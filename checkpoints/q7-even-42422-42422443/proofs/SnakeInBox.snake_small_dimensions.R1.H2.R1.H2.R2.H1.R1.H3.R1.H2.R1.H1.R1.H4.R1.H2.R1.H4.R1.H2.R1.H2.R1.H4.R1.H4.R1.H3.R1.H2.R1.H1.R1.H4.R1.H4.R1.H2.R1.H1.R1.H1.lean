import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s33503 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023647) (lf 120957419880486) (lf 57349)) (node (lf 1269903) (lf 878304192388087836) (lf 1269903) (lf 1269903)) (node (lf 1026937276495052932) (lf 7822257251347178405932) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 12819185706) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885902347) (lf 3522845) (lf 134154512400466) (lf 2885902347)) (node (lf 7046750245) (lf 14362894422) (lf 7046750245) (lf 7046750245)) (node (lf 50033618214931) (lf 8265123229802647207990) (lf 50033618214931) (lf 50033618214931)) (node (lf 1080994218402152620) (lf 945864779774967878) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1812111379) (lf 3359055) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 102264245534736) (lf 12282388627) (lf 12282388627)) (node (lf 1761493) (lf 138554572243056) (lf 1761493) (lf 1761493)) (node (lf 68727597867093) (lf 1044926379994693640) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393365) (lf 3506553) (lf 12416393365) (lf 12416393365)) (node (lf 136902151184537) (lf 123155503644696) (lf 136902151184537) (lf 136902151184537)) (node (lf 9298167940976811344028) (lf 14966423564) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615707) (lf 93468420816916) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597575) (lf 17249050873) (lf 127554758180906) (lf 1597575)) (node (lf 6509830169) (lf 819749701120606252) (lf 6509830169) (lf 6509830169)) (node (lf 15637995717) (lf 136350985551916) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 13288333382) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 3391789) (lf 9002902928456405270596) (lf 24740957888523)) (node (lf 90068884478223274941366282) (lf 1008919577168183374) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206032956583854226) (lf 117660629778496) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194319) (lf 1099000918181838922) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944596496389) (lf 3424599) (lf 15944596496389) (lf 15944596496389)) (node (lf 1515685) (lf 8265069165716397735952) (lf 1515685) (lf 1515685)) (node (lf 2039961) (lf 9150593983432754987092) (lf 2039961) (lf 2039961)) (node (lf 16980549845) (lf 16375513096) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698373275) (lf 89620667195420) (lf 14698373275) (lf 14698373275)) (node (lf 1532061) (lf 9298239960631389061144) (lf 1532061) (lf 1532061)) (node (lf 12987084341976450695200) (lf 14966489108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084829) (lf 8117450179329202356244) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 115461069619256) (lf 4630683653)) (node (lf 303139) (lf 1008901984982138926) (lf 303139) (lf 303139)) (node (lf 1053962173196812426) (lf 8265006131814288850990) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449976939) (lf 15839518828) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 3506487) (lf 9003002008747719229510) (lf 774704907278172292)) (node (lf 1351139264859291660) (lf 1135030264486920288) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14295916693) (lf 8265123235300205346880) (lf 14295916693) (lf 14295916693)) (node (lf 13577380161132323242064) (lf 1062977062656868447) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14295441557) (lf 3514795) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669491) (lf 85772107743256) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 122605479125012) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781975) (lf 8117234002149041668108) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 13087408144) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 102265050841116) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1044916484390510612) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 108862657576996) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 127556637229126) (lf 11208351879)) (node (lf 1368103) (lf 963872585778118714) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 102266795671606) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722712109) (lf 891820484734795844) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13892706439) (lf 3195205) (lf 13892706439) (lf 13892706439)) (node (lf 11142328850567594819598) (lf 8855139796094808195088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 131955623329876) (lf 1761367) (lf 1761367)) (node (lf 8255332435) (lf 747687700647411720) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429659287) (lf 3285391) (lf 14429659287) (lf 14429659287)) (node (lf 3825655833) (lf 8264961083723387158552) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 108858027065352) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712130805) (lf 134149814779916) (lf 16712130805) (lf 16712130805))) (node (node (lf 778273) (lf 10939990040) (lf 778273) (lf 778273)) (node (lf 581699) (lf 8855392004271011168284) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 909817291058266148) (lf 7047258181) (lf 7047258181)) (node (lf 1007727) (lf 8707745998485074772004) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 155655) (lf 9445859000902036996286) (lf 8560118003799113007142) (lf 155655)) (node (lf 1564823) (lf 10469531676) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 7822284272944942678060) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 1004410480452206634) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3522847) (lf 129757942218856) (lf 10403029131)) (node (lf 3825508361) (lf 15033983072) (lf 3825508361) (lf 3825508361)) (node (lf 102158438020455122562727954) (lf 9150449853951027707962) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1957999) (lf 1004423676470984774) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 3211601) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 9150449830861283524624) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101255833) (lf 8855392031758801862734) (lf 15101255833) (lf 15101255833)) (node (lf 13724918087124272316500) (lf 1044928579017981960) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3959660571) (lf 3375485) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909018) (lf 7896134288639582126104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 909804096918732812) (lf 1826911) (lf 1826911)) (node (lf 16980599027) (lf 111060607123476) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335443) (lf 17249018097) (lf 101167015591986) (lf 1335443)) (node (lf 10805813401) (lf 864785697394393132) (lf 10805813401) (lf 10805813401)) (node (lf 1663051) (lf 8855364991469339918380) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 14966931530) (lf 8121032807) (lf 8121032807))) (node (node (lf 9887652990688889487364) (lf 3408175) (lf 1098986069003206724) (lf 9887652990688889487364)) (node (lf 102816082649227) (lf 1008922875703066708) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 136352327729216) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040911055) (lf 134148203872319) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046451145187346) (lf 3391835) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443187365) (lf 8265096187314162008080) (lf 16443187365) (lf 16443187365)) (node (lf 67626206978131) (lf 8265123247394833252438) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147507) (lf 1044936275599491080) (lf 8121147507) (lf 8121147507))) (node (node (lf 18143888187405) (lf 1597475) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581213) (lf 7084324429206577840156) (lf 1581213) (lf 1581213)) (node (lf 15101304993) (lf 1004403881905946644) (lf 15101304993) (lf 15101304993)) (node (lf 68727329366109) (lf 945837291111841812) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 134152767569976) (lf 13221601413)) (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 61028331806795) (lf 123156980039726) (lf 61028331806795) (lf 61028331806795)) (node (lf 7181262891) (lf 882803389875388466) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3440955) (lf 9003002010946742485066) (lf 5301739535)) (node (lf 11611234445) (lf 83572547584016) (lf 11611234445) (lf 11611234445)) (node (lf 117112149942421) (lf 9150666030031676768320) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419347177) (lf 765688905285599240) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408773) (lf 3260771) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 6715389545532692463640) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 122605478772744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2039929) (lf 91268860657676) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 981891930814890000) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 9150449837458353291292) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1004396186398179364) (lf 1990887) (lf 1990887)) (node (lf 17249050861) (lf 120957285662756) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 115462277578826) (lf 13356032135)) (node (lf 3691307015) (lf 1135014320964337722) (lf 3691307015) (lf 3691307015)) (node (lf 8781650092016033906830) (lf 8265006136212335362102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144620) (lf 1004413780731969604) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44531361882121) (lf 3342661) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 7600833256674315042832) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672326) (lf 123159664394326) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662547) (lf 882795691481792520) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 3482023) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120705081) (lf 102264782405656) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 122609640030216) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956283625) (lf 1098955282677628940) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778267) (lf 1008895936929988632) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 9150593952646429409308) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1004418176631062564) (lf 7315693605) (lf 7315693605)) (node (lf 909407) (lf 8560280132286187012132) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1106053) (lf 8658067553) (lf 9003001991155533185062) (lf 1106053)) (node (lf 8191210140627507527822) (lf 963877533110681628) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 9150449846254446313516) (lf 14430101703) (lf 14430101703)) (node (lf 108203214782563847118569510) (lf 1044928579018416170) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13624270987) (lf 3260709) (lf 8117450199120411656248) (lf 13624270987)) (node (lf 1333122668064718884) (lf 16644595832) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 120410819158163) (lf 119859250413626) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584210991) (lf 1099000917913403462) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 3342673) (lf 12013707411) (lf 12013707411)) (node (lf 12416606357) (lf 119856431841296) (lf 12416606357) (lf 12416606357)) (node (lf 16711950549) (lf 9298122896727891165262) (lf 16711950549) (lf 16711950549)) (node (lf 16712114419) (lf 13153894408) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361555) (lf 3539325) (lf 10537361555) (lf 10537361555)) (node (lf 12550758555) (lf 8265096191712208519192) (lf 12550758555) (lf 12550758555)) (node (lf 778319) (lf 1044912086343999500) (lf 778319) (lf 778319)) (node (lf 16846315739) (lf 127553281785876) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 872488965) (lf 17248952513) (lf 120958225186866) (lf 872488965)) (node (lf 10805780625) (lf 963864889196724268) (lf 10805780625) (lf 10805780625)) (node (lf 12175256455500754599946) (lf 8265105209906579554348) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145191) (lf 1826896) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743115) (lf 3162419) (lf 8560280149878373056580) (lf 95117487743115)) (node (lf 8633859947400709554314) (lf 1080981571400237142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158293) (lf 9150512907644345892928) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 1044950569250971730) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 3244381) (lf 86321931657363) (lf 86321931657363)) (node (lf 2007189) (lf 8855401004873196158992) (lf 2007189) (lf 2007189)) (node (lf 104576584825608357357895706) (lf 9150666042126304673878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986896983) (lf 1098986069003108360) (lf 7986896983) (lf 7986896983))) (node (node (lf 10478164982626875818004) (lf 878285499884830736) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1417373) (lf 8264916049926136627228) (lf 1417373) (lf 1417373)) (node (lf 876645) (lf 1004411578487455764) (lf 876645) (lf 876645)) (node (lf 14020102025499227553884) (lf 91270471270436) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 882795696851353733) (lf 3244301) (lf 115461874925636) (lf 882795696851353733)) (node (lf 1351717) (lf 981884785264377910) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 8043735274921919152174) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 1062972119552196658) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3375425) (lf 9003056058540317540434) (lf 5301985295)) (node (lf 15906218149) (lf 8855121781696298680336) (lf 15906218149) (lf 15906218149)) (node (lf 14832803989) (lf 119860592590926) (lf 14832803989) (lf 14832803989)) (node (lf 140753663541484) (lf 990868890009567240) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1677910023) (lf 3506535) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 7822194189957278826520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 516104) (lf 1810525) (lf 1810525)) (node (lf 70926621122617) (lf 101164465455116) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537312397) (lf 1080943082922860560) (lf 10537312397) (lf 10537312397)) (node (lf 1441222253865320504) (lf 117658213859356) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1925315) (lf 14966620196) (lf 1925315) (lf 1925315)) (node (lf 16980549853) (lf 7231952429390097743908) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1677795333) (lf 3408153) (lf 134153975529546) (lf 1677795333)) (node (lf 127005875364007) (lf 963877535526600768) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 117659958689846) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091627) (lf 990899676537126980) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 87970662170764) (lf 3260743) (lf 87970662170764) (lf 87970662170764)) (node (lf 1071961176664227982) (lf 9150359758868735950864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134471) (lf 123159932829786) (lf 14430134471) (lf 14430134471)) (node (lf 16846315731) (lf 1062939679260966920) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330320810210796666888) (lf 3277173) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416639129) (lf 8265006119719660945432) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766869) (lf 129749620613128) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018089) (lf 90169885884436) (lf 17249018089) (lf 17249018089))) (node (node (lf 778255) (lf 1134996726496591896) (lf 778255) (lf 778255)) (node (lf 1459221260487139394) (lf 7822203208151649861676) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906709733) (lf 1062972118612672548) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 9003074047650059616292) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1597573) (lf 8658034753) (lf 108863060230186) (lf 1597573)) (node (lf 4362346525) (lf 1080971123422527516) (lf 4362346525) (lf 4362346525)) (node (lf 14430036103) (lf 117659287601196) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 12819300408) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3506473) (lf 9002956965054864048184) (lf 7453250302387237781643)) (node (lf 32438747504683) (lf 16913031292) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 138550948364346) (lf 133605092909203) (lf 133605092909203)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3293523) (lf 14161436819) (lf 14161436819)) (node (lf 2007219) (lf 138548129792016) (lf 2007219) (lf 2007219)) (node (lf 16711852185) (lf 8043744303011894837332) (lf 16711852185) (lf 16711852185)) (node (lf 16980582645) (lf 14093533192) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 3441023) (lf 12550627475) (lf 12550627475)) (node (lf 12953542829) (lf 9150548914451132366872) (lf 12953542829) (lf 12953542829)) (node (lf 1827023) (lf 1004392886789505044) (lf 1827023) (lf 1827023)) (node (lf 16846119099) (lf 7748461254658811691028) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 107764488110136) (lf 1409392645)) (node (lf 15100813457) (lf 11677319203) (lf 15100813457) (lf 15100813457)) (node (lf 120410416439435) (lf 9150593961442522431532) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016101) (lf 14967079004) (lf 16712016101) (lf 16712016101))) (node (node (lf 6346382602072256233604) (lf 3326259) (lf 9003074065242245660740) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 1117012567442522202) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 9150539929242110165056) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 1099000918718709842) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 3408225) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 9298239956233342550032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 9150666047623862812768) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 1044956066809085960) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 878301992559493136) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671697289372) (lf 7084369465202851627036) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 942187) (lf 945837291984273428) (lf 942187) (lf 942187)) (node (lf 16980599029) (lf 93469494558756) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2617368583) (lf 3408145) (lf 134153572876356) (lf 2617368583)) (node (lf 11611185285) (lf 864793393975787578) (lf 11611185285) (lf 11611185285)) (node (lf 131405532717255) (lf 8265123225404600696878) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 101161445752888) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3506497) (lf 13892722831) (lf 13892722831)) (node (lf 1433647) (lf 85771570872336) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 138552290541646) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 9932275720) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838921751) (lf 3244397) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 9297942723055982067736) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 105015708942344) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872528070710259515448) (lf 9395896332) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117288054694580748428) (lf 878297595049787416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559289) (lf 136349911810076) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 882795693293994020) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056887) (lf 8707691955289546227748) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1006739467) (lf 3326235) (lf 15838576720) (lf 1006739467)) (node (lf 1035927981061849222) (lf 14227767331) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513271053890756624) (lf 9150512902146787754038) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 139104396091565) (lf 1099000917779185732) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10738606222) (lf 3195211) (lf 10738606222) (lf 10738606222)) (node (lf 11289920815357227327522) (lf 100065222246416) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14430036119) (lf 131956428636256) (lf 14430036119) (lf 14430036119)) (node (lf 2007157) (lf 882796790993436680) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345582600) (lf 3375481) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136901614297241) (lf 113259898847256) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218653) (lf 738667311078342668) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 91269397528596) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319055) (lf 878297595318222876) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 7822239236948668891180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 1004413778718703654) (lf 16443613413) (lf 16443613413)) (node (lf 2056431) (lf 107763280150566) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 90117) (lf 2023615) (lf 127554489745446) (lf 90117)) (node (lf 1564827) (lf 864780749122306076) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 8264979109117012951084) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 14966669354) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3359007) (lf 127558113624156) (lf 5033517067)) (node (lf 3825524745) (lf 14631067738) (lf 3825524745) (lf 3825524745)) (node (lf 63227757748243) (lf 9150593966940080570422) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135039063399415980) (lf 1004418178912763974) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 3422724115) (lf 3490127) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 105562780467216) (lf 16308953267) (lf 16308953267)) (node (lf 16711868629) (lf 138555109113976) (lf 16711868629) (lf 16711868629)) (node (lf 66528306045013) (lf 11408850952) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416458905) (lf 3539321) (lf 12416458905) (lf 12416458905)) (node (lf 1116998273120780440) (lf 131951596797976) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1135030266232520860) (lf 1004400582834143244) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615675) (lf 97866467393556) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 17249050865) (lf 129753781469226) (lf 1204363)) (node (lf 4362346513) (lf 878301994438541356) (lf 4362346513) (lf 4362346513)) (node (lf 1908935) (lf 138550008840236) (lf 1908935) (lf 1908935)) (node (lf 15503777959) (lf 14966898758) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 3440941) (lf 8117477227315245695044) (lf 15944059559941)) (node (lf 90068884532266470469812234) (lf 1008919579315667022) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 119859653066816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194287) (lf 115461539381328) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515669) (lf 9150512881256066826256) (lf 1515669) (lf 1515669)) (node (lf 1117015867253227672) (lf 9150666041026793046100) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443547861) (lf 882806686598234120) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618171440365453450) (lf 94568939282476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2072763) (lf 9298275989428408090648) (lf 2072763) (lf 2072763)) (node (lf 106390194929471084095471648) (lf 801722103908155412) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727732019293) (lf 9002893894868871446548) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 120958627840056) (lf 4630814725)) (node (lf 319523) (lf 837769597188259894) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 113261375242286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 16375513183) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907479523460) (lf 3522871) (lf 1098989367538090058) (lf 774704907479523460)) (node (lf 1351139264859242508) (lf 5756068777307456864272) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 121510330785989) (lf 8855446067257749012544) (lf 121510330785989) (lf 121510330785989)) (node (lf 13577380161132323209296) (lf 1099008066416705644) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537312389) (lf 3539297) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 8264843990133075312664) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 122609103093823) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 90169349013516) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345243) (lf 927831143100301328) (lf 14832345243) (lf 14832345243)) (node (lf 516143) (lf 105563585773596) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1062930883168428052) (lf 1876163) (lf 1876163)) (node (lf 141304224719069) (lf 111061680865316) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355835527) (lf 3424531) (lf 129755660517446) (lf 13355835527)) (node (lf 3691372583) (lf 981891933633462330) (lf 3691372583) (lf 3691372583)) (node (lf 999912930287337614) (lf 105565330604086) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68726792478765) (lf 1004411581708681284) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13892968591) (lf 3227973) (lf 13892968591) (lf 13892968591)) (node (lf 96218744414351) (lf 6862963493724590800912) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003847) (lf 136353669906516) (lf 65426781003847) (lf 65426781003847)) (node (lf 7718199347) (lf 765702099425329160) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 3375473) (lf 12282159251) (lf 12282159251)) (node (lf 8120639543) (lf 9150404799263056248856) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 111057050353672) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130793) (lf 8117396131735627300876) (lf 16712130793) (lf 16712130793))) (node (node (lf 221207) (lf 13087473688) (lf 221207) (lf 221207)) (node (lf 614467) (lf 8043744272225569259548) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1004413778584485924) (lf 7047258149) (lf 7047258149)) (node (lf 1007711) (lf 9002893903664964468772) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 155659) (lf 2105473) (lf 7748515307749944885286) (lf 155659)) (node (lf 1826967) (lf 13087506460) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 7896071249239915102252) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 909820589593149482) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3178789) (lf 134155988795496) (lf 11476770955)) (node (lf 7046897701) (lf 16107462768) (lf 7046897701) (lf 7046897701)) (node (lf 102158438020456222074355730) (lf 113262180548666) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211051) (lf 1044943972181205062) (lf 7584211051) (lf 7584211051))) (node (node (lf 82814444134824463330082835) (lf 3244369) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8929061901273685835922) (lf 113259361976336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2040023) (lf 9150539936938691559502) (lf 2040023) (lf 2040023)) (node (lf 13724936101522781798484) (lf 1062942977795899400) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6107144219) (lf 3391869) (lf 6107144219) (lf 6107144219)) (node (lf 11585104751532957843482) (lf 8265069170114444247064) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794719) (lf 945832893937762316) (lf 794719) (lf 794719)) (node (lf 16980599019) (lf 9932767252) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 17249018081) (lf 107764085456946) (lf 1597587)) (node (lf 10805813393) (lf 864785690951942188) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 8265096202707324796972) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032805) (lf 655423) (lf 8121032805) (lf 8121032805))) (node (node (lf 9887652997285959254020) (lf 3457327) (lf 8117513256112264724548) (lf 9887652997285959254020)) (node (lf 129205167055019) (lf 1008922877850550356) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 138551351017536) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040911023) (lf 134155384815696) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981044251920580612) (lf 3440987) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443187349) (lf 8855391997673941401616) (lf 16443187349) (lf 16443187349)) (node (lf 51133398278171) (lf 8855419057754612645974) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147495) (lf 1098979471933243400) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129505521685) (lf 119857706909763) (lf 51129505521685) (lf 51129505521685)) (node (lf 2072769) (lf 94568469331996) (lf 2072769) (lf 2072769)) (node (lf 17248821409) (lf 882786897200971796) (lf 17248821409) (lf 17248821409)) (node (lf 114852675792889672658419804) (lf 8117513229723985657876) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 108864805060676) (lf 11074183301)) (node (lf 1368227) (lf 13087719478) (lf 1368227) (lf 1368227)) (node (lf 61028331806791) (lf 131953073193006) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 1004410480989077554) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239499) (lf 3473723) (lf 1098993765584617552) (lf 3154239499)) (node (lf 15906218155) (lf 7600743184681767469072) (lf 15906218155) (lf 15906218155)) (node (lf 134704470319253) (lf 9298276011418640646208) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153054011731837160) (lf 9395339272) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7822122132367603810436) (lf 3309923) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968418983) (lf 6862963498122637312024) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 105014366601224) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440393833) (lf 93467883945996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805813389) (lf 1008895936393117712) (lf 10805813389) (lf 10805813389)) (node (lf 1564847) (lf 9298023790048298139676) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 11006369828) (lf 1892547) (lf 1892547)) (node (lf 17249050845) (lf 127554355527716) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 891803995751956615) (lf 3293461) (lf 120959835799626) (lf 891803995751956615)) (node (lf 56628540203047) (lf 12886237248) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192783) (lf 9150449851752004452406) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314407980) (lf 122608700489796) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10035172900632860393480) (lf 3162439) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 855780147877691534) (lf 7822194185559232315408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12617996332616565440534) (lf 131955757547606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662515) (lf 90165322481672) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 3506545) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 9150422813661565763608) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890978005) (lf 120952453586952) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018101) (lf 8117513225325939146764) (lf 17249018101) (lf 17249018101))) (node (node (lf 188431) (lf 1008913529116033048) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 9298275991627431346204) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 990882084351082532) (lf 7852564549) (lf 7852564549)) (node (lf 115457138689183988937637950) (lf 9003001990056021557284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1138821) (lf 8658067521) (lf 97867943788586) (lf 1138821)) (node (lf 1318945) (lf 981891931620196380) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 9298023798844391161900) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1062972119015325738) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3309861) (lf 8707746009480191049784) (lf 11476885643)) (node (lf 1333122668064718856) (lf 16912449571) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 133604958691475) (lf 123157785346106) (lf 133604958691475) (lf 133604958691475)) (node (lf 7449960527) (lf 122609103142986) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 3162451) (lf 14161191059) (lf 14161191059)) (node (lf 16443187379) (lf 123154966773776) (lf 16443187379) (lf 16443187379)) (node (lf 15101239449) (lf 8265123242996786741326) (lf 15101239449) (lf 15101239449)) (node (lf 16980549875) (lf 13288128520) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361547) (lf 3359103) (lf 10537361547) (lf 10537361547)) (node (lf 16845856939) (lf 9150539907251877609496) (lf 16845856939) (lf 16845856939)) (node (lf 1843423) (lf 1062926485121916940) (lf 1843423) (lf 1843423)) (node (lf 16846315707) (lf 129752305074196) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409359877) (lf 17248821441) (lf 127555295051826) (lf 1409359877)) (node (lf 12953329817) (lf 981879287706239020) (lf 12953329817) (lf 12953329817)) (node (lf 12175328513094792527882) (lf 9150548925446248644652) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712016103) (lf 14093639762) (lf 16712016103) (lf 16712016103))) (node (node (lf 86321394720901) (lf 3227955) (lf 9003002007648207601732) (lf 86321394720901)) (node (lf 8633913990596238000266) (lf 1008926174237950042) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 8043735284817523802176) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856946281) (lf 1062964968028889170) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268876947) (lf 3277149) (lf 10268876947) (lf 10268876947)) (node (lf 16443023509) (lf 8265123208911926280208) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825607806998102042) (lf 8855446081551400173658) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986667575) (lf 990900775847247880) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164982626875817996) (lf 734172510832263184) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2072749) (lf 95667980976156) (lf 2072749) (lf 2072749)) (node (lf 942181) (lf 909808494965243924) (lf 942181) (lf 942181)) (node (lf 14020102025498824900700) (lf 6789149506826970382372) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 120959433146436) (lf 1006706695)) (node (lf 3020201989) (lf 1008906383028650038) (lf 3020201989) (lf 3020201989)) (node (lf 61028197556239) (lf 8265096203806836424750) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943819) (lf 1099000916571226162) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3408193) (lf 9003056064037875679324) (lf 9731956875)) (node (lf 130303739076749) (lf 9150269686876188377104) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416773) (lf 123159127523406) (lf 16443416773) (lf 16443416773)) (node (lf 140753663541480) (lf 1062926485121237000) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3691192343) (lf 3539303) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 8264916047727113371672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 1564680) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077753) (lf 107761535320076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572181645) (lf 878287699444989976) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 119857237147676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 1004400584444756004) (lf 1925283) (lf 1925283)) (node (lf 16980484317) (lf 828752496758816804) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1677860873) (lf 3424537) (lf 14093533264) (lf 1677860873)) (node (lf 819750800901554310) (lf 1116999922857476160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513271053890756686) (lf 119858981978166) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057873069) (lf 1004423676336767044) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87970662170764) (lf 3293511) (lf 87970662170764) (lf 87970662170764)) (node (lf 8781505959233624260750) (lf 9297933711458680799248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650899) (lf 131956025983066) (lf 16577650899) (lf 16577650899)) (node (lf 16846315699) (lf 1098968476816801800) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428900450345598996) (lf 3309941) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622839) (lf 8855301930079440338968) (lf 16711622839) (lf 16711622839)) (node (lf 121510733455517) (lf 134155384815624) (lf 121510733455517) (lf 121510733455517)) (node (lf 141303956185273) (lf 7231862348601457147924) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86441664369572614215221262) (lf 1135014318682636312) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459212463387459588) (lf 8264925065921484406828) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443580645) (lf 1099000915631702052) (lf 16443580645) (lf 16443580645)) (node (lf 2105567) (lf 93469628776486) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138823) (lf 8657969249) (lf 11409162282) (lf 1138823)) (node (lf 6509830173) (lf 1116982328255512604) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 119858310889516) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 14966784056) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3162411) (lf 8560280143281303289912) (lf 1155085)) (node (lf 58827026571307) (lf 954876383787122766) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929206034056162730178) (lf 8265123232001670463546) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 110620845065368920025317422) (lf 1044946171204460618) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 3342675) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 7822347307946563190800) (lf 12013838485) (lf 12013838485)) (node (lf 2040033) (lf 8265123246295321624660) (lf 2040033) (lf 2040033)) (node (lf 16712114405) (lf 14764703752) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111123) (lf 3506559) (lf 14698111123) (lf 14698111123)) (node (lf 12953542813) (lf 8265123213309972791320) (lf 12953542813) (lf 12953542813)) (node (lf 1843297) (lf 747678908379611156) (lf 1843297) (lf 1843297)) (node (lf 9298289549712696230074) (lf 8117396136133673811988) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483134469) (lf 3195139) (lf 108863999754296) (lf 2483134469)) (node (lf 15101075617) (lf 11678277678) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173398212802) (lf 9298167914032467279916) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712081641) (lf 15570108511) (lf 16712081641) (lf 16712081641))) (node (node (lf 702640716170477700) (lf 3359031) (lf 1098987168514834502) (lf 702640716170477700)) (node (lf 59926403964965) (lf 1135026965952036954) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832804051) (lf 9298113881832055013440) (lf 14832804051) (lf 14832804051)) (node (lf 70926084186193) (lf 1044956066809110620) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 86321931657349) (lf 3440993) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 6346382606463792283672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 9298240000213807661152) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130743) (lf 1098999263142838280) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361557) (lf 837759150552727568) (lf 10537361557) (lf 10537361557)) (node (lf 1564735) (lf 100066027552796) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1004418175557320724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067180253) (lf 97867541135396) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764852231) (lf 3440913) (lf 13288210502) (lf 4764852231)) (node (lf 15369347237) (lf 12483584058) (lf 15369347237) (lf 15369347237)) (node (lf 113813078204559) (lf 9150593962542034059310) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 1004418177973239864) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3522881) (lf 11745222795) (lf 11745222795)) (node (lf 61026049777679) (lf 7822122127965194256400) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206549) (lf 117661971955796) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255348851) (lf 882786895388639240) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893331) (lf 3309933) (lf 10268893331) (lf 10268893331)) (node (lf 4362543159) (lf 7084369463003828371480) (lf 4362543159) (lf 4362543159)) (node (lf 51133398294557) (lf 122607894986760) (lf 51133398294557) (lf 51133398294557)) (node (lf 13872496543863466164280) (lf 120955675049996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 270363) (lf 878301993096364056) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 138548935098396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 1004410480049553444) (lf 1876069) (lf 1876069)) (node (lf 1056879) (lf 7748515306650433257508) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2885787659) (lf 3391773) (lf 16375513168) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 14228414548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 8265096208204882935862) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 909835982755938374) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10738606220) (lf 3244363) (lf 10738606220) (lf 10738606220)) (node (lf 11289920813158002606098) (lf 7822239221555506102288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116164807) (lf 136354475212896) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 891803990382395400) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893333) (lf 3408249) (lf 10268893333) (lf 10268893333)) (node (lf 12953526425) (lf 116558433779736) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 1004392886252634124) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056315) (lf 7231871355800711905300) (lf 2056315) (lf 2056315))) (node (node (lf 1564833) (lf 819744752848519196) (lf 1564833) (lf 1564833)) (node (lf 15369674949) (lf 8264961094718503436332) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 1004423674323501094) (lf 15906676933) (lf 15906676933)) (node (lf 2056415) (lf 108862791794726) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 155653) (lf 1958111) (lf 129753513033766) (lf 155653)) (node (lf 1826971) (lf 10469269532) (lf 1826971) (lf 1826971)) (node (lf 56630687948871) (lf 105564659515436) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041038983332) (lf 1004403883382341674) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 80396297311661228071944203) (lf 3440927) (lf 129757136912476) (lf 80396297311661228071944203)) (node (lf 7046897703) (lf 14631329882) (lf 7046897703) (lf 7046897703)) (node (lf 102158438020456222141603906) (lf 9150666024534118629430) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135037413930598572) (lf 990900782491205702) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570207763) (lf 3539279) (lf 5570207763) (lf 5570207763)) (node (lf 102816619585683) (lf 7822284257551779889168) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843415) (lf 7896161339924160348238) (lf 1843415) (lf 1843415)) (node (lf 112434676557187077582389332) (lf 909820588183601160) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 828750302635278484) (lf 3187075) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 136349643374616) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 1004410478438940684) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8255266907) (lf 101165002326036) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 1335435) (lf 17249050849) (lf 134151828045866) (lf 1335435)) (node (lf 6509830161) (lf 837764099630121004) (lf 6509830161) (lf 6509830161)) (node (lf 1908933) (lf 7822347323339725979692) (lf 1908933) (lf 1908933)) (node (lf 1908841) (lf 13557555274) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3457325) (lf 8707773037675025088580) (lf 24740957921293)) (node (lf 96218878664843) (lf 1080977171206242382) (lf 96218878664843) (lf 96218878664843)) (node (lf 1744981) (lf 123158187999296) (lf 1744981) (lf 1744981)) (node (lf 16040943823) (lf 122609640030288) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182728842672787832836) (lf 3539287) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2007225) (lf 7896161305839299887120) (lf 2007225) (lf 2007225)) (node (lf 1794139) (lf 9298239993616737894484) (lf 1794139) (lf 1794139)) (node (lf 9298276040563618513108) (lf 945857082320945160) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 102265520676922) (lf 1286173) (lf 1286173)) (node (lf 16980074653) (lf 6420241642551826022428) (lf 16980074653) (lf 16980074653)) (node (lf 12987084341976450596896) (lf 1004400583371014164) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926889558125) (lf 7748524305053594992660) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 127555697705016) (lf 10000375941)) (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 116559910174766) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 16376389748) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3359035) (lf 8117513259410799607882) (lf 1171471)) (node (lf 11611234469) (lf 6715299469142098378768) (lf 11611234469) (lf 11611234469)) (node (lf 134705007206611) (lf 9150593972437638709312) (lf 134705007206611) (lf 134705007206611)) (node (lf 13577380161132188991568) (lf 666609712007053320) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 117108525670533) (lf 3162467) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 9150287705672744402968) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 76972189384712) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577650871) (lf 6789140486433576091660) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 954870333050617872) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 8265006121918684200988) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1062972117538930708) (lf 1876131) (lf 1876131)) (node (lf 17249050869) (lf 11006509092) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 11208417415) (lf 3490067) (lf 134153707094086) (lf 11208417415)) (node (lf 3154436103) (lf 1008908582051905594) (lf 3154436103) (lf 3154436103)) (node (lf 1071978770998050958) (lf 7600923349557583544374) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727060930605) (lf 909834881834975295) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842263877932630150) (lf 3260741) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 7084324422609508073488) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 138552693194836) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896691) (lf 11006148616) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3441009) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 9297978751853001097240) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 122609103093768) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905775456441) (lf 8117459182130410602508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 221199) (lf 927848735823216664) (lf 221199) (lf 221199)) (node (lf 680003) (lf 9298122869240100470812) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 122606553006116) (lf 7852630117) (lf 7852630117)) (node (lf 974959) (lf 8117513238520078680100) (lf 974959) (lf 974959))))) (node (node (node (node (lf 286739) (lf 8658067577) (lf 9002893904764476096550) (lf 286739)) (node (lf 1564815) (lf 927848736091652124) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 8265006130714777223212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927751) (lf 1004418177033715754) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3195173) (lf 134156257230956) (lf 13624254603)) (node (lf 7046733833) (lf 16107724912) (lf 7046733833) (lf 7046733833)) (node (lf 120410953392339) (lf 116560715481146) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211047) (lf 1062958370959122502) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 3260753) (lf 10134659219) (lf 10134659219)) (node (lf 1515699) (lf 116557896908816) (lf 1515699) (lf 1515699)) (node (lf 1761433) (lf 8043744299713359953998) (lf 1761433) (lf 1761433)) (node (lf 13724936103172250566740) (lf 11945787400) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6107389979) (lf 3416479) (lf 6107389979) (lf 6107389979)) (node (lf 12550824107) (lf 9150512885654113337368) (lf 12550824107) (lf 12550824107)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 16980599003) (lf 115458653700116) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7158066364012550996100) (lf 17249018049) (lf 11946033202) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 11544059948) (lf 12953329821) (lf 12953329821)) (node (lf 50033081278475) (lf 9150539918246993887276) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121098345) (lf 1564752) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887652997286160605188) (lf 3506479) (lf 8560235113882099269700) (lf 9887652997286160605188)) (node (lf 6862972516324592599178) (lf 1080980471888609364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158341) (lf 7822347334334842257472) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040714415) (lf 990907373118521426) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981046450943836164) (lf 3490139) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1351829) (lf 9150539902853831098384) (lf 1351829) (lf 1351829)) (node (lf 67626206978123) (lf 9150566962934502342742) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147479) (lf 945863679390810120) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 123156241842243) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953428125) (lf 7822194192156302082076) (lf 12953428125) (lf 12953428125)) (node (lf 1153045214564941984) (lf 1004410478975811604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14020102025499227619436) (lf 9002956945263654748180) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 111063828348996) (lf 13221666949)) (node (lf 1400995) (lf 927848737836482614) (lf 1400995) (lf 1400995)) (node (lf 44535523106831) (lf 136351119769646) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846266603) (lf 1004413779524010034) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3506491) (lf 8560280157574954451026) (lf 5301723147)) (node (lf 130303739125901) (lf 7822104113566684741648) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832804037) (lf 116562057658446) (lf 14832804037) (lf 14832804037)) (node (lf 1153054011731837160) (lf 801717702841434120) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 3342691) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7084324427007554584600) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 90166329114632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528440393785) (lf 8117333081340843999244) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506840682637) (lf 1080943082922598416) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 113260167282716) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 12819136548) (lf 1892515) (lf 1892515)) (node (lf 139104664527069) (lf 129753378816036) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1140924423) (lf 3326229) (lf 127556905664586) (lf 1140924423)) (node (lf 56628540137479) (lf 13087801408) (lf 56628540137479) (lf 56628540137479)) (node (lf 53331750412305) (lf 113261912113206) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788191944845590572) (lf 945863680263340100) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035389081661512728588) (lf 3211591) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1071961176664260774) (lf 8264916043329066860560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672278) (lf 136353804124246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 990882084149297160) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 3539313) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639513) (lf 105563317338136) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218715) (lf 120952655151112) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114409) (lf 8560280119092047478796) (lf 16712114409) (lf 16712114409))) (node (node (lf 516119) (lf 1080953530968047640) (lf 516119) (lf 516119)) (node (lf 1728707) (lf 7084333445201925619756) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1004423674189283364) (lf 7852564517) (lf 7852564517)) (node (lf 2105595) (lf 8707908128071660404772) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1204357) (lf 8658034801) (lf 101166478721066) (lf 1204357)) (node (lf 2214830105) (lf 1008895937198424092) (lf 2214830105) (lf 2214830105)) (node (lf 13893165191) (lf 113261241024556) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 1099000916034355242) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624369291) (lf 3326245) (lf 9002893914660080746552) (lf 13624369291)) (node (lf 1333122668064702472) (lf 16912769148) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 133605361377491) (lf 131953878499386) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449960495) (lf 945866978798223434) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161207443) (lf 3195219) (lf 14161207443) (lf 14161207443)) (node (lf 1466533) (lf 131951059927056) (lf 1466533) (lf 1466533)) (node (lf 2040021) (lf 9150593980134220103758) (lf 2040021) (lf 2040021)) (node (lf 16443662549) (lf 13556596744) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550643867) (lf 3383707) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 9298113859841822457880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 1099000914021089292) (lf 1827035) (lf 1827035)) (node (lf 16846250203) (lf 134150351650836) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483101701) (lf 9482761497348356702400) (lf 129754318340146) (lf 2483101701)) (node (lf 15100813465) (lf 1135001675037114412) (lf 15100813465) (lf 15100813465)) (node (lf 12175328519691862294538) (lf 9298122878036193493036) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905372803301) (lf 14966997074) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95117487743109) (lf 3277107) (lf 8707908145663846449220) (lf 95117487743109)) (node (lf 8633913991695749628042) (lf 1008926176385433690) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 8265096213702441074752) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946257) (lf 1062972121699680338) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537312403) (lf 3318163) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476094877844) (lf 9150593946049359642640) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510733439179) (lf 9150593986731289870426) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 990907372917112840) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478164980977407000588) (lf 878287698908119056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2072733) (lf 7822203199355556839452) (lf 2072733) (lf 2072733)) (node (lf 876647) (lf 1004413777510744084) (lf 876647) (lf 876647)) (node (lf 139105067245805) (lf 8117315080136474017828) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2617319431) (lf 3326221) (lf 127556503011396) (lf 2617319431)) (node (lf 6778363941) (lf 1116999922186387510) (lf 6778363941) (lf 6778363941)) (node (lf 100949364644900102929465358) (lf 9150539919346505515054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1004410481391730744) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3440961) (lf 9003074085033454960744) (lf 9731956871)) (node (lf 15906218125) (lf 9297843639466133225488) (lf 15906218125) (lf 15906218125)) (node (lf 14295802005) (lf 131955220676686) (lf 14295802005) (lf 14295802005)) (node (lf 140753663525096) (lf 1098955282677071880) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5838675991) (lf 3178861) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 9297933715856727310360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 778248) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259515496) (lf 108861046964236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14832345237) (lf 774708756306296856) (lf 14832345237) (lf 14832345237)) (node (lf 1441222253865320480) (lf 123155772080156) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990851) (lf 860288694903832612) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131228) (lf 8117396144929766834212) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9739988966106397196292) (lf 3473689) (lf 14764703824) (lf 9739988966106397196292)) (node (lf 1035927981531652258) (lf 13825761358) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1513262256791076880) (lf 123157516910646) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104396091621) (lf 1044942872669577284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731948684) (lf 3342663) (lf 9731948684) (lf 9731948684)) (node (lf 1466419) (lf 95667175669776) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 136354072559706) (lf 14430134423) (lf 14430134423)) (node (lf 16309182643) (lf 11140382728) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428896601853558792) (lf 3342709) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 9150449835259330035736) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103053766813) (lf 666609717040283660) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018041) (lf 7748371182666264117268) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319067) (lf 774708756574732316) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 7084369473998944649260) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241477) (lf 12819152934) (lf 15638241477) (lf 15638241477)) (node (lf 2105535) (lf 97867675353126) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204359) (lf 8657969217) (lf 115460130095146) (lf 1204359)) (node (lf 2214797329) (lf 1116999920441557020) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 123156845821996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 13154115652) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 3244331) (lf 9003002001051137835064) (lf 15944059559947)) (node (lf 58827831894059) (lf 963883583041880142) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043744303020015894674) (lf 113262583201856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194347) (lf 1062960569982378058) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 16443138213) (lf 7896134284241535614992) (lf 16443138213) (lf 16443138213)) (node (lf 1843353) (lf 9150566961834990714964) (lf 1843353) (lf 1843353)) (node (lf 16712114389) (lf 15570108424) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627467) (lf 3539327) (lf 12550627467) (lf 12550627467)) (node (lf 16980123835) (lf 9150593950447406153752) (lf 16980123835) (lf 16980123835)) (node (lf 70925010313297) (lf 1004393986301149204) (lf 70925010313297) (lf 70925010313297)) (node (lf 2072701) (lf 9002839851673342902292) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 111063023042616) (lf 4630618117)) (node (lf 8265006124671490523280) (lf 11677491246) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 981897982089117834) (lf 9150666019036560490540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621465828) (lf 15571083368) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 774698310208405636) (lf 3424567) (lf 8117513257211776352326) (lf 774698310208405636)) (node (lf 59926403964941) (lf 1080987066810892384) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916741) (lf 8043744292016778559552) (lf 14295916741) (lf 14295916741)) (node (lf 13577380161132323242088) (lf 1062970465587028060) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537345173) (lf 3473761) (lf 10537345173) (lf 10537345173)) (node (lf 101717107957927) (lf 6715317487938654404632) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 9298276029010826690656) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880279) (lf 1062977062656868360) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230805) (lf 864780748316999696) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 8264961085922410414108) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 990873288258060308) (lf 1892581) (lf 1892581)) (node (lf 16980599021) (lf 101166076067876) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4764917767) (lf 3457297) (lf 115462009143366) (lf 4764917767)) (node (lf 15369281669) (lf 13087752250) (lf 15369281669) (lf 15369281669)) (node (lf 131405532717199) (lf 9298167915131978907694) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 1062950674377728056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3547567) (lf 13892706443) (lf 13892706443)) (node (lf 11142328850567594852390) (lf 8043483056850111528976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704470204565) (lf 119860995244116) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679251) (lf 945837291111350280) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893319) (lf 3342701) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 100065759117336) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 107758515421192) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259417144) (lf 127552744914956) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 270359) (lf 837759151089598488) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 7896134290838605381660) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 891802892548751396) (lf 7315726437) (lf 7315726437)) (node (lf 1056863) (lf 8117450188125295378468) (lf 1056863) (lf 1056863)))) (node (node (node (lf 5033271307) (lf 3440925) (lf 120960372670546) (lf 5033271307)) (node (lf 3825524773) (lf 14228676692) (lf 3825524773) (lf 3825524773)) (node (lf 50033618231379) (lf 9150539923744552026166) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135039063399416036) (lf 1004413780866187334) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (node (lf 11289920815357025861650) (lf 8855256889685120040976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 138553498501216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306159701) (lf 909818389160312840) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416393367) (lf 3424633) (lf 12416393367) (lf 12416393367)) (node (lf 16711688377) (lf 117657945423896) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520916) (lf 12818939916) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615731) (lf 7748380189865518874644) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826977) (lf 878301993364799516) (lf 1826977) (lf 1826977)) (node (lf 14295801989) (lf 9150404810258172526636) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 1062972118746890278) (lf 15906676901) (lf 15906676901)) (node (lf 2056383) (lf 111061815083046) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 90119) (lf 1958079) (lf 134151559610406) (lf 90119)) (node (lf 1237135) (lf 10940022812) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 7600923344060025405484) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 882798991828877354) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3490079) (lf 134155183489116) (lf 9597722763)) (node (lf 7046750217) (lf 15033720928) (lf 7046750217) (lf 7046750217)) (node (lf 102158438002440724053245970) (lf 105565599039546) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135039063399366828) (lf 990900776048754758) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5570256915) (lf 3178833) (lf 5570256915) (lf 5570256915)) (node (lf 133602945163411) (lf 8265006115321614434320) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711950551) (lf 8265096221399022469198) (lf 16711950551) (lf 16711950551)) (node (lf 13724936103172250681428) (lf 990885382684229640) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 138548666662936) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232471708) (lf 891789698409218060) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8255135803) (lf 107762072190996) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1597579) (lf 17249050817) (lf 8117513241818613563434) (lf 1597579)) (node (lf 6510092321) (lf 878304193461829676) (lf 6510092321) (lf 6510092321)) (node (lf 15570878660) (lf 8265069181109560524844) (lf 15570878660) (lf 15570878660)) (node (lf 66528037642343) (lf 13556768842) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887580933094851559428) (lf 3359023) (lf 9002920942854914785348) (lf 9887580933094851559428)) (node (lf 129204361732267) (lf 1135020368882270286) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995625029) (lf 131954281152576) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040943791) (lf 120959097602128) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980732527781374738436) (lf 3359067) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416491669) (lf 8043735258429244735504) (lf 12416491669) (lf 12416491669)) (node (lf 51133398278219) (lf 9298276022413756923988) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 990893079265738760) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 105564055560256) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581229) (lf 6715389547731715719196) (lf 1581229) (lf 1581229)) (node (lf 17248821469) (lf 828743701672427540) (lf 17248821469) (lf 17248821469)) (node (lf 70926889492573) (lf 7748542319452104507412) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 129754720993336) (lf 11074117765)) (node (lf 417827) (lf 878307492667850806) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 117659421818926) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960523) (lf 1004403883919212594) (lf 7449960523) (lf 7449960523))) (node (node (lf 3154255887) (lf 3391803) (lf 9002956974950468698186) (lf 3154255887)) (node (lf 95119232770189) (lf 7084234350616960499728) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330785941) (lf 9298167925027583557696) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192107241) (lf 738667307118723080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295474325) (lf 3228003) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 9297861658262689251352) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 81370235961352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9150697582724241866934) (lf 7231862344203410636812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805813397) (lf 963877532305375248) (lf 10805813397) (lf 10805813397)) (node (lf 1564859) (lf 8855301932278463594524) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1099000914557960212) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 115459727441956) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 13556645962) (lf 13355901063)) (node (lf 6912598055) (lf 1135009371618508858) (lf 6912598055) (lf 6912598055)) (node (lf 1071978770998018190) (lf 7822284278442500816950) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13429788193594314408036) (lf 909834883244310596) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3293509) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 94567664025616) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426780905495) (lf 119861129461846) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846332147) (lf 828752495148040200) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 3457393) (lf 14429905047) (lf 14429905047)) (node (lf 4362543129) (lf 7084387477402337886232) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861204) (lf 115455096930312) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712130745) (lf 8117477196528920117260) (lf 16712130745) (lf 16712130745))) (node (node (lf 516123) (lf 981891931351760920) (lf 516123) (lf 516123)) (node (lf 1614019) (lf 8265123215508996046876) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 945846088077295652) (lf 7315693637) (lf 7315693637)) (node (lf 974943) (lf 9002956954059747770404) (lf 974943) (lf 974943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067569) (lf 9002956955159259398182) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 954870333855924252) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 8855301941074556616748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 1004423674591936554) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3227941) (lf 7748515317645549535288) (lf 11476787339)) (node (lf 7046897673) (lf 16644333688) (lf 7046897673) (lf 7046897673)) (node (lf 133605361361107) (lf 117660227125306) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584211023) (lf 1062972120894373958) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 3293521) (lf 10403094675) (lf 10403094675)) (node (lf 12416606373) (lf 117657408552976) (lf 12416606373) (lf 12416606373)) (node (lf 1843413) (lf 8265105228598277226574) (lf 1843413) (lf 1843413)) (node (lf 139104933028083) (lf 12348489736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85232590957988797898440714) (lf 3506557) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16845856947) (lf 9298086838244058185752) (lf 16845856947) (lf 16845856947)) (node (lf 778327) (lf 990868890211549196) (lf 778327) (lf 778327)) (node (lf 16980598971) (lf 120956211920916) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 17248952545) (lf 115460666966066) (lf 1089541)) (node (lf 15100813469) (lf 13087637548) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 9298113870836938735660) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803303) (lf 778320) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 86321394720907) (lf 3522863) (lf 9002956971651933814852) (lf 86321394720907)) (node (lf 8633913991695816810658) (lf 981902379597906006) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 46734814781461) (lf 8265069192104676802624) (lf 46734814781461) (lf 46734814781461)) (node (lf 8855513644349823500462) (lf 1004423677276291154) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046451145187332) (lf 3539291) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2007205) (lf 9298113855443775946768) (lf 2007205) (lf 2007205)) (node (lf 104576584825608357357961242) (lf 9298140915524447191126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 990899676335603720) (lf 8121147447) (lf 8121147447))) (node (node (lf 10477894764999764770828) (lf 138549404860483) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16980123821) (lf 7895981168451274506268) (lf 16980123821) (lf 16980123821)) (node (lf 843877) (lf 891794096455729172) (lf 843877) (lf 843877)) (node (lf 14020102025499227619420) (lf 9003001981259928535060) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13221798021) (lf 3440907) (lf 13153992772) (lf 13221798021)) (node (lf 1466531) (lf 963877534855512118) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 138550143057966) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 122607492530226) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723143) (lf 3350935) (lf 9003002015344788996178) (lf 5301723143)) (node (lf 11611185293) (lf 8264825971336519286800) (lf 11611185293) (lf 11611185293)) (node (lf 16443482325) (lf 117661569302606) (lf 16443482325) (lf 16443482325)) (node (lf 132507124990184) (lf 882782497342062600) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1677910035) (lf 3424615) (lf 1677910035) (lf 1677910035)) (node (lf 7010591510958326464662) (lf 94568200896536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 122606552645640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621122665) (lf 97865930522636) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14832378013) (lf 1080953530431176720) (lf 14832378013) (lf 14832378013)) (node (lf 1441187619047669792) (lf 116558702215196) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990891) (lf 11006631972) (lf 1990891) (lf 1990891)) (node (lf 16980549869) (lf 134151425392676) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1677795335) (lf 3375385) (lf 129755928952906) (lf 1677795335)) (node (lf 100617059360903) (lf 963875884313002048) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 116560447045686) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314358828) (lf 1004418178778546244) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10035389081661512728584) (lf 3227975) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1071961176664260750) (lf 8855211853688846254096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 138552827412566) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880243) (lf 1044925280483049480) (lf 16577880243) (lf 16577880243))) (node (node (lf 84626873552489231146975240) (lf 3178869) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953526455) (lf 7600923333064909127704) (lf 12953526455) (lf 12953526455)) (node (lf 123709890977949) (lf 127550328922120) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712114361) (lf 9003001976861882023948) (lf 16712114361) (lf 16712114361))) (node (node (lf 778263) (lf 1116999920173121560) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 95669054717996) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1062939679261450276) (lf 6778560549) (lf 6778560549)) (node (lf 2105591) (lf 9003056033251550101540) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1335429) (lf 8658034785) (lf 107763548586026) (lf 1335429)) (node (lf 2214830097) (lf 1008913529384468508) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 116559775957036) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 12348547128) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3424553) (lf 8117513249515194957880) (lf 13624500363)) (node (lf 1400875) (lf 16912449603) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 136351925076026) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449927727) (lf 1004418179181199434) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 3277139) (lf 14161240211) (lf 14161240211)) (node (lf 1466517) (lf 136349106503696) (lf 1466517) (lf 1466517)) (node (lf 1745049) (lf 9298167932724164952142) (lf 1745049) (lf 1745049)) (node (lf 139104933028069) (lf 655368) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698127515) (lf 3408255) (lf 14698127515) (lf 14698127515)) (node (lf 1581243) (lf 8043744270026546003992) (lf 1581243) (lf 1581243)) (node (lf 1827031) (lf 738671709124853780) (lf 1827031) (lf 1827031)) (node (lf 16846250171) (lf 7231952420594004721684) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 134152364916786) (lf 4630585349)) (node (lf 12953329809) (lf 878304193596047406) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 8855446056262632734764) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145189) (lf 14764728412) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293082253) (lf 3309875) (lf 9003056050843736145988) (lf 95118293082253)) (node (lf 1417261) (lf 1080983770423492698) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 8855392024062220468288) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856913489) (lf 1098993765584617535) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670547) (lf 3375457) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 9150666003643397701648) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 9298167939321234718810) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 1098993765584617480) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164982626875768844) (lf 774708755769425936) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16979959965) (lf 8264925057125391384604) (lf 16979959965) (lf 16979959965)) (node (lf 942183) (lf 122605479264276) (lf 942183) (lf 942183)) (node (lf 139105067245789) (lf 8560036937906308562980) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4764803079) (lf 3375377) (lf 129755526299716) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 1135007172595253302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100949364644899552838074382) (lf 9298113871936450363438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250187) (lf 1004413779926663224) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3473729) (lf 11745239183) (lf 11745239183)) (node (lf 1062944631225090188) (lf 7084252365015470014480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443416725) (lf 136353267253326) (lf 16443416725) (lf 16443416725)) (node (lf 1990771) (lf 738671705165299720) (lf 1990771) (lf 1990771))) (node (node (lf 5838659591) (lf 3195245) (lf 5838659591) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 95667712540696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 1826824) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950943288) (lf 111060070252556) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14832345229) (lf 878296495538143256) (lf 14832345229) (lf 14832345229)) (node (lf 12953526433) (lf 131951865233436) (lf 12953526433) (lf 12953526433)) (node (lf 1990819) (lf 1004403882979688484) (lf 1990819) (lf 1990819)) (node (lf 1056891) (lf 8560118002699601379364) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1138699) (lf 3490073) (lf 15570108496) (lf 1138699)) (node (lf 1035923583015338118) (lf 13826023502) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513271052884099088) (lf 136351656640566) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507057823917) (lf 1062972120760156228) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87970662170764) (lf 3162443) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439284424723) (lf 7084369458605781860368) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650887) (lf 138553095848026) (lf 16577650887) (lf 16577650887)) (node (lf 9224480056519836713138) (lf 828753594659684360) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428900450345598984) (lf 3252619) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136902151184567) (lf 9298023787849274884120) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218709) (lf 1004384090159480844) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712016057) (lf 9002749779680795328532) (lf 16712016057) (lf 16712016057))) (node (node (lf 1319063) (lf 878296495806578716) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 100067101294636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 1004410480183771174) (lf 15638241445) (lf 15638241445)) (node (lf 2056439) (lf 101166210285606) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1335431) (lf 8657838145) (lf 120957688315946) (lf 1335431)) (node (lf 4362346521) (lf 1135014318951071772) (lf 4362346521) (lf 4362346521)) (node (lf 1630405) (lf 131952938975276) (lf 1630405) (lf 1630405)) (node (lf 16577781959) (lf 14966882372) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582155) (lf 3309867) (lf 8707908139066776682552) (lf 24740152582155)) (node (lf 90068884532267570048622626) (lf 981897981551394894) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929188018558074372242) (lf 116561118134336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194343) (lf 1062972121162809418) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944596496403) (lf 3408215) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443138197) (lf 8043708236831480463376) (lf 16443138197) (lf 16443138197)) (node (lf 16711950489) (lf 8855446078252865290324) (lf 16711950489) (lf 16711950489)) (node (lf 16980549861) (lf 15838576648) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 107212047671312) (lf 14698111115) (lf 14698111115)) (node (lf 1532077) (lf 9150666008041444212760) (lf 1532077) (lf 1532077)) (node (lf 12986944728738600452128) (lf 9932890132) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 68727732084845) (lf 7748515297854340235284) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2483200005) (lf 3260675) (lf 12348686392) (lf 2483200005)) (node (lf 1335331) (lf 13087653934) (lf 1335331) (lf 1335331)) (node (lf 1053955576127045770) (lf 9298276000423524368428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 15838576735) (lf 1925227) (lf 1925227))) (node (node (lf 774704907479523466) (lf 3473719) (lf 9002956972751445442630) (lf 774704907479523466)) (node (lf 59926403915789) (lf 1117015863829921888) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416787) (lf 8265105220901695832128) (lf 16443416787) (lf 16443416787)) (node (lf 13577312605488510992464) (lf 1099000919389798492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268876933) (lf 3490145) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 7084252369413516525592) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139035) (lf 9298276037806919712880) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577880247) (lf 81373255860236) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361549) (lf 10939924496) (lf 10537361549) (lf 10537361549)) (node (lf 516155) (lf 9150404801462079504412) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1004423673115541524) (lf 1925349) (lf 1925349)) (node (lf 16980599005) (lf 107763145932836) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4765048839) (lf 3490065) (lf 120959567364166) (lf 4765048839)) (node (lf 1026915284114751620) (lf 927848738104918074) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131405532684431) (lf 9298276001523035996206) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 1099000916973879352) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3178821) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594852366) (lf 8264843985735028801552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9003002017000365523092) (lf 123159530176596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 1098959680723648520) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282175639) (lf 3211631) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 7600878297068635340824) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 122608700391432) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710125199416) (lf 129751768203276) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 270351) (lf 878307490654584856) (lf 270351) (lf 270351)) (node (lf 565315) (lf 8265069172313467502620) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1004411579561197604) (lf 7852597349) (lf 7852597349)) (node (lf 1007735) (lf 8560172045895129923620) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2885804043) (lf 3490077) (lf 127557442535506) (lf 2885804043)) (node (lf 2617548809) (lf 14362632278) (lf 2617548809) (lf 2617548809)) (node (lf 63228026216531) (lf 8043744286519220420662) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298240007368016167084) (lf 945864786217418822) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 9150404794865009737744) (lf 12550856883) (lf 12550856883)) (node (lf 15101255893) (lf 136355548954736) (lf 15101255893) (lf 15101255893)) (node (lf 68727597867109) (lf 990883183660941320) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805780629) (lf 3449251) (lf 10805780629) (lf 10805780629)) (node (lf 16711622809) (lf 119856968712216) (lf 16711622809) (lf 16711622809)) (node (lf 1008927827197329564) (lf 9396019212) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389615723) (lf 9002758786880050085908) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269911) (lf 837759151358033948) (lf 1269911) (lf 1269911)) (node (lf 15369543813) (lf 9297978762848117375020) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 1099000915765919782) (lf 16443547845) (lf 16443547845)) (node (lf 2023663) (lf 11140726822) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p33503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15262ca85488a9b16542a645ad8b2616b2903c3e9240d47762fe91dca3a30fb48e851c5849a471288ec3c9223919ae125866a89bb013426e52378d461b4a91ac0f92467018413b523182e648be49d887392fe21ca916c2991f7148ae2af91e0a45301041fb5227825a48968d883f6a4470414806489792fe225a910c8c11247250449148bd92fe22f290fc6a30d9948760398f0ea437035c90cc23101f1485e384921587ee484e47389729eff040c8064f7b9ef63dfa908c86b12e5483e030920504ed48362fd8400a41719c433a85d8a413067c87e42e990120ba4108520780d2188c20e520581be036c01643f787be0fda901c0190b86030a805c5cb004209da7bec58b103e168224fc3ed093d3dee7bd8f7d0972402a7bdc4b1095a3dea900c56123c147fe1e580d7220d47f612486192312004413c51fb843206240d851f9896242aa8fbc8170b1e47cc23e8927125226544c68937123e16840ee84eca3eb086c4a181b11103237444051e1844e47828f9c18d0f0e11f429751f1846206122d2c58b0b4947be34f869d0bb147b61e4815f069d47ae49d897d92fe25f28f4c58b043615842d04b5b86da0d8c1b48b5aa3cf186431e51af8c0646ba859c8b111bd403e7d790b3095e433a806c3df008204ac8d883f6893f1bd424f4b6398d62d8a7bfcf7f201e12bc80651e5a0b23e542579080893f046424f51e397b2158467d51e18b16207c2d0914f21d1477e1f5865b0bb1477602382d30185476e0fa81ff030931ae1b3836118d547660fe820b0309475e027840096c72d8c1ad8b74a3ab044c25051d38b2e164c29151d18b2a165c24d51cf8c42187440442fb848e0bea8e6c2290309472e1f68113093d451e4119146a3930fb424f484b926a212a854c36714d9428685090a7088e42a287ac24b0c3209d2453d0f5114d471e06382e0a38b196c04b82b2a38708ac05b80f685e30f2c17850a58c8a192485251c185da1aae35586a70bb10fce1ef83f28547091403d82a287b720cc1ed51bf8bc20fda8decf0f01d23d428dcccf31a02155467c489f87c6192444f91b8a37700f41fc51b9848a020c15143f98bce0fe2473c93511cd46de887812a90d724d443551b586da1c228d9c3df035a446c8a191b191d221b6467886ca35f013c0614f3b9e6a3cec2568f2e8f37171c2e4879aa1db188c87651ad8d220f0c06382de87ab20441de822707a946ae34886650d8146a640983d2a34f162c40d84710b4546961ef85e707e9468e0748b12a34301ec897519f9136222a8cec8b110cd466e8b68821101146661f485990b2e10728cbc23922cd1dce3b287731011465604182a09163261445840fb983a199467e40f581f607e407a519381b203ca8c8d1910bda17a485c51919fc217947f1518f9f7e09fc7fc518d8232128a8c5c03707ea01d4424c84911c146262fb80c2a1af0ef486b5187806e0fd28c2c3e900c6038c20e5183867a43b28c0c02d02ba0c1c1a9517f858e45f602380c2a2f7023421e517988e211ac585517791a245d64ca88a6a2e707ec10680f2a2e33dc413f8f78a2df24e443dc98d10f545b63c587890bb145ae2ab8c1aa2d308dc8b3c0d701f1097e7e28fff04fe3c5a061c24904bd02fe05f8013018509de1258276a2cb023421f50ed849643b28b1c657087e10ec01287910bb145861e283daa2bf0794076515d831614c28adc6910d8511962cc80e308c945660468440a2af1e44247854aa2ab17c43278680a2a7035c07a51518b16089c86b85a3229f236449fc941127d45361e082630d220b840f5833aa2970114087802ca2930f1c3cb91478d3a20228a2c0d7046e03c2894c5bb225219b28a1c4b9020604b28a0c36706c2318a89fc60f00be103a446c88d1093261c424513d8d461b4289dc1a50a4a44e63ce8584a26f208c3ea513592b2223a899c91d132a21ba898c7a90cd944be01880e9015144b641c88dea25716ec894c955130a2512893c7a9096e1c2a892c24100760afc12b512387220842890c3f50cda447e471895992ee2562420c84112e21c2a88ec74502ce0d4a47bc8f7130a237a88dc5eb008212e41fc51198d921b1c40451178962041409651158bda095a889c21b03e616844418995126d4446096910f912221a64b08868a21b055439681770eba442e43b89411301442635086d0a20f1a8c17851058782054c397833b22071d74880c8bb132a25e287ec78d0a951b563b18771101119be1f590fc8cd718641a1806504f116c633785b10cd51b3e36787f10da943fe321866ca1fb196c04b843e821f043c0868210a1f722c44c2896e88cb1ab423242ef87960bba87cc59908c923ce49a88f2a1ef1fac361899321eb26544b148eb930a23da41cc83911d513761f384dc9137261444d4917907a23e20b0c161042123fe420891691db182420648b5908222d241ec83d11d9227e2198845113d13762ff84dd08010bae1e582ea908b211447f489d92ee227242ec93d0d0f25a442e46838d0e16fc341415d82ca058c016415b82ba056c01650f38f1a065c2a550f1818e03ba877c6d10be21b4a876c06904f143ae4628995131143a61de83d4a1cf029407550239e960afc81150e59e863f3415e8fb8a1c7092c17182aca1c30afc7b050df8966129c84c50dd950a11f454050db80c2019410850d98092100286bc22707a5) (ReplayFast.packedGroup 6 0xe2a481c90312954b0e2d2922f02ed4b0617582f10d4e0aca95fc89511d14af642e85a4a57745d442b52b9840e061295bc3d324b605da92cc56324b14ad63cc854ea4b3086c23880a5234e496449e81e50d0e03b2959c6cf25630b5407a52af8cee1762956c0b5016200b2955c54f0a9a12342c352a98e66056427752a7846203c2952c47124d94a8e0af8352a543031c94e529f808a02ea94ed0e924fa03b2184c7930611264606a80f8861306641848394910322044c8529b831a1e1c1c5529984fe03aa94bc18d0a614a560af8354a5270aec7f9529181b203e2920d2410b45457e8af81b2a51f186413b528d82aa05da2bcc22f0af216b2945c1970a9949d610080f2a4bb062c2ae87810a6144d62f482bf224a44d43365259843649d24ced25d0d81258e3c1899d0d220a644b19175118a496416f528983421e642a647db8822118a362c12303611afe36287db0d7d4a1e10c927ea50b49dc941c8d9250324fc2d2527f903a43a293ec85f11b149ee06b82eea4f343a416188a511ad49de40f90e8a4eb469c939d16f036549c649f88aca4df035c929526d903e43a48a785a2a4d7254c3615269831206ca86bc81f21ad499e04680c0a4cb1e342a652638fae43a2930c8db12d921c643d8870a4bf0d9c1e7525da4aa169292dc87711b149660f2838aa1af0d9c86b525783161e0423e852ea4ab24fc4b552538d460bba928c6ad05dd493e34c82e0a49b3c44790924b89723b62924c0ef10c21b0a923c8ff11c949163c0852ea48748f4920c7b1241f254449c51f7a34e217407751f3850e3f2a890c15522410f6e1e283daa38f236449f8f7ca383239c43c51bf928e24da421c84310f146ce2f8863ca35708cc8b051a983e6252a8d0c0ed0d822186430896ca32b1a84233518b8bd6485a8c3c5f123cd460635086caa2c70324077515d9f7e17ac7e751519022451e2b1923ca28712b47c351319d963c7c15e8f02a24f1a8c176512190e605da174c3cb05d144561e49180a227162c889510587be4482878c72d23ed439e1e591c096c70f7c8c54b5b8496483a2d0c8170b41267640791aa9337179489349998bca44c24cbc3bd22a126561b291049327085c873498d8b1a47ca4c5c037237d1e2e3c59146913f020c44f440187d610024c3c3c3238d26165ad8b6292ff0ef48d443f987be0fe24bbc3df230d25c602091b292d319248ca4967857a46824b0c8310da1257e2c6915c91db0f844764941807e445249ac3eb22c524b6020914285bf0f0c16f429f848a0a7a150c2450541237611190f08b47162c2d1440987c21022207c3e1081d0cee1e0833a85c30f0c170443387c610ca19cc3c106710b761e182dc84af090412b42fd848e0bf217cc24705f10f4e1de83d287a30ef41e843cf877a0f3a1fac3df07e90fc61ef83f0890f0f94243440b87c2102a206c3e1081912161f2848489170f9424545318b1a14c222ac59108a9219646e886491b7237446d48c391ba230a457c8dd115d218646e886083e725040f9410b9282042a43fc94110fd240e4a08902919f2504496485f9282217a43bc94110ed063e467818e801f233c0074895919e225242ac8cf10a92136467884c9173233c45c4843926a210a487c935121d214e49a8852923324d448c495392d2259a455c969115522964b488a4928b25fc4a2484792fe211a490c97f124125464c6898a9253263449448c7931a231a450c98d1141251e4ca8946909f26544274927932a249a48ec995123924064ca8900918b265446248bb932a22ea4a7c96112e124ce4b08932926325dc498490b92ee242a47dc97711f521464bb88508d37261c34d4909930e2422442c985110920de4c288369227261448947eb933a1faa4a6c9970fd5252e4cd87ea929326643f5494793261faa34dc95f0d3518464a98610928b253c308488992a218422ddc9490b75221e4a385ba910b25142dd4883929a16ea43cc94b0b7507ce44381f290cb22240f94863910a07ca427c88303e5063e43c818e82172194085484790c6042a042c84f0109003e423800e9087210c007483f907e003a41dc83b001d20de41b800ea47f013426c923887130efc1c4438b877e0e2a299c58d0a6514be2c6852e89d3163c27444ed8b1e13b2275c58f09d513be2c784ee88af164422b443187c610c221ac3e3086910be1f1842e89130f94244523d8b1616822cfc58b0b3d48361f3920ca41316549044f7d844e3df287ec59521f90f6e11d83daa1b30f9c86c51d787ce475a8efc24d23bd47561f691d4a307188c8c151a7844a469a91dc81f21ad45ee1f5917aa31b1bd48c6515987d6456288dc3df223544962f49124a2cb0fac8b2513f87c244fa8abc59522ad441e1e59106a1e715d487942ed87960bb2179c3cb05e511a62cc8468855b093415642b1849a0ac2157c24d055d151e2ca8546a4730f9c200444387d6110a21ec3eb087910ee1f5843a88c7166423144618b321182233c59908cd0d461e4835086ab0f241aa435787920d5a24dc3ed09350e561e3839484f3092c13c4275849609d213dc24b04f50ace12682b2a1c7023c87144a387da128a24ec3ed093909ce125827289fb165c27e434f87920d3a1a9c3c906a50c2e127830a856b093415a441d87d2107221fc3eb087d11061f5844089430fb4250454f8b2a153a2a5c5950a95)) (q (ReplayFast.packedGroup 6 0x3029efc5f30eda1ba49ef484990920fda9f7c4bf23914fb60b5900ca7d723cc43c53e9908223c29f3c5c70d094f9600880c2a543171c33e43bb9bea0eec95053d98bf21c942e7867ca7af442c0b952a1a7b2109a63ec35b18f94a0632791649d4f239436f894f0e113a1629a849a9cff12e47bf44cb8dd2044c26591c89c4b01ec0544cf59072323e46f83f498e7196c04b82b4877737d41e483cb077616f413a4c6d911e256433443bb8776354a3fec649086513be00a9238877737d49ec8807041a0f241e5846707764f5c3fe92390022004c13d85c7087d0eee6fa83bb07920f2c9f28df527b20f2425e84cd0a2e1ff428a850f1c4a31b47428e7f0a4e2dfc67a8c7302aa4da439684ee98db37d49ec820d100e119c1e483c518da328c5bf8cf119ea33446398819043e4da42239281118131b66fa93d9041a201c2338c6d088e323a636c3c9078a32746698c6d19ae2de4110881706be3a8e9b488bb11a20f4a647cea70a4e3a8a1ddcdf507764f64403820d07960f1421285170a1a14742908467247232846238ccf19d233b40248817044e45cc5878c8f08da4a821ddcdf507920f2c1dd93e5a472004413953df8fa21c92647c8070fea1b4c6478b13162a45e47164c8f81d238b21ddcdf527b2082440184bd09fa2df41e482091bea4f6440184bd09fa31c40a983c51942087c1e38c8f0ffa339c0c683cb188e201c10683bb0a2a119c6768ccf27be4da29f1c63f22c94f8647f88f0a7bf23049eec59101a207ca9edcac506be2b1a3fec7fd040612f4266854aa7b30f241e5862300d209ea9ebc3c9079610ec21e85c7003609ea9eac64f22b14f4e00d80baa79b17bc9e652efa5de06c29e8c5f5247d4bb69768256a79f182420453cd8086095c44988e707e94f2e35c8668a79314d48ac53c783020e0a9e2c6e90e494f0e4068994a783193c33e53bf8bea43629dec8af0fd54eee1e383cb275546d62f591b4a7730d6c5fe53b786c62fd29dac3c707964b4a9d9c6df02064ecc17d88b7116221ac4b7812b06d61c229d9c35f06ba4ec28dac6df02064ecc17d88b7116221ac4b791b502554ece1b08363276304ac9088708a75f01ec05553ad8bce44129d5c08b0559103e02b840ea75313c48e553a78dc6042424353a581960b829d1c2570e12253c44852218dbe1c22277d22109dd4e861df8783128d4a76111929ca73f236c3f546f3849a092c17646ef8de61bba9cec7830f614c36016920526194e6e4179399847216b29cbc7ef0ffe1b329cac72d02aa13ba9c9c84907e54e463968155102e08840b9886f10ee24744c084ef0eba100c9c7c625084d4e360d087990a95483e408920ea717034c06a802ca4fb49f41e9538983121e0c1c4531b84764c6a9c3c74306ad4e16399815906754e0e14c92d6a703158c0d9537f82aa1cb4276537d872e0aca9bdc2891f954de62f783f6a6ef0df44169160a6eb155467a53739e1e41141468fbca6e316949b488c312854dbe0ae802d06020d4a8a5c08b049a452a9b6c08b01814dae10d818b0aae49ce939923ca6b70d949ad536986ca054c397833aa6cf3d4415f8fbc81f703ec67c53658c5a26523d9c6650f654d8e0b384fca6c31e04920535f844205da9aec72d0eb14d6e0a99352a6b3045c08a8210a6af2e1c2b18b40a6ab054c0aa8c7096a32d442b08b3aa6a7205c961c22125854d46008801b01814d3e1e3819504214d362b785aca5eb038435092f4a6971fb43c9879721de1762685cd0b08da2cb29a4c46b19ad4cf635680e308cd30f699e8c3ca68f0ae46e6529b85324a6a9a2c38b268243a293bc2990f0e063493b934387164d0646388d2a67f022c99d533d987211c4578533b8ca20ac299cd17705bd4cde1139276a52f1e1c94b5335962e33ec2388cfea5b302947a1515f842e217c43f915e90bb085c238881b0ac24b62076d2db10ba03b2999c0df04de0bc295ec225257a03ba990c6ad26414cc6175820706ad4cbe32c82b2a6271e0c0c48389262606c2996c50f19c54cae67d856317b14ca60aa81f2a64f157c110920fa47a483c3d7532591861faa920c81124814c8e1f683eb0a914c8607182f0a63f11948e2925090e321c40d751a1901e085c33280a5234124164328904a63b066c108531b906616b298cc7ed0fe24c5e2a69315840243e2440c88103654c4e43f88cca62322043d7530f808a02e2986c2a505dd4c2e1df88c5109e0e240a682f506a54c260c5852ea60f08042a6525181c64942982c0a910aa23a2981c22f25a94c06024920ca5ff104423052fda41e48f297dc20101f14be643988d507a54bde33c86d0a5c3086c09192e123d149b6113926ca5eb105423352f380e603ba978d0e903664bbe43f88d8a5db4afc1fb4579904a15e245ac8230cf244f20a8c91d126e16920a7c151029e0bec45a883ea5d706440c9802ca5d3054c0bb52e1a45e05e28d6c691018e24dc49e91750d0e254c8d692e101d94b6696c91a6a5cf1cf440452e58d321152377c6ef10114b8e34c82dea5c30af436052df906e222c12b52dd902643a296dc5631022168a96cc93d12a61a1c49b9175018e1a448ad8987050e03ba96bc1890f060e2a96ac82f0b594b4e32882aea5a3089c40f85a482c3165c0b052cf90264b2a966c8310da54b2e87487b12593254446952c7827604c401652c58532) (ReplayFast.packedGroup 6 0x38e470f84a70b7200f471e85e107ee237c48992171c7a1d4ca4888fd1ba60c446eb48fd86360c9c72348458a4e0f8c79988fd108a23fc43c800d09112b762cb85990c1618246fb92071cc520fe1f19491021220fa3f5c5970b3237fc9038e9089bb013490644d78b2e166430586091bf6481c74443b79c7a135c56e84dd076e38e21ffc8eb191d0ede734807d28921fec1db85e1007a0ffc74f83f511d2238c42a90ff1d6a17e4a4680ab066637a415c87eb1c1952362c985950ab6525274fd449291e525c75a43ff894e0ffa1dbd4490ff6164c2ca8e6f0a4e0ffc678855f0ac233dc5e987cf076e39dc60d8333057e376a74cd2550d8139a6a248e971d3239a4253948d1d3e525e2c9859519ba337c2aa87cf19c95236a248e971d3239a425385930b2a523466e8cdf182e15542ab8ce5076e2f3a87fc8fb10a243fa56ed4490136083c0fe82050b2a36fc6da81d91b76149ca4b8d491b6e03cc0748adca92f36d46df94491b76149c3fd83ff0b261654a4ac56119e1524e2f1803b04ad135e26b8da0a923149ca0b548f807a0fdc46f88e911c623ac42a90ff92b243faa46c2bf0666378a87fc07d0c863ccc21a90ff057e0ccc6f450ff80fa43fa3f5c7cf227116761108865089616743f5548b80be183c20652118dba484488b547b899a51ea41fc8ff107d2c762cb85950b322c7423e8b1ea9130884a43c817247a52168f5875ca8d31c2c0d29468a9071b7c385548189a2474aa3fc15504422044918923ca21b0db4886547d8982512aa3dc5930b2a075c2bf44ef8b8213baa3cc84111c94f9e2de93e6a8ef17ac80654758a4e129c66e547381d2111c58f54438f3a510aa38c7fb07fd1326264944a93330af44cc546f8b2e16542cc843d0876008c2e784a2a85750ac474546d8b2a166404b865b088551ae3e88580a8d31e742c14acb81d2111c5654127820a489409354678b2616542bf9465876a15f2a31c5950b3210f421d80130b7e48e2067c46b1705033606680cf106d51864be875ca8bf165c2ca9444a8bb04ac908d2110e15516e19287d4a8b32dfc2ab8b40a8af15545c352e381a24b8aa2ac5970b2a339c2aa8ceea8a716542c981d50afd5146a2685a2a673034434c9338a89f11ac667526ba4d60f4aa26d2550d854b2640e83d0a4d749ac46b4d8da5921eba6c1c5970b2a03f408281031b1a360c37a84a2a897165c2ca9446a8931ba48e8544782261272a22c3ed2319510e0ea8580a88316542cc943f8c9e10eaa1ec5930b2a1f4c2be543b85aa02fa965c8130f024b2aa16c233070245829fcc58b0abe1c042d091eb0eb1467608186df0256467417e53efa6b24fba93ac1f524e906a61fe81a8a2230e141594f3d8c3250b2799c07d27f13c2e15f89409e130ae47854f078dc21b8c1c44f05a2224492298c919116d06a60d485309ad744ac9e54531809a3b621ffc47b0aa20ffa0d4c5311e42013c0d48ee4931f1e342a343ff8a8e149c66e41a989621b7408283ff005e09042f68f090352445c433886910d6244c44889730912250438582b705721e7434286510c9e3c1c2938f0483533c242f6824109621b7432f810507fe00bc00983e50352069c0d68d6d1ad63cf489c8f07057201ec4a0888b1122244c41b894f090e12240ab870b0e121e0440687b1131e107c0f9805b1e6544e632882cb0d093cf60d685ed04821e743858975112a250415b82b91e0e19441d182b29e1309041ff8049005e3cf44a082b7057244e43e98f08a27719443404f098d0a19442128f08a273090479e8941056e17b425886dd07ca11ec89c911710ce21ac4b9870b0e121e7431486850c7e221289cc2b7034a029458687d30d0a16142c3864d0c9e153c11c92749e7b17b425886dd020a44ea775c64f087d14c6212802f1e4212c4298804f1de23bbc79e86b91dd53cf63678ce08a6312c436e81050bda14c479e91251116224c448891310d6253c244911713361c2c29281a522723ce2298c5311e3d44ee44588931122244c435894f0912445c89d870aa8730ac48dbc5c704ed198e32d84408a6317b425886dd020a0f9489291b70cc6222c4498891090e1224475886b129e163c0aa8525222e266c3858709034a06a40d3879d0f4a1e7c3a9874b02ee16144378d6b124e251c427853108a650ca056c0e9015950de2be81970b0d50d632193caa86701f432184328cc7090448d88ff122622544b789410e161c2431486630b7550c6304805708194fce30493f2a85f12249f088ec8547191415e82a2a85b0cf413c542b90da04aa8dbd1b722494d8e3a29362a85300ec01a8ecea84f008c06054258a6a47526e6cdcd077609fc6a95423928e50864bc875ca83f008c05e541da5ba213c46852f184324bc243ec1b30eba25f443e541b84c62fc2a0bc109282d50662f7804304ad4bb62f7804325d9505e3718488a82b4f744a554138c9e1a12a08c75907a6503e46d8982a81b0bf445c8882a81720641e95409a42a1c2a02cc24300fe016400754078b7e173c39254058b0a143c2c1540382da4032a00c6450cd14ffe00d80bca7fb005401180baa7f712b438449998c8a26629fcc52708694fce02b93f2a1ff02ac2ae90fea7ef20e4206492590ca24949bf53f5810619242238432a7e7111c2064917922e10ca6fac6e923910eee6fa83c9079643d41dd53f183a2))) (q (q (ReplayFast.packedGroup 6 0x1bac3924b2181160aca58fc7f10ff21f5258ec59526392b76416942c959b056c0c249998316266253cc21b0361266610d81b292ab0864934490586be0d745ce4903902e4d72479c44719a913be277849c91371b7c17d4151902e08840a8937e910f165c2ca855719cd21462cb8bd0909724744bc47eb865e374414583251c351e9e40b936a8e97342468f846d16551c161208941233e25a2313c8df07ed182e4588247110a0bf431f91108b3b0dcc29144d980820fdc46f88b102060bec9b4900c89af173c2e08684898b022c158440780860fd21f2c1d30b261654268857e863f083c0fe80f88637149c72b40ab897e512202ec05d288202ac6d042a3898a5122055c59d080e01741518e3d28da372418d8ded0156212c6ed40ab8c8a0af403d85dd07be00f44798df328fa37a425391bb11be23a4471891310aa256418f80ab0cda374c2ae9416863751b46e484d909ae376a151ce3d0b3a017442582a309c651b418d83e50c16135c706460ba8da1b7426d84d71c290f962718e6f0dba136c73c431b89c61774a36831b1c122b747378245057a19141f28d6b1cd50c6ea3684d7063613443a491d3030238143a9860a89af00f42ee84d107ea191415e807b007a1d2a18dc5dd09a20c6c26d8e148637138c70683df0b26165425691bb11ca253ca2187048547212c71e85dd28da0a8c18d8e0f1c120f7ca3e8e0d094e46ec472894f0c4e1b7426b4627a8da182e1998e1489af1ea4382431b9096387c71e884b28fa135c30585dd12aa189c1998eb90dc60c6c729460b9c7a182c30483330fd5189e01e83df0c8a0af41228887110a44a442888df275e15948dd44d78c8a09142ee862707be23cc26b8eaf095a1b748e091ba8c4f191415e82450bba39bc56e86271ce50a8e4258e3d0bba51b4a3e8333054638247378add1ce639e412282bd0c8a189e1f287a90dba44a2151d46d08520a8c70a8753064e3812151c90512aa191415e807b007a17742c985890b2a1664882862707ea1e9c3d1872911be23a4471889b10aa256415182a1275e38949e58669077e15742b180c70d66344c48192e492ab0ccc75f4905857a00f4a3e88f31d5e1b7431348f387be12cc4cc911f2375189e32282450bba0f7c1fa88df11c622144ac86270cd1167602e8e3d1b8a16742f0884b1ced167671e805d1b8a51bc75a946d1c2616742ca8599087618fc4258e77007a323c122890490971354a31440780ba38f442584071b8a1674479946f1d6916762cb85990c1618242ce48f391e6178c12085950b32241431f843a91e751b4479888b292524161f288850dc61b74728831f1d85101e482864500f60174a36884b11e600ec71e85e304a2090404d82d70b2a1664a37843d087638d400d85c72332388c30483e50b2e16542cc8c1b182a3064240840708fe210a26cc4d928c5241602e946d1c0523ce15f82b91c25212ea20805c9077180c8eb4785888e522a3a5c5930b2a23a447188550e9501763c28da128a601723c2c05d09a236823a7c44712aa23aca19474b92b202ac33681a50c8f1e742c0459d9d1e481c6fe44db83aa164c2ca84db28d5139632882b289c7131ca2544c9844e207c8e383d288570604a4043b7899a50f2188c4cd0afd017671e85970b320edc1888dbf1b6a132402e8db1240e36741438d4880bb371c6df8dad0966177c01e83f711be23ac03e809b03fa08140ec805d0862111c6db405d89c612cc2ef803d07ee23944a788df10720f8c6a085970b121654293852d1b760fb48c68da5048e1b7c910874b0e9e2214323842b1296248c27284e909da017420644e58b26165c2cc8d0f0aae2f72271c5970b32182c3048d9d240e36c2264ce3d099236ec2938db70136083c0fe85950b32107c6d88d4901e651ca264c3e700fa0f8c2cb8595231a12f46d291d1093a091c2e480fd003a46646a48db11b6e00c42238057107620f4a184311876e026c107859303fa16542cc8e390622132427184d5083e03cc2728ea51d0635a422380e916362c842a98b1e89cb0edc71c831109c613942548eab0136083c0fe841f1d2203cc6b9844701d22c72272c3b71c720c4427184d528e1138e71e8ea109ca138c42587531cae060426a91d289c73a842648e970952350c04d820f0fe6164c2cb81fd0b1220042ca85990ef213540c08e93083e39f46b280f301d22c6c5668b29164e2c9422681550f0a14ac271859c90973a842648e970952026c107859303fa166426a8d211d2603cc68544e589923a5c75086dd1c7a177c25483e51bae135453c887911e6212c7498d430136083c2c9859703fa16242ca841f1aca03cc73e803101d22c9402b943109ca138c226807516522c9c29585290b390c4671c83b71c7a51f470f83df0bc200f418889051d2e3a8425386dd07ee237c6eb88850482091c6f1831b1c99375e2cb85990c1618246fc92071cf9241671e85e128fa38d401e84a71e6623dc1fb43119c7a51f41888d6928fa0a341478de9064e396a188ce3d06223594146828f1bc60c9c72b4455920a11526adc51717010c4671c83b71c3e00f471e85e1094e0fdc46f891329220c44729831b1be60a346b943118b7238e470f84a7007a38f42f083f711be244c293848511ca253c18887090ea6375c0c0828d1ab5375e3a985930b2a33c49c88b7e91fb11b406492bc8623) (ReplayFast.packedGroup 6 0x54ee5848ad306ba2bfaa9cc1f50b5954de0c1823caa6b1cb48e85533802e009405d54a9a2c207dc1aa53d380224f4a663c7f90ffe52a24edc9df06be276a539c80d198d2956539835d14a94bf62b192fcaa6317e433e551f8126547a985c783261623429fcc22127f154be2ab8ca2aa5b4cac681552b8226052aa94c5fb084d549e30d841caa4b118c2a7854d082212ec29153258b1e4c92a91c0d908c5330e40b881919851f6639687d926fd474640c91d0a5bb206496e5521844e086c1108b3eaa3f195415a551d81aa059403555118b7a5442a8dc123196d546612785d9060e4ab2a6dc1f729b5545e5b8821517895456126824905ad544e6538ca508d63272a88c5bf0d5d543e329843eaa1b160c26f550b900e2014a84c089010e08428ebc807100a0b9417391d6a247201c40294f32956448aa83c65505615416213850d0839540e0498210a9db056ca76802caa031cb4a6652fb83ea4beaa7fc04501e953f602280c129f7008c0a554f9899e12ec6b251c183ee47020d8c36b036153de1b594e2a9eb05341ab51bfa37e16928b7c5570316444a731c56322de398aa79c655055d06c6091855b03614f5e9eb875ca9e30d9463154c18ae65302523c7130ded277e4ef8365148d5216a4b872d29094cc6126824b049e4cc28c6c26327094406880918ca9df04fc06054ed82660612a5bc371296d53ae24a86f6a9d3089423685a4a9cf08644bf940f245d53962e485cf0d5d06c610a81b107a5538e091821f0aca25fc0d8c8d511b221cc43f81b0a9c3054c3979498a9bf45f407a54dd86a60d440b28276a9b7081c07c54d982a61cbca0a54d786fa467a739c2211ce5535609194989caf1e0c72b54d38496093c1a854d18caa1312a67d1eb0eb506c60d88172a99b4e843c194cb93121ebaa64c6130c794c4e2b29312a98f192c34054c586de467a593c6a9164d48be40687010eb105c62b081230b3e48bc0b854c38032009c06054c1891e35aaa5fc1a1077152f68858c8ea977093c1f686f50bb1275e4ea89d70bb152e61818352a96f0c0c95154218c5a52d2918c221024648c48f451058f0e063429747d9923a50823afc24d049644123adc75f0fb21d6aa5ac72d0eb952ce0cb81d8a9631e0c38087aea95f086c56b54ad8abe308aa4ad49515cd52ae04782b0a953153c0ff84fca26744cc9af54a782aa4d82a52c011003608ac06054a38a02481a9cec36b12fd4bf697e939ca94312ec2a753258f064c92a4fc6370d9d52761108e730e021f7c72b549b8aea4a2aa4cd3d70eb1310e624846d1885525e40b85a4a92b11b460a5493804600740725491983a141460c548f82ce0d5aa45c263132951f69728426a8e70dec8d5547182b213b28fac7d32635168e8fa85a295d311c42358ae8a2df45bc91e532587821ccc9929384a8df20442af923ca8db08ac684546ba26605daa30c35f2319514e23d811d09bd512e2a68547033647229b8c81704424dc2a24c81b0b4921c610a887102e506de0db886ea88715b42a65441884e142c90351d7a3ae0842a1ec04307ed50d639783650eb950b606c9218a85310443574acd8b8a170c56653f9902e4fbe0bb910b0eb14f760b38354a2071c7c30241dda2064e120dbc8bb067506d61c6833482f306d40ed81b682eb05e40ee81748363078c0d853cb89724bb29d7d207230a0baa9d4c81926c14e7e18a8352a7030114908537b86da2dca9b5c06504f14d8610f92b6a69b023405e4e69844239a29a5cce10cca339299fc66519554c9e397939ea63b158c264530d83420e52972c06904ed485e03292169d47206410f8ea2a5bb087c8e851d78402475c17552db8fe21ffc38d8778a5831cbc0a991a8a54b205c11085a4a507074405f526982a64b0a92fc781128d495e0089210a42f0d0c13c5211811206fc060496f819a25ba906c979130622ec46d833b03ba0f4a8ebc39101264b028e8c3d328c223528e3d2310b4946ee11391baa383081c07851bb903e4a0c91d519f846e45828ccc1d7017d4636397875ca22b041441b4c2988da30a2888d1eb0b4925964be8964a20b035c17550ff85ca1aba879c0d71e6708ac07c4f0b80fa20fa782c04109721b7c8c54ebf82aa4b0a75cc6df02060bf2757c22b01e13a86081889a9d3f251c4bc87589d2f0b94157483f848e20fa749c4b124213a4601d8f049d1f02ac9f74e898de64c32741c7f9269539f62ea91149ce720349fc40ad806202b2734c55526c11ece40787b29cc7086c9c04e5790224c9a59ac21b166926662ab89989ca709047854e518bba50d2726c3c327b9391e11292a49c4b156c92b4e15843a497a2d0c58b0b41384e40b8994880f17bc2034e0f90624582706c0432851382626093a89c0b08bc9a64e0384324b726ffc21b25b537f61ef91ba93170f7c4c54969848a25a24a0c241128137ee1b1872f229937e6166933e9bef03648ca4ded8b2a43ca0cac1950729375e00b801923dd37262f089769b8b01249334dbf8a6a11026dad2c1055936c63098615101136962b793029b3b022c04382ee9ad7065c2a54d658ffe1fe437b91ee9a8707fc0fb81d880c7018c1084d41851e4dea685c22b01aa0842684c59901b20842647c21f02e5316e12583e90c4645b259ac55724792b0e10c8223043e2b0a595cc5b018e2cd2593c6a50bb1265e40f8996964b)) (q (ReplayFast.packedGroup 6 0x482a0d9c3b303653bde08284af20193b9e7738eefa5da3c42773d2ed231d223601a8075111a095a770c5ed2119291e4f78a471dde3b841428ee6948f291c145827d1e01291e77b8f2893df27bc147828305123eda4f7c9ef1f660a1c7eb49ef851a09fc80441b3a0da06cc3fc87f113de012491c87212af527be52387d113dd3fb62f385e11fd942662f185e90bde42d2764c0d7246927be0d98a470e32532483687ff28b60eac18c833113dd2dce30e8276948f41b43fc87f1076a1f5452384d129fa08c47644a47a132146c3fc87f120da0ed43ea85150afe142c3a481b322fa530c9a49351148e0e8ca1380e70ffe50a43bb9571093e4beca6d95830a9e0d54046830b01821b5c0178b731e223c8438f918a96e73b748c782891ee256445b9515da11a12e47c95099836653248be906d076a1fc43fc87d529864d249a88a4707561ffc8ae909929b656628aec4270c3650b4a825099861a1ffc1c194db06ad291e3fc87ff0c3a09dc13c86ad0d560b9418194b7148e1bdcac7833506e65324213506d8366531a77bc2811ded408601b918a9dbf1304a954edda2ba17b42f79058948f187412587f90ffe0fa49d790ed0d5613c41818a4683670ecc0d94edb9db612e425790989db74254258908e8e3f1c7c76d8edd095a3b7a38fc71f097212bc79b471f9e6212c47964705895e3f9a0d9c5c5036601242e1871f26ca0ed4a13938b1b8a0fec41d85f50b7e0e8c59085bd083e548c90c86af29fa0b6481087052ad23c7a382c28d0e0a3e42810cfcd1f963f0c7e0956b1f891c16146902120da422cab3870483671ffc3f8871f036617dc1908779062a0cb41d589ef93de109a5b9c03707ee23a4426816d2b2927bea6d91f106a643b44c2899d9fee3c3c143904483671fc43fc871f26ca1f541da91032b3606cc31c87ff09a2536cabc82390462563c27e85228367566c9b291030c721fc43fc871f0faa0ed42df92fb29b655e410981f9047208c40d995112a4602342208571133906ce88186250b7e0e8c59087f10ff21c7c3ea8551076a0eac2ed809b0f3a0b64356916516e615c425d95172a2627bc8f088d910fe06ccab14b7396e63f147e08f711f7e3f0c7e78447097232b48f08d0696e7564c021959f2b3a12e41fb88e911ca22544a782570e1a1c2cabf86d92b0a2dcc65a846b195956760218f931f123e04321959cab3f010c84690250c8a567615d93acab374d942119102ab33560c1aa8984aad33c8478a8f032ad23b62acbc2bb1f01565603a80092019564e82b904d20b2405cab48f86ab1f0114263952aa85347cc78e958f1dc947cea1491f31f6150a6146827f20054d968ee85fb0be24d94a145543864651d69b98d419a823c741458ee4a6cb16fc35691650ff24bec213957904564d44a93850109e2550c2a493652b260a347e48fbf1f8651d47e355939e363c4478a94751e3156468f284b109724142a14c3ab0be217ec8ee871f0b8216fc2de87f90ffe544406c942d01f24beca6d842728fa08aca1484590fa61534ac88515284e128c26f832306aa26149b95427802a509aac8c5c109364d94ac78ee5050e3ec2ac7c28d05023bd2ac6c6dd0e15562e47b84329ee73f6c7b984b11fc5562678f8ee52b0f0aec78154ef846253baac2c36923a1560e7fb8f0f04fe3ef2ac0cef51dca09f4787557fa0f20aec80d557d8c5a554aabdc4cd0fa955e6a6d92fb100e03e468480d72a214d968369055210651d483f51598d4a4564a914f09902a4d92764c18102f604f4a774ec79d920aec7634ef186be2d7a769ced31e123bc2abbc2e52a0d55d602084b9231555ce02b80551ff5223e449888f11ce2564203866d0576405a08cc6f5023155c63e88334aadf179c8c8556d9f8a0afc7ac556b8d7223caaa1d19725f6550aab4c2bb0e09559e7e5902105764222a92d01705763efa80ccfc105764062a8bd079209e406c83d8fc520e60aec25692ec96872d0ca8b499d8d4a1fe43ff85230afe10444ce9524a8b71fe43f8945aaacb206ca264c9b8aae3372632c36518c925561b294e0836725540d9818b1935545ea909516aac747845ea55539032554c1e9555b900e2014a9ad3590939546e10f836b2a694d2600b8025018127be5a1955b103243a2482c90526920dac5b049db93b627ba5e3cfab095a3e825b9cb732a362f1a92ac18b0aae29e28a1c81d07a5277e7ae87531ec1276e4ed836b13bd0ce639783388d8320743604e99a2863e3235fd2550d7d26769e484fc92cb206c4ce459f9d32167a35ec9650d794a16113881f2509558640e86bcaabf1c643bc555d903a1af4930927eaa1720643a4872f120a5042a77c1852a1653baaadcb43266e49fc69c44e98e5a13a25a1d521043e08645a1532b8f02062c2ae852e9a4f4cac8f18d26a69324146414a55a69233fa4f7ca5513dd55662478586a853186ca1451bf8e5a46fa888c8172222240a15ac807100a195415a951f011e0842aabc7010abe483aaaac4950a45554ea07875aaaa311b45bc46c58aca1b128a3c80d228d553e2b7928a94e72064539554d915622faaa5d40f26b92b5e10f821515ad5526325867ca92f0894a4b5547a602109aaa2c501193d550e2a7857ea90b205ca42411982321282aa0c56d0fa954fe09e91ccaa7b1cbc1af91d0aa7711c465353dbaa764f6c1b5836515ed) (q (ReplayFast.packedGroup 6 0x3824afd8e869c2323944998e3f0ace38da6c8c5910b1a162c29a8e9b12ee237c47088eb12125804218847508e63b0403e808301ce1ac46c88e11059a02fc2ba8682ac13131c8ea5425898e50922b3c58d0b16159ab03c2bb2831491e25683f7248e1212b02cebd1b263a749e48eb2890b16342c786dd0909580e2c6858f095a1b74b0183f88acf1ea42b35603a48e1212b00c5910b1a190c21753cf8b22163c9e755ff80fa10c2afec36b293157ee02b840aabf3135426e55f783a2499aafac5910b16101ca178474ab9316442c595c88dc71b8c17d55f38c8610d2af8c5631c8d57bea7995ed98e643e2af5c56d263557a61e4873b10114abe33992aea21b0874039910cabcf19443424663812e198aaf2c6350c5e176239cc7390ef1578e41786a10b5a07e4233541f802a507aaf0c017004a02f286dd0db04f54cbe1c9932eab971a8c88395cb05d94e8e2f693a2abbf1a8c41886d12bc20f6c351859310620f142e3864d0ca2202417682ef068a577aaf0d31b0d4620c436887d321de0e9c34255df81be09e2aeec01b01b609e488355cd8cde573421f55db859202faaecc6f10dda2022aebc73d10121bc427e4fdb89523f6aaeac4b32ba712b47f255d185aa4662ae7ceeb0cde573606d82eeab97036c15955c9880e50bc23955c78c3209e2ae2c215042e2b22875d0eb0715570e406878325ae43ac3d7554b88f250be48588e2a4b71b9c3728808828b088c40c954b07a504de09b81452409493e414913c8dc3034492746b78d32098c4c34529903e089c1e988d512fa1cb43ae88d9127e1694ad9815524b60dac396881f044e162c1de846b0d6e13241e988d511a221cc4908947191e4e549bf86e10a52041402b942ea4b70dac92d55c19c36386488c47358e6e1cd42ec55bf903e089497c8172ab6b0d9cada55bd859249baaddc82924161cd43878778a4fb088c93e80eeab731a84adbc82f0da556d6039925ba6be496c91d55b382aa1cb440c83d311aa21cc490897d191e4dfc2588758ab6320b48cf55af8c6656baad3c81b2b4d56be31c916cab5b104499e55ab902a11c4ad3893b127a25f44a987552b531f9436155a7844a11c42d255a586d648eaad1c22b252124c641886a101b243bc368941321f115a625b911b126215a2ad0c61f1011211636e8844a58f410c82387a92091434625384b321a1064e09d8131079648141088193258d567e12582f2ab3b088c874559b8ab211f486753bd8b220f0c34c93bd05c156660af8184a21f443c09255958446554aac9c6e9093556468279075096a3e2aac7d4c320a6421c25c8f8eaaf712d482841df8f06077aabcc5bd0b8e19faab8c5590e02403aab7d05320fa12bc7c7556b8c9a19faab4c7f90fda1b32ab2c6310c6e45b24b6c81d12da236c1e855638ff21fb436853458aa216820efc299103a1a44ab182df03be07949a25563915245d446388d10716076c93f412f90521b4a094c12f000a04a23b9c5f10b8e19343b9863ca8a3206c10d9450a4ef089c93b50f18aa643c287fc65521fd3fb62f78fecaa2f074cac754c18cbe55ba539c81714e52b5e10e8ad69987205466154438f1a510aa5cc73f29713a5e32a8e96a96f1cfca5b549b8f225302a06c78d29354f763a293dca5cb188c97244558b22115295fc2472819053e0a9814e98c74afc6318ca8a57f0d6c1b48c7698c70d8c6315223aaca51225c9c36706d22e4a7a2d04720723d447de85e71e8a4afc8925023a446408c654522386d20db45b64f4587ea101c01e8f44a1cb199c88f83f0a0470d9c5c24f5fa1ca488c81182b91ebd4a4e9499004a837506c5fc4ab7982a30742358c1e95630a4c44b88d4955b2ac455b847d15595446329843aa9df3f14976904ea42b17c43404f778ff21ffc27e81ff0a9524c649888e29eeb02542a181a28e0b3dd43828f769eeb12b425c8f74a3cb17ac02084b9242a1c3274cd5911d324792a68c5fd0185530ea618f9509663e1aa61c4b7096a4162a4fc369173951f61868356a8b708e48c95009a0120d6c1b48c828c3b187413a506da0da450a2cfc81b0b3d4ede25e9238a1ff187487f536586ce0d6c8f08b60a4c317dca645223a1ca0aec8115209a1123b8e78f828d1f993b1e76382bd057e3b8a852c4f1023541b693095608d831b0493f5009998a0d8c63446c1a4c21b023fec0830ff93fbe9048eea9e6f12cc2538f36836706cc07a48438bf6531a02fc05f10853f5e6708cdf08d633327ccc5eb24453ca608285eb095a4032780c5eb1fdd06ce1d981b2911f3e5c7ce84ad1f3106ce78081b30d9e10940d98f010d9e18eca4f917d29b60eac3ff8f29111e560c1aa89852a7e53ba7dbc369276d3b9e1448ef4911f3ca40d98f010d9e18eca4f917d29b60eac35194d10d421a74073945b22ca1f443ce87ff1dba0c3419183570706108c0b58fb31f6e567cace888f09721b7c77390350576404a7dbcee52ae62d8a7d9d18f1e213ca60d994db25f61a8c7db8b72911f223cacf959d09721c2c4a788e5080d223e80b8f8720ae416485282bb111e2502780c1b30d461a7c3ff91dd07564beca6d8fb71e522dcc1f393011e02145428b8fb29e53536c1d586c70d461a8434f87ff28fa109c1f48f011e52549c2858fb29f6f201c4028d0b26a13ece1c189852b053ca690c80d52a093c061ab824f0606) (ReplayFast.packedGroup 6 0x35842b384b7051a36bc1968ddc87ff390c0018431010a181473084cd07fe20ec4238ddc8c0b000c35c85910b164f3c477890b08e50ffe86c883b07fd11d6024808d017510c635c85df0aea351c4838909107223849e789771ac60fc425689771ac2359c1f884b312ee13c46b6810b8b1a163c29a8ce6805f16342c7858b0f623462001c003021600ba217cb2708c2119c04680e100590be632785d88217042c252883b26020be41ffc8591a890be608584a5083e20ec2c8858b05f235346ee80e9279e11d448588ee85f30a346aa410b810a163c2c5810b2472143c2808ce882170ff4085402f80060214721802f1d7a0ffc17c8915107a4f3c43e43ff894a12dc91c804d1b850be672184851d6612f4085402f8006133441d88888007390c2ef858d0b1e387400183ff007a00bc92383f51d3a3acc46f82f910723af49e785351d1a13c467343ff9c3a000c72185df07fe491c01b8d7087ff364c75982f91d7a12ec08584b91b86545c0c08e5d051e35c2085c58b02161fa217cc5df0aa212cc30883f08007000c17c8043007a373c1698d7e85f3390c2ef85910b160fd4470890908ea0b546bf80e91aa900be01e83ff05f1000e0428e430b22163c2c586611b2e000c23a847301ce1ac434094c70c7e173c327842f017e00bc0528bcd25fe2f42217c58d0b1615e4a068cf0805f177c2c8858d1b1210bc47c88eb107a237c30240038bbe16442c68907121220e447588e1279e0fd44bb911b07e200bc001803d095a10c46cd8d631a8a499c04691652b4602f26cdc5cf0c9e3a5473d8e091b65365e72185df010a16442c6858b0d0a1a0c31f85cf0c9e1ac42398907121220e447588e1279e10bc88d83f11cf636cc2568e091d2935e62c8858d0b1e162c69484111a2535d6282841c8cf7171c3404085810a180c33d8d55051a373a6a3c5910b1658042398945921223e2444c8891bdd230e00e814a91130a346b8487d883e3a32423c5910b161ae42398911112a449233dc0850bea38ea330c58f0b165242042c0851c3907c602295f68217141466f40859c86176c042810b03e21984020867b09660fc446f86111226121233dc5c10bb63af46de8575120e242441c88e1279e0fc474384ad1c123ab2330c1f10bb6491c1fa861191be238441c8909279e15d475e8eb31d1a12cc27887e88aeb16442c586b908e507c62fe85db0aea237c41c93cf03e115d620383f1096637aa0f8ce210bb617f442381f10aea57543088de68aeb010c9238e3283e3176c2fe85c10b22162c2ba84f112ee2384484847501ce216433d87e92392198425981f1283d21661468d788fd3163c3f448478bb616442c5803d248e0fd4470890908ea03a42ba8e328fd319ec66d457589e219ec2ba47b18a1e34a233dc58f0b16143c674457589e2163c66d84b31ad9042e0428e430b82176c2c8858b0aea042c01e924707ea237c470883911d624249e782f908e61ae43d885fd1bce377433d8de08f633acc7468e9d0cf714d427884bb0935042e72185db021612b4308c48511fe23941f8410b9c8602142ba86110b8216fc2ed85910b1a042c2fe8de72792378425d86611bba4f3c477883911f6237c218800307e919862c78e0909e2365c25c8cda8217390c04285750c2215442c8858f0b1619849e7810b0972446c470890908e61ae47598e8d09e212ec66d46618b7e176c2c8858d0b1623bc41c890b11f6237c23983f50d72000c2189604821717042c8858b021611cc35c8eb31b863824746410b8b8216fc2ed85910b1a241c48488eb11c237241fa80030862042c3308e951c1239ea330c5bf2792359a308c5c10bb616442c58d790bfa364c35c8473120e242441c88e10c0b4f3c88d83f1095a35d22bac0850c4a390c12886050c221544afa95c901ce1ac42ba81f18cbe1f8c0f081f10fba163c2c5867b051a03ac42c89510f6233f42828cee8aeb1a0c2ba80bf1afd15d62c6858b0aea15e467846118bb6010c92385c107ea572446f88e90d6223ac44a82f91c4e1f4c34182b7128238cca128d9e85f316442c695fe810b390c2e085bf1c7617c42fb8e3711be23a470888eb112a02146b88d4d2c02010cb018d631ace14d49e496091a8a394c6a3408591c2242446f88eb0b7e176c2c8858b006e491c71f960108ea11cc07480851af2379c9e48de0810b01b4042410b9b664f246dc408591d222542a8886d0fce07a40f087dd010a2504144866500e6479443e8e9a810b163c46f88390b22102c07388eb2c02176c01b924711d222542e08847051209fc04286df1d82366ca0c82b71b46361c046808b1c150216464858f107216442058895048222c41ef85db0fd21f9c3f181e903de0214a0c82bb0cc20e2c44282f90c22230c19d40858b1e20e42c8840b112a23acb0085db248e0f7ca0c82410fd21f9c0f481ef03e20aec3308085110a20dc0858888908f039c2c788390b22102c12088eb2c02176c01b9247112a0f7c2e087e90fce07a40f7828904fe2514a0c82b70cc2221436f8847001e01dc6cd8d871b47362ca128d889b3736bc6d38da32306366a6c3c1d3261d35d66c58d751c12361a760c8e9112a581a74dc4b902510be636f82f89c6f176c4bb8d711a9a010c8d24e1191ca24cc7088d711ada12cc2b34e1191be20e42e085db0b22163c01b92471c2212cc25c8ead1b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x260c46d81e107a52656499885908be16342c7856d19cd255e1af94e69267216422f858d0b1e24cc7028ce69267117c48688590a3a117c2c78cef00021be43f181e903c21f742c786c516f924566508cef29ee2df2486c58f17a11b9e37386e91ad5216622f885890fb117c42c845f0b1e146c67644858f1a15b440481fb0b59117e22f84850a0a16342c5850b1a6912162c5858d10fa117c282841101b22ccc28684a500021be43f3858d03c207bc3ee858b1736243464083652932048ca85848517cd243637c9363023244741ac807327dd117e282845e8eaf0f4c27dd40f0ead117e22f887d0d5213ec230843707d61d0410685890002496c48644fb8fee13ec04246a9841a081c2c48809082213f42a0846088bf1ffc43e820708be13f400086e907da141435286a9121b00042c58889950e245243ec0010df21f9c3f181e10fba162c444887d0a0a1434285841108c6119c1f58437150e2e0467d890d0dd2245647c85d8921b4d8c7bb8c750aa20d94a708759024625ec5ea89511bda1ebc67e490b8b8a175c39246c58aca4c443624907824657f243ec7db10fa00042c6858b07d614142088ab308ce2c9c47cc5ff0be6109a478c5f30e492226354841b08cd21f600086f90fce16343ee858b0dd21414286850b08222e6c69a933d232a4d8c62c8d3319020d943ac897922ea22ec8a644858752330217cc3eb0bf20be222dc63b0da5066e0cd802c810b080422d854e805f08ac8c9400388261aa423340018006390c2c8858d0b1e162c000802f090a02146948d1310fa13c423086a11a6614342858b9b1a6a1c041358d370756330243ec001005e16442c6858b010a344c2c78d291af215d623084630ffe102610384fc810b00040018e43081202142ba846108c61fe4100854e810b1024000887d08c210241f6802f010a162c42c8495150e2c9a43ec4850006390c211841f1cea35bc2f584b31b223aea42cc58f0b1633a2423c78d0a9d20f609193128f63118423187f9260d1cf62a385490ff24c52204c485005e390c2c8858f0b16343c2048d170e02142c68a45af83424ad2204c02f00060004242858b0b2250345ef858f1a1e14342c7858b0b22343c5c581230a163454204836b075632ba242c02f000202143f485910b1a162c2808d071552346c5558411090a331c24a8b26805f146c28280031c8616342c7851d0b5e34b40178b970e0234bc2bc8be3024610241b583ab197916be28785050002390c2c785af092f209424b45af99da33bc3808cda892f15b4a9c9442890b118487c84f1083608042a7842f8f221e542ec40018b5e14142d780010006390c2c5842f1d76121473a84b3092d12160008003085e3aec0428e430b16121475884bd19be48e425b804d1b8112162c58001000610bc75d85af1c8612a424b442f884a02141f585af0b1600047218e1d085e121439e44978a02337a242c5910b16334c2c68cf1150e16bc00083eb010a390c278848d092a337c59384b308ce363c06c91a31ad910be2c8858b19a616346788a870f6213c424b848d092a337c2178485096601146de47b18b161cf62808cdf095a12cc75641f185aa07c22d7c58f0b1633a4000931b0006390c2c7851b0a3a32843f48ced16fa0dac20484b7090a109475d448b8b1e162c2c8851b1a1d121625c84b71ce110263f381e103de1f749eb426b8fce07843ee836b0eba503c8a1410b81b2119a000ce43010a000c0858535091610942ba85910b1e00047368d671d0217ac01b805719ea102a000ce430006042c29a8575010a122c212826b000223c447f8485095a3872135ce6104d63582000c5910b1e102420585af0002015c9238d5c89173ac42ba8e8b0b22163c2138d6f0916015c24293e1081515d620f84231ade39d4758826b806e17ac923410b821616342c78ce6821709ac0854567812a1102218c7ff08b213f214ec365223a3202135c5050a0210c421c8e43010a000c2b3826b0a6a14f425c84ad1b723ac42ba829c8cc303648e1429d9b160fac2c58a870c221984208829c8cc3162c8d18d668aeb074c02285870176036420881b308cd14f62c58cde8803075c2c3426b8a0a09aa1ffc01329f509ae72183ff04d6390c04280030a6a15d4245856707d61002245d23f084a3ac42588dc0880310442858003010a390c2c8858d0b1e39d47368e610dba357402b840b11e223fc24581091c92093c30884fd040e5324233429da38213f2135c5750ace000c0428e430a1a142c1ff84a50a7a14ec29a83eb0fba163c2c5841126c64cf48ca820709fa1cf43a091df0bb2005c11f824f157e26b44f48a4114a610041ca87030dfa26547038e6114ca09ac89f829d27d515d629a85050a0215d2308c6150e7a17622bac50b0b22162c68380030fba3484286841117224d8c99e8c7b2916314a2b3c10b086e10c672183ff8b22162c66984ff0ada141c6668cd90e02335a085c5050b1a162c67840038c22159c1ff8e43000610c42c6858f0cc2399c2ba89071226042c73686dd090a122c25881091b560c5c724410b89e2042a330c6b91a8d184620f83fe8acf0ffc20f8e43000610c47388e43000610c43d486b9010a16442c58473121a242449989571aba0a342b385b11bb212dc15b8dab0c0b012c06143ff80061ae41ff8e430b22162c2398907121a20e449993cf1d0e) (ReplayFast.packedGroup 6 0x173c6734d5581b2034c21f4d4d8dbe0bf26a3c8230da535162f383f09a6f36740604d35858e1312699c7ef0ffe1b4a697c4e5055e023c1784d2d82aa51ac9ca4d2b86da055489993949a531a84a934d1b81ae0bc268bc0d90d4243e268ac6191a1d344e32882cd16413446414863b246d343e0af936a9a1b48940944d058e8a523a67ac411021533b68468f61057a4092673c2a721cd33262208cc9236d14ee32b853b0881332633192510879331e13c90f500c20bba660c535094132f615680dd2bdd32be1ae92e884db22c412186df0206221441b826d113532062cb92e698ff170433e4c7b88de1b02638c5f90d01316636e8105276117fe2ff923897cf205446a88d712fa254cad4875c97c70f040a9886497bf2e04067c0cf16f12f76409818b0aba4bc25cdc73f06060d5a5cbd28703124d0a5c4c283050e1d72599c23726ed2b3e418919e957f1a2416f4ab38c3a43d436946bf88e21afc8d34aa9855a023ca814a7186d248ea537c36f27b9299613e827f1e1d294e7738ff69483206cad38471289927a640d95a708e246b24f1c5370935223e76d888e935b29b4535802c932b278c4f0802c92af3dac81382b91fc924ce0ba821f25f11b8e08486e2922b193c220490d843e56ca483c5d30b8a1a123f3c7e72a2923e62f385e10bd64352444c5e11e0122062f887f50cf921f61b4937a90572e7c1b38cc88feb171c2df863c8b97172c2e1863c8fd317342e2863c8fcf174c2e2867c8fc717442e1867c8fbb3014610836b169d1d5e126959e8e7b0f2c41786a310111c8e39d83528e2b0c041a746e790320554a5e94b48dcb47bc36646a9843e088c567466d82aa56d22b5c35b04c63fda29ec6450cd9141e5e78ce50ac6337a27fc04b2311017e121805e89ef238c4ac940089974c144bb448bab16101a244c04527e1121608284b108bf1b74244445d8bf64f02218c0490175106e2b1821b241d1026ad3914f22850be62ac898c84d7156c98441ef83ee45820f4c929123d07868f786d2810b086c93940018b220004042858d04d6163c2828d0c800309ac2878409083609ac042800103c208bc2bc8e05032e1b9c3f6854d0e4a16fc8b2833103b10786204841b04d64c6c04280010df21f9c2c881e103de1f740f488250b5a08d45e68b79199a32744838cd683d309ac04280010df21f8c2c881e903c21f742c782f8883709ac042850709151026135808500021be43f1859103d207843ee858f0ad615bc2b682f98a0a14746888bdd1a0a1b145c4419f8ada43f20cdc19f03350a7621782f90a9909ae04285910b16334a0fac8810f5d046641488230e49021600081f50ed60a7408c845d0fe21fb43f7858f0b1633a467d808508121c944138823194a33e42868b810c5a09aa204c1f50fe2163c2c5829d19d21024278811908c210dc0008a8908ba16f444444098b160a7400081f50fde1fb43f8845d02321dac2c78ce9010a14342184085950e2a2425f8085081210dc20d87230bb110c62188522853b0a7425284ff0fd10a7608c81f50b4e4c6421c85ab10662094415845d0fea1fb400085050b1e33b466d829d121a065c6b584cb23923a3c0ec801501b20ec405e429d8b1e147448a411983ea0464419848508be14144d6411983ea117c242858d0b16163c69483590fe21fbc20885010a1a10245cd81190539121622f874908ba07d400086f90fce16340f087dd0b1e162c2428d29082214043ac88f913061c9446d83d3104e3302242c45f0b1e07d4417858d0a0a34ac4198cbd09ee20943a4845d00021be428784850e4a0c4c2fc8e5c89ef000437c87e703c21f7435c875688bf07d422f858d0b1e162c694882b1a59117e28281f5000216342c5876b1a6911760fa87f10fde000437c86eb0dd2117422f882b106610c4242c7ef0fce16340f087dd0b1e32f469694110b1e163465e83590dca0d7c9518c7e88bf162c22e858d03ea1fbc3f880010dd2163c2188d2888bb117c0fa87ed0fe20004374845d0a960804233858f0b161044674445f83ea1fb43f880010dd211746b5854b08be0804233882b104a20cc20887e70b1e336c6778ced17a2328448a8957296e31c222fc715000111762c7858b08ba33a42d381f4810b118404290f888bb07d400086e90fe21fbc218c4110813102423341f5890a07d40008431099e14f2218c58d090a162c218845f03ea140468d443188be10c439e84f10f6110c622f84310402117435487f709e6152a218c45f08621fe42088466886312140fa858b19be117c2c4848d0a9607fc1018431101213dc2334859885e176421b854c8c0307e470744858a0a117e3f481f588be21644998579121a117c43e88591266129400086f9090a1fe44ca85ad263607d411a89e92646152c37491c900522c9c2ff85f30c0127a63f3858d03c207bc3ee858f0dca53545cb4485926600043e88484935b14743724485890a117c43e88591266129400085890b5a4c6c0fa81f903f608d487c846724b60fac209841f08461804372878d086e152c2ec802923911b962c6858f197a0dac5cb4601800218043724485890a24cc00086010be617fc372c5f9220512164998859000212143e8931a890b24cc42c845f000216342c4858f135a32f45388a6f0ada125c24284370b5a1b942ec81f90c3e119a4d6c7e710fa1f7400086f90eb2)) (q (ReplayFast.packedGroup 6 0x137c2a885a1127624849ca848100b623b41f483eb018a11342318a76890324dc4da847f0902213c06480c7141a373c4fc4481831a0e8c500447f877a0f0c2e889f880b708841f3872107da137c2a885a1127624849bf848108fe205c0aa805b11db45bc1de83bf078617447138397146d016e11083e70e420fb426f85510b4224ec49093950f3a38fc4cf805b07bb0dac6f7405b80b608840aa872d094a0f7450c9111290a04842ef88ed12de1c2a476c5df27d223b22b8c5710fc5209e413919e8af707b42bd83e707da1c846ee442d885a26c24ecc6910d1e27646e789e494330f9c1f68817044252640b986f910e6137c49d9344922711c423689131431284e80a8fbd0576411a4f4c22513d128460aa8c8e93b740547de82b91ea126a6408959d229e53a2489cab514191ec61b4931c83db145c0f646ff8b1e1634557469393ca055454e41ed83da143c5444487905e1b4220dc32105ad07b67458a9903da158c408821b247a24dc462841b07d60fb424386930ba2389c51f8a850b5e29749c186fb874e28ba349d31d06d62a42243c1a50b360f9c1f68525090e0474a86458b87d20fb452693631539121e2b18811043648f449c887b24a910b671b89e483db00ac01080270032265454882211532204420d859b0b160f9c1f483eb07da07b44378873123a24ec952923d0aa2137c0a38abb142616bc99185470f6228040ff87f7141a4e8427e844b272a28420f6ca99083612941f383e907da276c9b1836d14c6051c26f85510ae607b43968a8083db0fa41f6936313522044110923d127625f43ac86ff0df61d7449083dd03da10b49af8173090e4dfc54044878066181c082911710ce20e44898885090e1a4ca189394885b055454041ed9022088491e893b12fa1d743ac8937124e248449f858b14d23874216817703da055455c4e1d8442204491e89370b1605cca3f81ed1573497c5574a69a6fe2abc3c0924503ce252a216c0330df624ec490893f07ba0f9c1f58105222e219c43488391226239422f848713161e049ca894b00ae50c4732842d106d298e110881107ce0fa41f68abb1422055450ec173023a137c2a8923d127625f49c7875c93b728741b28e1d13b52876110881107ce0fb453184df0aa248f449d897d143a36245254a63823a051c0b9815313f9287640888bd149650d4143936893cf16bc534441b95321be475684cf14c6174450e8a0b07d60fb498e856308360dac3bd87810a8e279a50ec3eb07da28742b1841b0ef61e042a38ab894c73ab426786f90b360fac1f68eb10a8e287c5318e272a423df449c894312a2236c759897f1d020dac4f34a638df2298a758c6f90b361dec7589323143e106a55dc3e907da1cb43978aba9d631fe43bd87f71022162c1f483eb07da061c0ff820109fa11a475d856313a628744fc8a11141a08841e181550e5a3ac275dc77b0df2106a758c6992829298e1f583ed08361dec3c187810a8e0e5c5314ead8df2133c6e08ead1d623df45364eb19b82204449c894312a2236c758822114da4e74759ce8115713ac66e089e70f021eba756c5551509106e20d920f0442274a74ec5d113b131ee3478c7a9d3703642344e95903a1b0a71fc0c9018e38fa746d2ef2b393a2e0158021004e00644ca4e8784fe3c32740c78110261eba73dd341271139d605292f09ce3081440449758bd61b7c37188b912ea4fea736c73b06a1399e2238d6111ef23dca194e639c66142486e4e61848200ec03e92de9cbb16bc2c24e539022398a724c1b324f5390e348868f1c7f28fc6e78a769c77179c15e8669223e25da71bc3e907d6548a423c3eb07da211a55ac3e907d6370a50fca13156a287a719c56d0fc517462e891691c4f00ac0108027003226b2710c8151c41389633289649c430324237868f0c5a492270ec3a913f927de1d389f694db0ea45364e11868a09e2705c7ff05d9381e0d285829bdf0eac5364deba6c6292a6f3c3211ebd17462e889c0958326c44da92310a2a27124e4c5610aa626d46e089c88ba329b41d485d114d92ad655a8ac0957727f49b18a10956b155c55d498f902a18b488647e387d60fb44c745d1956a197c6e785c30ba229dc50583ab0d0a1f8c54c83992bbe2974544878308da363a55acdcf14ee282c6f08a8d0d1e11bc06483a7145e468455a4de1906244f255ac3ab1531284e509855d0ac62ad2509ca170aaa284a555cde10aca158c5554de1941e157c50b4ddd828e137a6ecc56f1b81172e1f383e9084e14842e54dcf8d5a0fa41f580e308d1372631d84269b871a842304dc1832e4c8a372c5bd0b9218bc3724dbd8f0238944068701124e532a6dcc6f1093536ce0aa88731242323c25584ea9b5f43b49904dab84524d3a6d3c2292965368e2b28bd49b3f0db41b48b768f8f20242a08d928f771f1c3dd88089b3717e465b4d97a85e11da6c9d5d90941364641193e68b47155c2d14d8f8ac6086c9204d8b8c9619344044d8982a60d949af4d7f92424e526bcc5bd254134963518d46996f1aac2ec865105dd2f865f08cb71a3e4c746924c378a6a1602614c64b0ca249ea577caef185230da6b7d3212a1e35ba6b8d32f07b220226b7c66f05d935b637484a09acf42647f68fe10bba3f7a38bc70f0e2e17626b1c3cb01b602541084d61807a0fd26aec82903c134be3288d2e99cf) (q (ReplayFast.packedGroup 6 0x15d453b453f933e2a443bd899f04d617542e1805b0e4a0fb486585098eb24372135c05b14fa14243628a910ef6142436585d50b86016c392853f0af60fb413590ce8af706c402d83eb07da287c55589e684d71b2c284826b0baa170c02d87250b16111c29f81b1152200ac1f3801907d60fb4253900f0296172c52f85af0af5172e55a85ca8a7f17542e1805b0e4a00ac1f3801907da1eac42384a70a7e403a423c02b00320fb486784b50a7e3eb23d5c05b005600641f684b3095a12e429f8faa8b170fa41f6858b096612b485e458b87d20fb442345098d9609ac2ea85c300b61c941f483eb07da14243d5858b045e16b43f8846114ee111c423d0bf094e43022c5ca890a122a643d58dc104d617542e1805b0e4a2a441f483eb07da157c86090cf088e15ec55a95230aea2ab423889c08af715ec23e8a9e8a131d64284457b954e2a8c2c58a9d0af614344f2450984d600042ea85c300b61c9454883e907d60fb454c857d150a20343808781108e11f454093630aea14245258a771d160f04397836508923a7a423c00115220fa41f583ed217e3adc2238a77156a15d428e8a8d15023a2c500892326fd1b2e0d883eb07da1b2c548877b0baa170c02d872507ce0fa41f583ed214242bc542847d14ee15d454046c58362016c1f583ed1cba2972135c5d50b86016c3928a9107ce0fac135877b214d09ae0d883eb07da1b2c2ea85c300b61c941f683eb0f56431c3628a8508fa09aa362c5d50b86016c39283eb0f560fb486384a70afa1b122bdc72f0af51eae548877b8e022a623acc1b107d60fb4365c5af14b91b161f383eb07da428c86284ad2191168e1f590c28b1f1cbc1af87588a7f14740a543dd83620e8c1d98a2685f30da4abe41db83661b420d8ca910a7e20343c185d50b86016c0d88725077e0fa41f681db07ba376453e8a850e0216342ac858f26c62a04396959b05f224ac49388cf0b4e25f44c48a0112961d543d58a8d0d12189432f86ca8b1f016c53e853f03b60f745488dd9150a292c39781e9150214242ac880d1d160d94917897b12a252c21eec3dd1415076e2c783dd152214fc50b805b141e1c04555880d0f06168caab87af03b643aa2d1c3dd152214fc50b805b141e11a42e889f91c4e0a644fb458f80b62a4429f8a7d151211a4536457b86ca39ca234c783044e555a0f4c8ed03d20be21eec1a50baa170c02d81b10e4a2a4401583e700320fb423483dd0b0a14fc3c18a8514fa211cab88dbd02961424540453f83622a621eec1b107ba1e0c54c44699532159453e43dd8af60694013801907d20fac1f6853f07ba1c9c3fb87ff0a9e151c10085510d8a11a493a80c10ef606c4548805b153229f453b8a8d101a1c042c88e43299914fe1f583ed0fda169c2a343dd8af606c41df8a9100b60fa41f583ed0a7e4c8c2a785510ff21b141ee8a9914fa29dc40687010b22570c3d7829712a249ec51f86990b1e25349b185a28ef70b5436846c58312016c0d88a91005600840138019153229f44e0880d0e02085c362851d132914fe2ea85c300b606c43928a910a7e2a6453e85650e02421a29fc3e907da07fc27e82030b2a154429f88090d12163e0d88a9100b62a6453e8a81101a1c042c795008af706c402d857b0ef622d2423ca9100b6211a45ac05b03622a44423ca8914fa086caab8a988fc718b48e841b183620fb46f6802700321f8c1d980c08fc71f8c0d89275108d1f8e46583ed036237b44da8e33142e089454888170fc6154491e894311b6205c45a48cb836238cc548899f1512270440b91e91286236c45ac3ab2b3a389a135c505150106c65428913104a15e4135931b0b5a389c11a8a911032016c0158021004e006453e8a0b03622652135c9130af22a140c68787104a2a442a8826b133e2a345058ab514ee22d451f869901a2283471383af0fa628bc14c838b119622ac55f86d0941b06343c3858d077e00ac010802700320fa41f688190432283454093630a12292c9608994916b15e450585d1232e22d440c89c11cea28ba506c819131a24bc46d90e8933f016c53e426b80b629f448985791416244c5428a91133e174440a8551031a1e1c2c683bf00560084013801907d20fac1f68e43147e2804467898d04d62a0473193630aea26545258a77042a5362500c81507d20fb4721894b13631cb43978deb1501267e2a88913150a1e1c0158021004e006494388d910fe233c8fd826b0246398c4ca4913950a2a246f7805b12de2a441f483ed14fa43c454093631226292a4b7c55314f9244e1af84c891db11f4a3845a38e5e292a2bdc3eb07da153ca1b85468ae30fa41f583ed1f4e3ea42238fa480b7016c548448186b2458223fc221238d016e2808a810a2e016a1eec3e907d63a6a02dc05b1d1507b640b8b3480b707b402d8571150905ce1b593a880b707b402d887311aa0f740b98819043e0f4a02dc05b03da1c840aa83e707da0f740b98c8f023a137c2bb8a8882e737bc0f6405b83da1c840aa857b0e5a0f9c1f483ed102e088402d8e3702e60f7450e41738442205c0aa858f10de21cc48e893b26fe4e542d092a5166a14ac23f8a0d089a218a02dc57b03da088440b81550b1e016c08e8173254a12040c585a282e705cc48989b482e7088440b8155166a24ec43983dd02e5016e11088170e4205542c783e707da) (ReplayFast.packedGroup 6 0x2d8a4d5ca430746295a4d3c1030dbe4afa4d0c9a1134e2f744d549f7843215745ee82bd259527ce484847691971fe43694203840639c2423c8471195272e10d89ca93df086c72949eb8d223a524f4c5e71ccd102611384089383475c4e343058bae27020ccc1990609278e37889e2911317bc44446a9844e1aa24f3c22322851cf62c9873c8e2b058c38a45a38116168a4f2c0011c5d27660008e5893a7006416c81592409273e1e092c09397204497e4171842a05c20a7c247029d27268ac810a938f195489149c586d64b724e1c6e91d1d270639f8e7c937308548a349b586ba3a8a4d9c81928c1262692893ae908f211c1da89890a2e2a5453d922b1365262642383b50c7626244d9c3a914d5262631283cd103e4cdc8f088d512fa408c54a8a8f0abe52d453d850114fd211e4c482b7076a0924126884703ae4e6c54349b18a123ec47de82831dc9267eabf8fc493130ec4516496f875228a24b6c0d921f1255603980ea929716b40fb8356925f4cdc480d17705c123ee52c818914051646409959d1c0626ca273c8fb0ff9115e2c889012742213c27384569257098c3168e12924b27fc05289ba889f5784483844e922718b436148cb8492092ca1441599476092c126912702b11bce409959c82b328ec379875f02b223b446589cf08da2a92476c2490496097a0acca3b0ebe0564124824b157a232c12f48dd819249f2465c15914761bcc46e88cb139523760ac8a3b0de611c42378aa0919711ac4e1486592da55820cac24f049a0652227c249049a113a3abc3690c5a016a399c22318f51bce07186ad0ead056651d824f0052007c012824b049a005c3af86f32642449c17587ff0d121fe4062820126620e540ac87332a9e147428d8a7514b626fc5458a49150626545478591077e1e1c0c6821d102a4b02399c24b004a35ba0acca3b049600946b78a3b0de6092c12682eb03f21fc42d68a3b0ebe1bcc1259321049a0bac06287ff2662143c10087f90aa205620f4c73303d10566127824d072a29d45038a5b137e29242c88189042e05642828a7e82b3093c126839514b60efc53d85d7005213840ac91c910ca153c497898d150522d6124824d1ebd223e31d91809097157474041ef86a20d3c3f781ee82df0874039816e908f241c7af43e983420fa23d7c01901ea486406a92ac860b0c141ca47ab94aa33ea3bdc04123691bfe113846b0d1e016a37dd4b510964e52365c7610ed62022349c1d3011a4a7a2eac941007e443a2e8c47115cd049e02081268b17204c6c683d08af71a842bcc8290eee1b4a29fc0190f261e5caf2405f8c1e017a216c03727590fb610d8219042e2c1a1f4c24f049a1e641ca43e78432085c4de414d95860f3a02dc81d24d500ae2f8867c80430e8415940198a7e0064713822700b614543658e370a7e0064713857b0baa11ac53b40198df60fa42e8900b1c4e162c02d8515029a10b40b582b72406008401583e700320fb41d489ef02961db44478a7c87d3162c02d85150af210b429f822102d615ec01083e707d20fb42ea923b0d9611ac46a8e37084e21cc54d86930eda3b6c647458b80b60f9c1f48777084d05362c585d12016389c216853f044215ec40d859b02d6008402d85790a2a053423584710dfe05549af8873127648f41d48aab158238dc1d58aa68b1710b429f82210af600842ea923b081211ac46a857922421bfa216c05b085a162c28d89ea885b016c290857b13b2016c28a877b085a11ac2ea8e2707520eac4e989f3043638923bdc57b01ce08944f48e9d0d9715ec01084c90812154436547598bd60fda0a6c57b0042016c40d9269258605340aa8a4f06ee09aa37fca9d1c6e271a365c9c913891b1641494d68bab00848dd457b8af62a322e5c8d7079d170e8ee8a468b470b24997453f80b6146c54440278e7615d2010c53f00b600ac0108027003214844ca458b8a42016a2bdc05b07ce0fa46e4453f8a7e0d6402d95b1215115e6285805a8aeb2084aaf453f8a7e0e9c8544571814a0a647a5453f86b2016c013801906ce0d8490185d11c4e402c416916103ee08b413580b9137227f451192d90a132994529444f9d8e3b4a1f5c8dd2576261a1eec3bd03165072135c73b06a906c6408923c80b7016c2b88a0a80b706c452e802b00b609ac0b58019034a052c1ee82211522205c28483e707d20fac1f685af14fa15fc09185611f563e8429184ad26c6255452543dd8a122a22135c50904d606c402d802b0042009c00c83eb07da29745448575132a16bc4b7850d089e14fc4e08571141615fc05d8f6b014a0f7229fc53f0ae306c452e83a504d514fe01080190056009c4ca80e715221434540872d089e016c2848a890aea25bc40b83ed07d606c452e85af07ce0fa4505857f03da42f48558f351276015c5b1897d0bd617843aa45098a0a09ac2bc844f0a1229dc28e8a0b00b629f40158021004e00644ca814b024615c2284c26b0aea15e4505818b089e2a0471986ff152200ac010802700320fa41f58dcf2a46118c51f89c1018a0f0c10b851d132a0554492444f80b6142453e426b953209ac4cf85590ae909ae2bd85d50b86016c392826b133e2a443808ea90b4614fc2c5844f101a16441f483ed0f5e26244d889468b170fa485d457b8f0215d60d883eb07da29742d78a848a7f0fa41f583ed0a7e)))) (q (q (ReplayFast.packedGroup 6 0x17ec34043e9884a1b4a1f3c01127fd0f7636e86df1cde517c72543878b262f542c9948d19bd0bf6443885085bf208c97b429b8ada4e6214cc3690c5a2192129c46d08de347a11fd235294a09da0bac71b0e22176205cc3c510625762051c359159e261204ec16d18b1019e2f78043095a5022014c5eb09661ea4a3c83f8804b05644df82df049e09241258029004a0e9c1cf83b114ce269452c89ff1026380c468917500ce290c2b58263064a0c8c7fa8fb1130e401c7bc85ed0d2e1a544d34067849e092c68289f714c227740aa807306ce4d82012c029137e0924012824b049a005c04e80a302ea019c1cb83a913ba27fc05c892506f64b647a4827d13b505d6124824b049a27c2033c2df02ea026c0334175813a0bf40ac829b014600a416f817504a608fc14c42fd849e092412582f79fea3a1c7dd429981460274014815904920094125824d002e0a6405c81d107423de44ee826313ee26aa14ccf431e923cfc13e832313b5094e051809d00520924012824b049a005c12983a101723d0c7a48f6104fa0c944ed425382b2092c52c89dd13ee290c2b58263064a401a11fc10302b20924012823f0496005c36f82fd116e22e443582990172075c0d281250252094c25b8fc885333d0c7a4825504ce220a0bac9a5135e0fa41d089a0814702744df82df00e6113a04ec02902b226fc06382df0fae1114127824d134628d45128a3307420e5c2c689f5115a28a45ee855d0316204c2c883dd013a028c74688d911a6233c4a8925d248a212c44f84b10dba404c0a7919c805305644df82df04920094125824d002e0e140148175034a0ee405c8571053201cc47685d706f6098c2848fb085330564125829904c63bd214cc24d02b226fc0ba80250052005c0d280b90ae20b7c1c283b90492092c510836f2b0105d60148159137e09340ba82f7070e0a64781438792de27d217bc9bf00520bdc0bac15904920934039817504c609fc91685d682eb05641278249049609347f98ff51f62294c14c8325064605d42eb42f784963bd41248ee502b226fc1118029049e093413e83cf11b23c0c7868299070e275a014c3b10052281a0bad0071ef20bdc2ea4029916a26fc1d383b1115a0564063824904960f9ca8a865f0b961e0c2c892cf11aa23642b1856510e6217c4de81ad137e00a400f8249004a092c00b8a8714f6144c12f8511132a408c07481748b970b7c54a43e7876254ca16fc3b305be0564124824b049a0e8c1da89f5140627fa16fc249004a092c00b81a507660eac1d180b907ce0b7c0c488fb13762894492899325b23d24343827d0b950b7e0ac8249049609341d983a305be26dc4dd8a03853227c67f98fb904fe3c0a16fc79d07660eac1d182df10be00940d280170172056412689930ae20ecc51649d782b2031c42f83c3049e092c131827f0bae28840778d0500024ca451849bd9e864a647a4499382b2031c01281a5002e02e4124824b144a249496c899304fe3d2216fc025034a005c05c81590492092c46c89bd018e275c96c80a505be3d2452c827d079d275e4f88e15079e0d6c4eb49bd91b223340ac89b7137a26ec93192c4915b088c10b8a0285bf056414c88ad119a0b7c3f092c493e327c451448b5874e22d24b7c3b112dd03b605280ec93ab088ca9e49ad849e092c51091ed13a923b603989d48d87206c36148a99052116a3ebcaa114920e8c1d983b514ea009400b8029003e28b452d89ad137e23b4236822302b22a7414c87d710324b8c45488c7258a062450a851b143529265508a4907420ec454a8a75137e00a400f8025002e26b452d8a2d0446204c54e4a49954229d45038a95137e2a7c1cf88b511da0004409859111b223448ba821702b21a64127824b14b606249d086b71c9a1c9ca7a8a48953f009454f4aa1874e0eac01283a9153f005c05c8066953b056414c933921d128ce51283e9146522d6014801f004a005c4d64067920e22d4516406380ce018a54dc0a525392a6653181d89523025c32d82b0951f03840164a8d844a555a544c39504220b8c9194a85815e02cc0ad4a8388e208948fb4a81a7d6103253fc5cd0c32185c035802c915f22bc4c14a7d97d22ef44d9c81913660d7c397920c94ef1ffc3f88778898f131c8e5461b8c36568200cc0191ab929b600c8cb694d300646cd471780321c5a372c0190dc9299600c8ce6853b006414e485980322162217c019085d184600c8610833700640cd41e18032078209bc019026d298e00c92ea94bf0064ad74a5d803256ea39ac0190e69064e00c819294af0064ab24a5580325792528c019255d293e00c94ec949b0064a8c4a4b80322c9a522c01929f128fe00c8d64947700647444a3780324e2a517c01926dd289e00c914a8d5700643554a2380323a0a50fc0192559287600c8b5a943300649054a17803247ba507c01921cd283600c919a941700648b6415d803205720adc01902b500b600c802c8bb300642ec45b18f5216c2140c2490496291c50583230501282e124824b148e0c8c7bc42819ee20a047c84a01807e1b7c9d148a7914e456a4f8c3ab1469275e2eb83b314ae27dc4f8488f9052223a2ebc5d70b8a174c2e68a2113ee275a4fec24f04960dcc73649fb8c5a2f9a4fbc24f04960dc48f649ab82b20a6452189ab07420fa41cb89fb14a227dc52249f98bce) (ReplayFast.packedGroup 6 0x38e42ca859309b60c842b88e5f0baa129436e84cd1caa17ac268853d0eb223944a7870b0f3a04b46d445718fd61a5c2b8828f1c7915c638e8321100a082c3f981fd100217dc2b891dd22c21b444c291e706a915c626d85d5094a02ac71c84cd097613442b8871d10961a5c190820f041607f440080f310a203a45698363273e2b12428cd771b0a36546c187fa909736dc7558ea51f3239aa2b8c5d5015638e426884cd0a7a12ec34b84a509b60c840b685711b5a36ec36e836d23151a5e26d8d730baa12940558e39099a12ec268853d1abe35a46a485eb020a1b74806836d0d2d1fee2f594028fd714542ea471d8baa0c840558e3909a247622eac3210416164c2cb81fd0e3a17540c285228bab1c740558e390b2616542ea91d28e3b0cb419084db10021fcc3bc8593084a02ac71c85950afa136c3a4879d1c3e39148f28da08bab04f42bf44db8baa1fac71e832109b51c6e0558e390546133c3b78e3523a6041425793ec825b0414474886d1c0e04b2388c5eb1cfd1a5e6af918b1ae5175605584cf1c7106360558e39099e063226dc18d0156136c71c4589820604aa2b8ce5f1b8e05b46b9453d8a7a010401b8d488a7b36b40198d5e8a670aec29e451980823432284c041025a46c41f944cb8eee4f1a229c0e9099511462f6948288931914894435f8dba1b7c1af8de8870f1b7c014435fa8be374a18dc5150a2e0e0a161c36918f908161298d06835b11b4656418d841607f43b6818523a503de66c846d163102ae05583b307621752055c5510ff6082c3f985931002165405581ad183a33c407b847b28be08140c683a3076a0eac39082c319262f5465287d506360d641af835319f631d428c835d17010c6e10c85930b2a33c43c383bf0ff61fcc400838719f60c6cae087788637164c2ca8cf10b32334c2cb8ce90b120dfc5c0815506360f3a1c3c2190b2616546788787077e1664669859719d2162439688192816236446888cf118a251c299929b071611242298c49052e2a6c9378b12831b06b42c9820501ee517c23d859519e2175467e83a907423294649818d08a2356a1afc20b0b2620041ac835f070d11461de85930b2a33c43c0859919a6165c674820b0b1220040aa821f063625fc1ac835d070f0d4c63a431b91aa236449088cf03e613ac2288532840b0e1c1da884a81ef08140d685930b2a33c460e859719d2082c40082c3076a0eac1c38bd5194a0c6c08e814106460c5c07b8b8106a6055443883e986ba31d218dc2050aa202ac1da83870e420fa2102c1ad0b26165467880ab0aa2082c0fe8205100216642ea884b028e0ea40ec8ca522f60fa418c871d064a33ec1a98c7506be0c6c72d43e9900a1fcc1f484de85fb1f3c34242c3831606345ea83a5192503de107859303fa026c05280f7162506b61618595035a51642ea8509041e07f41d582fd06ce46ec236857101f22c422b8c2c30a1217542ca83ab05fa06b4a2c8367237611b410781fd0aae03e456c42fdaa5e2f0a161c1ad0b2a0b0c1da848107520d9c17e42c385860ed42ca85710a2a212a161c3a90585155658c855516210b0e3a481ad23a615440d68711044e205c0d281fd040a16540a383b503b2515434b84810136529c86b872d00e2235446991d110e624844be88a10c560a34508937f12060b0c3d48e928e2316541da82fc835b145c2ca81ad070d15c69ba8d0285fb328c2aa8caa835b0ed42a940ab835a06941c38517035a06942ea83870a1202ac08e85510ff61fcc2c9859505fa33c467c8b8103161a3c10a8571194a4a1c46c887f0e4206bc3ea871100b915c60d681a50756175217ec1ad034a1424055811d0fe607f42ca857105fa155c10d8cf316fe206c23f944906b2250c46d928722c2328a0d6c0ab035a1c6c0a3884b8b2616543ebc55319e233f42ac8cde8e370ed40d647118c4a197caae45538e22157c2a98cf68e2333942aa8cdc88ff055423f4481a8ae2dfa0d6c0ab023a164c2ca8509070e2f545eb8571035a145c5a041ad8b262f5440d885102aa11fc24081aba50a2f0a055c5510ff61fcc0fe82050b2a02ac0ec85090baa06b42b881ab17ae1a3c38887d50cbe1c6c5a0822112c91c6e3fd85d50fe61544284868f10361c443ea865f0b2a2f4c17e83870b121c6c3608bc3073a2f041df87870a3246fc5ec471b8baa089c1d58bc28e231754390838689031fcc0fe84808357154410281fd015607642ea83870e42154410281fd015607642848595035a155c679868f1b4206ac2b885d50ff61fcc3ea865f0d820eac65141ad9b42154410281fd015607642c98bd5035a36022eac5930b2a16462938cfd19e215745ea45278baa2f6c2aa8bd2815736842c885510b26149c055871101f63902388c5930b2a15442c88527015646e42ca85d50b321c442aa8cd117a611ac1d4928519451c462cc8cd917b611ac1d49285195517562ab856319ed02ae3fd87f301561f52293c5d70b22175471a85950a4e33cc60d871119ee199472047118aa21fec3f987210fa91a5e60d8555184517562eb85950baa38d22ebc5950b3245ec71445918d060ed42c845d58a4e12ac66e45cb844e1b022c8c31f017d15c62358bd70aae33ca1c3c595070e15ae2b58561193515ae5e98553179d144e2e785c10d0114463e786828a13164c2ca859919a2334c2ab8bcc889f)) (q (ReplayFast.packedGroup 6 0xf2c414873503f92ab61b892a2955733d494092aa955307f4151874304f12a9e11e8383068607d2552c4b510092a8e40284b9201d2a8608d802c953f0c341ca474199021d042ec4a9d95b62c14594931d165d2a262368c9c86cb31a41b28cc4950f4c7c9034a7984422b1a53ac5270991299e2808989084d1c5e38b8a768f2f1e5c2ec430986120e543cc849a94c32c6c2358b28810b06240424a59885e53aa529c595076f0edc8e447cb8f9607f2524c8a129e1290e0e785a9047928d651a84b5096e425251ad09109724272519c4b31f3528c65f5855f17d11d0e3a1873f0bb1066e0cd854c82d3507c05e81690b2d28a632b81fc944f137c2914a25804605a2511c39101261392510c201040e274c852918494371ef43e481fc942b1d9c3ba81fc941b34d42df917c8d4f17f461486848a5f0f2c0ad838886cb0d945b8420d83f2081c297818480431a9c01041fb83f6083407c40e5811e03923c4c6850f121762501c17b02fe07d236ac78b0daa1a124ffc4f9084d27de21384f10a4527be0c489ee93eb025477549f38e8e1e2a4f8ca2309c927763108e1093af09841dd842b06961e2c2ec49bf8b06161c21794a0937b09e4531815d03e926ee2f38d9712ed26de3fb87ed0ef1073602486a31b3a26da0e0c1cd038207d24dbc0bd21e603024d7c4f1240d26ae58b8b0d0e022c624d3c22902c12696470844713e5268e39a821093431f042c949998a1610724cac5970179264e53181f482230444016497f904225be50587d4888710bc22149659f9e4384846495faada41e249cc19b0a9524b60d98210924f10bc2a349258fde1ffc368435d99620d7463c48fba032418a476cfc9203e0aec84248b9a6ce411a0eec72f03b922d641894728887195c22142038a8a080a456cab107a514fe217854c878f0f1c29f81fc91430d741b58c76913f136c9a8488782c6046a0eec26306c60772441c1f9257121ee952914f2b4914be099813f13a50e2611880d703e9053e1b8953e80b31e1c10d85a1126e249c4af83e3031614bc49c887b118a24ec45e83bf102e266453c838b07123c1c03e8121023e053c9d391131236016445c93690dc521c62fd8a6c90cb17bca1e485180ca01840fa44518982475217dc4b9007e1d64472894f11be22c408186df10a211449e182fa88a700dc22948518bde3dfa425c5eb2451202625c892d23621d62402c80510123eb42598f9e9013129c2548fa2900b2f1c7d7480181c646523f9c817286a442c6c447eb812607d23e6cfcf21160a3479047c7887e10f432b854a80bb017454440b980ba02e2031c05d00c5186e02e861a8d97017436547bb80ba358a3c5c05d1b151dce02e87c68e3b01746c946ef80ba36aa36ac05d0f751a5e02e8d708c8f017436a45d780ba2aa22dac05d2a69166602e95d6832701740c9459780ba54222cac05d2bb1164e02e925a8b03017486d452980ba1dca271c05d2bd1136e02e8d0a886701746d8442b80ba1bba1f2c05d269d0f7602e8a26876f01749ac42e980ba0ba21afc05d0f150a8e02e91ce84230174506420f80ba4462105c05d2291043e02e810e83fb017440441f580ba08420c6c1890f0607d2054c369099100160058005015104b62da8432815744b43c240a186d614a2036ccd7162e11b467d405d80ba355a033c6dd00cd01760368289025a353c0368359015638e4107820b03fa1664050805d023a05b40c2818d083e1334a3d94631bbe35ec0798de3159637920c6c7491bb60a8c71e876d1be60d7caba405d81421d240968d4f1b32138c02e8e3d0eda10946f98ddb06be12b481040a1825a353c0368359015638e410585930b2a0edc71e84231bbe015c0c68d9909c61344a40842502d6376c6f283dd1be602842f38df10f9a54fc2c040a18e3602821eec037015638e42c98595095a17ac3ac871b11ca35ec4a781d30c8e56320c6c3b71c7a04b46a7806d06b202ac71c820b0b26165c0fe811d02da06140c685231be6133425d8ddb1e5237a21dbc12d1a9e01b41ac80ab1c72082c2c9859703fa01740c28d990a4605b426682a280bb04b4312811d00ba02861f28d7a80db04b46e88e1b1aae0edc03684db07ba10ac2f783df006a09040558e390846388c02b85d7094a133c25d937925da237c47482bf10da368438e86971d6a028488a471d815638e425d85950b3250fc7148e3500fa44522ebd1d302d61c6c2eb8db68e3703a45b1406d80da36021eec77709b50ede6ab8e1b076e136c3bb8425085636b21dbc06d025a0f7470f80ab076e38e21eec0ab1c72164c2ca871b094a133c26684bb1b0a39dc73c91911cde44941ee810511223a444a794688e3702aca338e388d2f3ad488b8ec280db01b471843e581560f9471c42a3815638e46ed85e11dee37a4151945f1be61c446e9442b815610ac71c45d7815638e477b8ea50546517c75587111c9d01b62eb80ab1c7251ec09685970b3201b42eac427063f481ca14406d815638e4a3d8e1f1aae108c711812d1c360c7c2ea8dd1080e23a444a9419056e21b446f883900da01cc2f78037015638e4223840d0b6a122c00580771b0e3684095871b097239122eac4230baa111c71145d58b322c2a2b8c2210e5a521a29ec5c10c79138e0558e391bd2138c6cc44db851a38f2096c12d0baa02ac25d8e38825b0c842b88e5b0156) (q (ReplayFast.packedGroup 6 0xdbc19287470a0a2aac2c18ab12b1e140428345098c2200042f882b70a12536c0fd8a191ae21a149f3850d041e173c0a787469433000415b80f50c22142497d81fb29b60e2490c80d51bf208c42cb85f114312ac678d8fc904fe400250ccd71120e2a7c64045098c2203d400086c70d9217c415b8a19034a02bc059822b037e075c0e88d710d0a241c9f38ab10b9e193c11f928b132200b407e81fb03fa2b6c3a28301110e126c2528425165e14247d94b2fa2e23b6256dc0a30706560a50cc00101ea184497d82b7077217c46b8868527ce44e454f8395185208fc17f80a32b0518461d583b501ea2b6c93780010fa64e6c15b92fb0f7a19c43e7809b0d8e1b242f8934926a20e8c94794db03f610cc0fe8a0b14321844376854b27aa345c20e8cd70462314c02480450a2e563c64f8cdf19ba2cbc93b8c8c99af0e0c0518c7ba02a40fc7fb903d0c9240ea56dc001056e344c6fc83a515b647fc5e3d3512b8d000600086ce8e63074439849bb86aa0c3c1ab49b584c626d24a2c3b905fe0e5248bc2ff06ad1ff6aa58d6082b702cc0ae815b07051cc618b8bc68ccf015c4fc44838b7a172439240018c76000204ec03301390aae6cb91a48003108c000405d888e11dc4a287fc800300048318df7084a000415b80f5195a3f3483c86b101ce415c20388e1121211dc223906f00ba0aac337926e8557000415b80f5195a3f34ab18631125e2a4478f92fb08960aaa02ec00120f2039c35882b701ea32b47e6840711c2242423b844720de47fc8028a9104fe361a000c423000218c407a805d090502061b683671791017602e80f500920004045808080bb37dc33782b701ea01746568fc50d62039c4d28ee480bb000431880f500ba120e9378d9488f342cc37142ab8512284c0ed8a9e80bb0004155805c889b0e2491a42ab81ea022c07a8049010318c415b844b018101766fb866f0002020415b80f5011655dc4b085e9048237dc13083bb049618dc31886250d62039cab194db25f61b442438823015600d422583b9071a0174118844d00224a3cae38abd18f60aac19285d90dae11e4826906b005241c223cc64308f2417c8258d9b20c911e61f18057088e362c66b872b1501113600082b701ea18c49b6844ba1e608fa055cf151e2636647884081856e000407a808b2aee25842f480e7209e3c5c82d840700ae237c5b188b102d60a2481f8383064a0cdc19e832320f640b47508f8a800310946c982b701ea32b448b80ab1b521ac40738fb91af63ec46e586450bce00dc4dd897700aa237c47088e316c624244ac84790cce20441108423107235ec1ef8245000223ec307844d089644fc44281550e621df48d489490102248441b848309d9364e0558d8781ea0adc6569588922f02ac6c99587015702ac6d480f5122e108c15b91ff152232b435880e7134b3efc7e08d871f85245e15b8916815736a4055842323fe0adc54886b101ce09fc7fc8ffb1b0e3ff2055cda9084647fc15b8a910d62039c4d28f111e2a3c4c02180ab2349269677c8efb1dfa010c4d291a49b530adc07a8cad04bd24be11b9234922f32b4772469981a21a6449746498c92245a6d0c3b9061a31526cdc5e709661ea487249178106111c48b87849b33111c6cb84069b2b0adc11f4d93857609fc7f94d8d879217643a1842b29b9017e1f0805e9b17327466b89c516f1361e22389ba9b0b527c5b8424d8ec620a412693bb078e191c32c8b208baf20a437293970d9a1de434e8174855b0ab451285d69b0716f49f2443d8876360c21e42af855e0ab46c1c5bf0026030a6c0c31506420d4a6bec011251d35eea9290569aef3f34802827f1e3d35ce30a8746990308c464091f08b034bec13083bb045643cc2c04d63856e4ed46b14a0b8ce219d45058aca9ae31ef432686849ad3075c3e98a9e83b7208c0ed4d65904619d40f04d639c024d1c6be4d5fa02e3d4c15e90569abb405482382bd1ea1356e6ad92812b5a2db465493951941356e15b8d17157a481cac795449aaf01047b84d4f86a635243f787ff21dd31ae2f48ee0949329246354d498e860d4a69dc743254534d62f886849a3f0accae586192bb934363a1835693df02944f74d0b897251da67bc22d1c1d2a7e54f83b88127024c1594ce791064a9a1c7d5590b050666947802d071e066263dd13d29b61fbc4118c7a996f03540698c81110532b62fb917c994728dc90c4c9b902a1d72647c817101a34ea3cbc5eb0bde53047f84793872a1e4c3cb45818c321602640c13f149d31f60e894fc98f70d4c63cc2ff077131d61868323023504e609c802c933743ec4cd465d8fee197262cc78b0cfd0e4e32c83928cbb19743a14c558f324c320b4c1cb02d1314e2cb80c0944b006c5124ab5956a1e2a628c06308392fa613a942887270e4c1574be78b2a47225e3c39507712d6e13b9428966b208c0d986d291971fb44654b2f98a62ed462a87a718a12ca64288272964f109c9729428871f1fdc1c783568f9712f441d47bf8f7e1f2a58dd44b09352b6e35182d902b20f2c33888230cea1ef4565c74303f92b060308278937b02cc4de4abfa8fa0d5255ec3b90b0e160c25d85ae8a5f0b640ac81bf016614ba55dc73b06e615d255cc82109c52ad6286874695630b640ac83cb01ae08ac8ff81f510a209e40ae80b323812abe35182d902b2) (ReplayFast.packedGroup 6 0x249400c863129b603d405183c925f6227c13b8abe89d7006431b80a300321b241e486850f1602ac39380010c4a345a225cc8118390f966108c1d180a308c3d88baa839b1b3c8ee80f48033028c1e486cf01ea4beca6d91dd2852006421381cd27ce227c13b40198d9e03d48ee942901564b3400087dd26e6028c19e86d3101656dc32f92fb1196100c31192e5083e112c9378d9d09ca0e1419291390bb60064555850114e900665a187dd0a4600642a88d4b180a0f4c46a887312420f9461c939518610f962758baf186a1ec4619401996861f741f28b4d145630346098ba91822302c00c85710a12047c69586290efe0a343be92bf1f750f961e984c911aa30e45a98d7f18610ab60008eaf183a301429391e0815720a431d86d30d421b3c28a850b01ea477498085d481470f9405187371062467c8b490f5072e08dc1d58321078a18dc2c0939b0a0a108c21282ad04be0f14a6d823701ea165c49886b101ce1a9c363950f1aee02ac50c827f13491a9e41883c512c21b5426b8d728b030f9405187371062467c8b4832307520e5c1928237075624c41e280010e6a03d497d94db0b2e026c318863717564d2461087a70b021b44a8789bf0a7e306a2c0c4250c6e197c6b884d70b02083c2808d7281470f9439b80a30d4e00045a68bf50706304431280010c6e18c4a6f8fbd0fe6303411c9197246a560a3f9c7f304fe384a1f2c3e51062467c91b8321156650a2423ca1917de098c5fb473598722fec61d8c2717e6300c397880d01a2098c3c193bc8b03161cac78c2b185e2eb44e58c0087cb1cdc3538001169a2fd41c18c110e6a1604609826121da0f949b48df71752230445f8c07127e22ac4dc86e1181a465c5f647378c7620a436983c70b0247fc1be851b0d42000434486a7169a2fb45fa8c0d180e1454110826301a206cc60482e1182649c4a3746a78d4e0f3439b838300022d2439a86370c62537c07a958308962f1a39ac8231a4a2acc2c046a78d4e00045a48735079a0e0c8cb882f1566160431b94df2b051a9e0008b49108e0f3439a8383184a2d0c48391ff04c200041e988d5112e1a9c3128425136a0a42353c6cf0d4e4dca4dad3cd2071241e1e68001136a1cd628d8734878f20a41258ab324de1a8c9278c29246e43bc1e38d1e8e6b20a442380010c76344455985810a2a142c1e688290da61a843448ab316862d241e788d511a20c8448388bd22ea47cc40f84c9174a2fc49708b508b031b3c39a8a4687cb08ac4c882730b020f9436747378a361cda1f2d3e7045649bc06b91ff2bba4dac1f284e48e6f20a40008b490c763444369850b0d421cda5a4c36706b62d226b4cc810991211e4238001079a43cc4da4847908e20a431d8d110da62acc0ba8321285130fe972842697d30d9c8dd4ba7a37630e25d2cbaf174a46345d3473797d22fcc6188bfb184e098c39b938497d348ec468917517de30545f48bf6826b04d40a1802c984b20644098c3e9423055495b44eb82aa2844a2984ea97e32fc4612941b0dc1358609f81330059352e9ab8b5294bb0eec52e828304fa352a6adcfb7277230426acc7450a4533c684992ed1fb129761dd8d5904fe37524dacbef180a30845fb89b5169d1cdeaa686e08aeb297439b857482eb1a7434f817514ed26ce6068bf317f630e413189b29763098413a82a387760a8a105c5c70b9e1d1c1054a7599e229d461d8b53187230aca7b8bb09a2f2d3c60289c5184133c66068c11169a304ca4e8c08920f30ec6068b531856241ca7183a117613206a568c16920f30ec6068bf318622fec601881304c64c922b8c4c918162d34a3f8c12803330346058c110ae22d32000c2b70002006439ac5fd29bd02660ff809902b91b162fc87248583008c775401980321b1416047319e4e426c1468fd48a132044921401981ea0adc000873509ae241c16088290a1248dc46592fb0da600646788df90a361cc46b486a10a2a17e42fd83592b1e4a042a68cdf0aa63202678c8291a6600642fc87789903337c2648c9e821f043c0a54c51993e4a1466f4be984c61b82160c50905820adc000873527ce03d4a168231000229a44c8950494d3145c980455b8ad633c466f855b17a90b065f4850914d20b02451c36b12190b0615b8be907920b0411c919700024e6c3e993e719021424282850f084e31446fc81d726a2161420e8d17126236844514c8184ee00446b0885085832fa428482c114d30f2415b80f51a664beca6d81cd113e2afc00082b716e608fc6c886d285832fa416088a590625312160cbe90a120b02451c3b905fe31541a793d523810b0621384030002197c15b8d3301ea536c04d8abf04964b94311844b1a4a49bc35180d71a6e2d0c1dc84d7052e0e340228a6905820d4c45188a506b2248446b83cf1ab52fa62848d87056e000464093e722d22fa2628c23924ea516c6284d878706028c284937299030eac284838319013586908927499af036420e4c819046028c7879045050e3494369861d1fed2cd62a6854f097647220b9c15502e52b6e7e782b920491cd62848b348c23339464f8bcf19c61ec466f43c78e6a0f1a284c63b0a120ea43084a199ffa3fec02e8ff2815702ac772461181ea0adc00086110a12536c11b83c518a6011402485f10d0a173c6b8820f0d924f9c07c80d522d24a3c97d919f0d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49e2578126938f1d7c53641938452064a297c0af0a5d202602088088a6717a4299458f9032163a3bdc4b90ef526fe2df8a648dcf0dac37349bb8ebe283a4dcc8ab1c3126d640a8c8e9367086c8a843cb858e28321c4c3cb0711053e0af814e8537209414d49ad902e47a24d2c2cb14451d7e3af8024894314d426185bf0882008c2e084a092bb19d43388001004a1762151c261054524be31081fc917f085c74643e387c6398234bc3c50d2d22963228e3a8a53192c294489fa9a628ba3f9c4bf27891ebe7c290391f7a4f2c82447a7a97e25123bfc46525c91cd65818a8919491a9e60e8ae7180a305434cc46d237518d66548cab0e02327a313c36d1611185e7df9057057e3d4a298cf711f260afc79f43f399be33342368b0c87e30104a1583f285873f047e18fb11f8a19247dc41dd8586319c1b18cb883b720c48d54019a0b240ac7df8a011f0d000631a8001047214142878991003256dc36786a12a4e551c07a4019800208e44c8850f0a3a146c8cb939b003218c431b9291246a03e407a92fb29b6034c05b94050efe121cab183f10d3a543c2a781dd2976545c9e281da87e3000400c8487124a1a74526835683b70b3c19a4085a282227a000c8bf010a1cec00081db07e2344407a94db06ae1454972954687e31b3c0edc63b010b021411888bf02be03d4000801905aa0b24367892524de0d5c0ed928e810b03d400c82d501090e56a0b85310dc5021604280f5003202dc164926f0d9e18c445f89250002536c1ab892f06a60d641d98323064a1894212839519f633a4652951b17010e5628085870fe61e9a042c0f5003202dc164926f0d9e18c445f89250002536c1ab892f251e4bd41a983592ac64bec1ca83b306460c94130809b07e2140430b84c90109185e2a89357136611ec2b5923b11aa248430b931d19de4dfc68146178d322f322b5ccab0ac62f0a1f8c5710e6a02160428a731022332a19fc35329a60572180cd4904960d3a055c8370c4d000605588bf0002093c00c83010f5d03462558aa5215d000600c80011bee22fc3bf86cf124a034419f92e5114a01a430b89a501e90cfe1aa81f72521034619e833f157d000600c80f5059e093c3bf80f5003202dc05a80b1117e05744d68acf124a0ecc1aa8301143e09bc00086a7146e29fc1818637142e1b4440586b10606093c2ec863f20460bfc5a1809b13b2109418b831901a202142b58cf1298219a44ad895d11ce22541f88f97212a25047e8408589922f0c0428c8681a3329467e8c4917aa334c64983d301a2062498546998d322eca4d9c425144d26b600c80f5049e22fc19e86a70602287c211951c934b18dc5264931803609da483c6c70d9218646c6490586d20d9c5c648c19b0a0d9c1b68cc4898f153c263853e86cb24141b243e987d22e0245fc8bf003256f407a48bf917e077456780ab18c522fe00c80f5059e1a9c87a81dd2b0522ae1dd82831aa5229600c82a724dd227e5b6835b16b91d065e48363177107760ee8635876600620eec1dd0d4e1ddc28e874083bb00641d386a70eee0e0c00c80f5016e18d416482cf24de189487a85170a1a227c6628c4118d232fc53981dc913f161c44f8ab119fa1594308489f977a2edc1318a7c908f2e043f9cca519fa2f54a718cde8f63538c67e47a7ab1e2e423bfd2b100311df621786f68e83160400c47378b9e19646b981fc8e6b15c426446e584422db231ac019076618d435386310a3e006407a80b70642166c28b85870ae22ac236ad00f154647e440245718b3615c2353d2b3003118d600c80ab0b030e9c1c145718a0e15ae2af856117b5155e50b81fc80b3155c02c452789ae0782226c63b0d9d0de63a081fc842320a437241db84c20eec97d8850839b0f244118a0b0da1006600c8231039a076c2938a5d042218641bc9599089a4e0493a444d9a1e08c4226421183b600640e6852714ba2b3c108816b0002560c6ad8337135a08c407a92191106536c4c88597008a04441a741db839a00640ed86190a3f08c4764921886f3092c0e680192b8e004400e8ca283b7076c1b8801883b707340ed82ad995a03d20edc2ad1b9a47fc0e6801904624a4400086b101ce03d4a6d859703b6258412f89c72a1e108c42341db803214741ac81cd0c4a084400081db0a2e143428f8c1114e60de228fcd6913650de65fa8bed1822077460542ad855a22d400c42ad839a006428e8231252203d49408dcd25f61b2436385f123fe084400085170a1a0ab46b8820e855b373431287f71ae6165426b854f0fa60ed44d9856b1561093613a8d8304e5073600c921b039a4b9400c80f50d9e29a42134211803208c42c085710c5e08443519234842300642b8821124de035c12692a6842315c431786350b02092c13083bb1052006468783790ec607f4217821123e22b7428f8231251e03544289381055915c62c0824b00320de4a3a85d723ba15c21e3c6a30c390de62c0801906f20f1a2c0c63b0399149e65691892382149a0e6c1cd285115c68e094d10a4f012c8f8423f866a0e8c18540a390a209da00cc019014606cc41183c900021b4c3688631145a282a00cc0190d4603d4a6d869f014608fc34f869d0ffe0d5c4dd8b9b049e50a4284c6370bb113ae25d84d1110d0f9605780b30059006605188a5000202ac2758487003243cc1f2401989d6) (ReplayFast.packedGroup 6 0x18ec01e42ff9aee2ebc14180ed9e423c343bd8ed8807b00f40768213874e408a0f7cf171f8a0a3483b40ed81da084c0f7422d862a51d2109c03d148e35a418a832f143107be07686ce839b3cfc0748f8a81db0734364865f007a408c8b0822d01da0eac1cb89b1062a07bc5fe8b5516a62cec4e58b4a81db00f40e686c92046108c4d8803d00020ea48b083ab062a084c0fc81ef232a03b2157cf931f020af479f42439e2205b47c341cd8c6218dc0e68925007a26c44dc80c30c0a004c12182af0fba20c4a548bfd169d0abe18a832f19e1090e30082af06aa0d4410382ff1b6907368be89b0807b267401e81cd05a2560a0e6c03d074a2d7c31881cd224e1b242f886c70c4a000401284230f0a31ec3278d8d04851e1601e8631039a0e9421186c9000245840fc919517fe31ec4ed864f087e004c8c443a5807a0b368ee9582839b00f42f886c70c4a000401282cd16be0b2c89c8d2f039a0e7412142cd8ca217c400082cd1a2602fc1d28684807b00f44ce424396062c5c6d48af8807b00f4312824300021e145af8b0315922c5c35489c52a7a1cb457c93dd161d1e1615b82cf141d19a651a8f9714663e72305d0391e1e3fdc823903f2076179c01b9573234a183c46f88e31072256420687850cd211149f1903c807b36640008b5f15ce22e46ae90391fee411c7a883df007a179c8d2832d11be3e148c48013062a0cbc2119029209240ec36f81030c1e182a6d4c6a92a7936666569582848726741d3883122c207e488390391e1e3fdc01b8243208e179c1ef8001004a18dc21186d1207e40ec50b91a50c1e1b5c46f8839110a1e14322903d1522405204cc207013104de0fc813703b1365e04881f49b2b13442c348fd902e23f26c9d4951839362e1a88303142d361e031802c892312446b54d858d52474265cc597017531b62f48c6d04ad2e4e5c98b7b06da32e26c1c59509352b4e2c988f08c4f2b4c1b3862695a72b1c1b48ad29aff24145b74a6d8d4629b26bbcf1105063fe26b4c04b29a1068e00e81a297ff40fc8de8ae696ab2d541b08bfe83533b2c0d48f189ac72e0c564846f16f117d62fa92389aa70a8c0514d4b8ac2391a6a4ceef1dc934ae0398ae69a2f30841b68b4e98ef119c070928e96cb3f1478b8b61851240fa5afd1bd207d2cf69368c04958b10cc2ec47378bea479a179c6ad01c60bca076c0ed06da0d8463b40ed81da2e12157c737055d18069ee8601055f26141cb82ae81db0d8c68b8b61158a2d7c5b280ed1679331e30c8cc69a3f01cc5894d1786da0d8c5b08ac508da2d7a39bc6a3130a20c439b89852bba4df2300d3dd220e18044c24d119f920a2478d461b83fa186c3a341a38036068c42843f18e860d42004c00907e133c68988283175d3356a6e90f499973c7c77282bf1d9509f66658eed04fa3bfa665c28905063ed2662c03700e903b606480ec8bc317842f3909e998717cc31e4cc1a67e329a543c073043a3882386ca8725c91c1e78f82891f9916ce38685b30e0d1dfe3bf9206997f087c8a14139829204e2651ca4b12d9323e428928e9903035ca554c7f9496118263cc4cf0b0d31a68a183d3198634e2633cce3193e2c345bd8cdb1032443233fc5cf0cfd310640888fc8e0b1c147b948058b4e20142c24c3b960611bc64e4c3998862bd2582c78b005506b658281ad196930d63968b7c945328a46668b0d08de3382619c6ad2a4d30c641a878a985f198c2324c0d88ca481a0e7c1cf038607d253ecc0d2089006600c8a7d25da355a614c1cb037e07d232ec7ff0cb92ff61b6836117f930960209226982700043414c0d8d72411a402c42f03f913de1fa86b909ed1b56a00901481a31b5440284b701a110ee329843a98173e1c2538f8c980f36fc2e78cc083230f240ae8b1d03ea06442c14c038ca61102514cb0d19c2327c666881d11b91de641087788ca7194c5144bf58b7e10fa5d2cbf517493006600958e860f0c1c1ab4acf856e2b3a600c5351d312fee29a849c807300e4020803d1e7d2fd68bc8b1508da33525f9d04f1f8a41ec9e58f8a856b118c230933d03f2081c15a4bf18fea48525f6cac9170611c45c04bc987921cec3c54a7d9dba29f25a6cb4d15212f1e3378f5e977b3ef4033904895970f245654bb99b5e4cf25dbd0b31d4114ee29d81fc94332edc82a908b1f221dec81942a7854e286253ac73b113d21f60218a74905721f44154bb7850a2ebe7fa8ff91ef21dec8034bad97be0d9ca894b4da67a19ba5a4cb4917ea0d845a64ba998f20cd25d2cb1319a611bc67c4a7d80324bb41fb8fcf1d4e3eea2e8cc1f0ba230724afc95f14f92d766108b4f180a21ec60e4b518ffe1fe437b8a4a959f2a447af453d8b9214f2555d0491f0a12e481c4709a4421c2436e902e8ed71d843b5878b2a612a9e66f8b0d08e23382552cd6314352a8e29492148cff170433f4a7f9496119a01ccf5300723e1a53ecfc5279a413a53ac03d1e8511ae5eb8bcd08d62f52536d333147529a65eb8ca719f24c746804a6597ae18b45ec4a5da4a24b92526d04f205a41ec4048f8a945f0b0c9e6904b209a3fe48278649202d28ae671862d19c1289e68285229447150c553467b8b7a19ea50cc2710bb1283e81c93cd1f7928362e78c7e94032c543168b1693134b94311898893b306cc50d48718ebe21c204ec4b10139)) (q (ReplayFast.packedGroup 6 0xa2c7764811882629fa3b5c42725ca00f232ac76b27b117361e48a0a86bb309c1ae457386e629d2184c49f061112462cd881085cf15cc24842118b9a0842127c65505cd0446127811093db009400089ec937b00940008a8a833305740cc4457845626f21dfc3bf08ad131e21784c687c30f845404a0b9046282a010c0212a0d275e12789d6853b17e414e474b9aca1b3a184c117061108163a5820514c131968298f8f101240c2613c36b18c92bbe20a8cd695d32bbc5748aed08de309a61dc42721da50a2102c471040930be08684fc95a7437c84a4a35a0723d4480a8f0f209228d481f406780ce3f12519c09906a5272e3c289cb15a628ca179cc2f05e52456a9d8b0285cf0b9ca5545678ace365c48a473f8b921cfca6e49d393a630c635582ee966b0a3c8414af7a8ea479c4d84a29844a52ba482c9051e7520fe7958f23095a3c921b1c36906c62bda35ec62d0d792016680846f19b11dd661d8ca68ecf1094a1442e585ca4a3a041c5152601013e041837304a617ec3ba87670682013c1d9867d1b9a1e2a1a0c31b2471020e12984250105038623292e501c1072676c8f91051a3dc2041c0830a2e0722041c2530bf60ecc33e865108ba0e0c1e481c9094a31fc266841f097a143c44488051f163c5c80d906720e641d41a28341006655cc041883f20591926812900720ca192483849bf8dba1b7c8174805986219f2399cf031e9603a480d41c983920dc412985fb2472004441d83b31af209e4a1441c984a617ec91c801110760ecc6bc8b5b04a620ec98085fb18fe0ecc33e8651061a0ec43268a0d1af2552422e8383079248e400a8011004a197c1ac89bf138e49444ee82010f1620d420f88050a0a2cd40e48cf10e6628a250ccf1b01d23d6a399c733121a1564513490da0fa3e3c25890868e6724343998a1902463e3a678ccf11e2e3f1482d9075205a419c7ac9073006a015c7854cf1a0f641d4254907298ff57e41294889804a28349e08c7f1749178e2f188891fc6177c7ef4cd7951e119a668d0551f22422c3889032996320949cc4c559ee24bb47c341a3834609da620cfcf200e09fc7904067a0f6413c03390728dcf2c0c58b86e7161d30ce39686bc84a70ecc129877711010ad663982b484a70e9c1294a5d974a2974a144a31946215842b28d3c8f773ec49768ff88a773cbc9768eec84a7094c28e83250766094c6bc87bb05a250a461f825306460ecc6bc921705960d64928851b0a1e0e0c1a2826f0a76563c51447bb84722644213850519ae03e229dc5a904c20eec282842717fe30cc3dd853a981b414482c84a920a514ee2d3853a97ff30342134bfdaade12acabd42538596094a5f5cfbf20aa2f961468f1097c33f3c9e6905897970dc4139425385aa03d41294ba186e2299e594942884a70c9453382b705a20ecc1d8832306b22fcc129842681c3118c23080e116e5094e1298e9909e22a764c4942884a72f8454e847104a650a452e8d06971f563c2838b5294cf0b441d98d7914ce2c9a5bbced91e223c344048f2085d7382c1754733971e2b545bb873317412efe7348b7a96ab274c1774b539f92420c1468f1a969728dc953430781223baa175c9bb05d6081c18389d2946b17ac51a4811936a204440d8d3e951f03745474b4788ce037448a42c19fde50fa0e4c49b23920b04a2541bd839206f40fa46bd902a1af464d4b3b886646ca2f1c8890bda178c85b4a3580f6114a486cbcb17d62d1c4868be4943315946818cab14322e1a513ccd119e611bc5884785944e1e1451a4ad3851a24124e5cf3b144e0a344e54a2994522c340398b7a948f16548e54a33a1a228ca51acfdb1fc528ce85684a9216d289e7f595d31fb9272e86990b1095a4332482cf371e5a12a479848c3944e0e0a3fec01111851fae08b8f748f0b12cc2538fe68a53126ca728d82805714a401545678c9e159a3a0cc9d16062db4655807318811c6e1b48b44832709bc0af81932399195e32b91648c0b2414658836d1afd153e05f8143038a2652272c289051e3fa20bac001004a05d40974055885e153a01ec03d0a42015217fc01b09c90156302805505fe291a302c05513390bfe19682fe8baf1d041b4835b177d0b362c3858309760b322d7cb13014a2f5211ac5711b4633f20edc2352b31015601e81db00aa175c2d78c628baf01544d885f70c0a0bfe197831505fd01564d885d7007a05ac81f90391e1e3fdc7a880550e3617ac305c32f2091175e4d882cf195916be0008025252a1cfc30a8a5112490fa62b084c8811f023c3f542cd98aa2a442d7403d807a146c4e5899d0c7600f41ed90230c760b320f4cb19161a2c0457c8b0f03d22c42166c03d07d220bc2cd86b10c620b345af850f1372175c363859312ba2b4a166c2cd07d1175e81c903f20923d442f587fc87d318ec3c2803d07d2175c3058b5f0c4a00042828c67162e2c0c564890d161d28664868cee8c17182c3c2c9b10bee0fa401e882f0002009450c89848c171e1415b86b10846182a50cc9251b161b423c2c78513970fa481147858f0a00f42cd86b116be3d4481c9047207e179c3fe4785807a000405f919926051dce27987728c03285c36845d78a1e00f21f4c3db00790e9600080250bad00f601e83a5133a51d418a832d14310e961978a4682d302fc05e801b02d10d561f48ca4807b) (q (ReplayFast.packedGroup 6 0x6b202cc05900d61fc43fc8807167600ac0e18371187617f4a6341c380b206b403587f10ff2201c59d842700561ffc19083a306461f4c1d5830d040a070c27285051d2e2622102c02b03de109c2878501063e1ab465e8a5c8387109c29184f108223a6410281ee80d701640158bf100d606b402c83210f920eac3de838307922cec16881fc835b0d0402cc32500b1064678880e91ea5016602c80250322189431886c70b9a06b4265831b00b200942e687d32b1e327c6718c6f13aa2c320d6c3ab00b1064602c8675104600ac01284271a4a1b4c59394d1061e0044249405980b214340158059032218c436486c7035a0dc40b58423030606040e1820b034a0c8418683a11a5e2ddc5268edd1b9a3ecc8b885191d32563c25c85951d0a1922105c02b00b20dc40c886c906f60ee41058d348387098413c8cc70776269442841ad86e20dec18d419d95c62bb45728af308d22bc20c8c05900d70dc4031c3211875016603186c70d9218c40128323061a01ac0e18d0507060ea41cb8505078a17c401580251a6a193c3c584e10a0213cc2c3892701a2337466f8bcf16f6323402c8ce280d7018c211802b00c618c40d6836f07920644186832306421b1c36485f10c4a0d6469a84d7227235c4327878b224e1184393834700d6069452681990a1e369424d8a8a83331cd46c2806c80d700941dc8945017e08040ce805100d606620d6c6c9070634d426b81ac83231b1c36481911a69070e2f88261242e06441dd85d9084616620d6c3c506de27ca0c8c261077619443c58345198d018e191806303224c0c1ec84270386148c20884f101a24c0c32f88cb1ad606b466f8ce5161a26a466641c380c6137c280819107b20e0c213802b27ce070c1d082cb082e50a224ccc65210d105e1e4834325ca461461442cb8706350c1658d33157d0b2e280870d084d064603183d9084e064416583270ffa282c213852309e2272c30842cb8322018c1ec830d0596230c4178d3309c90b2e1ec819100c6109c0348a0b0a4613c406886108323018c1ec83210646137c01593e7032250a20e1c4d727ce53442fe8011002a375c342841d0946193c32693168323143c11e850107060f24213834325ca2ffc8c28a230acd018e1ec83830792109c1908323061a290cae880510322070c03182cb14160e0c1e484270a46230c20b89ff25ca28840e742cb8792109c031802b004a140427593e7083a2a3c0fa8343285106465218383084e00ac0c88587280a0ee41e481a100c6282a0c8c02b2ba20c840288a430706109c012850f07720f249f382cb280a2af41ba8a210342025c0c88d86835b32ec0d68cb5177e32ca249ca3f09e234a21ecc02b09ae20c401292cd03c21a8c2fe8b268283050409e858686eb36842c1434180561a0a168c34528510b368dd874085970b341dc41a38022007457740df95862cfa027cef116dd00ae1d9804f00560b2c01280df084622043b187710a36222206fc4250be219cc31886c90d8e00f4663890713ae494c1038d4e809f00ac168947480570ec402781a301be0c9401540df864a0094027863114a21b1c36480df03460b2c16881810a3a0dc466385170b0e10946e68ab10b2a0344283404f83460ec402741a38cf2068a027c3250682037c02783d906ea0e041e282530bf628346bc8ab50cf90d0619280df0ce619dc16582d11196147428b858706821a8c92992512b9a08042a6877c868306041d3858706e22e3c1a08011179650a2175c563163100ae02783c50055037e06f83a7064a013a0d1c3af0f9e013a06fc1a30c76037c28a82d10bf619cc4658aaf10521b4c34f923900222d6a0d1c0df084a0ec40d1802501be17ec33985810e860e9c18682eb24720044249882f2b6e13943518b7289270bac1d383b1034619e41ac82d104e10bae28780df0762068c16888cb07fa00943398679097a29d43be41a381be00942fd867905a2068c91c858700220bacadb85c90d462d6a0d1c4cd01bf094c33c835905aa0b2c1688025074e0ec4191830d00a2068c24986a324a62d5410082070236037c31d851b0b0e09c64238b5281bf0b2c129912724a6037c4ee858104e2294437884990e7a148a249c1a3064a0c8c1d882530cf20b44249863b0a36161c5c7449383460c94186832307620e9c12986730cf219dc16a82d1056e00942c083c90e86124c52c8acb0d921b1c10785950f2203445f98be113562f3c66e8ce50aba2862565cb8f105e30fc2724a598cf20b440128a5105d618c45c74493804a19dc3398743079219e42c38585105e0bac2e4879114b2083c37b8acb084e14e46948a4300c50bae4178c6683470b54168832300a2094c33b82cb004a14542c081a305d6494c536827106860804528849318e9068e192832307620e7c1d382530cf20b442c083c9184e137c287823d160a1724247859103462ac2633ca510c6219dc0f04c27804a094c33b86730b021d0c192830d076219e458285c90a1e0e3a582c253004a294431882d1164d24be39d8a3280ab120c9e280548f3709d430e879b125d2a2e74c8c6695030e0c01e4a758a9624e42a3809525ea10fa2aac5551625211e2b888468efb16445a9438f8b060e3c3be4a61943241d2505d5b70a0a34a24a5d07d095a421a444c5f1160a222471640e585c60392272c3831296230a145c4e51e72) (ReplayFast.packedGroup 6 0x74416780be90e3479c3fa83f0864f373419389b890973f247ad82bf21090fbe2fb85eb07de0cb47c284b91096237c47288b1129e21c431e83150e9248848144871807a47f418a83371d4240a22e1c44707c10b56230824f08c50b4607a81f1a3ba07c41da890507fa0b5406080d326a20004289867b10e22d6a0f8c90503e20eac1908dcd06360b444ec41f1920a07c42e147c981e2408a0f8c501120a07c4213461b8bfa51d20f8c2610776092c00082d50a2614543e487bd240e10642fe877f03e2116450d861b06960cd2482d2b100022412493c5eb0e15247e078800117be544c1b587aa8833000420c490781e20d144ee862107064d448a249058a2a2fc2227c64f089d23e6322912b280123ce479836706da3222479cb6b06d22d9a46ec3030e7d229649284fc8c431fdc3f782a30c4122262828bd4910317e43bc86ca90932d1ca1f478980da0da439a47798c9a1e2217fd5c705fe331a39dd4750c3226c2234c0f102fe05ec65c43058982472a153c73b0ef10a96124825b04b20a9418282a6801300242344807800200aa129c67304a51fa629a86628fcf34ac5a747c390a2571a3dbc001084a01623cbcc0300461c723cac5b50452148a3c8c91519491e1e348922288671f0c3db8719086618f23c2c30104f200f238fc22301d51c1638f870504fe3dea3bec025002a0074a0f8a988e872dec6708ccd19c62a1c58641bf837e07d20d6cc0d035a252a01dc03b006a3b2a0a1c14300a11d0641185f30f6a19c436389a11589038e00080e28e63410c7c28f51207240a44b890488e4f07ac95e470d86ce0f4a0f3c72d0f0211f49bf891f124224a44a481e724891bc63278c708dcb03c40008bac8d4f39ec701467d8cfa329410f8b808cfb089c3724679846e4a4216fc6a105bd19de38094cf28dd19ce00080588ca33e441468ed88c430d1413a45dd9e863b2c1468f5c8bab21444ee452f9f7640cc1468f0c8a3f457482b44f58cb20ac2249c23925211066340864f19450e4e1c989c103f9105e4798fc285032e9c60842319a06199467f4209884e148c4fb8419154106fe27a83b6826317942ee908a81e303c40df813103a245ca0dfc131041203c48e6813b86423732098c0f5026203c40e8813a8263000409880f101ea02dc5518cad02fa06042118517277e06940b580e7037e075c29784db251e0c9418684cb2b1e2ddcab98417231d06160eb958e82631484098413b91064862098c0f102760744098813b846204ec0788001030a339c05980af150a2b341248af68277188490c80f10166143428b813b050248e42de851f28510a0606c85d48277036406a80f1016e145c41d849329bd04c60788131027604741408b4a8c430c8407882311d5e49d406b814f14cd166660484c918551606100951f2bd907ee6829387083903c607881fb22e60b3c6e64389920a0a243c240f18712145c07884250acf20eca3a40f18712143429081fb0462000407880b1016a0b3c16489910ace1fa452740f1871207ec1d98231000203c43f38cb6871305f40fd858125f60e2428b82310b32028c07a85bd016a48e22ccc5170b0220ec3b3458182fa08c40fd92fb03ea0e24000850d0a420adc07a82cf0592159c3fa8c8f084635545174567953a109a2aed1eb1935153603e95f289cb3a6412ac49f066907ee290825501ea08c407c81fb29b6220c0228c5284ab03d4118817d03f609540238c5284ab095411880f901b203548b381fb02fa03d40008c5300922c9c947851d156e097a12ac23103f605f407a8c530092139411880f901b20354069916702d60004073928f0fea108c5f894ab087e35ec47d958900ae0b0c12a8b6289cb08c40fd92fb22ce2e82265c7972321129e12580690059124e2de9504812b025421f428b85161cc2247c8f9091e42dc2f290b4891f17742ef90b888d300dc9c98cc4882f331401b884887b30d3c1a9862124690f262f59478871f1e1c5cb437598d63f342ee8fca868f4e348e282b30f2a151a18fc3c524ea4514594430f943e03c2031c6a900c506663548199043a2c1a165d057211a40d44048f928417081c08d8a8e840b3c6c84290531eb6229480f41c38a322cba0ccc6a900c62dc2071c20505960c6c31281c300b20ed40a381a50a1e145428b850106b2249418680e304162ddc03681990e5a2df40398b0e859b526c42c42058752070e10280bf059a0b2c21188311046143c10281c30aa216446d08b4d25120ee20e1c2cd1062143c1ac81c314c20bb658184c91625070e16688310596108c411850f040a070a166c2cb0c6e18c42878517040a016401282ed061a0b3452b87d5148a1b42166c321047a02fc1ac89250da2442416686a70cd627047af42ed9bc20dbc87a89250da20eac166c025142e0c3451f838f091e16441908ab085970164367420b859a2c4c67d8ca51702334c0398a7311b9038e21180e2840b016410289250766108c312850f0a2a145c28084a506b20c841d383830762038c5a182b729de1cd4036819910320f4c39688d9127e33a45e889b319dd038e97a919501c6081c9478abe840b145428b82b7094a0c8418683230b021f345f5833725da3f2c7728fbb1ee22edc4c541c3957a2d341ba4063844a29e202cc0590eee018a0d6c4b3094e4202031c05906e6018a035d25315820bb202cc0590f9e)))) (q (q (ReplayFast.packedGroup 6 0x4ec3ca474182761d02219c13b0865220609d88808f8704ec3e1479782761e5a1c9c13b072514a609d8528814704ec0514169827605a232ac13b0ca91e6e09d879a929b04ec65c492d82762cea47ec13b148d06f609d81bc8ee704ec3b948cd8276360a464c13b1aa5231e09d8c8e917b04ec5f341cf8276073a455c13b18b10ede09d83b6910b04ec6144851827624b2329c13b0ca510ee09d843a906f04ec50d47e7827627621bcc13b06f11efe09d87be8f9704ec62944578276115a3d2c13b14051e7e09d8b288f1704ec4d347658276268a38ec13b10a11b2e09d878a8d2f04ec38e45b5827616d22cbc13b0b2d165609d85948b2704ec2c94647827634222a7c13b1639058609d816089b704ec26d442b8276270a1f1c13b08550d7e09d835e841f04ec10741fd827607f20fac13b03e90dee56c8bd9179a23f45ea431f8276294a149c471250909a609d8aa8837f04ec0df4177859214840458177280e0aca0bbc0f1074202fa08dc4b50235047e8e4813b29ca165206dc21f195d03365068ed8812704ec323408f86f6023c0498c1f0c4a2d3c0398ae70756308c407837d06de45a46108bf729162fba049c001116a1f9a047c325011e3bd41b780db17ee098c5f791070126033206dc08f06423b9477a8c410bda0dbc5fb826304d22fbc06b80db1ade3c541bd83a906462d3c05f8bab1db23b2c08f83e28127307c1b7808f1dea2fdc1318bef264230541be916918422a1c573408f8c4a0f5c1ac8261011e024c1b78bf7063e2b9c2a78293113221dc1bd8b4f02a608740bb454f811e0f5c049836f063e2b9c03980cc81270f5c049408f87ae023c049c36f0276571c92b87c2811f26e409d866b06420f5c7af89c1011e1a5c31087650a9e0e440498de10fe91ace110821517a91a6e28e88348caf04ec50a4641842e08645b680f1160515ae09d8229132513de2b58ca489eb0e9c5d544d98bca4eca247c82322110f6609d84f113850f2e3678ba4878b2cb469184711a410e2e286849e867704ec4ca42d5a8520cec16a828f0506400a19dd4291dea3c7414282d586422672161d33d15220b52104c6a1267a31da08dc4b31f29034e190832d0492011c51b8201040e0c5408d87cb059e32b418a832f059e0cb4023824f01aa036406b80d3040e0804078848f05860f2c0618209169240fc7c28f0f208e40548229039006613da104c24901e256c410442c3862a035c10381f907b1093e161824f008e0adc06a80d901a6081c100833b01850d7607889848677092407885bd0c0617dc213841d0a160cb410442c3862a093e000835d056e0b0c64080d7049e034c27a813b06750d7606980d701aa0adc161943928510b0eac482c32ace0a3406b835d25ca23ec0fc864d0b8e267c161956701b2034c0738fcd1f721ae402e843f1f850d76a1482c38276562406b81f90402323c06c80d300020d7421182c304fe4a4a1aec13b0cae10fca87833b8c8e1fd2027c35d009e2e3206fc3c515ae037a09dc8ab0276386216dc103024909b630c8cd484bb092c50b86a30e7e0f1a123c5f9142e1b2a0f9ca8f08c502ae1ef8057015503361bd8b4e80a7179436f80330792446caba87a50f3e237c02988e080f312e402083df0dbe040c12e8dfd1a1630943d2879f11be239410a81a71162253c7508eb92442054c96b872f1192233446388bd03e6253419d80790c8209b203fc04109720f22029c8090e2208544588eb903123a8436f8103048e12e402083df019a0e2c322888500a6290c30389ce80a7014c03f8836819b1cbc1e081530206091c02083df1192233446388bd12fa07cc4a684d9286a033430386b30c820b6c34d4a4397c6260ca1a42d385a61c2a1e4c3c90eb11c2e07a802a88bb1174403886084bb179438592131bf9001e0748031109a215403a8007225d082621385bd04ba35d420e8501041128ce1a18b2894534b94947842694474a9449d897d102e4dc43978b8926b522ee8ba88bb1bf50b8634882e0922720544894a2186e609aa499c073126528361418f78894312842619239002600546034a0b956e00046c9409181222a3c21f49ff866e3a824e5c08b03ae0b24060480382061b7ca2e470d859e4662326d1672469175610f870c8a9f200c2ea4327864e153a00fc01f13950f7619383dc8aaf20943264199905e4422031c1990b36018a072c06101c90eee000802504c20eec411855693ef09e42e4824b0b7a30c413949f3844e166c5a180f11451115e125845693bb48ec63449d7a9a628ca3b9c77317cd274e5528f5e93970044577475f8ebe274a326c78d2a8106c611081b0878b085410b8219158d0e762118fc085ff17c41d989cb05fe48545f894c70c9a2ae45f8839d078a38642908084873b485432685f1298e191c5f842ff87661e7435888230c7618c43638425137a25742e6803d04c247f417f83bb0e8216541ce8c6320822ef481c49cb876626e63db877717e11c8639081f093533c74074907690c317eca0946c38d9e00ac5d540ef81de218436149a5934a20744098d00934b329c4078caa9343455c42c41c184c20eec9e9806100ca07024c5cbab22d630724b8c20103f207624a5c425007904b6475883900ae111c096840c9293081c1a98ac0928b481c1a8492992522b4c84e49299252425c25690909253437c254908e920b) (ReplayFast.packedGroup 6 0x57456c872703550576000815d03421fc467a850508d506860ae80010a0a11acad68bb319ea1fe434480d90fb610440d580f116822f543598bd7102a1d24532836d034216842a886791786269c17c86f920da197c3ea41a181b203c45a0800117ae06ac49b89431176236c5dd95a502ce4d8c5e18237232607d44e481a10fd505760d5800117ae03c45a08749046614145ea92a5127625f40ae8912846703c45a081ab12d624fc9528888835709ac56c81ab045b03c45a041ab84d62b641168359136606ac5eb831f1786166c8dd846b02d608cc5ec431f845a0df45ec422d845a2f644cf826b936606ac2cd822d074e2eac4ce83ab17b508b611689b317864a145e18bd9168206ac5eb89b30b3611ac2388ad9046714542858bcf17a2206c2cd85d506ce23542648db3108e100c0d9810a845b14845ec41ab97b206ac1168bcd0d420c7a116c1ab045a000456c8073116a2d02116cbd903560ddc0008ad9136611b4112916310ae45d41198bbb1c1e20a450381f703f209ac39182610dc22ecc351925309c60f8c32c8a55045908ce707823316820d847874377835626cc0008ad917b20e041bb8b41177601cc2bd800115b2089435186a117662f3435b846d2576458a2bdcbd90c764b340d5cbd903562f342bd81ab179a2f0c4d98bd9140e18ec447857523c214542b841ab80022b644d9846d035526ce5ea851b17b1269e10f836b2286236449f8bd5247a02842b8850117a105765ec836d0d6229940ae499fab622b624cecbd717aa11c4332879d056e1a0c83c49498056135a3a7c74f1ca1043e3d2810e86af1274a2288cd003a058c5b98356928f41dc486c28f1e2d23f65dc8272912327dc16a43a5847a2532108c2ef251d020e31d821101060e92108c77706e6020c4148211243e09d416a457384de15ca42cc73f11a12106539875c8d2f423415d90248a7f22442dc884084071dcc45e86970a7e13cc101442f885e15546b582eb95b20bac5894495885e152c24a88588e4f11c440b807306da1c9c9a94533a23e14ca151c2a304ed218e0008025142d1aae16c81590d551f064c482d48f6b4c7c65e43cd8bd2040c1e647418f6a1f043a0892c8c43188416a40a9984230140548c1c909f2794a11405393ca014a03cc9e500f1079e4f281e68f8b27948d447b993ca43da3b2c9e527411d864f288628e7f2794427470f93ca251a331c7c50f7207f219fc03f1aae3efa01fc043007e3e1a088c111067d17fe2fe89c68ad717445ae445d8e3a09e21c8c15f0ad50aa65fe8c0b2add04d609a81d8848f230439a806d06d65544564412f800200ac430864f0d0a34d49f384d708ba109c0008059007a01a42fe864f0056091c69988cb025e56dc13b82792b9e4c7cad6925105520e44331838d067e4a8c29185ff0a9638240da45ffa3321344028445d80021a8c363845d00b21daa17ec6a30e7e187401e42478bf20bf2041c001004a020c2ff870f0f6a091a2ffc807010617e441487610d961a12041c0830bfd1cee44283b88bff17fc000812f00b229da356c33d176118be4a482ef04d917fe36380930002009431785f1100e1de22e5c5f30b2617622cac4d30bfd074e02281d308d2545a2c6c50519b5154e90a8d350c62208c4ae86c70b29153e268859511fa5824279853703f907c60f8930089df03ec9428cc089b717cc3b6863c88af08ac1d8845709b632b48be82d50b7a193226dc359045613ba22bc45704560d648e092751d5e136c06b854f1a824a3c4d8454f9b020c543f787f711920d3a277c73b0c9a26c2232c22b134d115e1d4841581e20212209c4ef09350f96aad949309390f46111958486730ce4406910087830f046438c911932322c64b8c9507a216343c0868f264d0f3601f910f04ad0c7e31d92cc85e7108c2128209007905763f28c9a8167189416a402f988a00bc1d9802f01ae470c8cb8cdf0a0e03c45bd890d06ce1322017cc17121a267c4dc8cdf05e603c44868159182e267c4dc899d103a02cc46c893f02ba0c7c01789b318ad00be99e8415005d0c7e486899f02ba305c07882f30166236449f89b90eca37fc672415d921a305c4cf89b902ba1d94942415d85e6267c60b890d02b203640ae8f331769057607880b31372267440e831f034600ba059c81d0baa0f545ca402fa67a100c23295ad01ae235446c8921127e48f4283855319b608ac01783e508724aa4059854f02ba31ba18fc0010d121ab43b2934b0b950bce17983cd02b2297c0d9809285e7104c18f82f3079a243460b899f137200046228bcf1fae336c943933d11aa100c49092a9157631ba209c50b07990bce179831f921a305c4cf89b901e2337c5f48b7a85e708ac1e6882102b2243460b899f1372000407a80af188a3f5c4e180d70d5a4cf40d18413063e115c6f682f2879b03c44868c17133e26e44ce8001079a2e4c4ee8ce30a4627ec4e1c001188a56b47eb49b9903a0f34078851b01ea2e4c04d89b9076a32c414d8505179e154494392f111aa062c4be8d1d284234624dcc239134f03d400086831347093c07c499f800233824cec227043e2e423b2c0011fad1c5e38b8764932b2ccc64f459f8cca167a486cc9f22d23112255c90d09563e342548f948957243425584b7210104ee09d8a32848f04ec1234993827651b2087c13b021d11a609d84688f2b)) (q (ReplayFast.packedGroup 6 0x5a697a8001004a24e487e89a12ad200ac9f34137883e12f4266820b084a072c10584250d9e107c02484d3097a133410584250a1e140428a851706220fec00084a5005604dc0b48823235e000401281e105aa34cc46594750d5a1bda0b4d43f0cbe0004036802509ae1a1450b863f235e05a4966873482d3282c354881902e617742aa833b02d105ce4ab90e923c22364674885f1626310c06381731e9a49e438f8f6f1eca3db47b382450bda1b7402b86090b8505ce074817317010cee07489a91e263c8478a85df0c12211209bd43f000200943588d2524a604dc2c88a1920be407c02e906a86230fec00086cf227200ac4118d2526764b4c00d878f05460b5215ac66d199d082e20f82710a1e012425e84cd084a145428b82b483e3107c138850f174a0bac02484d3097a13541fe83fb004a17441618f5f03e2119c1008315041507c65d2802503e10bae015844f1086118215acba5056a174416191af05aa3d7c22780e0856b4cd41be82b506da0ec41d9935717010ad65d2933d07620ecc0158ba505d616441c0841b16bd09c602480f4847b1ea467741f3856a0b5a0f8c31516a1072e36788cb0a8e152c100919513e9026e58f810a81130ed41d980be8093012404486030135034e06980f881370b3c061408981121094a3a40898112072c11c8049084a4bec8cb80f906460b54125864d0f3e28dc2de93b70135072e0f984cd0802012404481f329b6072c0f8878d099a03c40d986570706148c3a287be83e707c404481f3076a0ecc97d8dc524c907ce0f981f10092022419080f106b2109420f92fb047a12f49db85bd05aa193411b8270847b152c2a487f9011a042c3e341f383e202241908425016e065ca6d84651326282c0f741f18112107c21280490b2a0c840f9823d062208ac4e4917b00022d4c2c881b3074607c41d98d3713164eac0f792092b1223ecab386b9051a105a188c9c929b60c445a9859103de02dc2328a0a862301241da83b30f9508f62669465062107ce02480890472536c97d80f90a1e141486c84130b8a31d451b41cb846e0ed41d787ca82d341fc839906920ba3c64116901c81370cf4443408982d201240e580890a2e143c04d83a483970f5c4a683ad0675022602481690112026e0e583b10675022621293010d9e43642e0804902d20d0c19080250136107c23a93fd017602fc4a681f30112060c11e850523920ecc2a4837703dd0d0e0eb894d0b520f5ca9b4169884a05a486c85bd242e0b520b4c17d040e0c840248425083e143c280816908ea02eca1d8463144a0f2c1a1825e82d301241d8816906860b52229d3630b390e66680847119f90e069c68c730b0215221beca611402420a1bdc4910b490d8e3e9834085e30834178426386c6098a1bbc09f0eea289c5ee831f900a2c6215ad33d05690c061449048857322e4505426b9f9e4bb482c4137840204da112c79f032e1e6a077c22501dd098e584835b15fd01ee03d85ef0572114a119d4bb060108b69f9844709ce23ba0dbcf5f011d06ae01e91af1361068625c9054833f447420e861f128905d64178001004a149c367404f88da013a0aec35902ba05d40c7c63b02bb0d6467b902282a7143c5bd41458c7605d2083c7b705e503ae350800101d5027e0d5874902a62f440d0815d00022b640a28b4100e60874946887311aa502c5e1819f013e0dec5d586a101d700ac4b0409f828a2d040d5815317a205740008ad900e6068410e928d10de24749bf847b10e624ec43a86871a5a100c0aa872d0e922814504819f17aa0dec2d09195100215440628201176603ac1e1809f0ec2205c9fc84a9020e443429586dd08be18a43158bd3123623fc87e818f0b762f6c34a8764833f06ac0d0815d00022b640a28b41043a054c5e88073251a21cc46a940b178621bc48e937f08f621dc4c081550e5a577c5d9850f0786031c5e78761245e11f40c38bdb033e2f4a0a2c15d0356054c5e8872d00022b640db8bc30a3a2f5411295850c4a1b0c0ae81ab02a62f44396800115b206dc5e1851d17aa06848dd846d179a4bd4350923b11aa24842648145044a561415b822d1002100c27484a9046508b631282d50d9e1b4c6c88276836f22d40aec1ab0e9229945eb81a102a62f443968c9b130224fc0db8ad9131e569c0ae8b40836f2f5c0d081ab02a62f44396874914ca326c4c188db036e2f0c4c08923127e25e40788b4126fe08b45ea92a50cf211aa116c1ab102a06840a98bd10e5a143c5e7916908fa2ecc5e983c30d220a6c35e870f17b619943c18bab07322f020dbc1a113ce32fc1168ad8834306ac13181b703422f0c0788ad907562f6c28e899d09e9098e1b68b40836f000456c81a1178606ac0db8b410a3a2f541d5839717b62f043c18a8d0467145c5e741b786da06aa0d0c3690355057628e8bd482a706ac0ae8ad90a0a2f540d08bc30a1a2d041b5887b081213242368bd7179a10446e181b702a62eea0dbc4110d421d149b185010ab6211c2a0882303f9054e0ae8ad90a0a2f540d08bc3035614345a095a511aa25f41b584c902a6163cadf84b70a022f3a0d0c1a1106214145ea815d15b206ac3a48233168201cc1bd86a1082256b46e18bb3036e2eec3a293630a0207f42a08796836f0db43978d8902a6098c0db4233916a06860d0850d168106865eb850517aa) (q (ReplayFast.packedGroup 6 0x107437681151b72104cac99447022e2e94095811987e604642be958e823344dc2bf81cf02321efa095c5cf0aa6109a08bc49d0936172400e841d0b9e008c22086ed022a36e42099445022e016428984d706a6146c8fa851d0e7a09ec99d898518f5045e24e941f0936007401186ed022e36e423d8025031605340fe8825106614743ba8d63043e169c2d5812b026a027a0a6c49b0b9e127401184410316289c2e4801d083a1bb42e08115022e36e4ac99447288a11ec01287f10d5e14746b1814d076a08bc28d877d13820ba42a883091a1a19241d481e90c6a2694524959d0416236446791048317126c3768db9105e1cf428e88cd07ca08bc0a6c09f2b8a23346dc959303a61f540f78a27031623340f78d630a52126c24e86ed0b82173c08a81171b72511401283ab0eea0ef428d85a90b6a0ba40628d0d11424d5442c814c83df126c3768db90e7a16a41f241d38936173c24e8023013e571437685c10b92045c6dc944508f600942c2931b077204ac3c9873d0561071e28e81c7106620bc1d9847b1ac61dd410f83b10256027a0e3c51b0a3a0ecc24d85cf093a1bb42e085c9022a00746dc8413288a11ec1d883a701be027c095873d0f0a0d5c1c1412b934a289c3ba90e911b2233c995831e82331a8c350949282031db447840ff876a027a055c819102a303a04ec6cf0ba101d6972861d08cd019e32e89d6801b003403a8425209e02740339075096641ec199832b16c9019e04e806703a601d404e80ff0156109407a805916c903fe04e832d013a01d42128f1700ce3f144af951703022d8204ec075084a413c00684a500ce3e2cac884b927be41ea03ac07520ed003604e800d1f160cb45b240ab85a613fa04ec00d06463e2a006cf17001a05b481f83211e2e00340b6903f01561ddc0338425209e097c07f907b013a3c5c83c8053061a40b207fc619049612fc37488f1198617cc08c895d0c0102ae78b800d02da40fc83b8321051a3f1203ac0ab03dd003678b8033038e21a4006812b020640b41868b64801b071c4348f170066003418e812b020640b2006cf17006641ec108820f11d2213446f88eb107202ac83b85f711ce0924211905b00ae01d4190806720f6413c388902d0dea3c5c211905b00ae17ac1ef81c710d2253c019847b1c5640fc3fd828302520034005810101fe3ffc10b86190bb218fc1208927231621e440687490e9a18348f382f3054a102c06487c508aa1e0421a42a588f613842768405093e143c48e8517126e16945c5424180ae16dc36c840f081a13b406489210ec108461908425128e40fa0e3c21111ca3c5c7e28241051a071a120c865209d08464728f1700660cbc83d820f064240fc14781c6841f1d64827409d8ce6461a033c2111f16083c04e806703dd0846107832316c9083e107832d1f15083e04e820f00cf1094033420f815641da04ec20f06563e2c19081ef084a0272107c32f16c9071e212907682cf1d4c78240ab8642243481f409d864a019e8279073095e041478b8625008241ec2f586dd02ce0c847e2824100ce16fc2f8842320b653bc81080ab056e55fc13f82fb00ee0acc1c6902c80cf41ec8398f17209e17ac04e816706423f141ac86dd095e041431280672042403413f807304be0bec8f3902d06720004071833d15f5059e8279073095e041478b87fb207d02763a48777013a40fa0b2c4a52b1e47540d641638ba61714340412d88321044a94410f93e60fb45e2410984de0a9204cca2102ca1c5450f91c0805b0194ae383491a2a0424096809902c6043c016866b0c3218f42fb833482c7019430c8001251e09e40b38523105e00ac89e4099825a043c084802d00ca19ac10381f70c32092c31c928f04f2059c0b1834d06920cd412c82a5059e0c3c51d875f01321fe437b842517f62d7c3348b0c825b043c084802d00ca19ac30c827902c60d2430c8279251e0cd42fb825914da145431e410f884a0194ae3810f0be61db41a4866b04ba479a087c12d038e043c0b181090592042401680650c32014451d8276838f17cc3b4810900ca081c8f382ef251d04b61258619069a07f42e58659021f01941038210821319ac30c8109235e40e41f7860a8213186403282790692059c19b802d0cd6081c0fb8fbd2052109481c83350856101c23c9040806b4cb43d5402d80ca19ac1038619251e09e40169253006a0a9427f403580ca4a3c335802d0846081c0fb925307ba109401a8109021b0adc50741098c320194947866b040e494c13c834d04963d144f8820e806b01dc04b903d1e1e3ef481c903b006a17bc1fa88df025a2d92016c02d008a012c3358425021217c47a24109805a0114025866b00ca0434212861904f20d240b38337049621c43a4876d0a2a3ef48149039209225d49e6904113b60b940e3402d8cd6019408684250c3209e41a4834d02ce4a3c10381f703fe092c0168423021221c428d87710a2a043c326933d07620ed427f88ab208e40fc57481d126cd042603b85db0b8217cc2fb83051e1e3ef4814903b2072412482080350482042425680aa85df0b1492941f58d560bba0e3c305117a1dc429e41bb8376071c0fa420b878231820e5c819102634fa0b9c2bf1f8505a63a489ab07e61c0466c846d19f904de10584cd097a107c21283fd07f604dc8ca8dc30d4208040b488490d9d) (ReplayFast.packedGroup 6 0x79617d8f0483c70da43f141af8f9e0b420d1c55903cd0156485805482130c84084406b8d4601aa0c9c24b0325066e0228468809f4f6c027836482a73bdc82041478b9e1bac69d41398caa000401285f927ce1a144409406822f277c7a840e7814a2c543328b18819f08c461040918272039c5c0811716da02449ab91e08123039c04881470456033c08b8b6d01ce4a145c0414795922e0c08b8b6d05262e0208bc3a7169e039c5c08139170e02445c18117159249641d4809e822f45a40a98147013e04e45c3809117060e9c5a7811716ad054e11b80ce828f08dc09c8b8701222e0c1d38b4f01ce2e04067821b0ac619942cf87e11b1d033e0738b8101224a4406740e781ce0d641ed851b2046039e28d80e7013e02445c18139170e203c5c281530aca1c040a3850516fa4d744bd8951074e1ecc5a7414781ce027c09c8153170e2e14380856516da162c3ef94e681cf039c1d48b6c822f258c0a340e781222e0c09c8b87101e0ec45a7866503362b2411186f311aa234c4be89510a0a146c2878b7d170a2dec396922f0e02045c3d680e70fc21b020cdc13907622d3c0488683045e05e64d180f4828f0e6c5b4413981222e0c1d58b6d02720ed4412809f250e236446781470472141414d850f0b5a2df45bf8b7b0aa226341d18b68828f0ecc5a783ab16da02445c18139076a027c94388d910fe23544be89210c82051c5c2819b103a2b2405f80a50a0a143c5be8b7b0e5a068c0738755035e39d40bc81e3096213b20d7c4b7095206bc0f184ec8347029443f8a9b22be3da40f284b7035d04e60488b8307562db45c0813905262b2209cc147170a0ed404f8b8107562db40488b83250e236449f89ad16f607b48f0928516fe1544067878d07562db40488b83076a027c94388d51242051c5c2819b13c206cc98b8cf50346042c21c8b7d080604e4274847b026e137a0cdc719076a027c5c2809117060eac5b686f90c820be20c6c41102e9051e28d83b5013e14545bd8b81075648045b6409181220004564814717020e9c1d583a9072e2d3c5c3809f13de2da20abc11500b1051e048823b25aa15442878b7b0a362e140008ac9074e0eac1d48397169e2e1c04f8b69014a203438095c50319024604881470a2a408a0a3c20b17022db45bd814724562e1a0a3c20b16f62e045b683b52402027a048cb6d04162e0440f81f100022b2491d88d9127e53a45bc86a11a8e082c5c08b6d2476236449f80011592207ca748b790992154446a897d13c22e1c9ab84810abe065c5bd915701221be4107888f170a14049ae8b7c812327840f8820b17022db426485512476236449f80011592207ca748b7926ae12045c3855f16f6024498e88d512fa248446883bd0a2a14045c28b7d12061cb43d088410e1e181c0a381568123065c8ab92f5022a0ff41fd956903360b341738437012220420abc72d09be038c23d8f8509d213b4094815727ee219a107c02b27ce0a72105c1f104160454367420b83e256e42138505240e0b520f8c20b0c7607c2105c63b16da2e0440f800115922e1453888d9127e082ca748b7884172db40008ac917022e1453888d512fa408c31289e10c6218dc083820f2b2a132410586f90aa225ba107cb851046082e5c08b6d13c22104264872d0aa24d5c2408b7d032e12520f8c62500022b245b68223170a141461a958481cf039c3588bed0a362e143168b8283df10940f0c00d035304dc2b341759496042a0a4c2350a0d04560068149022a012409b842516be20ec6a04115864a07c40a480e7005610940f0800d0092107c09b883b022a05d435084610da6208c430417581ce01b46c985dd014a03a404f8f21076a05a208ac5fb001a04dc91c8013083e012421288cb1a660524073802b2b6e1414adc873d02ea07bca8384970e6604540d480e91eae3d741168f5483e30524073800d0bf600ac1a08513076a02fc20f81f105d648e45d280150a0a14748e48d6300e606a20f0c00d0292039c0f0820b004a17ec015867b298e1de432b420b8bf615e434f86a3026e48e441d801104ee1d9a0f0c14901ce00942fd820b041e20a43b681e10aea2522107c14901ce1f3c1a0420b8292039c015800d041617ec34185130d0220845e4813709ba48e441d8015047d082e414842514ee116a0f4cc211832305c0f48c0483df193c4308eeb088215b4af141e991462d3a0a4c149001a17ec0f486830cf6531c89d8681076a174c1388ae7017e04dc2fd84dd24722c3441d801513a61fbc3e987cf040612aa0f4c0490e1505260008149163217ec40388610d0a135c32584250d6200044de800d05aa078496680e1105e1cd4589822707aa236449f946f026e2c320a4c6b1137a208c2fd84251a66232c16a8d250e960a8c559871306061bdc00893b682870ed40ae8682822f0dac3aa8b870e022dea025d0e924fe072a00bc04b009a01140a1814907660c8c02681e90b0e012c15b8017002600446b083a7141e045c2b88d1083d3012c15b804d002e004c0088d6106460e9c50781d38a36408a0e3c6310a11062e7a18fc31f7e23dc6fe414d90fa383477480311e8d04d6351869f0d4224c4a87412b8002189431d87892aa601b208cd58f13c63a6208bcb8106ce329208ac49d288e126cac984131b72045437681170056071c08c8ba4822f126c2e4849d003a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3c3ad8d1f00e62604709893f15f24d8c0d841ed865e1db42f991e7064a26c20d8cb0f162606c4396842f291106c658c8b130aaa06c2092c21d0249072674c802e838f1864687818f005906660168352832f031c979419382ca03d20bdc05908350496063895482030cfc2f183370f9a0b545f5833d07ee14bc46f88b11d42072206dcea10a5d018e2379162805f0494031851b012200bc0318101193e0d9c06d41578b0e052478d40db99be48ec46a88731e1e02441b980db18dd04060318b33105a055c080800c82af2a9c006402f80c604940488073161a26540318125012201cc586851b19be000467080d1005e29ec1b3820b11ae254c0ab82d5016618cc31c89eb1fae536c97d8993013e4c742648ce50aa21c644bf4157824a02440398b0d0002338410588d122ea0d9c01782d900c6146c66f826125ca1b84666810b29b64bec4c9809f263a06cc67241258a42018a07ec8b506da0242031c00d01fa0004586806319c6040428e809106da01cc78781250d9e016608a8058824b03f40318001161a0494080851d19c602441b680731e1e04a43128073199a14142118cdb1e2644342238819101a3c5464f8ce52bd65442094c6d30f6e1b42092c06301fa04040cc81072b71040600083f30d42442408386d281fb338c6708a2b102a00340808aa71fae03f406c94db25f603e44c9823703661842080c51d145633846718091020204943a18253074e305a092c493161a263c2c6410199c602441b68ce1102a049464f4063801a018c5158ce10fe2202c67180fd1066327c0808b93024b0a4c46a897d296a163207ecaa71fae03c40858091080610441b686fb19b5018e4058ce3000220bc4118831161a337c64f822314e205ec46c893f23760fcc07e809100e648f478785510fae055c98c80630d9d03f63f8882f0002208c66f8831193e2c34111817b19c629c446c893f23760fcc00f880b0a1a48f4308824b0fae08a436780fd05aa065c0ab93e70146064c47e4101993e05ec671881901e22c3411183d311b224fc0808ce5104a337c553949682031e7434d40fd80561b3a03acbb904e6018403a404190da04a402082db054a12bc817804110da0b6c14e8129094a049407e82a5097240dc81886e91bea13cc15382d502d20404358835f03da071a153c86d02521294020812501fa12e416d82a5206e37d4374829d206235b429b832f09e60aa4153876f28e90a9e2528d6d1bea13cc29c87d109060a9c0488aad15821e2a154c1010eda17cc1dd91e6854f12942828586854b0c644368129062a12e47e7886d02520c3425c83011e410a7625a812880570344015429b8e362cfa149c20b04f71474048425f99d62c3c2388ce884a708dc0688178847f0da4690417b86d2338a02ad43700aa15f20b4c4cf0be610cc124414781a20d8a06ec50d0a2e14742908425001a092c11f80dd2b1e1ba415440dd8a42147428b850d001a092c11f85c10b9e03c40128423084a06040bd817f028e08cc0b48c6322c21fc400f846701ba3582119c02b05fe1a120a3c5c10b9e17240788025028e08cc0d6423f8a1a145c212823f23960cc40d6424b81e218945868ce319b62a9c39688b507a2327a11fc42301e20094212958f0be629fc192888281ef145c28e88b50d6226f4492863b0c6e000421184250f120fcc0b4823f2b1e03dc3f9835f038d05a60b5813d0336060481d90391e1e411c5af866681ef08fc374958e80c718ec31b8425012a018c417931b25aa1b440fb8863026a2e6c5404095924a18ec21182f3100246541259109040e20c455f838280c72494ab1863b0c6e018c36886530876218c04a91572aaa152a031c0910c760004036836d084a20c441180630e6a04ac37c816901c63c3c96380f71a3d092e9728208847f003415483f280b3034402c422f8a2e0e2a0d7ced709723bca0b1d051072a40aa096c7f50c41034600080d125621442068d2b100021a0c0d7824b04a600040b1812d136e144c34187d310421ce4117864f163616fc20c8cb1104e51d4196883b01a23f5c628422f80021a0c1da80010d0619ec0b1812d0496094c15387170bfa03d4289822f284e08fa096c0010d06094c41385130fa632c40788523049604b41da87bd0fce1d14279835d0582151c2ad904284a7097c1d5825284bf094c0d782530fa632c407887e704be35641c1425f84a606cc3de865684a7304c13882528497092c0d9825f01261fdc41b425f84be00043f787f71259097e3f3824b80024ac434142498eda120c26d4241a696305a11dd1af007a1dac6be9188846b0da4316875707a61f9427d422f81e21c84a7e41eb8b8e343a0b8c47102e207ac54141a19e7e3d8425c8f5282cf422c0d08f9082cb01242134161809200f2081cecf1daa3b340b38ec4817b000405f8cad23ba0c840008049120a02f40ae8315020502f605e85c122f902f60238001004a0f9c05e8087072208a45318161195a4774ab483a1283e0ea4190934d01060124482830b02060cbc0eb928b02ca128c26f81dc8207069481c8f85205217840818c25065e2aaa116c03700863b9210dc6971f9d08566cd85b9005107fe191832509bd051e2e08146827707fc09d41cb903a072a108c2150c81083e2fb91e6841720742ea401f803a007a0f8c32d065e3e520f6c02501e227b20f3c24511f1) (ReplayFast.packedGroup 6 0x434211952301b208dc079808d0216034c068855100aa2c7c0c6933d084a272424484df0a86231c4d8418d810a064c225409b81a2026a0bac1e32071026e042810d01ea32b402a8193084a108c2658179046e06340ba81e30e0e08b404d41e39f7e0a24788409b87ea484c04d41759f9e0a24790409b8aa203c425987a90b661d246cf809b02e90636042810d195a015426585510c4a003470b9039208e4b1c7879049045a25dc25988e5079208544a786d90db61aec35a884f0b6505d648f800c82971ea42b440d78402035c3cf410d81a651d2042c3a7010902662fb863c810b02640c980f5016e02141d98035801a0004235951301e22f7c10f89a507a623544be8a69021a00bc28a8501006a0a9c31694b5289d04361f487b08133026407a40e1aa5a13dc0f182f905321cb411e40998766021404c8661032603c405a80e1082233d40b287ff0a02109402a8587029619a401740e1809203840b29475058e1f02070c3b3010a026400084230216498408640998a2a064c33081490b0e410a042c7c9010a063420a89fd03ee02640ba80e108b24b948a98d9d016a15ca0bac17525b6042a0c6c1930dca0032042c193001a03c4372808513fa07dc31c8633013203848ef818d131205d20fbc8dd297207dc8b3419381a6064a169c50f05a314140f4429d853a00ba0c9c9b104724bec8b392e5118e064a166c32503dd0b06044873a83cb0c941908059211a0c3481a8f1f1dc609fc0f241f9864a563a021c0430f5212cc0fc42b5824603fa044c00101110ac61b3921c82bf057ca9f424d803a123a125cf411ec605b476840d381ea034c167824b074645f407a85bf0bee2c84724824d05a90a6e09b883a8497034c07a94db076a011c1678321062a06cc88e834f195a499c4b6920702c9034e07a80d101a60c8414d832f059e0cb418a8cad05aa536c8d7824b05621c8c876842685630034078800110561f7435c86651f22422c82a8d9f23c90a6e1908271062a0344197832d1f0a411c555904920523c3c029903881a7034411b80d301e907e629983f8835b40d47a782bd202506ae198853083531094083414389864efa09cc4b900a50206040829a81bb0c5406e412f91ce0a92083c01d0d9d028e00e868280d30074368405d80562fc400ec12f001a00ac08380a300b2007428b814300d240ec000850f19ee1cd428083b50d621a14af3864f202a40f4223809100ba0ad4669412f80b218dc30d40a3822a01a40518637084d028e097802b003a0ed426b80590002218c45480a31296071ca9f814301223c3c82480731355028e08a80a2825f00ac00e83b509ae17e44318138803b045400e86c7014701a4213401d801a01a402c801d0352109a00ec02b025e4f9c26b800d020e22a40518001017e01642f886c9084a34d44a595e7138e1b2c13b823b003a145c2878091141601b41b689da803b007402a82b1005e07240d687fd0a3a3652097c82305fe1b4a051c001004a016410081f90146208c09786d30c62252c2e687c2825f01a43638115084d028e015806909ae028c363952910c5028e01593e709ae041c18381f90402000405f800d00d2009402c88a9014620bc1ed851d0a0a143c96a90ef022a04e4a02802f2046131c55540a383f2080400086b10356028c1718e0f0f1240ec80a903d237a0172083c0690d42370c08386d3104604ba134c13d1b4d01a6015800d00b209a49f382c1083e00f40348d7508460b3416885870752154426b89990d8a481c27c9505135e00041f98e9902ba0c9c5af82ec85a309a426b805905820b349f3841f007a01a44cc86c51aea26bc000800d035a0fca166c41f294600f2160c26900b2107c01e812f01c109a6000802500b219d44118671083e0b04350803d00d2316c13442c1883e016401e8671104619d4000802518b6481c1bc86a325c90ac63f784f3117906be0d782b104fe3c42158c1af04fe09849258c40835f06bc130918f1f9e06bc13084b922e106be0d78ee885534b949478164854f33e46748cfb103a5082152c03707ed0a760488123013d0a4e316878684db2cf460e424ba1123c7c1468fcd04960c8482342538a2a00ba125d089051e3c7a055c81d01563042124c3891251052e0a5952b185e148a119c74d0ea21d4c3dc419b827a066a0ccc19906a1089e02c8de6807f00fc12b421988460b0a077c47101dd07b6111822715d906c64b0838282d3565c7b8412b8446086457040f7a5da058a06ec9250c5d0156006876d00aa05a407b812b036207b43c480dd204507b61d58054836303c41d59022825701543b685f3025600040d8412b80aa0c94212876d004a1d0409581ed007a378418c892504d907b63b685f30363136ca6486150cc504ae1928f0f01ee05a4006876d0df218940d8812b01ba2e92095c4250c4a0bcc01e806d0e6a00b409595952a7e27cc58941b1812219f40398b172aa62c0a07bc16900aa0c943b686250a0a143c28e8cb126360ed407b802e82d31f4402a40f78122408c04f8f0f024601cc3734055864a10943b685f3036203dc267816900aa31e439282f3007a19bc09a81c72972331a0d8c4250eda17cc28782490e4a2c9441782fd0b2503de2f9876d0fe60c940068423084a07b435880010c620bcc01e89bd00da09840d880910a2e501c11980f6836317cc37c862506da)) (q (ReplayFast.packedGroup 6 0xd64130928f1e7a571c14882d91f760cdc44c8ea1119e22dc4598919113a25a4150829f1f864a5c03b8cc9090a14d47e3403f809200fa045c2d511220cdc19e80da807f065405f82b7059e0c8c192808b249a016428f833f18d60a340b3803f1116224c45888e701a204068b88fb309723102068c30d2b8e0cdc8d28f8720b24f2c750902a8117065405f82b700b231ac045827f007e222c45887bb25da2fac7c390591e7a571c4ff902a811702fc15b8eee80ff02fc16782b703460124186832506460e9c1d9805909960d6404f82112b1e0064135808b0132040431280d10f522a4c54b8cab010a47444ea87290e56112403f40d181a214ea080d58f005e040418d40018002091a0f6c00103d904ae000812a84bf000421840678002097a027c001009d002e0058066813b000404e40e78002039a087c001021d080e005820285c7000468f42db800215aa169c00107950b1e0008d62858700041e240df8002037a15dc0010f110ab60008a008553000438641c180020702153c00125050a6600082ec84fb00041f9419d80020672138c00b07e1098e005892e849f00042e840e58002039211ec001122908e600086e6846f00042d7422b8002098a10dc001187101b6000806c840f000431341ff80022e920fdc0010e6907de005844283cb002c54c41e380021a4a0efc001253d06ce00083ec83470004aed419580024f4a0c9c001233106360058a3e82f300045954165800230f20b1c001266902ee00080ba817f000405f415b80022b420acc00115d5052e0008ae4825b000457a411f80022c8a086c00115a9042e0008b3081f3000458540f780022be207ac001162503c60008b1681c3000458740d980022b8206bc00115bd03560008b3681a7000457e40c180022ce205bc001162902d600089d0816300044e640af80022c0204dc001160502160008b18806b000458840258a4a0c9401281d107620e84186931f197a143c0008321034a016425280e3001a174404588ed1af6086c0a582ca804b000419280bf059e07fc260848d061a0e9c28780e300020ecc15b8359094a003462a825f0f220064534851701321cb404886b91389002e0128001810a146c07a8001006a02141da800b00b203c405b81d727321fb4057809b049e0b4a057c159137a29ac5168a95032a077c52d4001810a124c0058035045601640bc80850a1e00bc28d8035263615bc1d6850501e202441da80011842305460f8c2318363064347880f0345026e01a8885015e056c005408581ea00d411580b70109026602c8fcd03ca415a03fd01f202601fc812408b9f023dc47c982bb18a901fe36f899b1d4100d600580f101360304192832306420e0c07a8099006a1e740d983b307464d4403f83450f7e022c0588b530ab612940248100816300043fa928f16423922045c035001603c404d80c103660e0c07a83210f3a0ecc03f83450f7e4bec9a883a3064a0c8c9328dc5238a3004724928f020101fe005832506460c3416a8c4105ee109436f8fb300fe2cba01ac0990116160c13880348117026c05883b9013200040608835001603c41c180f51b421e6404594db016a245cabb81fc816b030407a800b00021ffc4838d1b025a131201ac0f50162509c00580f101360304192832306420e0c04c83590002563c017810109be14f42118501006a128c1618da08163002c078809b01820c94191830d06420e0c04c8b4300b20d6400082b7016209c405a84a504d631540808a690846140401a8d4902161a24070908501a3414c0299030816b002c1918325016209c4ac780c10136026430840b181ea4bec05880b5001603c404d80c1061a0e0c04c858701a20b54024842709d6129a068c0c1001603c404d8325084a02642c185250b0e129415b8323061a0e0c19b832100b212ec6a480f71f9a3f3c7b88fbb00a6058a060c00b0eee002c07a837305aa43b40b2409b813208dc1d3808580160164042800c813302641d382390132002c07c805902f2124c192832301a603d4287851b0a0a45a4419800106de035c3b3809b284e047a04dd16901e2000460f870516f630b4a0d8f0917f1026611c899101f2002c02c8179232e124ca6d80f501e2146c1c1830d01a6000404c82a9084a1fd40fd9165145e0b24640409981ea059400580f10a360e0c18682390a0a03e410380d901aa481c0fd4085a9b64bec0bc86471415002e042810d055a0214086842301a2026c00582c3142602140868423001603d4a91808d02161fc435282c3013601540688425013223b48cf93c909121f2428a81c8801703d4060800a81e74fd47e1400b810a043402a80f50136034421284cb084600340009039208e3ef47879049142640ec11683f504fe168c46f8ff7116243fc04987f522ca2c8481e8385071a190c223848b2052002c6a640c1810a0434212809903260034078800117be1b9422b836d22d24d443d583ab145214542c3827c813703d404280f303260434211800d1416548c04d8055084a023406080450f5d03ce1158085032600349488a0a81370214086805501e2026c3ee8b490ec6145431c863329a6214422b808501e22ea43fe83ff29fe044204dc08501e256c468b4099813602140c9800d141602140868423084a03442a8805501e200040858613163e063428a809901e61f7450740f3810a) (q (ReplayFast.packedGroup 6 0x2561cc808481170d9c49940878bd2449429f913480ef145c017851d00c20c841bf851707620e84012817d0a1a01dc0e782d5004e438c7af809d001901de28e813d12e209a43ca84aa80c3148403b832100aa18941ac851d027a05ac28b842500c20614006800704f9018676e83b5004e06941d083b100c2259429886170972146203bc37106420ed402a83590a3a08a409e81a502d620d429e808b010e05f42868517084a108c6b98edd012a563c74c94c3030a3a141d881a1072601dc56d8a2e812b070c7d9408b86e2022a046c1ff0019022e28e800d177207fa043c371045204ec3cf822504021bba02fc1b300bd019e147810280bf27cc02f810e80bb027c61080a501e1009e01580a30f9e009c033851500b9019e015802700b2145404591af23ba35a428b8501062a0b5404384df0e6202540468066812b534400a80110bfa0074abc867f2ad64f0413b84a3260e17fa046c3ab0fba0ed41d58081014a081a045c05928e9009e01580270145019e02c8f511eba0a3c765402781160ed401580bf0fa6009c07f802f0ac248047ad80a50756026a013c7d3076a00ac05f801d0a26022c02c82371eb6156c3c680270a421434a2586f122aa045c0334027876a00ac05f808b046e01647a883ab06aa016446082ff004d022e015801d049e00ac60e802f00560ed45d5856100560eac1364087803a051a03fc7770ede1f32032c0550669014600e844c808b041c00fc425003e0112027c425008b14142808055003a005c003800d155609f200fc425007a1414211801d0a1a18dc318850b000e003400f911d26c652ec34e86d110620aea00fc00d003a09d46f0804e800f093408382f300aa007c1908065116a14740b58045003a145c21284230432060c8ca8dc3267a0804ab18a9f034a0d64222830d16ee0094006801d0d6207645678551000e06842cc401f83520b7c028803d06b2041c0d48051007a007c02a80e280a3041c2118208803f06a401e8321020e06a401e806503060154075801d0a3a011444786a1003e0094028807f03ca00bc0a48077035e404203fc3b10b0d01de31a84c919f61c0467e4065803a0254083400781d2001c4888476808b007400b86ce807f0194190804500aa10940718777002e20bc282803f07062494ab1913d005e0d5c0fc81af0a7216a446481011de90196012803f061a015421280e308461ddc1ac80170c4a0034461867d04c208240fd827d00da20640fd88ad0342530c074829880c3308c60b8c0518421c04aca819c807f0c844188de1072e0e9c09494f3007e06da022c63700aa0114186818c808b1ddc0d8842500aa038c211848708a5005e1918425007a011400b89250119005e212803d04c20bcc03f863b00ee189400680170a1e19f40324017884a01dc022818f05e600f403f86370c6218ec02a800d01a2141404580d70fde208c00b91bd00c2021c963808481af01dc3188637084a00f4045807f008a034421180db01ad022e045886281b7044c2a7820281af071c45240d1831e18ec212811d00aa1894291882f1c0a02440179447047201cc41f4045884a00f43188077008a143c41780d0808b01fc03b80df084a00f413082f30c6218ec312800d008a0194068c7fd227a09da032c11d0a0202440fd806d000208e440c8073115901162128077008a0bcc01e807f084618c431d811d0c4a003440587ef0fe2005c00880651dbe13f404881fb000224cc11c401784ee09e400b84ff00020ae200bc0171476008c0884045884a00f4318804501a21fbc3f8819504ee09e46ce811081a3109401e913d01730654947407f8646109401e80770c760f6c03f850105e60474006809100da0db478782e300e64e44070407f80fe148a046c0450c3207140dc81c708ba165c38e811081170f1c12e83492971021e0e381bc80ff186418b911d2b8e4dac56081bb0ff901de28b818105e618dc286851d0a42109401e861902fe04f402a800d026604fc50e87a5030e0cb40178077049208bc2da83b70a8a0974a5b91370172318c0a4904280ef04f404f806d023a15440a083ab057607ec14c8819117d019e8f18d2080bf088c06b4053876a02fa01fc3a9007d0096012804900a60c940714053809200fc0eb81d100bd0096024803f03ae074401285150ede014a012c049007e075c0e8802500bf0c94029d58f005d009628b85010a1e014c024803f076a075c0e881a500b2003416981630122009419280670e5a01641ac84df08f651149bf82cb093224748dc89790d72326a029c049007e0ed40eb81d106b2189402a958f00a61ddc006802f0a1e140428b84df02c6019c048847b136a1f62029c03f03a201240eb80552b1e038c017403f817e0b3c01f8053064a3f3a029c323017e0b3c01f8f711dca01647e682b70346065402f807704be3efc25c8053061a3eea03bcfcb00b23f34043808d01163f0c45989591ca2003202fc0bf059e016401f8fcd0bca1be477283231ee200cc0d18fb90c8a01fc15b819501a23ec41228077025e3f1c06d81050dba108402f8fc0825f3b940a18101025d091605f82cf007e3b940ca82b700fe068c7dc83231ee2034437c825f0202036c097c4bb005d036e7df83df0df23b940808fb100b23f342f28645048a3f1c36e80db10f2183c1ce40db9f7e04bc77240d18c4a01647e686450aa2) (ReplayFast.packedGroup 6 0xadc164802d1dca3f3c7df8fc11f7200dc8d2864511be10b447587a91f92078c0794005808a005c0068423084a015401e814d1dca3f3c7df8f431f8203a48d2805713f2237c47488b110aa259c7dc8047056e001418b8fbb06463ef41b0889a808f00347a18fbf002e3f044f48b4d1f85011601582ff014500fe02a9474807b00b4212832303c100b600e8251064605d200ec01d054e0adc9e6401d802e007415f93cc803b094400b8ecb279a0a241919366802f3c7c00b8015865a005200bc0151f9a0a241919046802b005c00a8f930642026200bc01506421094904401580023c7c8238015051e0a0c844900500aa083c28a84250a3e00ba00ac707208d00460d280be800306a400040078f52265a000c011002a041c02a8321001a005c00e80070001007600a801d0a3a00fa000c01d0002005450589650c2e14c4071801b897200ba008c01106420052008c011074e000400e82d7052e036c00a835907620ecc1cf809f04220f3c46888c5005a006c003851d19b233f42369284803700541ac92d7000e14746458699192500461d380db056e00541ac80110002024410f832102f60ec41d9801b052e027c1cf83cf11a22314039802d810a008e96b80ae8037000400e86b11e3e3c547728643007631b200ac007001a006c1ed801500a203f4036401583de006c07580150c761daa00ac04503de003400d83db000e03ac10d806d0ed604bc787862504c2005404882e300e6205c07c80e10dc222bca5a401b83de006c011810700aa005c016850f155600ba016c1ef025e006c01181070c4a00b4787809101b6001c00682e300da01cc91d881f11aa25f402794b501c100b6003863b2881008e0a290228037001c006851d0a420aec00ac51d025e07bc003800d0a1a145c903827d084e015400b8aaa8023001c000801d0cde004416b801b001a282c00a801d0a3a05ba00ac1071296186409a80110cde006c00686370c7624d400b8055066a0054505882f0a0a07f41f1834b0e8d005600e800105ad004619081a9007a04d4008882f00d100460d4803d026a040c33780110352005401e8135004618ec15d800c8047040441482131a8e56dc28b83b10002007435881490b0e081200ac107035219bc00d8055000228d2008c66f003600748d7843d002a46242fb8055007a004400991fd0c324a3c0fb80eb001a282c6d285570f4d00568d7803d002a528c2134015a35e00f409a843d002a008c080866f00361fb44148831104620bc0168551015100b6000801d0d6235ac07a40238cde006c000801d0d6214d43b98823105e112c1024015802a008c5fa80c280370adc0238007005a004c00d918906420adc8d7806a805b011c15b8007064200b48d7950f087e171c01e80830642007406e4083856e16fc0618011235e0c84035c03d084e0c540784047800200740038bc6805b001c3374001804a020c05c85170172012401e80bb005a057402380070a1e00341d38000808f186404480bd054e4d4402a928f04f203ac5d4402d803a411c02490390bce3c3c05d80b9094a1ac431b82a511c6256401680bd22fe0adc36a402d809200f405d861920723c3c05c84a5003a411c2f382a511d22254035802d04ee004401b80551f7a007482386b120920854a0c90431396284a016c007005a022400e86a31b3a09bc07f80eb0332011c50782b7142603941c6873a80d7007482390391e1e00dc01e86190d6243d4ae3806b0022015482482151396410a023c047113d02ee08c94748173012401e80b901ae03fc099882f0e7a0a8c008801b0176070498140b98276066c8ed813f009200f405c813b0336012401e91db027e02240ca827303b6161c0a48157166a410a09fc15f04521e7c0b0413b8d46367445a808905e20834929817702760b2405e81b5058207ac159413b8d46367409e81de826701142914119859e02f207ac149040903c60cf90ec810f0adc051405d8f5212dc043401f86de01741d383ab01d60ea400f8501047603d202ec0f10a0229bc28587370c32330c1b7911d062e0eac1d383a90292161c05f8091005e092c334836d00b903d60a48587051503c61cb81190a1a0244078800d0a1614040b1802f0c5a1c0467c8e57192903c6078850d012201cc78e40f182320dbc88e82f5072e03d405780f10a1a0242078c22101e2140c1d4802f107a027a078c22101e20ab41b686770a0200ba08cc1190756021208cc3ab19fa3404285850d1a061c9c04840db823209ec031c133076a027c09d80db00c504ee09983b5013e026c09d8ca11952263c653801d00c504ce0a1813b1942055404d8073043a0464655813f19521cb4406814127dd018e04d8133193a032409d8ca102aa01cc6a881431e1e018c0a380251d95018e04d807302d6050c7878133193a08740318ca702df00fc0834147843a216c42b88730e7e069c0b7414382d6074c08c4133813604ec6508119000e329c4c781328283143c31a413f8a36046209dc505023104ce28d8ca8825f07bc01e41198136329408c800c8253145c01741199512001c11e4117948251243f2855c8227093c0038a0a8223357c15784b919d902ae35880aa802f007400b410f803a44ea081c01d12c1040600e86cc81ff007449240eb803a378206dc51b004d035e00e956281a3141401340798bca01e204ec4a50231)))) (q (q (ReplayFast.packedGroup 6 0x86004816880230adc1538029000a00240c08d4111710026196832f0042002415b83211f0a412481c8031062a40a4008880880630024010832120723d441978009064241247c2911b11be22c470b8031006a0adc18a902910123ae40d2838507720f6c0138017057a01e2018c32f00420c84014801702d600247c29049207217943889029045e054a014c51d004d002600480270a3a021a004c009009200a4121802900120cbc18a801701da0aa40b680371f2a3e0c1c38f8e8053002418a832f009200a400b803120b240ac78885e5006600e4ac790530f52200a01cc009056e064a018c009062a0cbc024802900623344147809280630adc6564029865e005c15b8ed91f0e3e547c180370dbe00a40c98f8e801300242128013001203c402a803100720a0c18a8bae80730c5401c400980620d6419781e10012059c18a828f0073024c7884031802600c4078832d019900c61968f91051e3b62004c03100120c540494009807200c400b835903c2047418a800900ce3d72004cdfd11d20104052800881273c343bd8f208063005c098835903c2185c78890551ea6416401883150ea640ac9108973065a21ac7c3816d0b1100e60b680531e220c54786877b065e3c82009c0d50026148401a401381c60c5429080e306420084009904903e202bc7904021856e46ba009c0e3002e004c1968f87064240e4788816d0186064400640138e92005c01c80e70966034425282b70a36142c0029189013a026c00980930042161a068c0d12b1d039e2f280e712e6239c6fe83f7006e3b2a073c5e501cd00e62f2874900723514472894f01cf48842d987090f5200bc25d903081c71d2400b896501c60c8c18680530a6202c4782861681c72594071831700a601f412940e392ca005c05883350dbe1484029861710fa00a442584d1000a00e401740d5865e025e02a832528e9007632f80531ea60cb400e8f4280b3197c01a82b701220354196833100b2212c04b834701c6130408540e3865a185c259896481ab197c196833112ca185c43e884b0052035436b845081ab0cb418b887d137e00a2068c65f065a212a01cc0d10072029c76c84b91e21029e05380d08073034401c80a7806a0cb432f8617007a12cc7a1884b01ce075404f403981a204c432f80352b1e3a6408881a10fd2024401c807d8a6212e430b403981ce00e406a8f871f1225dc03e88e910aa073405340d5897205b4190903881a33d8432f896520b200d415b80e70122027c1909049065a0ea408d80e523c20dac06a851b019d021e01a80868187043433280c281633eec15f8f4e80a707bc026c321084a015a023c1731ead00d6023803510760ed415b80bf074601340238045056e3d7c298800d0f6a03d415a802e809b00d4023804d064617d40f04035808e00d402280530162212c30b802f096612d40d5896481630cb401a8047005e0cbcac7409b86420cbc18a809a815f05b4048409b855e06b46af8d5d0ef633b2023c50f008a0e8c1da82b7017e024402c87b5008d01661138f5f065a3574157816d226100d601a800d008a0ed415b80bf01c6024402c8f5f07461ed202cc3b5056e02fc04f800d01c6005c19083ab01b61f441d1832d062a1ed40d68d5d055e33b409082b509b100d62bb856d01a200bc04883b5013e048c02c82b7017e01143e8832d0222068414b80a507560e8c058809b015e0e3c01a40d18aee01141da82b7017e00bc048809f024614c419188b907b60d9c06d4059876a0adc05f8045107614c419193d103c10116022805880a70adc029405980b251d42fe811505aa00ac21380d1021e262205dc139062a40a2056c1e100ff0c8402bc0ad0176003402c801700ae3efc7728fcb0d720a1c7d88623045a4694470890911be22c461d918325ca0cdc29786e31f8e13c44d7877f13124614222865b055611cc074859b1e864f247e482151f9e01fc25f83d90306148a05dc0ad00ae016400b8323067e02ec09591a511be0b541468c3b1162460c76c8f0d066e3a841928f208257016402b8323067e02ec09580250c2d04ae02c80171ace095c44988e7234a2f9205dc057015a3c7482a83231f22016400b82d5230640cc09c8325211502b62138057859a015a034c3b50175015e0068137083e016400b804900ae3c747658ee519963c4c790802f007a1d3c0958ed91e2a12c42508f1880af01640068137083e0c8c02485dd001a03a402b8fcb00d202c202bc00d01d20dd400b82bf051a41848458f9100ae2504446889310a602b4091802e82573b6478d8ee500ba3b2a08cc11300190006000812a8217000412040cf8002033a083c001183d012e000804a81cf000407341038002072a080c001046103fe000837a812b000404a40fd8002330a07dc00109dd03e600082da81eb000416340f380020b0a078c001041d03ae000880481cb000466040e3800207fa06ec0010a79036600087f481af00040b240d5800203ea069c00102c5030e000815a818300045cf40bd8002042a05dc00101b102e600080d4816f000406940b580020302058c001016d02a60008d308133000469c408d80023212044c0010169020e00080b080db0004625406b80023402034c11500a31ae400b404f80020adc0298230808f0004046402d800220aa002c32d000a0a9c0028045002e0034211842500aa) (ReplayFast.packedGroup 6 0x444988d111ce23140078423001a0044009809f0322008c020400f801e09443e6852f0bba194403c8bea804f0944212833f00aa00240078013001a40ac7c390591d420cdc03a80331415007e0078251007e0192007c00f084a0c340f0401d86ce0da40234019800a0372009d1a5002d003e186800f00124f32007c25102e900061e792c90001000e04880070026036c00183590b36009c00b8009001e0984132826705aa02cc21280550dfe0c84a608fb3045a0fd446f8839081a4f341ce400f803e036c00e801300060d648a188d5112e166c01380510522094440d88ad002e001c34888d122ea0b7432282e101961b84004807f084a01540079007231e122c9e5807b00863ff47bc8f4903c64002007c00300fe0154212835901b60024007859b21ea00fc3bb833d0992035c1d983b11462006200fcbe901b5000e06d8013001e001c2cd8027003e02441b3820b11a245d4014803505c23fdc37080c5023e2fa40048a7d0006109407880fd007e1eba01ac029001e001c00980db0122082c46b895306ce3c3c40d859b050e034c8ad40298026024400e80db0416236449f83670b36009ca24800514f9007e00380130d22007423880c7003e016c8a18f0f050e2344010d17505c1007e06384710d220084141828501dd004e00780130052036c00f803501220d9c15884c9007a094a01ac0b90562030200fc81f003a0d6403f87770172030401a80a88027142c01b801f0026003c003801d0172065c343893d01fe4b441d780da806f003c2cd850b01a5007e007850b0181003e0488037003a012440b85a5127a1a1c49b9175127625f4490800706da065c0448083003e02f4396815122223afca42847f272a041436e85df00e201bc5c486290dc210341f088f50d2a4e94007401f8092288c01b8007003a205c2d2893d0d0e065c05b887b01b6166c00f4049812201240278625084e4b94059404f8092013c14d862528e9013e024862500fd01260248037005101261b6803700260adc40b80070b36009c00e80db2b4a554c264801711aa236446885e5112e25f442f91750b621d744ad872b0e52243c02480730116049402e82948093022423b81e725c500de00e80070d2218b4024847101220db402780db01421324aa9906d0f52014c02b83b5076600da02bc59b0129013e1d5804908e202441b68057000e1a4431683c3009e021440b872d1866213c3d1948880af02443a4859b00ae007c2914057800e24ac23880f680a711c4027c50101c1012600e8293000d00a61d38012803b08840484007800e00245f74007803a3124036812d005202443938c4d00e6012404f8007075e313c2b181710a2a3112014c00715ba04b4024809f003a3124626806d0c5a28f451c8471042e002428b8117148256ac622868d0e061c04014401d8a36313413d806d0c5a0074627880f025a44342828c468093001c00483ad17dd001e036800701b604b4111851d01220d9c105807311aa21cc282928d188d001e0368027002e036c0968223103a012462484712be2027c0278c4d0072001c11a404f989210241b385210121012602480db025a025462e804f18be014c1b3852116b1014e2048c5c809f036c09682230c5a0da408b404981b604b411183b51892027c2388049189a18b41b4887b290a02442868c46809314546a58c44800b013c0028048809f001402780090a360462027c32f074e036c29084250122145401783671555012621280550a16145412a81c8808f2dd45a28ba30d4e2daa020c0eb010900f62b0855f007900fe002832d2a8500f603480b4806b01cc5084033807a146c28e850f074e00740198034807b002428d85050a3a143c0f483db011e01fa01ad023005e024406d8103053a24cc01a40338762002401980f90066143c00482d0806700e40d2816b0a3a04f41148027002e00cc030888301ba10947c2903923b6179c0938517037e4102019c0390012041c05580db0a3a07b41e98027006629f44fd828080670024083851d004e005c1da80330a3a009c00b813d02d606940048f9100ee0c4c1949033079a3f2a01cc00900720ec43ee40398012053c1d88d5a806f00240ac814b07d22eaa01ac063013e538c04240338c5a033a018cba3003a2e72014c5610dfa1d4c35f94510d1644a2010c81d0d220fac4c3828f114d0076287851d0012146c28283b3075607a2009c009020d00461cf81f280130adc00880350146004c02482b70026064c009800900220adc2528c7d0062563a004c013056e064c0048013003a0adc05f802f0752004401a801701ca004c15b85150a1e013c07d8095258e0dac048401d804a004a004c013004a007402a800926e5007602a80091a81004e0048013003a259419280090026007401f8964803b00240088053002e1be4053807c802700240108531007a0c8c45c801309a200ba009c0090022014c30b8017003a37f446f88eb1b9600d4009833112ca212c02c87a9008e062c03580850a9a0404347846f0a5a08ca010c0091996005c010816d26ce0c340048017016200840b6936700a6185c192813912c9008604880118a2e00840088009005e00a4018896500fa109402b81e08063002404b4021825200840248011056e129405f8193076a05dcac74021856e00a400480491af6004400b80210a2e064c01784b511d9)) (q (ReplayFast.packedGroup 4 0x2b400183b3000e0ec4007851500360b3c12c832f058a0c5406d851b005e3a64ac794c3155630dc1319364803751d4007c0ad00060c9428a801a800f1484001c03b000e003c16a826101b600e40408003005a081c1b3836900621a4406389011c05003e003803b01b600e41b482d504c2147402f83b301a6003a005c0db06d20d6c2eb822b2012023442e81dc800f00ec1ac800705aa00aca3a8359059e2614016825b04b200d41cf83b10052036c040820701be0ecc18a836706d21814479881d250e062488e800b17461a3c06488d1173210a41df4007807600e428b851d06b2001c06d83b328ea0d6c1b4825b058a349c01b91e1296e320a00dc3210046000400d8010807701fc01f802b00263c3c00b8f85065e004c82481e1017640e2007c2d9001d000e16c8002800f0834003403783ea001a01ac109000d00a69288006804f26ec003400180023efa012c0011fa5008e0008f70804300047dd401f80023b92009c0011f7900460008fce801f001c025928511a205e4010809880030114000801f04a251d4000c001002e17a40048251004a0c8c192803b04ae222c44988b111ce0134007802700263eca007c00904a21f3432893cb17d5000601f80170bd200241ac8251004a0ecc192839f07620e9c01d82d7009a036c12b8297077a) (q (ReplayFast.packedGroup 2 0x2c4c28f0f1f0a40a481c81392091002e00284250a2e14740058a34800f036c1d9839f0762000c0008005066a0bd4003801d0025001e06d80030002001421285170a3a1434272800701e60da40094007804a4a1411f4001807e0c840018055084a00ac18680170002004401180210272007a001c3a7007e) (ReplayFast.packedGroup 1 0x330012003408983a7007e000c02a80030002001406c80190762109401582b7000e0b3c12d801501e20b1418a8271004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33503 : (runProg 6 (evenMask 217) (s33503,get4 s33503 0) p33503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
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
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h68 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33503 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3258 127),(R (R Z7316 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4144,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u102 102),Z5356,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2576 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3458,(R (R Z7556 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R u20 Z974 20),(R (R Z4600 u38 38) u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2096,Z5643,Z2096,Z2096⟩,⟨(R Z2802 u102 102),Z6579,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3680,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1264 90),(R (R Z4840 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z5815 u38 38) u102 102),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z2977,(R Z6776 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u108 Z607 108),Z3863,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1439,(R (R Z5025 u38 38) u102 102),Z1439,Z1439⟩,⟨Z2397,(R (R Z6048 u24 24) u88 88),Z2397,Z2397⟩,⟨(R u63 Z3127 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3291 127),(R (R Z7408 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4262,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1847 100),(R (R Z5388 u38 38) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2635 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z255,Z3528,Z7740,Z255⟩,⟨Z1046,Z4634,Z1046,Z1046⟩,⟨Z2134,(R (R Z5719 u38 38) u102 102),Z2134,Z2134⟩,⟨(R u127 Z2840 127),Z6628,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z470,Z3719,Z470,Z470⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4879,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5848,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u90 Z3010 90),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z660 79),Z3903,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5055,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R Z2477 u44 44),(R (R Z6116 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3183,Z7133,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3324,(R (R Z7506 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4354,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1922 u102 102),Z5460,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2701 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3578,Z7793,(R Z298 u102 102)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4720,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u108 Z2166 108),Z5743,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2883 u24 24),Z6703,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u90 Z501 90),Z3763,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1371,(R (R Z4912 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2338,Z5882,Z2338,Z2338⟩,⟨(R u127 Z3061 127),Z6897,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z706,(R (R Z4016 u38 38) u102 102),Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5129 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6159,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,(R (R Z7206 u24 24) u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R (R Z7536 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z917,Z4490,Z917,Z917⟩,⟨(R Z2024 u104 104),(R (R Z5589 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2757,Z6535,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z344 79),Z3633,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1154 u24 24),Z4765,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R (R Z5799 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u49 Z2929 49),(R Z6748 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3823,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u20 Z1402 20),Z4987,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2361,(R Z5995 u68 68),Z2361,Z2361⟩,⟨(R u108 Z3100 108),(R (R Z6958 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4086 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5175,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6203,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3238 63),Z7255,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3263 127),Z7340,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R (R Z4155 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z5366,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),Z6312,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3467,(R (R Z7564 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R u20 Z984 20),(R (R Z4608 u38 38) u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2108,Z5661,Z2108,Z2108⟩,⟨Z2806,Z6588,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3690,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,Z4857,Z1280,Z1280⟩,⟨(R u108 Z2275 108),Z5820,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z2989 u26 26),(R Z6790 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),Z3873,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1470 u30 30),Z5030,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z6071,Z2401,Z2401⟩,⟨(R u127 Z3151 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3295 127),(R (R Z7489 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4270,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1871,Z5394,Z1871,Z1871⟩,⟨(R u20 Z2656 20),(R (R Z6372 u24 24) u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R Z270 u38 38),Z3538,(R Z7753 u104 104),(R Z270 u38 38)⟩,⟨Z1063,Z4658,Z1063,Z1063⟩,⟨Z2142,(R (R Z5723 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u127 Z2849 127),(R Z6649 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3735,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1329 90),Z4885,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2301,Z5853,Z2301,Z2301⟩,⟨(R u63 Z3019 63),(R Z6826 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z682,(R (R Z3938 u38 38) u102 102),Z682,Z682⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5077,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u108 Z2493 108),Z6124,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3194,(R Z7152 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R (R Z7511 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4434 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1980,(R (R Z5477 u38 38) u102 102),Z1980,Z1980⟩,⟨(R u49 Z2719 49),Z6411,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3593,Z7814,(R u15 Z309 15)⟩,⟨(R u94 Z1110 94),(R (R Z4742 u38 38) u102 102),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2171,Z5750,Z2171,Z2171⟩,⟨Z2896,(R Z6716 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R u90 Z505 90),Z3771,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1381,Z4939,Z1381,Z1381⟩,⟨Z2343,(R Z5960 u68 68),Z2343,Z2343⟩,⟨Z3071,(R (R Z6918 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z710,Z4032,Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5146,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6176,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u94 Z3218 94),(R (R Z7211 u24 24) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R (R Z7540 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u20 Z925 20),Z4512,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2029,Z5604,Z2029,Z2029⟩,⟨(R Z2776 u38 38),Z6540,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z366,Z3641,Z366,Z366⟩,⟨Z1174,Z4791,Z1174,Z1174⟩,⟨(R Z2210 u44 44),(R (R Z5803 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2946 113),(R Z6754 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z562,Z3830,Z562,Z562⟩,⟨(R u20 Z1412 20),(R (R Z4993 u38 38) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2373 u38 38),(R Z6008 u68 68),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3108,(R Z7021 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z734 15),Z4106,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5188,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),Z6212,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3244 63),Z7287,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3267 63),Z7394,(R u65 Z19 65)⟩,⟨(R u79 Z757 79),Z4168,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),Z5371,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2619,Z6339,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z233 65),Z3493,Z7648,(R u65 Z233 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4616 u38 38) u102 102),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2116,(R (R Z5675 u38 38) u102 102),Z2116,Z2116⟩,⟨(R u63 Z2815 63),Z6600,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3696,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1317 90),(R (R Z4871 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2280 108),Z5827,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u90 Z2995 90),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z645 79),Z3879,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1481 94),Z5038,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6091,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3299 127),(R (R Z7497 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),Z4290,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1893 u38 38),Z5404,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2679 100),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z276,Z3553,Z7763,Z276⟩,⟨Z1072,Z4684,Z1072,Z1072⟩,⟨Z2146,Z5730,Z2146,Z2146⟩,⟨Z2859,Z6663,Z2859,Z2859⟩⟩,⟨⟨Z486,Z3745,Z486,Z486⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4891,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2319,Z5860,Z2319,Z2319⟩,⟨(R u63 Z3030 63),(R Z6847 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z694 u30 30),Z3976,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5084,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2510 49),Z6136,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3201 u30 30),(R (R Z7174 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3375,(R (R Z7525 u24 24) u88 88),(R Z87 u68 68)⟩,⟨Z864,Z4450,Z864,Z864⟩,⟨Z1990,Z5489,Z1990,Z1990⟩,⟨(R u113 Z2733 113),Z6444,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3614,Z7841,(R u15 Z320 15)⟩,⟨(R u94 Z1120 94),Z4748,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u108 Z2175 108),(R (R Z5791 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6727 u68 68),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z517 15),Z3791,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1389,Z4945,Z1389,Z1389⟩,⟨Z2348,(R (R (R Z5973 u24 24) u68 68) u88 88),Z2348,Z2348⟩,⟨Z3084,(R (R Z6947 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u94 Z714 94),Z4039,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5159 u38 38) u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2535 113),(R (R Z6180 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u94 Z3222 94),Z7228,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3433,(R (R Z7545 u24 24) u88 88),(R u20 Z155 20)⟩,⟨Z961,Z4532,Z961,Z961⟩,⟨Z2050,(R (R Z5619 u38 38) u102 102),Z2050,Z2050⟩,⟨Z2781,Z6555,Z2781,Z2781⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3647,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1180 u88 88),Z4797,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2217 108),(R (R Z5807 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2955 113),(R Z6762 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z587 u44 44),Z3847,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1423 90),Z5008,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2380,(R Z6023 u68 68),Z2380,Z2380⟩,⟨(R u108 Z3114 108),(R (R Z7039 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z739 15),Z4118,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5320,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2568 113),Z6228,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),Z7292,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3271 63),(R (R Z7402 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z4180,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),(R (R Z5384 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2624 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z244,Z3514,Z7677,Z244⟩,⟨Z1025,(R (R Z4620 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2125,(R (R Z5679 u38 38) u102 102),Z2125,Z2125⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3704,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z4875 u38 38) u102 102),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u108 Z2284 108),Z5838,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u90 Z3004 90),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z656 79),Z3883,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1528 94),Z5045,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6104,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3166 127),Z7112,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,(R (R Z7502 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R (R Z4333 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1912,Z5413,Z1912,Z1912⟩,⟨(R u100 Z2687 100),(R (R Z6388 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z294,Z3561,Z7768,Z294⟩,⟨Z1082,Z4704,Z1082,Z1082⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨Z2871,Z6672,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z495 90),Z3759,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1363,Z4902,Z1363,Z1363⟩,⟨Z2328,Z5869,Z2328,Z2328⟩,⟨(R u127 Z3050 127),(R Z6878 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z702,Z4000,Z702,Z702⟩,⟨(R u94 Z1550 94),Z5116,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2518 49),Z6147,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3210 94),(R (R Z7188 u24 24) u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3393,(R (R Z7530 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R u90 Z907 90),Z4470,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2015,Z5499,Z2015,Z2015⟩,⟨(R u113 Z2744 113),(R Z6467 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3618,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1129,(R (R Z4759 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2180,(R (R Z5795 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u49 Z2914 49),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3813,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,Z4965,Z1394,Z1394⟩,⟨Z2354,(R Z5982 u68 68),Z2354,Z2354⟩,⟨(R Z3094 u44 44),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z719,Z4064,Z719,Z719⟩,⟨(R u94 Z1645 94),(R (R Z5163 u38 38) u102 102),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2540 113),Z6195,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3233 63),Z7236,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3449,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z195 1)⟩,⟨(R Z967 u84 84),(R (R Z4593 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5630,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2794,Z6568,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3663,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1257 u26 26),(R (R Z4829 u38 38) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2224 108),(R (R Z5811 u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2965,(R Z6769 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z591 u44 44),Z3858,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1430,(R (R Z5021 u38 38) u102 102),Z1430,Z1430⟩,⟨Z2390,Z6035,Z2390,Z2390⟩,⟨Z3119,(R (R Z7054 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z744 79),Z4132,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1737 u38 38),Z5345,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2572 113),Z6264,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3254 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3259 127),(R (R Z7317 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4146,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,Z5359,Z1765,Z1765⟩,⟨(R u113 Z2577 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3460,(R (R Z7561 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R u20 Z978 20),(R (R Z4602 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2099,Z5648,Z2099,Z2099⟩,⟨(R Z2803 u102 102),Z6580,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3686,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),(R (R Z4850 u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2271 108),(R (R Z5816 u38 38) u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2979,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u108 Z610 108),Z3864,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1445 u84 84),(R (R Z5026 u38 38) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2398 u102 102),Z6052,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3128 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3292 127),(R (R Z7409 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4264,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5389 u38 38) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2636 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z258,Z3530,Z7744,Z258⟩,⟨Z1048,Z4636,Z1048,Z1048⟩,⟨Z2135,(R (R Z5720 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u127 Z2841 127),(R Z6630 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z472,Z3722,Z472,Z472⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4881,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2291 108),Z5850,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u90 Z3011 90),(R Z6819 u68 68),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z669,Z3911,Z669,Z669⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5056,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2478,Z6119,Z2478,Z2478⟩,⟨Z3185,Z7136,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R (R Z7508 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4422,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R (R Z5473 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3579,(R Z7802 u104 104),(R Z299 u102 102)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4733,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2167,Z5747,Z2167,Z2167⟩,⟨(R Z2884 u24 24),Z6712,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u90 Z502 90),Z3764,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1375,Z4917,Z1375,Z1375⟩,⟨Z2339,Z5922,Z2339,Z2339⟩,⟨(R u127 Z3062 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4018,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5139 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6163,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3215,(R (R Z7207 u24 24) u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3405,(R (R Z7537 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u20 Z922 20),Z4496,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2025 u104 104),(R (R Z5599 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2762,Z6536,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z346 79),Z3635,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1167,Z4787,Z1167,Z1167⟩,⟨Z2203,(R (R Z5800 u38 38) u102 102),Z2203,Z2203⟩,⟨(R u49 Z2932 49),(R Z6749 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3826,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1403 20),Z4989,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2364,(R Z5999 u68 68),Z2364,Z2364⟩,⟨(R u108 Z3105 108),Z6978,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4088 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5178,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),Z6204,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3239 63),Z7256,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3264,Z7356,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R (R Z4156 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5367,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),Z6319,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3488,(R (R Z7565 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R u20 Z985 20),(R (R Z4610 u38 38) u102 102),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2109,(R (R Z5672 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u63 Z2808 63),Z6591,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z429,Z3691,Z429,Z429⟩,⟨Z1287,(R (R Z4868 u38 38) u102 102),Z1287,Z1287⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5821,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z2990 u26 26),(R Z6791 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z3874,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1471 u30 30),Z5032,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6079,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3152 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3296 127),(R (R Z7491 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4271,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,Z5399,Z1885,Z1885⟩,⟨(R u20 Z2662 20),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R Z272 u38 38),Z3540,Z7755,(R Z272 u38 38)⟩,⟨Z1064,Z4660,Z1064,Z1064⟩,⟨Z2143,(R (R Z5724 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u127 Z2850 127),(R Z6652 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3737,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1330 90),Z4886,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2302,Z5854,Z2302,Z2302⟩,⟨(R u63 Z3023 63),(R Z6828 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z684,Z3955,Z684,Z684⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5079 u38 38) u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u108 Z2499 108),Z6131,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3198,Z7159,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R (R Z7522 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4436 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1983,(R (R Z5478 u38 38) u102 102),Z1983,Z1983⟩,⟨(R u113 Z2727 113),Z6412,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3594,(R Z7822 u104 104),(R u15 Z314 15)⟩,⟨(R u94 Z1111 94),Z4743,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2172,Z5752,Z2172,Z2172⟩,⟨(R Z2906 u104 104),(R (R (R Z6717 u24 24) u68 68) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z507,Z3773,Z507,Z507⟩,⟨Z1382,Z4940,Z1382,Z1382⟩,⟨Z2344,(R Z5962 u68 68),Z2344,Z2344⟩,⟨Z3073,(R (R Z6932 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u94 Z711 94),Z4034,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5147,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),(R (R Z6177 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u94 Z3219 94),(R (R Z7212 u24 24) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3418,(R (R Z7542 u24 24) u88 88),(R Z139 u68 68)⟩,⟨Z935,(R (R Z4518 u38 38) u102 102),Z935,Z935⟩,⟨Z2038,Z5606,Z2038,Z2038⟩,⟨(R Z2777 u38 38),(R Z6544 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z374 u24 24),Z3642,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1176 u88 88),Z4792,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2211 u44 44),(R (R Z5804 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2947 113),(R (R Z6757 u68 68) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z565,Z3831,Z565,Z565⟩,⟨Z1413,Z5000,Z1413,Z1413⟩,⟨Z2375,(R Z6013 u68 68),Z2375,Z2375⟩,⟨(R u108 Z3109 108),Z7023,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4108,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5192,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6219,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3247 63),Z7289,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3268 63),(R (R Z7398 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z758,Z4172,Z758,Z758⟩,⟨(R u100 Z1797 100),Z5372,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2621 113),Z6344,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3495,Z7650,(R u65 Z237 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4617 u38 38) u102 102),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2119,(R (R Z5676 u38 38) u102 102),Z2119,Z2119⟩,⟨(R u63 Z2820 63),(R Z6604 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3697,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1318 90),(R (R Z4872 u38 38) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2281 108),Z5828,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u90 Z2998 90),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z646 79),Z3880,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1482 94),Z5040,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6095,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3163 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3300 127),(R (R Z7498 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z790 79),Z4294,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1894 u38 38),Z5406,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u100 Z2681 100),(R (R Z6379 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z284,Z3557,Z7765,Z284⟩,⟨Z1074,Z4694,Z1074,Z1074⟩,⟨Z2153,Z5733,Z2153,Z2153⟩,⟨Z2860,Z6667,Z2860,Z2860⟩⟩,⟨⟨(R u90 Z488 90),Z3746,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1334 90),Z4894,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2321,Z5863,Z2321,Z2321⟩,⟨(R u63 Z3037 63),(R Z6852 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z695 u30 30),Z3978,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z5093 u38 38) u102 102),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2511 49),Z6139,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3203 u30 30),Z7176,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R (R Z7527 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u20 Z876 20),Z4454,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1993,Z5490,Z1993,Z1993⟩,⟨(R u113 Z2738 113),Z6448,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3615,Z7850,(R u79 Z328 79)⟩,⟨Z1121,Z4749,Z1121,Z1121⟩,⟨(R u108 Z2176 108),(R (R Z5792 u38 38) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6729 u68 68),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3792,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,Z4948,Z1390,Z1390⟩,⟨Z2349,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2349,Z2349⟩,⟨Z3086,(R (R Z6949 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z715,Z4052,Z715,Z715⟩,⟨(R Z1629 u30 30),(R (R Z5160 u38 38) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2536 113),Z6184,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u94 Z3223 94),(R Z7231 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3434,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u20 Z158 20)⟩,⟨(R Z964 u84 84),Z4548,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5620 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2783,Z6556,Z2783,Z2783⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3649,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1181,Z4798,Z1181,Z1181⟩,⟨(R u108 Z2218 108),(R (R Z5808 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2956 113),(R Z6763 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3848,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1424 90),Z5009,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2381,(R Z6028 u68 68),Z2381,Z2381⟩,⟨Z3115,Z7043,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z741 15),Z4120,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5323,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2569 113),Z6232,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3251 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3272 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z4182,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,(R (R Z5385 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z3517,Z7682,Z247⟩,⟨Z1027,Z4624,Z1027,Z1027⟩,⟨Z2130,Z5698,Z2130,Z2130⟩,⟨Z2829,Z6619,Z2829,Z2829⟩⟩,⟨⟨Z455,Z3706,Z455,Z455⟩,⟨(R u90 Z1322 90),Z4876,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5843,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u90 Z3006 90),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z657 79),Z3885,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1529 94),Z5047,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2454,Z6107,Z2454,Z2454⟩,⟨Z3175,Z7114,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,(R (R Z7503 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),(R (R Z4334 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1918 u102 102),Z5414,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2690 100),(R (R Z6391 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3572,(R Z7781 u104 104),(R Z295 u102 102)⟩,⟨Z1083,Z4708,Z1083,Z1083⟩,⟨(R u108 Z2163 108),Z5737,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2873,Z6691,Z2873,Z2873⟩⟩,⟨⟨Z496,Z3760,Z496,Z496⟩,⟨Z1366,Z4905,Z1366,Z1366⟩,⟨Z2329,Z5870,Z2329,Z2329⟩,⟨(R u127 Z3051 127),(R Z6880 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4002,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1553,(R (R Z5118 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6148,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3211,(R (R Z7202 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3394,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z101 1)⟩,⟨(R u90 Z908 90),(R (R Z4478 u38 38) u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2016,Z5504,Z2016,Z2016⟩,⟨(R u113 Z2745 113),Z6472,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3619,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1148,Z4761,Z1148,Z1148⟩,⟨Z2181,(R (R Z5796 u38 38) u102 102),Z2181,Z2181⟩,⟨(R u49 Z2917 49),(R Z6738 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3816,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u20 Z1399 20),Z4980,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2355,(R Z5984 u68 68),Z2355,Z2355⟩,⟨(R Z3095 u44 44),(R (R Z6955 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z726 15),Z4072,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),(R (R Z5164 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2541,Z6196,Z2541,Z2541⟩,⟨(R u63 Z3234 63),Z7251,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3452,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z200 1)⟩,⟨Z969,(R (R Z4594 u38 38) u102 102),Z969,Z969⟩,⟨Z2083,Z5634,Z2083,Z2083⟩,⟨Z2797,Z6571,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3665,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1259 u26 26),Z4831,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2229,(R (R Z5812 u38 38) u102 102),Z2229,Z2229⟩,⟨Z2966,(R Z6770 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u108 Z595 108),Z3859,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u90 Z1432 90),(R (R Z5022 u38 38) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2393,Z6036,Z2393,Z2393⟩,⟨Z3124,Z7058,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z745 79),Z4138,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1752 100),Z5348,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2573 113),Z6280,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3255 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3260 127),(R (R Z7318 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R (R Z4153 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1782,(R (R Z5364 u38 38) u102 102),Z1782,Z1782⟩,⟨Z2593,Z6304,Z2593,Z2593⟩⟩,⟨⟨Z218,Z3463,(R (R Z7562 u24 24) u88 88),Z218⟩,⟨(R u20 Z979 20),(R (R Z4604 u38 38) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2104,Z5650,Z2104,Z2104⟩,⟨(R Z2804 u102 102),Z6586,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3688,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1273,Z4852,Z1273,Z1273⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5817,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z2986,(R Z6785 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R Z612 u68 68),Z3866,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1447,(R (R Z5027 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2399 u102 102),Z6064,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3138 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3293 127),(R (R Z7410 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4266,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5390,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2647,(R (R Z6370 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z261,Z3531,Z7746,Z261⟩,⟨Z1052,Z4638,Z1052,Z1052⟩,⟨Z2136,(R (R Z5721 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u127 Z2846 127),(R Z6632 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3724,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4883,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2295,Z5851,Z2295,Z2295⟩,⟨Z3012,(R Z6823 u68 68),Z3012,Z3012⟩⟩,⟨⟨Z671,Z3927,Z671,Z671⟩,⟨(R u94 Z1536 94),Z5073,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2479 u44 44),Z6120,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3188,Z7139,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3326,(R (R Z7509 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4426,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R (R Z5474 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2707 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3589,Z7804,Z300⟩,⟨(R u94 Z1107 94),Z4738,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2168,Z5748,Z2168,Z2168⟩,⟨(R Z2885 u24 24),(R Z6713 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z503,Z3765,Z503,Z503⟩,⟨Z1376,Z4919,Z1376,Z1376⟩,⟨Z2340,(R Z5955 u68 68),Z2340,Z2340⟩,⟨(R u127 Z3063 127),Z6905,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z708,Z4024,Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5144,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6164,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u94 Z3216 94),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3408,(R (R Z7538 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u20 Z923 20),Z4498,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z2027 u104 104),Z5600,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2768,Z6537,Z2768,Z2768⟩⟩,⟨⟨Z349,Z3637,Z349,Z349⟩,⟨Z1168,Z4788,Z1168,Z1168⟩,⟨Z2204,(R (R Z5801 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u113 Z2940 113),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3828,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,Z4990,Z1404,Z1404⟩,⟨Z2367,(R Z6000 u68 68),Z2367,Z2367⟩,⟨Z3106,Z7005,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z732 15),Z4092,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6208 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3241 63),Z7279,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3265 63),Z7361,(R u1 Z15 1)⟩,⟨(R u79 Z754 79),Z4160,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),Z5369,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2606 49),Z6328,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3489,(R (R Z7566 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R u20 Z986 20),(R (R Z4612 u38 38) u102 102),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2110,(R (R Z5673 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u63 Z2811 63),Z6595,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4869 u38 38) u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5823,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z2991 u26 26),(R (R (R Z6793 u24 24) u68 68) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),Z3875,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1478 94),Z5034,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3153 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3297 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R (R Z4278 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1886,Z5401,Z1886,Z1886⟩,⟨(R u20 Z2665 20),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R Z273 u38 38),Z3542,Z7756,(R Z273 u38 38)⟩,⟨Z1070,Z4664,Z1070,Z1070⟩,⟨Z2144,Z5725,Z2144,Z2144⟩,⟨(R u127 Z2852 127),Z6659,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3739,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4887,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2303,Z5855,Z2303,Z2303⟩,⟨(R u63 Z3024 63),(R Z6842 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z689,Z3959,Z689,Z689⟩,⟨(R u94 Z1540 94),Z5081,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R Z2504 u104 104),Z6132,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R Z3199 u30 30),Z7162,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R (R Z7523 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4440,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1984,(R (R Z5479 u38 38) u102 102),Z1984,Z1984⟩,⟨(R u113 Z2731 113),Z6420,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3595,Z7837,(R u15 Z315 15)⟩,⟨Z1112,Z4744,Z1112,Z1112⟩,⟨(R u108 Z2173 108),(R (R Z5789 u38 38) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2907 u88 88),(R Z6718 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z512,Z3774,Z512,Z512⟩,⟨Z1387,Z4941,Z1387,Z1387⟩,⟨Z2345,(R Z5963 u68 68),Z2345,Z2345⟩,⟨Z3075,Z6942,Z3075,Z3075⟩⟩,⟨⟨Z712,Z4037,Z712,Z712⟩,⟨Z1606,(R (R Z5157 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2533 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3220,(R (R Z7213 u24 24) u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3420,(R (R Z7543 u24 24) u88 88),(R u20 Z147 20)⟩,⟨Z937,(R (R Z4520 u38 38) u102 102),Z937,Z937⟩,⟨Z2039,(R (R Z5617 u38 38) u102 102),Z2039,Z2039⟩,⟨(R Z2778 u38 38),Z6547,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z377 u24 24),Z3644,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1177 u88 88),Z4795,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z5805 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2952 113),(R Z6760 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z579,Z3832,Z579,Z579⟩,⟨(R u20 Z1414 20),(R (R Z5003 u38 38) u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2377,(R Z6015 u68 68),Z2377,Z2377⟩,⟨(R u108 Z3111 108),Z7031,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z736 15),Z4110,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5316,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z6220,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3248 127),Z7290,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3269 63),(R (R Z7399 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4174,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),(R (R Z5382 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2622 113),Z6348,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3496,Z7651,(R u65 Z238 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z4618 u38 38) u102 102),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2121,(R (R Z5677 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u63 Z2821 63),Z6607,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3699,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z4873 u38 38) u102 102),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5833,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u90 Z3001 90),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z647 79),Z3881,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z5041,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6100,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3164 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3316,(R (R Z7499 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z791 79),Z4310,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1896 u38 38),Z5407,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2684,(R (R Z6380 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨Z285,Z3559,Z7766,Z285⟩,⟨Z1075,Z4696,Z1075,Z1075⟩,⟨Z2154,Z5734,Z2154,Z2154⟩,⟨Z2862,Z6668,Z2862,Z2862⟩⟩,⟨⟨(R u90 Z491 90),Z3756,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1338 90),Z4899,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2326,Z5864,Z2326,Z2326⟩,⟨(R u127 Z3045 127),(R Z6870 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z696 u30 30),Z3980,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5095,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2514 49),Z6140,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3208,Z7184,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,(R (R Z7528 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u20 Z877 20),Z4464,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2001,Z5492,Z2001,Z2001⟩,⟨(R u113 Z2739 113),Z6456,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3616,Z7852,(R u79 Z331 79)⟩,⟨(R u94 Z1122 94),Z4750,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 Z2177 108),(R (R Z5793 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6730 u68 68),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3810,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,Z4951,Z1392,Z1392⟩,⟨Z2351,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2351,Z2351⟩,⟨(R Z3092 u44 44),(R (R Z6950 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u94 Z716 94),Z4058,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5161 u38 38) u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2537 113),Z6186,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3224,Z7234,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3436,(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z163 u36 36)⟩,⟨(R Z965 u84 84),(R (R Z4590 u38 38) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5621 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2790,Z6559,Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3651,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1235,(R (R Z4804 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u108 Z2219 108),(R (R Z5809 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u113 Z2958 113),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z589 u44 44),Z3849,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1426,Z5010,Z1426,Z1426⟩,⟨Z2384,Z6031,Z2384,Z2384⟩,⟨(R u108 Z3116 108),Z7047,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4126,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5341,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3252 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3273 63),(R (R Z7405 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4184,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,(R (R Z5386 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2633 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z249,Z3521,Z7684,Z249⟩,⟨Z1038,Z4628,Z1038,Z1038⟩,⟨Z2131,(R (R Z5717 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u127 Z2834 127),Z6623,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨(R u90 Z1323 90),Z4877,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5845,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u90 Z3007 90),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z658 79),Z3886,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1530 94),Z5052,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2468,Z6108,Z2468,Z2468⟩,⟨Z3177,Z7117,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R (R Z7504 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z810,(R (R Z4335 u38 38) u102 102),Z810,Z810⟩,⟨(R Z1919 u102 102),Z5415,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2695 u84 84),(R (R Z6392 u24 24) u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z296 u102 102),Z3575,Z7783,(R Z296 u102 102)⟩,⟨Z1086,Z4710,Z1086,Z1086⟩,⟨(R u108 Z2164 108),Z5738,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2881 u24 24),Z6695,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u90 Z497 90),Z3761,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1369,Z4908,Z1369,Z1369⟩,⟨Z2330,Z5871,Z2330,Z2330⟩,⟨(R u127 Z3056 127),(R Z6881 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z704,Z4006,Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5123,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6155,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3212 94),(R (R Z7203 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,(R (R Z7533 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u90 Z910 90),(R (R Z4480 u38 38) u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2019,Z5505,Z2019,Z2019⟩,⟨Z2750,Z6487,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3620,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1151 u24 24),Z4763,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2182,(R (R Z5797 u38 38) u102 102),Z2182,Z2182⟩,⟨(R u49 Z2920 49),(R Z6742 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3817,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1400,(R (R Z4982 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2358,(R Z5991 u68 68),Z2358,Z2358⟩,⟨(R Z3096 u44 44),(R (R Z6956 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z727 15),Z4074,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,Z5166,Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z6199,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3235 63),Z7253,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3454,(R (R Z7553 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R u20 Z972 20),(R (R Z4596 u38 38) u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2084,Z5636,Z2084,Z2084⟩,⟨(R Z2800 u102 102),Z6572,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z406,Z3666,Z406,Z406⟩,⟨(R Z1260 u26 26),Z4835,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,(R (R Z5813 u38 38) u102 102),Z2241,Z2241⟩,⟨Z2968,(R Z6771 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u108 Z601 108),Z3860,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u90 Z1433 90),(R (R Z5023 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2395 u102 102),(R (R Z6046 u24 24) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3125 63),Z7062,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4140,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1753 100),Z5350,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2574 113),Z6288,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3256 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3261 127),(R (R Z7319 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z4154 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,Z5365,Z1783,Z1783⟩,⟨(R u49 Z2595 49),Z6311,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3465,(R (R Z7563 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R u20 Z980 20),(R (R Z4606 u38 38) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2107,(R (R Z5654 u38 38) u102 102),Z2107,Z2107⟩,⟨(R Z2805 u102 102),Z6587,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3689,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1277,Z4855,Z1277,Z1277⟩,⟨(R u108 Z2274 108),Z5819,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z2988 u26 26),(R Z6789 u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨Z1464,(R (R Z5028 u38 38) u102 102),Z1464,Z1464⟩,⟨(R Z2400 u102 102),Z6067,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3140 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3294 127),Z7475,(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4268,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),Z5393,(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨Z2652,(R (R Z6371 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R Z269 u38 38),Z3536,Z7747,(R Z269 u38 38)⟩,⟨Z1053,Z4648,Z1053,Z1053⟩,⟨Z2141,(R (R Z5722 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u127 Z2847 127),(R Z6638 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z481,Z3733,Z481,Z481⟩,⟨(R u90 Z1328 90),Z4884,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2300,Z5852,Z2300,Z2300⟩,⟨Z3018,(R Z6825 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z676,Z3931,Z676,Z676⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5075,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u108 Z2492 108),Z6123,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3191,Z7146,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,(R (R Z7510 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4428,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,(R (R Z5475 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u49 Z2712 49),Z6404,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3591,Z7807,(R u15 Z308 15)⟩,⟨Z1108,Z4740,Z1108,Z1108⟩,⟨Z2169,Z5749,Z2169,Z2169⟩,⟨Z2886,(R Z6714 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u90 Z504 90),Z3769,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1377,Z4920,Z1377,Z1377⟩,⟨Z2342,(R Z5959 u68 68),Z2342,Z2342⟩,⟨Z3068,Z6907,Z3068,Z3068⟩⟩,⟨⟨(R u94 Z709 94),Z4028,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5145,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3217,(R (R Z7209 u24 24) u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z129 65)⟩,⟨(R u20 Z924 20),Z4510,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2028 u104 104),Z5601,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2774 u38 38),Z6539,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z353,Z3639,Z353,Z353⟩,⟨Z1171,(R (R Z4790 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2209,(R (R Z5802 u38 38) u102 102),Z2209,Z2209⟩,⟨(R u113 Z2943 113),(R Z6752 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3829,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u20 Z1411 20),Z4991,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2369 u38 38),(R Z6007 u68 68),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u108 Z3107 108),Z7012,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z733 15),Z4104,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6211,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3242 63),Z7282,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3266 63),Z7387,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z4164,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),Z5370,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),Z6336,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3491,Z7646,(R u65 Z232 65)⟩,⟨(R u20 Z990 20),(R (R Z4614 u38 38) u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2115,(R (R Z5674 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u63 Z2814 63),Z6596,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3694,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1316 90),(R (R Z4870 u38 38) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5824,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z2992,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z643,Z3878,Z643,Z643⟩,⟨(R u94 Z1480 94),Z5035,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6087,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3298 127),(R (R Z7495 u24 24) u88 88),Z35⟩,⟨(R u79 Z788 79),(R (R Z4280 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),Z5402,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2678,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2678,Z2678⟩⟩,⟨⟨Z275,Z3543,Z7758,Z275⟩,⟨Z1071,Z4676,Z1071,Z1071⟩,⟨Z2145,Z5728,Z2145,Z2145⟩,⟨Z2855,Z6660,Z2855,Z2855⟩⟩,⟨⟨(R Z485 u26 26),Z3741,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4888,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2318,Z5856,Z2318,Z2318⟩,⟨(R u63 Z3025 63),(R Z6844 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z692 u30 30),Z3971,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1541 94),Z5082,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2509 49),Z6135,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3200 u30 30),Z7169,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3365,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4448,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,(R (R Z5480 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u113 Z2732 113),(R Z6424 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3613,Z7839,(R u15 Z318 15)⟩,⟨(R u94 Z1119 94),Z4747,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 Z2174 108),(R (R Z5790 u38 38) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6721 u68 68),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z513 15),Z3787,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1388,(R (R Z4943 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2347,(R Z5964 u68 68),Z2347,Z2347⟩,⟨Z3082,(R (R Z6946 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u94 Z713 94),Z4038,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5158 u38 38) u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2534 113),(R (R Z6179 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u94 Z3221 94),(R (R Z7214 u24 24) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3432,(R (R Z7544 u24 24) u88 88),(R u20 Z149 20)⟩,⟨Z960,Z4530,Z960,Z960⟩,⟨Z2040,(R (R Z5618 u38 38) u102 102),Z2040,Z2040⟩,⟨(R Z2779 u38 38),Z6548,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z378 u24 24),Z3645,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1179 u88 88),Z4796,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z5806 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2953 113),(R Z6761 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z586,Z3842,Z586,Z586⟩,⟨(R u90 Z1421 90),Z5004,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2378,(R Z6019 u68 68),Z2378,Z2378⟩,⟨(R u108 Z3113 108),Z7033,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4116,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,(R (R Z5318 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6227,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3249 127),Z7291,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3270 63),(R (R Z7401 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4176,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R (R Z5383 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2623 113),(R (R Z6353 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3510,Z7674,(R u65 Z239 65)⟩,⟨Z1023,(R (R Z4619 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2122,(R (R Z5678 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u63 Z2824 63),Z6608,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3703,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4874 u38 38) u102 102),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5834,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3002,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z648 79),Z3882,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5042,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6103,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3165 127),Z7108,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R (R Z7500 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),Z4324,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z5412,Z1911,Z1911⟩,⟨(R u100 Z2685 100),(R (R Z6387 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z287,Z3560,Z7767,Z287⟩,⟨Z1076,Z4700,Z1076,Z1076⟩,⟨Z2155,Z5735,Z2155,Z2155⟩,⟨Z2865,Z6669,Z2865,Z2865⟩⟩,⟨⟨Z492,Z3758,Z492,Z492⟩,⟨Z1341,Z4901,Z1341,Z1341⟩,⟨Z2327,Z5865,Z2327,Z2327⟩,⟨(R u127 Z3049 127),(R Z6873 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z697 u30 30),Z3986,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 Z1546 94),Z5098,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2515 49),(R Z6144 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3209,Z7185,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3392,(R (R Z7529 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z889 u26 26),Z4466,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2003,Z5493,Z2003,Z2003⟩,⟨(R u113 Z2743 113),Z6464,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3617,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1125 u88 88),Z4757,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2178 108),(R (R Z5794 u38 38) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2912,(R Z6731 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z530 15),Z3811,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1393,(R (R Z4957 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2352,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2352,Z2352⟩,⟨Z3093,(R (R Z6951 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u94 Z717 94),Z4060,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1644 94),(R (R Z5162 u38 38) u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2538 113),Z6188,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3232 63),Z7235,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z194,Z3437,(R (R (R Z7549 u24 24) u88 88) u104 104),Z194⟩,⟨(R Z966 u84 84),(R (R Z4592 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5623 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2792,Z6564,Z2792,Z2792⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3661,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1247,Z4827,Z1247,Z1247⟩,⟨(R u108 Z2223 108),(R (R Z5810 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2961,(R Z6767 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R Z590 u44 44),Z3854,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1427,Z5011,Z1427,Z1427⟩,⟨Z2386,Z6032,Z2386,Z2386⟩,⟨(R u108 Z3117 108),Z7052,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4128,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u36 36),(R (R Z5343 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2571 113),Z6256,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3253 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3274 63),(R (R Z7407 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4188,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5387 u38 38) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2634 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z250,Z3524,Z7685,Z250⟩,⟨Z1045,Z4632,Z1045,Z1045⟩,⟨Z2133,(R (R Z5718 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u127 Z2837 127),Z6624,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z460,Z3718,Z460,Z460⟩,⟨(R u90 Z1324 90),Z4878,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2287 108),Z5847,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u90 Z3009 90),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z659 79),Z3894,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5054,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R Z2476 u44 44),(R (R Z6115 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3182,Z7131,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3323,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u1 Z43 1)⟩,⟨Z811,(R (R Z4336 u38 38) u102 102),Z811,Z811⟩,⟨(R Z1920 u102 102),Z5417,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,(R (R Z6395 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z297 u102 102),Z3577,Z7786,(R Z297 u102 102)⟩,⟨Z1095,Z4714,Z1095,Z1095⟩,⟨(R u108 Z2165 108),Z5739,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2882 u24 24),Z6700,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u90 Z499 90),Z3762,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1370,Z4910,Z1370,Z1370⟩,⟨Z2331,Z5872,Z2331,Z2331⟩,⟨(R u127 Z3057 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4014 u38 38) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5125,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6156,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3213 94),(R (R Z7205 u24 24) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3397,(R (R Z7535 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z913 u84 84),Z4484,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2022,Z5508,Z2022,Z2022⟩,⟨Z2753,Z6492,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3632,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1153 u24 24),Z4764,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2187,(R (R Z5798 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u49 Z2921 49),(R Z6747 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3820,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1401,Z4983,Z1401,Z1401⟩,⟨Z2360,(R Z5992 u68 68),Z2360,Z2360⟩,⟨(R Z3097 u44 44),(R (R Z6957 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z728 15),Z4080,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5168,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z6200,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3237 63),Z7254,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3456,(R (R Z7554 u24 24) u88 88),(R u1 Z206 1)⟩,⟨(R u20 Z973 20),(R (R Z4598 u38 38) u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2095,Z5638,Z2095,Z2095⟩,⟨Z2801,Z6578,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z408 1),Z3668,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1262 90),Z4836,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2269 108),(R (R Z5814 u38 38) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2976,(R Z6775 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u108 Z604 108),Z3861,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u90 Z1436 90),(R (R Z5024 u38 38) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2396 u102 102),(R (R Z6047 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3126 63),Z7067,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4142,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1754 100),Z5351,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2575 113),Z6292,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33503 ok33503)
