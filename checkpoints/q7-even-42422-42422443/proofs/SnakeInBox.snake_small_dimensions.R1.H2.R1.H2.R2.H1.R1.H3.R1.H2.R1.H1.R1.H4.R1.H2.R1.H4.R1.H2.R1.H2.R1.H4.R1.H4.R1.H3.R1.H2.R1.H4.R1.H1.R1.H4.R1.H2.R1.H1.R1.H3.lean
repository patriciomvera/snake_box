import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 990900775847247928) (lf 57349)) (node (lf 1237135) (lf 9150404794865009737744) (lf 1237135) (lf 1237135)) (node (lf 1613957) (lf 9150548940839411433544) (lf 1613957) (lf 1613957)) (node (lf 9224444023324234301610) (lf 129755190755416) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3359063) (lf 1062964968028962898) (lf 10403029131)) (node (lf 61026049810471) (lf 9298059816646293913624) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832672909) (lf 1099000914021089292) (lf 14832672909) (lf 14832672909)) (node (lf 68727597867123) (lf 76972793724940) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 134153036538034) (lf 837769590141796396) (lf 134153036538034) (lf 134153036538034)) (node (lf 103367511432038939215151126) (lf 1004406082405629994) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255266875) (lf 8117414150532183326740) (lf 8255266875) (lf 8255266875))) (node (node (lf 3959644179) (lf 1135006073083625524) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311925) (lf 8855301945472603127860) (lf 68723839311925) (lf 68723839311925)) (node (lf 13060808272824844976194) (lf 1098983325056270396) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056383) (lf 7231970447087142141994) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3408183) (lf 1062970465587003448) (lf 1204363)) (node (lf 12953329817) (lf 138548129792016) (lf 12953329817) (lf 12953329817)) (node (lf 127007083520135) (lf 131955757547606) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980484325) (lf 134155384815720) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652990688889487364) (lf 3293533) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131954281660560) (lf 1116978477548273692) (lf 131954281660560) (lf 131954281660560)) (node (lf 999912930287337614) (lf 105013293285396) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028069) (lf 891789699013197836) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516071190675) (lf 864780748316999696) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 963880277192015916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691900403601495359512) (lf 1004406082942500914) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 68727329366077) (lf 1062930883168370708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129505521677) (lf 927847087293972544) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472885) (lf 8043681236124437119030) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 107759119622212) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 8707854088174666743850) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 945859281747066940) (lf 13221666949)) (node (lf 1324114369164197927) (lf 900803493190008856) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57730333745223) (lf 860268902083624972) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 765688905285812236) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3244397) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 9297996768450533867548) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512451469747699730) (lf 105015306240038) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130791) (lf 882786895388786708) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 1117024657037197356) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 1098976173398679602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 108856349229094) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506840682645) (lf 16107462768) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 9150449853951027707962) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 945866978798223434) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 9002857882564526833714) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187973) (lf 3195211) (lf 1062957271447437380) (lf 1187973)) (node (lf 1053937981793255562) (lf 7084369463003828371480) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893197963) (lf 909804096918732812) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 8117333081340843999244) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956877) (lf 3375481) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412501) (lf 131951865233436) (lf 64324987412501) (lf 64324987412501)) (node (lf 14161584277) (lf 122610311200806) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950943288) (lf 8707664924895688933396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48929945346069) (lf 109962102112300) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029082) (lf 136351119769646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 14966128696) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 129749620555814) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 7084252365015470014480) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 9298059838636526469184) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004680) (lf 990907373118521426) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490079) (lf 882808885621522488) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 90119) (lf 3440943) (lf 990902974870536248) (lf 90119)) (node (lf 1826959) (lf 9150449830861283524624) (lf 1826959) (lf 1826959)) (node (lf 56630687948871) (lf 138551887888456) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 134148203995224) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3211609) (lf 1098999263142838360) (lf 13624270987)) (node (lf 16040452267) (lf 9298140881439586730008) (lf 16040452267) (lf 16040452267)) (node (lf 120959836651660) (lf 1004396185324437524) (lf 120959836651660) (lf 120959836651660)) (node (lf 68727329300533) (lf 7748479264659274694668) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161436819) (lf 3539327) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 1116992771199516716) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 105014769680426) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599003) (lf 7305793440084505690132) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 900819991971561526) (lf 10537361547) (lf 10537361547)) (node (lf 33538661785629) (lf 9298059832039456702516) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876163) (lf 909834889686761540) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 846770195413827626) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 1099008059235991608) (lf 7158066364012550996100)) (node (lf 1466531) (lf 6715317487938654404632) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 136354072559706) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211047) (lf 666609713215078412) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 3162467) (lf 9731940491) (lf 9731940491)) (node (lf 63225878454323) (lf 7084360458003596869660) (lf 63225878454323) (lf 63225878454323)) (node (lf 7583948873) (lf 105013293416468) (lf 7583948873) (lf 7583948873)) (node (lf 136905641205941) (lf 990868890010189836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925139) (lf 13087408144) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 1117002666804314156) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278171) (lf 945860937054306354) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 801734195516096550) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 1080969474624847936) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730676) (lf 9298059833138968330294) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 860261) (lf 1062972120760156228) (lf 860261) (lf 860261)) (node (lf 3162371) (lf 846774590507515954) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 1062952873400926268) (lf 2617434119)) (node (lf 32438747504683) (lf 1134990677302935576) (lf 32438747504683) (lf 32438747504683)) (node (lf 7047159881) (lf 860280996711710732) (lf 7047159881) (lf 7047159881)) (node (lf 1974385) (lf 882782497342275596) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3441009) (lf 13892722831) (lf 13892722831)) (node (lf 8929043885775664726162) (lf 9298023790048298139676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 105015977410598) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 765693304271880212) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 98967723868206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 191323345494106) (lf 107764957872184) (lf 191323345494106) (lf 191323345494106)) (node (lf 139104664527037) (lf 129749620293670) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730837) (lf 16644595832) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705601592) (lf 113262180548666) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798631) (lf 122609103208522) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 8707746006181656166450) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253521) (lf 3178833) (lf 1098986069003403332) (lf 1253521)) (node (lf 3020251149) (lf 9150404799263056248856) (lf 3020251149) (lf 3020251149)) (node (lf 129207314800843) (lf 76972190007308) (lf 129207314800843) (lf 129207314800843)) (node (lf 111830139851395719213236274) (lf 801717703244398604) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10805715085) (lf 3473785) (lf 10805715085) (lf 10805715085)) (node (lf 7852204085) (lf 9298275991627431346204) (lf 7852204085) (lf 7852204085)) (node (lf 16443482261) (lf 129755190755366) (lf 16443482261) (lf 16443482261)) (node (lf 140754200477940) (lf 891794094777892884) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10330428900450345598996) (lf 1335340) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 7084369478396991160372) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 134148203995192) (lf 778327) (lf 778327)) (node (lf 974959) (lf 801734195918815274) (lf 974959) (lf 974959))) (node (node (lf 516111) (lf 819734300642869264) (lf 516111) (lf 516111)) (node (lf 1613893) (lf 9298122889031309770816) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 122609640210514) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 103359999082552) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162419) (lf 115454627168312) (lf 9518817189505810874372)) (node (lf 2214830097) (lf 9150485859658302554128) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 8855401038958056620110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788191944845590572) (lf 1062970465587028060) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 1098999263142936668) (lf 7453250302387237781643)) (node (lf 1433745) (lf 9150666008041444212760) (lf 1433745) (lf 1433745)) (node (lf 129757137633420) (lf 860290892853379092) (lf 129757137633420) (lf 129757137633420)) (node (lf 13724936101522781798452) (lf 8707709956493916209164) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004497941) (lf 119857706909763) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 12482723884) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 122606955855914) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 882786897804951572) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 14698111123) (lf 14698111123)) (node (lf 95509714816837451367415836) (lf 131953475846196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 8707746001783609655338) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 172037) (lf 3473723) (lf 8117450201319434911804) (lf 172037)) (node (lf 160535408967724) (lf 85772107743256) (lf 160535408967724) (lf 160535408967724)) (node (lf 8486466154191170060422) (lf 136355548954736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927727) (lf 6936642381429482881036) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246853) (lf 3178857) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357227335731) (lf 7084369465202851627036) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 184725470298184) (lf 1062930883168428052) (lf 184725470298184) (lf 184725470298184)) (node (lf 16980549813) (lf 990868890815528972) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190661) (lf 1134996725959720976) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 14362001452) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 990896933328093234) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 1062942977795899430) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663780156267462668) (lf 13825761358) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135012671898681500) (lf 9298140897932261146678) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7852564549) (lf 1004418178912763974) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 97863514652722) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1237127) (lf 3293509) (lf 9003002003250161090620) (lf 1237127)) (node (lf 10994736881380184383498) (lf 95667712540696) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 58829979639883) (lf 105012756152332) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194665) (lf 1062926485121449996) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706439) (lf 3539313) (lf 13892706439) (lf 13892706439)) (node (lf 3825639475) (lf 109961632350236) (lf 3825639475) (lf 3825639475)) (node (lf 16309182611) (lf 122608834625574) (lf 16309182611) (lf 16309182611)) (node (lf 9150697582724241866934) (lf 8707628896098669903892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 1134996726765027356) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393267) (lf 102266258800686) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810651) (lf 122609103093816) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345131196) (lf 1062952873400696870) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615939732) (lf 5756068777307456864272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559201) (lf 119859250413626) (lf 12953559201) (lf 12953559201)) (node (lf 135255904018630) (lf 111057654505546) (lf 135255904018630) (lf 135255904018630)) (node (lf 3490073) (lf 9002920932959310135346) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900803498022584452) (lf 3293521) (lf 1062958370959196230) (lf 900803498022584452)) (node (lf 59926403964941) (lf 105563317338136) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058124478159274122) (lf 1004423672578670604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 801717706465624076) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299797) (lf 864786790262095916) (lf 64325524299797) (lf 64325524299797)) (node (lf 134155184259220) (lf 134155384815654) (lf 134155184259220) (lf 134155184259220)) (node (lf 17181909236) (lf 81370840236052) (lf 17181909236) (lf 17181909236))) (node (node (lf 10330573028833030774806) (lf 136352529055788) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 33539064504365) (lf 9150404814656219037748) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 1004413780195098684) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 9002812842170206535722) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 1116971880478507024) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 138551351017536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 1098993765584724050) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 1098981670956531768) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 6980042808) (lf 1335429)) (node (lf 4362346513) (lf 119856431841296) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 136353267253326) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484331) (lf 129755190755432) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740152582149) (lf 3539291) (lf 24740152582149) (lf 24740152582149)) (node (lf 1581201) (lf 837755296490553372) (lf 1581201) (lf 1581201)) (node (lf 7449731143) (lf 1004411578487455764) (lf 7449731143) (lf 7449731143)) (node (lf 136905641320629) (lf 882782499758440460) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836929063844724740) (lf 89619861700624) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407757334) (lf 12885426220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 1099000916034355242) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 891794097059708948) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 12483584058) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399665309) (lf 105565330604086) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925283) (lf 122608700555332) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 990885382684606506) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1220741) (lf 3350935) (lf 891816086218522684) (lf 1220741)) (node (lf 30239724199943) (lf 810731499300421656) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964805) (lf 107764958093380) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194319) (lf 666609716570521612) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3309929) (lf 3154255887) (lf 3154255887)) (node (lf 100617462112403) (lf 7084387479601361141788) (lf 100617462112403) (lf 100617462112403)) (node (lf 63228026216531) (lf 1099000914557960212) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 765693303332323348) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 10939990040) (lf 10537312389) (lf 10537312389)) (node (lf 11511056563710617616408) (lf 1117012562409111596) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 120410684874907) (lf 122607492726834) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 1062947375842476070) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230805) (lf 14631067738) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 9150666024534118629430) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 108858631249990) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 846774592386596914) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187975) (lf 3260743) (lf 891820485338775620) (lf 1187975)) (node (lf 129204361715851) (lf 7379508360984463310872) (lf 129204361715851) (lf 129204361715851)) (node (lf 12175328519691862294538) (lf 882782499154460684) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952557) (lf 6936741460621285212172) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140973581) (lf 3277173) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834773) (lf 113260167282716) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832787653) (lf 122609640030246) (lf 14832787653) (lf 14832787653)) (node (lf 66528306077753) (lf 7305712375291212873748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 100060054863916) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 113261375242286) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 6376063032) (lf 14832853149) (lf 14832853149)) (node (lf 9445872510601273245884) (lf 1098986069003108390) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270363) (lf 7084234350616960499728) (lf 270363) (lf 270363)) (node (lf 565315) (lf 9298276008120105762874) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 1099000918181838922) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 1098976173398622258) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3227987) (lf 990902975675990090) (lf 5033271307)) (node (lf 59927477723149) (lf 8043681219631762702360) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611403) (lf 1062954524816015372) (lf 15906611403) (lf 15906611403)) (node (lf 16846315699) (lf 891789696731381772) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460787) (lf 864790088797028396) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 105014769418282) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 7305757411287486660628) (lf 8389615707) (lf 8389615707))) (node (node (lf 87971199107220) (lf 927840490224205876) (lf 87971199107220) (lf 87971199107220)) (node (lf 68723570860077) (lf 102266661453876) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 105015977771068) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 990885382684344362) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 7084360451406527102992) (lf 1269911) (lf 1269911)) (node (lf 13490495621) (lf 8043708267617806041160) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 122610311200856) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 107759119401016) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 108858631045176) (lf 90117)) (node (lf 1564823) (lf 102264245534736) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 119860189937736) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 129749620613208) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3424599) (lf 9003074072938827055186) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 113259898847256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15906414733) (lf 105013292875796) (lf 15906414733) (lf 15906414733)) (node (lf 68727329415221) (lf 1062926485121597452) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 134152566751380) (lf 864791188308672556) (lf 134152566751380) (lf 134152566751380)) (node (lf 103367511432038939215052822) (lf 882810541734133802) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 846758100785922068) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644171) (lf 1135006070465912884) (lf 3959644171) (lf 3959644171)) (node (lf 35738221912093) (lf 9150449850652492824628) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 1099000917242314812) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 7453331375972059414570) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3424567) (lf 1098999263142838328) (lf 1335435)) (node (lf 12953329809) (lf 9150666003643397701648) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 136353804124246) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399416036) (lf 1099008064269221996) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887652997286160605194) (lf 3342685) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 1071978770998050958) (lf 81370236518420) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980582645) (lf 8707754992490189996044) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876947) (lf 963859940119330832) (lf 10268876947) (lf 10268876947)) (node (lf 135252682399894) (lf 981894675969933356) (lf 135252682399894) (lf 135252682399894)) (node (lf 1549304248486395928) (lf 882810542271004722) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 68727329235005) (lf 1098959680724205588) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 981890282822516800) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472861) (lf 109963377180726) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 122608700686404) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 1062942977796407338) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3506497) (lf 945859282820808764) (lf 1105927)) (node (lf 1324114368627269638) (lf 963853888912719896) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5973286981) (lf 1004384090159480844) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 801717702841647116) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3260781) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 7379562406379015110684) (lf 133603213598867) (lf 133603213598867)) (node (lf 12470512453668770955282) (lf 122607492284454) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130775) (lf 1062930883167961108) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 1135043453861691436) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 5906038822) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914654638221) (lf 16107724912) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 9298023806540972556346) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1004418179181199434) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 882803389405626418) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1253509) (lf 3244363) (lf 1098986069003272260) (lf 1253509)) (node (lf 1053944578863022218) (lf 7379517368183718068248) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772377291) (lf 945860934504169484) (lf 15772377291) (lf 15772377291)) (node (lf 7986896947) (lf 765688909446594572) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187983) (lf 3408249) (lf 1187983) (lf 1187983)) (node (lf 4094107701) (lf 136349911810076) (lf 4094107701) (lf 4094107701)) (node (lf 16443400341) (lf 12818645030) (lf 16443400341) (lf 16443400341)) (node (lf 113643749955258445950812216) (lf 9002812830075578630164) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31338296188949) (lf 113260637044780) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227824150619963546) (lf 138550143057966) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 129755190755384) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 134148203937830) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 7379400270195359711248) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 113262583201856) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044872) (lf 1004423677276291154) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522847) (lf 891816085010481208) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 111057654333496) (lf 155655)) (node (lf 8191210140627507527822) (lf 9298023783451228373008) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 9150666034429723279432) (lf 47834057990151) (lf 47834057990151)) (node (lf 110016824881924623630630956) (lf 134155384815704) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3227993) (lf 129749620686936) (lf 11476885643)) (node (lf 131403384971407) (lf 131951596797976) (lf 131403384971407) (lf 131403384971407)) (node (lf 129755929673868) (lf 860285395295158292) (lf 129755929673868) (lf 129755929673868)) (node (lf 13724936103172250681444) (lf 846753701665669132) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7748434236364146507923) (lf 89619861889040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1135007169977434156) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 1004423674591936554) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 7453367392674450538516) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 12215148598) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810925) (lf 113261777895476) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 8707709972986590625834) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 7305793462074738245692) (lf 1409392645)) (node (lf 3557138437) (lf 7084252369413516525592) (lf 3557138437) (lf 3557138437)) (node (lf 8486466157489772093634) (lf 138553095848026) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 6272559594774731063308) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3195235) (lf 10537246859) (lf 10537246859)) (node (lf 32439284424723) (lf 7379508363183486566428) (lf 32439284424723) (lf 32439284424723)) (node (lf 5302198289) (lf 81370840555540) (lf 5302198289) (lf 5302198289)) (node (lf 16712114357) (lf 76972793987084) (lf 16712114357) (lf 16712114357))) (node (node (lf 86321931657349) (lf 1080953530431176720) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 1135017065582231596) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694859) (lf 1004418177570586674) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 93462246801446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85835946946058649289785356) (lf 1135012670153392192) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9298023808194401697948) (lf 113261912113206) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852630117) (lf 1098986074036666436) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 882803388063350834) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 1098981670956761148) (lf 4764917767)) (node (lf 58827026571307) (lf 6641611576436974796824) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490512069) (lf 765688908842614796) (lf 13490512069) (lf 13490512069)) (node (lf 62129856946281) (lf 945832893064986636) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 3457393) (lf 11745222795) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 7600959364060951412764) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134419) (lf 122608163455014) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 6936741465019331723284) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 10940022812) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 9297969756748374245422) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 191321265094684) (lf 107758515421240) (lf 191321265094684) (lf 191321265094684)) (node (lf 139104664395965) (lf 882808885621522470) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730829) (lf 16912769148) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 117660227125306) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 990902975072010314) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 9002893911361545863218) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13490135185) (lf 3211601) (lf 9003074065242245660740) (lf 13490135185)) (node (lf 7315234859) (lf 9297978751853001097240) (lf 7315234859) (lf 7315234859)) (node (lf 120410416439435) (lf 122604942458892) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 6936777489418304241676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1319057) (lf 3506553) (lf 1319057) (lf 1319057)) (node (lf 64325255864341) (lf 810743593928343596) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443285653) (lf 129757338239014) (lf 16443285653) (lf 16443285653)) (node (lf 140754200477940) (lf 909808493555810324) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10330573015638421454868) (lf 1597484) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35738222026797) (lf 7379517383576880857140) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 134155384815672) (lf 778319) (lf 778319)) (node (lf 974943) (lf 6936777505910978658346) (lf 974943) (lf 974943))) (node (node (lf 778255) (lf 864770297587662864) (lf 778255) (lf 778255)) (node (lf 1459221259681833026) (lf 119859653066816) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315742795) (lf 1062964968028889170) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 990895278289027128) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 115455700910136) (lf 1106053)) (node (lf 4362346525) (lf 113259361976336) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 9150548944137946316878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314358828) (lf 1062972122370768988) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3391835) (lf 1099008059235991656) (lf 1155085)) (node (lf 1974447) (lf 9298275989428408090648) (lf 1974447) (lf 1974447)) (node (lf 1695823) (lf 1004406080929234964) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566708) (lf 9002857861673805905932) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 83417800140907063963435012) (lf 1335363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 1116994970222805036) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 1062942977796333610) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 8707745989688981749780) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 900822190994817082) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187765) (lf 136351522422836) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892515) (lf 1004418178778546244) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 9002893906963499352106) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 882808888037507132) (lf 4630683653)) (node (lf 160535408902148) (lf 8855139800492854706200) (lf 160535408902148) (lf 160535408902148)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 7231790286609372577804) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 3211625) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158069854226) (lf 7896026204447548293148) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 184723188547600) (lf 1062972117538930708) (lf 184723188547600) (lf 184723188547600)) (node (lf 16443547829) (lf 1062926485121990668) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876933) (lf 89620398571544) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023605) (lf 1117010363385823276) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 1004423675128807474) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 97860293378086) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 13826023502) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 958565) (lf 108858027212870) (lf 958565) (lf 958565)) (node (lf 3318163) (lf 1062947375842525234) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 3342661) (lf 1062952873401057340) (lf 1630343)) (node (lf 10994736881380318601226) (lf 9150368770466037219352) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 12175328519692063694914) (lf 122604942196748) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8657969257) (lf 1098955282677284876) (lf 8657969257) (lf 8657969257))) (node (node (lf 13892968591) (lf 3424627) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 8855337961075482624028) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 111063492804646) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 801722101290909716) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 98966985670700) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 105564793733166) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 122609640030264) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 107758045659174) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615939724) (lf 684626311150501904) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17248559293) (lf 131953878499386) (lf 17248559293) (lf 17248559293)) (node (lf 62129454243913) (lf 122609103339594) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375389) (lf 9002956961756329164850) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3342673) (lf 1098987168515031110) (lf 1138699)) (node (lf 4094009357) (lf 8855301930079440338968) (lf 4094009357) (lf 4094009357)) (node (lf 14832722117) (lf 105012756545548) (lf 14832722117) (lf 14832722117)) (node (lf 16577880275) (lf 9002812825677532119052) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 3375485) (lf 3422740499) (lf 3422740499)) (node (lf 7852171285) (lf 11677319212) (lf 7852171285) (lf 7852171285)) (node (lf 134154513055892) (lf 860285396771553322) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 1062930883168108564) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774804) (lf 138549404860460) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 33539064504349) (lf 9297978767246163886132) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 1004418178241675324) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 846770192461004842) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1134986279256424464) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 9150666030031676768320) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 1099000918718709842) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 891820483057057848) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 129749620555832) (lf 1138823)) (node (lf 10805813401) (lf 9150566924451595370512) (lf 10805813401) (lf 10805813401)) (node (lf 113812943986823) (lf 138552290541646) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091621) (lf 129757338239080) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957921293) (lf 3178845) (lf 24740957921293) (lf 24740957921293)) (node (lf 1974465) (lf 864776894657429532) (lf 1974465) (lf 1974465)) (node (lf 131405532717255) (lf 909808494965243924) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 8707745985290935238668) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836931262867980292) (lf 810737552788455440) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418967) (lf 1116998268757737516) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882073) (lf 105015306289202) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558125) (lf 909808495569223700) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 1080966176089964602) (lf 1286173) (lf 1286173)) (node (lf 139100906021045) (lf 8855301946572114755638) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990851) (lf 990899676537126980) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 93465468403754) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1613957) (lf 3375425) (lf 891816087292264508) (lf 1613957)) (node (lf 56628540203047) (lf 819738698689380376) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 12818571352) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 8117234002149041668108) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3342697) (lf 5301739535) (lf 5301739535)) (node (lf 133602945179827) (lf 7379535384781250838556) (lf 133602945179827) (lf 133602945179827)) (node (lf 50033618214931) (lf 105014769303590) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 801722100888158228) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147990677) (lf 1134996726496591896) (lf 12147990677) (lf 12147990677)) (node (lf 11511308769138242404404) (lf 16107044908) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9224371956933029675210) (lf 1062954527366152242) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 1098976173398310950) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 14631329882) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 9298276005921082507318) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 122608834904134) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 8117414167024857743410) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3293511) (lf 909834883848290372) (lf 1253511)) (node (lf 129205167022219) (lf 98966247473176) (lf 129205167022219) (lf 129205167022219)) (node (lf 99740291233317385788735498) (lf 1004410478438940684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663541484) (lf 7231889365801174908940) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2214731789) (lf 3309941) (lf 2214731789) (lf 2214731789)) (node (lf 64325524299827) (lf 117658213859356) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482323) (lf 12818513958) (lf 16443482323) (lf 16443482323)) (node (lf 66528305946681) (lf 7453286327881157722132) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429905047) (lf 102265520603180) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 117659421818926) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 14965997624) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 111056580591654) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 7895891089861657165840) (lf 270359) (lf 270359)) (node (lf 581699) (lf 109964048269376) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820872) (lf 115461539430482) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 1062947375842918450) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885804043) (lf 3277139) (lf 1062960569982451786) (lf 2885804043)) (node (lf 11068532865973856059404) (lf 109961363914776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14832722061) (lf 1062926485121916940) (lf 14832722061) (lf 14832722061)) (node (lf 16309182643) (lf 909804095509299212) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 900818886352863276) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587207) (lf 93464864161834) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 7453331363877431509012) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 981883685752750132) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 9297996781644673400884) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 103361073111100) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 93465468141610) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 98965710602256) (lf 1269903) (lf 1269903)) (node (lf 15369576645) (lf 113263120072776) (lf 15369576645) (lf 15369576645)) (node (lf 16040943787) (lf 12818645080) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 1062957271447273528) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 1062958370958917688) (lf 155653)) (node (lf 1826967) (lf 9150422809263519252496) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 131954818023496) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 129757338239064) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3490135) (lf 120953259130968) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 117657945423896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906611341) (lf 122605478920212) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867109) (lf 1098955282677432332) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319574676) (lf 900819985864507436) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164807) (lf 882798991828877354) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 8707709960891962720276) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 837769597188259894) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311917) (lf 9298023803242437673012) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 846770194340085802) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3506487) (lf 129749620686904) (lf 1597579)) (node (lf 864779649611399312) (lf 702645107706527768) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 118211393151111) (lf 138552827412566) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 1099008059235991647) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997285959254020) (lf 3318163) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 32439284441139) (lf 6715425576528734748700) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998018190) (lf 122605479329812) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028021) (lf 909804097522712588) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 981874338628845584) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 13422362668) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 1004410480989077554) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 1062930883168501780) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 12886237248) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971869) (lf 8855337975369133785142) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852597349) (lf 1062957277017636932) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 1098971775352242218) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 990895278289256508) (lf 2617368583)) (node (lf 1324114369164140550) (lf 10200907800) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 7047028805) (lf 105012756004876) (lf 7047028805) (lf 7047028805)) (node (lf 16040714415) (lf 76969572352012) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3342701) (lf 9731956871) (lf 9731956871)) (node (lf 6863008549520194945170) (lf 105563585773596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102158438020456222074355730) (lf 12818251814) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 1098959680723795988) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 864780749122306076) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 6715425586424339398702) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 105015977410616) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 120952453529638) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386137229) (lf 16644333688) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 111063492919370) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 8117450195821876772914) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13490135173) (lf 3260747) (lf 990899677141106756) (lf 13490135173)) (node (lf 8633913991695749628042) (lf 100065759117336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698504331) (lf 1004418175020449804) (lf 14698504331) (lf 14698504331)) (node (lf 8255332403) (lf 8707628891700623392780) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 3424633) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 138548935098396) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482309) (lf 6980100134) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955258445145505848) (lf 846758097833099284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48930482233365) (lf 117658683621420) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227823600260169882) (lf 9150666020136072118318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 129757338239032) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 129749620686886) (lf 1007727) (lf 1007727))) (node (node (lf 778267) (lf 85771570872336) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860028488) (lf 115461539561554) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178789) (lf 909830483788398648) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3506479) (lf 1062960569982206008) (lf 548871)) (node (lf 1318945) (lf 7600959357463881646096) (lf 1318945) (lf 1318945)) (node (lf 56630687883271) (lf 9298239987019668127816) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429734148749317144620) (lf 120953259155548) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3277145) (lf 1099008059235991640) (lf 13624369291)) (node (lf 1071961176664260750) (lf 136349643374616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 129757137682572) (lf 1004400583371014164) (lf 129757137682572) (lf 129757137682572)) (node (lf 112434676557187077582389300) (lf 8117414146134136815628) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1220629) (lf 89620667195420) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 864793387331960876) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 105014769811498) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 882786896731209748) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 1080963977066709046) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 117659824472116) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 882798991359115306) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 106501) (lf 3391803) (lf 7748515319844572790844) (lf 106501)) (node (lf 6778429485) (lf 7379400274593406222360) (lf 6778429485) (lf 6778429485)) (node (lf 7896134315035445444742) (lf 9150666044325327929434) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 6567707499954620760076) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 3309923) (lf 9731940485) (lf 9731940485)) (node (lf 63225878470707) (lf 98966515908636) (lf 63225878470707) (lf 63225878470707)) (node (lf 7583948817) (lf 122605479460884) (lf 7583948817) (lf 7583948817)) (node (lf 16980549861) (lf 1062926485121859596) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339658901) (lf 1116982327450206224) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524816023607) (lf 13825065004) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 105015306551346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 846770192460890150) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 13423108168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 117659958689846) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 1098986069003329604) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 909824986230226994) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 990895279094595644) (lf 4765048839)) (node (lf 58827831894059) (lf 6715398552731947221016) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490503876) (lf 860285394758287372) (lf 13490503876) (lf 13490503876)) (node (lf 7584211053) (lf 76971719835660) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706443) (lf 3482023) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 7896107269240841109532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309248211) (lf 107764957872166) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 7231889370199221420052) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 1080953531236483100) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 100067235512366) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567320846287716380) (lf 122608700391480) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139104127525053) (lf 891816085010481190) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6936696433977169445004) (lf 1117024659922944112) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601568) (lf 9150548933142830039098) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 1004423676739420234) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 9002902918560800620594) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1646737) (lf 3244369) (lf 108858631192646) (lf 1646737)) (node (lf 33538124898317) (lf 102264782405656) (lf 33538124898317) (lf 33538124898317)) (node (lf 129206509461643) (lf 990896930777956364) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846332147) (lf 7231925394598193938444) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 4094074901) (lf 819750793317302316) (lf 4094074901) (lf 4094074901)) (node (lf 134155184259268) (lf 134153237332006) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712122612) (lf 81369766494228) (lf 16712122612) (lf 16712122612))) (node (node (lf 84628054252200188107210772) (lf 131952334995500) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 100067638165556) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 882810542942093372) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 801734199140040746) (lf 909407) (lf 909407))) (node (node (lf 86441664369572614215221262) (lf 9664036880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459205866317692932) (lf 131954281152576) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7315742763) (lf 1062972121699680338) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 103361072824376) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 1062964968028782648) (lf 1138821)) (node (lf 2214797329) (lf 117657408552976) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 119860592590926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 1098999263142862940) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740152582155) (lf 3440987) (lf 24740152582155) (lf 24740152582155)) (node (lf 12953444497) (lf 810733698323677212) (lf 12953444497) (lf 12953444497)) (node (lf 5302214727) (lf 882810540257738772) (lf 5302214727) (lf 5302214727)) (node (lf 139104933028083) (lf 7305793435686459179020) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182728842672787832836) (lf 734170311808974864) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855654) (lf 1135009369000722476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1062972119015325738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 9002893894868871446548) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 927843788759089210) (lf 14698111115) (lf 14698111115)) (node (lf 106115557187741) (lf 138550545711156) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 107764958036036) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 8707755008982864412714) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 565253) (lf 3522875) (lf 8707746011679214305340) (lf 565253)) (node (lf 160535408967684) (lf 9150287705672744402968) (lf 160535408967684) (lf 160535408967684)) (node (lf 1646665) (lf 138555109113976) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 7305577262904345001996) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 11289920815357093109778) (lf 100066027552796) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 184725470248976) (lf 1098983322371915796) (lf 184725470248976) (lf 184725470248976)) (node (lf 9298276040563618513076) (lf 1098955282677825548) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147957909) (lf 819744752580083736) (lf 12147957909) (lf 12147957909)) (node (lf 66524279119897) (lf 1135024762163740716) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139035) (lf 105015306682418) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 846774590507466790) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 14362632278) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 136351656640566) (lf 532543) (lf 532543)) (node (lf 827461) (lf 122608834773062) (lf 827461) (lf 827461)) (node (lf 3326211) (lf 1098976173398360114) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 1098981670956892220) (lf 13355835527)) (node (lf 102816082649227) (lf 6715425574329711493144) (lf 102816082649227) (lf 102816082649227)) (node (lf 12175256455500754599946) (lf 860290892316508172) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 6567806579146423091212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 9150485866255372320796) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953375891) (lf 122609103093798) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295513) (lf 6936777493816350752788) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429642899) (lf 98960543219756) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 9298023799943902789678) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 5906096184) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 107759119400998) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414155484147122316) (lf 6641512492847125954576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559265) (lf 136351925076026) (lf 17248559265) (lf 17248559265)) (node (lf 66528037642341) (lf 1062960569982378058) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 990889780731117618) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1812045835) (lf 3162451) (lf 9003074066341757288518) (lf 1812045835)) (node (lf 7315365933) (lf 9150449835259330035736) (lf 7315365933) (lf 7315365933)) (node (lf 15906463941) (lf 76972794044428) (lf 15906463941) (lf 15906463941)) (node (lf 16577880243) (lf 846753699786588172) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422773267) (lf 3391869) (lf 3422773267) (lf 3422773267)) (node (lf 93091568025198314593337364) (lf 819754091852234796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269451923604) (lf 801734198536060970) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389615731) (lf 1098959680723943444) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893333) (lf 11678277678) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 7084387492795500675124) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 105015977639996) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 882798990016839722) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 95667175669776) (lf 1564833) (lf 1564833)) (node (lf 1646789) (lf 9298276011418640646208) (lf 1646789) (lf 1646789)) (node (lf 15906726091) (lf 120959097602136) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 107758045659192) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 134148203937848) (lf 1204359)) (node (lf 10805813393) (lf 131951059927056) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 119861129461846) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 134153237332072) (lf 16175177957) (lf 16175177957))) (node (node (lf 24740957888517) (lf 3244381) (lf 24740957888517) (lf 24740957888517)) (node (lf 1974417) (lf 900805692213264412) (lf 1974417) (lf 1974417)) (node (lf 113813078204559) (lf 1004413777510744084) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576181) (lf 9002893890470824935436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182836931263069331460) (lf 819744752043212816) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 104465887019158) (lf 1135012667535654956) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526426767385) (lf 122607492333618) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889492573) (lf 990873288056700948) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15944730714125) (lf 1116994973108994106) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 9150449851752004452406) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 1004423676336767044) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 1062942977796276266) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 909830484728037436) (lf 10000375941)) (node (lf 56628003266567) (lf 837753097467297816) (lf 56628003266567) (lf 56628003266567)) (node (lf 5973286983) (lf 122610311200831) (lf 5973286983) (lf 5973286983)) (node (lf 16040943823) (lf 666609717644263436) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239499) (lf 3178861) (lf 3154239499) (lf 3154239499)) (node (lf 102816485367955) (lf 102265050841116) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470512453668972421186) (lf 93464864047142) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986667575) (lf 81367618863124) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925125) (lf 89620667007004) (lf 12147925125) (lf 12147925125)) (node (lf 11511308765289750364184) (lf 16643981356) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8191345281055680184474) (lf 1062972119552196658) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 103358120001574) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 1117012565295038554) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 7379562422871689527354) (lf 1581247) (lf 1581247)) (node (lf 134156258156740) (lf 1062972120894373958) (lf 134156258156740) (lf 134156258156740)) (node (lf 3260685) (lf 846774593460338738) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13490135175) (lf 3342663) (lf 945863680867319876) (lf 13490135175)) (node (lf 837765199679471754) (lf 8855247886883911794712) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698537163) (lf 1004411577950584844) (lf 14698537163) (lf 14698537163)) (node (lf 1990771) (lf 7305676342096147333132) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971784716) (lf 3342709) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3557187605) (lf 9150548916650155622428) (lf 3557187605) (lf 3557187605)) (node (lf 14832787605) (lf 14965997606) (lf 14832787605) (lf 14832787605)) (node (lf 70926621024313) (lf 801722103438393364) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 7896026202252887867526) (lf 102259078152236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 119858445107246) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2072797) (lf 122610311200824) (lf 2072797) (lf 2072797)) (node (lf 1056887) (lf 111057654333478) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 83572547584016) (lf 270351) (lf 270351)) (node (lf 614467) (lf 8855337980866691924032) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 115455096979538) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 1098976173398753330) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033517067) (lf 3293523) (lf 1098989367538286666) (lf 5033517067)) (node (lf 1433647) (lf 8855337958876459368472) (lf 1433647) (lf 1433647)) (node (lf 15906463885) (lf 1098983321835044876) (lf 15906463885) (lf 15906463885)) (node (lf 9224480056519836713138) (lf 945832893065134092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 12080021548) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254355) (lf 122606955462698) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255332443) (lf 7748479269057321205780) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959660571) (lf 12080930868) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 7379562419573154644020) (lf 35738221977645) (lf 35738221977645)) (node (lf 942187) (lf 122608163815484) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 1062942977796014122) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 7084369458605781860368) (lf 1564827) (lf 1564827)) (node (lf 13490495621) (lf 8043744296414825070664) (lf 13490495621) (lf 13490495621)) (node (lf 16846250155) (lf 6980100184) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 1098986069003108408) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 111056580591672) (lf 548869)) (node (lf 1564815) (lf 105562780467216) (lf 1564815) (lf 1564815)) (node (lf 47833655336967) (lf 136352864600136) (lf 47833655336967) (lf 47833655336967)) (node (lf 68726792429613) (lf 134153237332056) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476787339) (lf 3178841) (lf 1062970465587003480) (lf 11476787339)) (node (lf 11745452175) (lf 119856968712216) (lf 11745452175) (lf 11745452175)) (node (lf 129757137682628) (lf 860280997248581652) (lf 129757137682628) (lf 129757137682628)) (node (lf 68727597867061) (lf 7231970430594467725324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 134153036538004) (lf 12214255660) (lf 134153036538004) (lf 134153036538004)) (node (lf 118211661586583) (lf 1004410480452206634) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 9002857866071852417044) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 109963242962996) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1004411581708681284) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 8117414162626811232298) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3522871) (lf 134148204068920) (lf 1335443)) (node (lf 1400995) (lf 6641530511643681980440) (lf 1400995) (lf 1400995)) (node (lf 127007486173319) (lf 131956025983066) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211051) (lf 1099008066416705644) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887652997286160605188) (lf 3514795) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 32439150206995) (lf 6862999529118679597084) (lf 32439150206995) (lf 32439150206995)) (node (lf 8781650092016033906830) (lf 1004423673115541524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 945832894541742092) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 10939924496) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813337) (lf 1080973869248479276) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278219) (lf 1004413779524010034) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 1098959680724336660) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 12885450816) (lf 51131384569877) (lf 51131384569877)) (node (lf 864795044787683484) (lf 9150485880549023481910) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7047258181) (lf 1062957271447494724) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344281792) (lf 9003074050948594499626) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 103361073053756) (lf 4764852231)) (node (lf 1400875) (lf 1116976278525018136) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 122604942049292) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855513644349823500462) (lf 846753699786440716) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3285391) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273753084066) (lf 9150449837458353291292) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698602707) (lf 14965735462) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 6567806583544469602324) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 927831143905607708) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 7084360467899201519662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 122608163455032) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 6979780646) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 16643981379) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568160) (lf 8043708259921224646714) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449927719) (lf 111057050468426) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 882803390479368242) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646725) (lf 3342667) (lf 1062957271447568452) (lf 1646725)) (node (lf 4094009387) (lf 8855256894083166552088) (lf 4094009387) (lf 4094009387)) (node (lf 15772246155) (lf 105012756414476) (lf 15772246155) (lf 15772246155)) (node (lf 7718199347) (lf 9002776796880513089548) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187981) (lf 3449251) (lf 1187981) (lf 1187981)) (node (lf 3825639445) (lf 9150666010240467468316) (lf 3825639445) (lf 3825639445)) (node (lf 14832672917) (lf 14966128678) (lf 14832672917) (lf 14832672917)) (node (lf 140754200477940) (lf 882786895388934164) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48932092846101) (lf 119857706909740) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 6863008549512073887796) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 134153237332024) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 1099008059235991590) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 9297861653864642740240) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 9150548936441364922432) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 115455701016658) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 945859281344233528) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 1098989367538040888) (lf 155659)) (node (lf 2214830105) (lf 109960827043856) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768226848834) (lf 117661569302606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314407980) (lf 122610311299164) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3293529) (lf 1062970465587101788) (lf 13624500363)) (node (lf 1581231) (lf 138548666662936) (lf 1581231) (lf 1581231)) (node (lf 1062970471896088716) (lf 122605479067668) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13724918087124272316468) (lf 846753702739410956) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15944596496403) (lf 10939293740) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 900822184887795756) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 93465468461098) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 8117450179329202356244) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 1135007172595253302) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 119858847760436) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 945863686705791044) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 882798992432857130) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 882808886963765308) (lf 4630618117)) (node (lf 160532187676676) (lf 7895909108658213191704) (lf 160532187676676) (lf 160532187676676)) (node (lf 8486430125394151096454) (lf 9298276025712291807322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960495) (lf 666609714423037964) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537279629) (lf 3342691) (lf 10537279629) (lf 10537279629)) (node (lf 11289668611578937106450) (lf 9297969746852769595420) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 7583899665) (lf 1062954525352886292) (lf 7583899665) (lf 7583899665)) (node (lf 139104664461493) (lf 1098955282677694476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537345173) (lf 1116999919636250640) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 1117005965339246636) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 122607492595762) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 93464394285094) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280076) (lf 13423370312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 119858981978166) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 893029) (lf 1099000917779185732) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 97862440910898) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1171591) (lf 3260741) (lf 8707854098070271393852) (lf 1171591)) (node (lf 10994736874783114616842) (lf 7379481339386699038744) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1663051) (lf 1004400582834143244) (lf 1663051) (lf 1663051)) (node (lf 7584211049) (lf 76972793577484) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222791) (lf 3506545) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 8043681221830785957916) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 122608700391462) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 765693307493105684) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 1116982328255512604) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 9150404811357684154414) (lf 103916399648923) (lf 103916399648923)) (node (lf 191323345494044) (lf 122608834625592) (lf 191323345494044) (lf 191323345494044)) (node (lf 9445872513900345131228) (lf 103359999082534) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117288054694580748428) (lf 1135043456478969976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 9298122885732774887482) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 111063493050442) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 909824988243640370) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1646745) (lf 3260753) (lf 1062958370959065158) (lf 1646745)) (node (lf 59927477723179) (lf 7379562404179991855128) (lf 59927477723179) (lf 59927477723179)) (node (lf 129207314768011) (lf 990868890211549196) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662547) (lf 801717705391882252) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 7852236853) (lf 837765192095219756) (lf 7852236853) (lf 7852236853)) (node (lf 120960373522580) (lf 134148203995174) (lf 120960373522580) (lf 120960373522580)) (node (lf 17181909238) (lf 990873288056438804) (lf 17181909238) (lf 17181909238))) (node (node (lf 10330573028832560988180) (lf 136350381572140) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723839311931) (lf 8855256909476329340980) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 1004410481660166204) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 8707664936990316838954) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 1080943082922672144) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 136352327729216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 1062952873400696888) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 120952453791800) (lf 1204357)) (node (lf 4362346521) (lf 9150548910053085855760) (lf 4362346521) (lf 4362346521)) (node (lf 118211393167559) (lf 131955220676686) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177963) (lf 1099000919389798492) (lf 16175177963) (lf 16175177963))) (node (node (lf 24740957888523) (lf 3490139) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174817455) (lf 819740897712635932) (lf 16174817455) (lf 16174817455)) (node (lf 7449731147) (lf 1004410478975811604) (lf 7449731147) (lf 7449731147)) (node (lf 16712114419) (lf 882782498684698636) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931263069331474) (lf 734172510832263184) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123407855638) (lf 900825483422728236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 1098983323848310826) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298289549712696230074) (lf 891794095985967124) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 981886984287633466) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472891) (lf 7379562420672666271798) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925315) (lf 107758515585092) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 909820590197129258) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1155205) (lf 3277117) (lf 9002893916859104002108) (lf 1155205)) (node (lf 1315106070263595012) (lf 9297861658262689251352) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 4899528773) (lf 9298276037806919712880) (lf 4899528773) (lf 4899528773)) (node (lf 16175194343) (lf 7748299120674179547148) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973575) (lf 3260777) (lf 1140973575) (lf 1140973575)) (node (lf 102816619602099) (lf 9150404801462079504412) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728595) (lf 1098959680724262932) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 9003074034455920082956) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 837759151089598488) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023577) (lf 14630469676) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 97863514972210) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 882803388063301670) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 14362894422) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 138550679928886) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 1004423676470984774) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 7231970451485188653106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 891820484265033796) (lf 13355901063)) (node (lf 129205167055019) (lf 7084360455804573614104) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328513094792527882) (lf 882810539720867852) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194349) (lf 765688906225369100) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 3195253) (lf 1187857) (lf 1187857)) (node (lf 4094074931) (lf 9298059818845317169180) (lf 4094074931) (lf 4094074931)) (node (lf 8929206034056095482002) (lf 115461539381286) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 7231925398996240449556) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159239) (lf 100066497314860) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393243) (lf 109962840309806) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 12818513976) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 1062957271447273510) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615890572) (lf 6715299469142098378768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 138550948364346) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129454227529) (lf 1098989367538212938) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490077) (lf 1062947375842787378) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885787659) (lf 3195219) (lf 111057654448202) (lf 2885787659)) (node (lf 7315234829) (lf 9298023787849274884120) (lf 7315234829) (lf 7315234829)) (node (lf 13624713357) (lf 122604942589964) (lf 13624713357) (lf 13624713357)) (node (lf 16846315731) (lf 882782497342423052) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 3416479) (lf 5570453523) (lf 5570453523)) (node (lf 103915996995733) (lf 837768490630152236) (lf 103915996995733) (lf 103915996995733)) (node (lf 134155184144532) (lf 1004400584847409194) (lf 134155184144532) (lf 134155184144532)) (node (lf 8389615723) (lf 7231970434992514236436) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805780629) (lf 837768497676632116) (lf 10805780629) (lf 10805780629)) (node (lf 33539064438813) (lf 7896044232040197341236) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 1004423675799896124) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 93464394399786) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 6715425569931664982032) (lf 1826977) (lf 1826977)) (node (lf 15369576645) (lf 7896134315027861192776) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 120952655151192) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 990899676335603768) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 120953259130936) (lf 1335431)) (node (lf 12953329821) (lf 136349106503696) (lf 12953329821) (lf 12953329821)) (node (lf 118210990497927) (lf 9150566962934502342742) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980517101) (lf 134148204068959) (lf 16980517101) (lf 16980517101))) (node (node (lf 80999653353768227677749252) (lf 3277149) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174817425) (lf 10469343260) (lf 16174817425) (lf 16174817425)) (node (lf 1071978770998051014) (lf 1004418175557320724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662517) (lf 891789697939456012) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657363) (lf 837759150552727568) (lf 86321931657363) (lf 86321931657363)) (node (lf 135252682399922) (lf 927851479636181036) (lf 135252682399922) (lf 135252682399922)) (node (lf 1549304248486510664) (lf 860290894866645042) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 68727329366109) (lf 81370840498196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18143888187405) (lf 1135009371618508858) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557138589) (lf 9298023804341949300790) (lf 106115557138589) (lf 106115557138589)) (node (lf 8929278100447367282850) (lf 107764958167108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 990885383489945642) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 909830485801779260) (lf 13221601413)) (node (lf 56628540137479) (lf 864774695634173976) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047028807) (lf 14966128703) (lf 7047028807) (lf 7047028807)) (node (lf 16040943791) (lf 8707529812508821061644) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239495) (lf 3195245) (lf 3154239495) (lf 3154239495)) (node (lf 102816619585683) (lf 9150422815860589019164) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470404365078690807826) (lf 122606955348006) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130803) (lf 846758097832951828) (lf 16712130803) (lf 16712130803))) (node (node (lf 6641530511650192507012) (lf 810737553593761820) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 16912449580) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1098983324385181746) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 107756703383590) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914654638229) (lf 1135026963804553306) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 105565599039546) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1099000917913403462) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8707709977384637136946) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646727) (lf 3162443) (lf 107759119564868) (lf 1646727)) (node (lf 1053944579064422562) (lf 9150395792063801491480) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15772278987) (lf 909832137485139980) (lf 15772278987) (lf 15772278987)) (node (lf 7852679251) (lf 765688908372852748) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956877) (lf 3252619) (lf 9731956877) (lf 9731956877)) (node (lf 7852171315) (lf 119857237147676) (lf 7852171315) (lf 7852171315)) (node (lf 16443400389) (lf 120959097602086) (lf 16443400389) (lf 16443400389)) (node (lf 66527500640313) (lf 801722104512135188) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 105564055535660) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 131953073193006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810589) (lf 12818645048) (lf 1810589) (lf 1810589)) (node (lf 1056879) (lf 1062964968028782630) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 9150269686876188377104) (lf 778273) (lf 778273)) (node (lf 680003) (lf 9150485886046581620800) (lf 680003) (lf 680003)) (node (lf 13282160193960349040712) (lf 122609640079442) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473695) (lf 9003074055346641010738) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597722763) (lf 3342675) (lf 990907372917162066) (lf 9597722763)) (node (lf 25841409253391) (lf 9150485864056349065240) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906611397) (lf 1098955282677751820) (lf 15906611397) (lf 15906611397)) (node (lf 2007157) (lf 76971719983116) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 103366241173652) (lf 1135006070465789996) (lf 103366241173652) (lf 103366241173652)) (node (lf 48934106488855) (lf 860290894329774122) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255332411) (lf 846758099712180244) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107144219) (lf 1080962877555081268) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 105565196386356) (lf 35738221977629) (lf 35738221977629)) (node (lf 942147) (lf 1062954528037240892) (lf 942147) (lf 942147)) (node (lf 2056415) (lf 1098971775351849002) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 100065222246416) (lf 1826971) (lf 1826971)) (node (lf 1876165) (lf 117661166649416) (lf 1876165) (lf 1876165)) (node (lf 15772246187) (lf 14966128728) (lf 15772246187) (lf 15772246187)) (node (lf 3375405) (lf 108857557303352) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p37222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc62e5804d0829009601290188ddb1bc43b986ec8b131e743a7457f91821fa21f5c88112061f3206fc71f0c210096880901d0b1616242c385831aae037c00d802100e61ebc2bd857d0cbe19848088faf07d63fd42dc901b21e20094803808f010a3ddc73f802d21fa1f943d587f10ff2094419f8f43059a0c24122804d1ffe112c21885070a0a0c8a012c0df07d63fd42dc901b07f600921f5d101203a1ebc3308faf0cbe40442bf857d01be01cc01080150b4216242c38d571ab60fa489690f307d6212442887ab0f66217c3f690f71cfe0214040807f0106401c7bb8459224a149488884d709ee44747f481c505ee43240a8911ea25f2154424512da1ee39fc1f48485224b44042de50f787d2440487b85bc8f5f1ebc80d85b91fea0f6406f85a121e6442442487ab115243dc73f80850106401c7bb85ef0b0217147a150f78b42440480e80df0b723fd4879910910a21ecc3f691110042162c2c391251eee08cc11a8273059e0b7c7f490f71f5d449642887b30fda16e48778ff4a23f05dc105510987b20faa3d7c60301be44042d090f10b7a1ebc1ee85eb004a112c7ff86510b86183485ec581117a23bc45440258bd600923d7d0071e86037c0428e7f005a023c7bb85ed0c0644042de90f1003616842c485830b8a08cc3f287ab115216041ed8fff0896118421740dfa20240742d0858b0b1242f4892911f1fea16e401d901b0052037c7768031225a3d0c2e291090fca1fac3d587af115223648949017225e0f742f58580a25f11cc803512d8cbe198480881091f5d44a638f869081bf440480e90bd224a162c2c4911f1fea00ec01480fd1f5e19842d085b9203644a46ab8d5b225639fc118827501be3fa2895c02d04ee08da894c7eb0f5e2364348871f09ce405a893c5eb0c1944962c5858905e60b7c7768faf224700e4890c0fd0051447e88f87ed0f66214401a83d90b4211141f8511f806a168411a511d85de099c11b511b87b20fca88cc22102f1444e10d817881bf42ec0e280f901be02ca85ed113005a39fc888901b217a44647f451118b7200d47fa50bda2223ddc88980531ffe170c7a18043003a09bc2f68003220240742d0858b0b0e0bbc11887e50f561fc43fc8811048a094485e8309067e0b347d75111a226440480e85a1006a0bbc7fa85b92036444413a823087df0fbc3089117909a230646f88c0a227444c88491171fe94466028804f0026355c6ad9118a177070c85d511981ce02cc0e181bb0415445e028804f003a004c880901d0b42162c2c38d571ab608d416782f305de0b7c7768fe91f5e0b2c1a6834f1eee082c8778177037e432473f5109a20240742d0858b0b0a16e480d8233046a09ac13a82df22123dda889c01d0086014c7ff91131fea16e480d87e50f5622a43fc87f11e86170c1ed9101203a16842c58587048a0c248888f770bda09ac2c086611f5e0b3419f825100ee01f488ace7f08ee401a889c7ed0f6621441ed85a108760fc2888c5850b16014c7ff85c31e861f943d587f10086090c13e8260a20f1c843485101a20216ec7fa80350b42441c119510f843608841d35107a20e16ec7fa80350b6e406c2d0858b0b0a09dc13582751cfe3ddc7f48263069a3ebc11a82dd1dda443601e81c52217039c059510984c63fa41a68faea20f16ec7fa803507b2168488390f307dd441e2db901b21e216ec7fa80350b42441642887b322071fb411951018fda1ecc42885bb1fea00d41ec85a107e543fe3d788d90d2143f62d08232a1f709443fc87ab10920fca87cc6cf02b60c8287bc34d059543d642f88ef109143ce2229018804b16e480d90f1203216842c1807307ba1944012860d216e115a878c26b04ee3ddc0418e7e804b009400d8493092a10bc7ff50ef805e09a42da8232a1db05dc0ba820aa1d716c401983f2a1d303c408d50e78b660bcc11b50e58d9e056c28850e3823643863f587c7918e1f1a86fc1ed112623dc3ee50dd814212b430650db90be23bc3dc50d982e21b94475c7d1114e23aa309c7090a7d183e04180b28aeb184c2ba860ea1af17ac30850d58d1e15ec2f050d38af2177a864c13f004203e485dc0e9016503e607d80f904151d662e290cd0bc243243f844a38c8a128a3abc7570ee21d62853c22905f6429a003c007000642ea3fbc57109451ede3db87f6a1a31fd442dc8a510b5433e477885e90ab1eac42a50cd8002432e2e28242a17b001416d90bca19323bc45850c791de1fe2862c85710c1430e0a8820a90f71ebc43d50c1800e000485fc5c3082522ce2f087ad8f5a22ca85ec3410cc20ad240bc7af102d215e3d68856a17717ac22b50b990c6237c43c47f38fe623c440950b790be23bc45e50b591e21fca859c8ef0fe1205640a87fb91be1fea858c15502b200a2857c15702a600a2856c14d029600a2855c709031a14fa854c56d08ba128a0f4c1e903c61bec1a5872d173b20ac48188f2879b0ed41e64a7580b201840144a6981360372530ca6914ea0cd41948a6094eb29a45ce832714e929a61998325066229a2853c0fd0ce20b22852c1f103f2074a851c1f303f6074a850c2ef204542762249032a12f426484e9096a13f39ac16f8e92a13b0ba41688fc0a1330b8c84c509b8ef21dc40c58360a12f425c84cc2ef05ae3ed284bcfa905be3fc284acfed0ca23fba1f6c3d907d9) (ReplayFast.packedGroup 6 0xd2a8d8ce5f04ee3e728d7c69b0e9d46b61fa84eca3570afc18e51a987ea122a8d3c14f0645469620c859ea34745ec1e651a1828a05c28cfc793079946760c68540a337062c1d4519982fe151c37c852ea32f11742a051958b5e464e13b912b232315fc308518f843604bc0e7518d88c202428c5c45d094507a637d872d03d223cc4028282a31311748c3c1970e2a15028c2c4170941460e20b84a523031e0c289517f8f320f328bec3f5092145ee3e18842a2f31884356874ea2ef05fc0d75161819245d289ec75b0799234642288d08fa31f44421513190f6213a894c6f90a59447605781cea1fb00a4873c12302f14326043808f0fed42fe027805104151f863d887e0a17707b44564a69815600a2484c6390cb5241e20b8512920b042433d82ca9207234c39849018452458247bc03d21910fbe1ec83ee91eb16ac89440df8b56037a478c21114d11ece38387b2850b0eec14248ef876a44c21f9c3d907e5239e019913c91bf17bc87e485f8ace217a46cc3db217d233601890e6914f16cc88e48a5806e42ea3d7c0330f5d225e36086e6879f0ed41e7428387760a0a22dc3dd08b5103e1ed840e882b0f6c20a431987720c6222bc3dd08ad0c561dc8314868f0edc1a343cb876a0f2a1e4c3b507910f1e1da83c6908f00cc1f644c187be1302208c3db0821104e1ed8412897b0f7c25e44c587be131225fc3df097d14be2b3852e8fb7211c3ed4845908e211241ac8471069209e4238826901f211c40741ed914e07b23ebc8a70fad20e645388968f87229c3e147d1914e1f42008c83900211fbe41c87ee8f8320e43e0481b9072206a3d8c8a50f61228645288a0911f22944474871914a21c23dfc8a50f7d21f6452887c91972334465480b919a202a401c8cd100519a647386689107239c44148d391ee23d2449c8f7112520b647b882c900323dc40048ab920622aa3dac9030f69220648188809057240c415481f9206207a463c8c711b1227e463889e911b231c4464837918e20da414c8c71051227646f889c90db237c436486391be218a3ddc8df0f752226478888890d723c443548a991de22a23d4c8ef0f5121d647788748edf24243b748af920a1dba456c9070edd22ae480876e8cd3234c334458191561602454c8a90b011f8e45785808fc322b42c041ed8fc207b23efc7df03d91f6e3f181ec8f6b1f6c0f640118f6a00423d8c7b100211ea63d4801086930edc1a4434b876e0d2a296c5670a5914062b485008a0715a4281445587ba115222cc3dd08b1114e1ee845289870f7c261516d844e45b28b3c3bf22cd184e2b68612a2bb0ef48ae51478ade451a5e0c2271781457e1df915ea2b302bc8ac51438bde450a87bc67b21ed43ae1ec90eaa25716bc89547f9876e1fe2378c3db0de142ae2ad90aa851b0f0c14644a78ae2129a12ec22704b90986113826084bf089c12f453b8ada14ea238c3e508e112862b884a0893f15c424f44a58ae2129218fc3c1063d0c8e1e0832286cb0efc1b2435f877e0d7a1aec3bf06b9098e1138262858b08a416242c984520b2226bc3e709ad10c61f184308a2b15bc28a45138ade144a288c56f0a210c761e0831c86430f0419042cd84520b32163c229058d0b2e11482ca84cb089c132443387c610ca217c3e3085d10ae1f1842a885b0f8c216450d8ade1432287c56f0a1d0f5e1de83d6a2eb18e485445438ada150a29fc56d0a7d14f62b6853c8a8315b42a05153844e454a872c56f21c9075e11481d6a1f30f0487c47cf91ce1f3a3eec7dd03d945ce2c786b4910b229c442482391ce208a8b7d16f0d1d45c634783f122df214446d516d850e021c130461b8f92236a30ac6150c36167a067c0cf019600a21f8c3d907e145ae384855b0ea545a6109836d02fa06b23ecc8470fb1459e385835ea2cb18dc31a859e97cf0f040a7831c91cb239c4724b138ee61dec3a74abf87b200cc08c913b07e12a865898ac7157e0dac5504bcd97ce0db45e64bc187ca17fc2cf4b1397822c6c1b68b12a2c700f43074361877e0d823fec8390ff94586166802904aa064c1b14bc186ee0e0c5e0515f8e160d823d9c79d0f6545763cf83d6a2b70ef411083a107ad0a1605c8284a2b308741ce856322a90d8e1df8362a2af0efc3858362a2ab062c0e951538bfe023c13151518f1e1a1c395514f8b4e17828a6c6430c7e167a8a5c4fb0a4143ee03b8250970709c487d4b71943e026c5714a5f8a3a2ffa52bc51b0a32301a52aca6114aa295c5b4833716e1295e195832f170529565308a5f14aa0cb452b51498ef61dc4377514782a214428a2c02f07e5450e03e825087e716b41f950fb8b5a17b41ec8077005e43ea428c8a510a14506078803105e6439c87081188f9322943e4513f8b6e1d2435a513d87b2069487587af2277214c3e5c8390f9544e62c6858f0e2d44de3c0877d051944d63cf8754a26718b41dd80b9050544c63c983caa25b16ac3908610a24b431c3f2511f90221f12888c7050f361e32880c3e30ae215bc21950fd80fa093a408c8ef102143de08484d6862f0ee418b50f18ade42c401481870415404641d8805920620123eac8f70fa91c1638387050b3d217e0bf852e894715c406984a28ff31c0c0c283488fe30efc38987b38c6a1e320ebc67b02120b220eac1d503de075a3d7c2e101de046a3d5c5a90469)) (q (ReplayFast.packedGroup 6 0x1fb442892cca59f00d41f652cd998a1de43c38cdb259a33b437586db17254b3666d92c51726138c1f88cd70a2e4b2e33380f709814b260b38118a58f0f041de8cc514aa4b163bc87870ddd2dae5b58a5906562df2961c7790f0e1baa95bc3bf07820ef416382c5249219c40768c8319da0bcc01885b3046a1fb43f587c9118e046495b815f0da6295466252c1846e4afe34792bd918e1faa95dcce904ee311295cc74907514ade1df83c1058e1974338868f19d94ad61df83c101da03bc1628cc0a56704d40bc45018a361402958c38111dd4abe6028bfb095a283a956c035220a4422955c03500623b328f6c67923d94aa637d872ca54f00c411752a58d361ab48a652a3815e08740e952a1888e453a94fc1970e2a14fa062c79b0d461baa061c0c3018a00a28bdd17b079d4a760be86fb06914a6e2dc8622a5330e3c12491de8a03051435c8500915f20b445752978f564a563f787e2a52719fc1825291a15e00a415c832086330cbc0a186bb06314a3e94790250db6424a947c6d70dbe40a2946ca5f151a29ec28b8a8494bf295c52f8c22a50f2cf4592851d14894a160d381a91c712f1e37d86f9178d4a063028730a4eb056c28a4103820e040c1055271898e1432936c129005148a60c58399039947261df818b041546d60c58362a243063423185409437157c0588401092127262af91c5249a00a2497c92f236a49d49458563250e49c44e489c514361c2c1ce818b22be1d543ab86710eea12943fb841908be4a3a50dd1b524ea4a3450f928b239230a44978bd5030a286c1b391212451286e8da9275125e4a2c50d91218c8a4a042514a1ba36a49d494591c9167a4a3450f9285140b087c8ae492fa51a46d493a928b23922cf40f980cd01a2034c5b0862d125e27144e48a0524da4a12502c1fb0ac64482497c1f303f602d42b1892d125e286c9488a0522430e74890915ea523092438181850506201c41691b3069628241b3915ca51f1ab42cf5275a36a30c4148928f015e49d290bc2610c7a485a938d1b524e24a2c946928f983212a40368c06a51b46d4618528b9862287c2568c18a513191406984a4a50f287c61884af180d4a165f78bd518520dac0c29228a47b06248c6c0cd231944860f990a303a202c48904149829248f28d9c36b049246ca939c0ab08c21222938d27324e2191406984a3094a0f9423c846125060e740ea818b22be03f41148053027200a2941c4a301a61914940d153051949fe0df80f8a4fb0b3c9249096a4e349cc8da927124eb49d48da829900d247246188bef167a2d845ea8c29151a1e64124836b0e06061410b927b86960f3493cc82d107949d68da9159073a0a842b19154a4e749d493952778106200a93ac47d094549ce8da80af24e30a84937c21f24db0e8c8ae5221a4420fc2401c5f704c11ffe316836b049209ec3ff8803100a210414181dd22fd46d614e91b4a023404414151fd873a47f2935c2df1efd47262ab91c8a36b0a6c149879d143e2fbc59e8b61043202e49358c190c3e158c32d87830efa1d541b3839d074a2f545c9824923d6201c402882d10760f341e3875b06620c941a38a8d176a0a8c8da526b8f3a18e4934475f84920dac13d87ff10062014420875ea4d3187c32d475f85061d7c1e65267943e30642558c06a4cb062c8af5263864a2802914cbd5167a2d848d2c703245145e61fa855d0e1211748cb91790a76121c0fd84cd0c324694250526182921af40f68825062d497e09181330051497601b80b2a4b7131c28852598b6e1ad292bc4cf09dd49562fe8262a4a71be4396522ba45606b2928c03900e1493e0a9831ca49b061c09381cea4970a943fc524981fa0b12923c15b0a2549160a8851283d309240f4523ba476131c3bd853ea4870f9c1f2853ca45309248999229069549061249132a47f19c489f4a69831607420a6c55f03f205340a5918f238a29a291ec6bd062d48ee263853d0a221194858523988ca06542a050fd80b6018c85690fca46f007409f523388ba48ca91ac1490d7a42ea919c7710eea48c62a0922f83f61fda916c7d9035d46262a89188a4571f5c4195229905a201a913c03d016548960fd8540a44702843e08852a443178490fc7ad109547be1df91eea43b00e485f8028a43712dc27752198f9e20fc1e752178bfe1fda90ac5cf0861484e30f87550efa196a8cbc709232d48462fb829104c1483e0a78178a41b105c226520b89d61242904c3cd035e1f5c42152078aba1242902d1bf07e1480e33a86d0a403061c0c48a74a3bb05f48ee51ff830e062401451dd86f647728fec18b22ad47ee0c3812703a147e63b9877b0ea947de052861123eb1f0446251f3a2d6138c0e851f18d8e1e328f7c70f06c247b633a878ca3d718cc1415155843e45528f4c5e123cf1eb43f351e58fca198445451e38e260d8a8f0c38f1d21467e1c3919ea3bf05f48eec6fb0695476e0eb8360a3b317dc12f50c38ade430a8ebc79323a547561fa8486a3a70f3439691d191a620f2095c12b023e00a28e7c249069547368ba845d01a2033429e91cb899e00a28e4c709238f06348cb51c5816204e40e751c38f5a22fa8e0c235237f1fbc42951bd87961f440b851bba15e0c8a8dcc7150a8546de2638542a36b053c19042c38e1e063c16183648fab1f543ee47d98fb223fa8d9c1850e06) (q (ReplayFast.packedGroup 6 0x1f8c3d485e700e609929b5c3bf077a2bdc57c836d15293126133827518924b9c63c536986160cf29b3c26725da33ca9b2c36f15f14d8e42288eca6c31b4c2f0535f856a206c3f153598f2e1b8c4768845079d4d4e0cd83a680f701ec0228010a23f0bf41d54aa5877e0f041de8b6716d20db45524e23a23e0aca6b3c2410af60aca453c2a3114e16d42d985af18ae4c346d58da5059e0be417d934b1a9235b464a8d03006237bc13392a70fda1f2408c81671b29229e9a988a71c464d646548d6705e600d411a87ed10a243aa6b3d2f31bca03c401a83bf0782387433882cd1ace005c00e82350fda1f24428811907e2057c21a8070a6bb17b43064d67877e0f0416782e7058e19c46b35117a236445c306535b8ce20be416353599c46039c6394def81da37ba9abc4431aad4d4e7118d9ea6470bcc9865309833602ca883c65f220d229e71188a71b3d33b611d824d1151229e1e083bf24920b3c01a88a719da2372453c3c1077e492416793210cba429c4538c7d18a21a3c36d8c66914f0f041df924905ee4c842ca90a726464c2470e88a719f21b6c68448a79af200d49a888a6a6130efc1e19308a6470f048538035077e492416793210cba08d43f6885107e21a3c2218e069c470efc1e09323006a388c92482cf26a54d3e36c868e9c474c8c7118c41006a037c2e2844507e2212c3d6934f0bbd388e9918e2326ab00d49a9c7ab0fda214497b4e23a64600d497983bf07820f0c1de82cf05e60bb416282c70042165433882651a2e36049a8823304d60ea4711874d09e94d463f6885122354c8e15183bf07824c8c1679249261a0bcc64a5323a5e6363c1ef8c5701be17141df83c107864c8c1629249058e008464a865d0b2a00c413287ab1a061f9445485ed0bde369423e8d88a647315c9a887ab046200c464a92ed05ee4c8a9a8cc570fce1eb406f85c5269e177c2248d94a69f19249a6c3c3077a039c150534b877e0f0c2fb9308a69309dc11953478a4e11629a2c2cf0f554d0e11893418afe183299dc5c30ca24cea99fc0a50a8e435a99ec3c3077a0a8299dc43f0bbd4ce662b82691a054cde36f85e0a5ff01e422b4dcf8bda17ac68692ff1b9d43161a08814a183125400390c52181317e62492ff18bd4cd62e185dea66717b48e1c5a30b8610fc32885df23861832998d0c508ad4cbe38f83eea6031c9498049e9865627a2996cb97065e2f7a6f7c0f1077e0f0497982cd0ce237ba995c07700f2340c97f8d88a6530ba411a5327865e0cdc58153258b5216d46cf53239a06099c6b65321877e0f0498fc0fd059905b6475816ca63b03bc08c531b8db22e4a98cc5950d694c5e3a492cca62b479c2ee5313806a4c469028234a61f09ac119530d877e0f046d592e31a454c2e17c8d6ca613020c132530780ee0282982c7ad0bbd4c0e3f78232a5ff0efc1e192df8bfe023c13252d3910a22b295ed1e70bbd4aee2f688a8a56b1a3c95e87aaa3d317bc22b50e18fca08d265dc5a505c232ea674c4150982338e43d885899bf16a48f487aa99af16cc16f823499a7146c50a4ccd8ad603040f64cc993ae0cb44ec4cc181de0b748704cbb8cc24bd2641c7b10fd931166228c831c0e1b646fd4c838dbe1b6c70e4c459aae357c36b8d6681bf4bfc66680df005a31142418ce90b5e4b7c6648c83219e22f4981861099074bfc66680df005a31142418ce925be338c23b8cd30006337c6608cd71905037e97f8ccd077e0f0c06f8ce9090611d46228cd3256a4c142f385ef04be32ea95acc4525764bfc6668cc119064ad416782370b664b4a982c07925fe33346718cdf1982320c3f290cf19af116429384e119ad4aee95d82691975037e97f8ccd256a0b3c06f8c4508ee334c664930126074aec1358cbaa60316bc11b857f21ad33266718cdf1982320c95a871f1991037e96f85af19c6337c6608c83256a0b3c13b912b0fd2230430880df19931c9466452ff806a16d495a82cf25d3470488d4ced8fde08d2671d2b5059e4ba497f8ccd0b6a00d411b87ed10a2338a664ccc905fa33b297fccc109ce320a86ec7e50fda1fa486787bf1182437422b4ce387e2111467152fd8fda1efc05252fb8b5200d42239205046d103e2e1840ea5f3014c2184cc580fa17bc22c4cc18062330495a82cf198a4be2974c3bf077a4ba495d8cc9197609ac1348ce9188a1d340e583aca5f300c497c85a919c54be695a8cdb859e08d2662c7ed0f92331466d8118a5ef11141f852f58dae1a3a95dd2ed25ce4aea66dc16719b5330607880ef19ae3304979c3bf07824bc6084867b05994bbe11a90ff0fd54b7e2f692df19754b7696e80a0902b000c0028251102a0ad2974c27504ce4ba2976c3bf07864b1a975cb1b06562c22974cce919764b9e1df83c323b1186e08c861b0d1d4b960e283a6a5c719c416352e180ee029296fc3bf0786179c2f58265011e334a95bc3410bda43ea95ad2b719824ad41688cc4a5bb1eec3f452db839a068c96acaa9154e0dbc55752cd877e0ef41d452c781060972870c11921c21eaa95ad2c7256a333496692d517254b66018811925af438411a52d5998a080c0fa8cdb02f21b6c969c4eb19d94b36101877903ea1e1c0bc84eb0dd54ad6963815f0b6a00d411a87ed0f924b3464192b502314b4621d85c3229d4b3695b8cc10b6a00d411a87e510ea) (ReplayFast.packedGroup 6 0x17ac2d58dbb085610b42df80430fc145462b7856d21ee137469c82e11959339e2b7856d097219846f490f71a7113f627e8e210f0a1ddc3738a8d0a471b6c6b044fd9b464ecc2af93c50a8a2eb461f85650ada15c433f84e909b632b46f4803301e213ec27e8dbb19ce28c49cd88471092214c42790b30f96223408c838d15062a1c29186f922a14e6e2b78571273545463c7915111f223cc47288ab0dc218cc2e393c9865209029e3c56d150d4f169d9855d151d47468e88728a7870d341d453c182764eda9dfd2d702254ef62b7856d273d4eee2b7856d0ae210ac216858d003611c29dcc021003a03f48808d390b1a4db423885271ba54ed61a683a6a7671ddc3c293b30dd238846b08a8d0db637fa9d9ce0f0ada4ecc52d93b50d624ede5188a870a8e2a3a9dad3b314b635840fb81ff276a04ec0e853b5840a1e1417c839f064229c4532832d0d562a329d9cd61040a1e1417382d1195a4ec669c93af8646429a9d6c4fb1b752eb62b78bad15094eae10281f709ce05e28f5c0c123d52eb610281f702f204d46b0856f171a08143bb856f0f0a1bbc611832906462eb29d4d13b02292226444884aa02303043199010a4971c0c457924aa74f15bc2b68c1c87931e641e453a3a3a21caa52fc6d30ade297a62ecc7718d64e8c62e8c76a74b03fc26b52d1918e22da62ecc5d0b4e4b4445c885122114e8e36f8c52a743146c5c6539f87ce43da9cec2f3046931762b78571086a10ec9cc8c5ca5a3169c2b7857125a2317462385c50bc24e6e21a939980a610b29cbc715032e0d8a8e9c7930df2474a88bc5eb0b5a445a332c6650df60ad29cac39b22bd4e4e3d086eea72344249c7d21f0bbd4e3622385a7266d334e6698a1ea5eb169497a538b867e098a9c4c04d04854e161498260a68f01e49a3537b84ee23329bbc82d06914dbe2be84c2a6cf437413b85af0465440e3df9102a1bb01e42f590dc9a7709cc69d53578b2a098a9a8c34d22a521f643e8818a61f1e8437392b98f06196a93ac4c10016105287dc2ef04e608da6cac6d70a3d360617881a321d1359e2d482329a770bb40d190e3046d34c636b85da9a53168c99d8d1fa3ce08ca68bc079014133ce2f58cb58ca21832657c34d0595324603c85eb08ad322e2f6827121f5321e385875098db19442ef4c638f960462624c77b0ee61abc3a84c418d9e49d25f4c05308652f3601a8236902b03dc16b82b51ace08da182c8150aee08c43f290c710220c1240ac2b1102a205c3f5822e96ef31345bb82d718aa2a946368bcd09c6318a5e6c5b5006a4d445e6936d179f44c488d4bcd859e0b5c62a931718f216d401a8527261e317a5bbc5b5006a037c2718c630cce03dc628830b26f52d566b38234954b0bf41df83bd03924dba182c2b1055e15f40078250855b229c6ca8c87055a2a9418282d705ba3242182c5b5006a0c1411a87ed10a20fc42218d74860b2a942da803501be08d43f6885107e22d54182830b26ad2da622184451bf52d5601a85b5046a1fb442883f10f921f943f78aa516aa110c6504b5587b203bc08d8119034e2d542218df496ab1ac4355881104061e1c1e183bd09b614445b48ddb0cce0ad4159834106f60db46848b4716a92da61df83bd0a3a14645e64aa58b6a00d41018787077a322c68f82ed046a1fb43e4885107e22a9435586b116d22ddc0d3837b06da34c45fa84db0a2234b428b8be896ef322c0fa81fd023604740788d2909b60744696851d15c52da668f8c8b077e07d40fe8b69023603c469484db03a22af25b4c203077e1e1c1de81a71a62136c5df8d290a2234b41c380f116d22f3a552c203077e1e1c1de8aa5034e34c426d8d290a2234b40788cf316ee2da628c8118954b4e1468d4305877e07d40fe83c1077a2a92156c5b5006a0efc0fa81fd07820ef41828caf18820ab468f9367046a1fb43e48c49154b2a945b38b6903a215841b78b72989332d468f83bd189233ce1b68b7e9893322c1de811d18922dfa65ac3bf15ed31261958d1a855b16d401a83d9077e312465a8d8101de08d43f287ed0fde1f2408d8b7903362a941a082ad1a2d312667986610b6a00d406f80ef189208d43f2881105660c2c6a24c4981de19842da80351a7608d2620ccaf0b6a00d46268c4118aa312463e80ef046e198469dc7e50fda1fac40887c9118e0ad43d7837b0d21321e6ca88a7190e0c0c65793830fd6231c3f687c90b6a00d41df83c1077a34ec1d383a903361c6408d811d01de057c69f8d1b14aa1b4c3494c878b6a00d41df83bd26ee4bb49c382cf2572321a9c3c5b525d300d49745385823a059c69653838b6a4e0601a8234a6ef31346208c5101de0b7411a87ed0f9204640b38c669a7732bc679d355195132be9bb8c8b05e634fa643cc87195e0b7469d4c878b6a00d488d88530fde33cc643826b26e933ce16e8cf304d64dca6cac8a71a46365464a537f861635226cacd9500620b740779325046a1fb43e4811902ce35229bec5b30cc24dee11a82b31acf20443f247f39ace1f9411a85770ae60acc3f982409acf42cc4088d66a6f3467c3da883aa413084c90453558b6a4d529bbc2df05ba32d29b6c0f726d94dd62da803504654dce2da803526e3441488d536f8e960eaa9b6c66709852d1e06f83bf07864db2156c0df077e0f0c1de82ad06da2d1c9b6c23b0472)))) (q (q (ReplayFast.packedGroup 6 0x1ac1fa8a5680d7388403d8da31bfe1e143bb86e700d613f46e9877f0ade11cc23a8e0f1c361d3c38f8c2489fb101c6dd800709fa383c26c8de909f612542b7857118260fd452f44fd800e149c6f484e1097332b4206c1671ac101ee01a8e2100f6148c6ff407b9c4201ec32f85b12236213c463868f1c420ba46b0413383920ec203dc06b1c4216c488d884f118e21244088853000e30fc2b785650ada37a41f390f71a72198403d8cad09ba37fc09982df0d1d04ce7078e210cc2001c28d82df0ade1a445c6854702762b6a03dc6610f9616c41ec82e10f5e03bc348868f041e05fc33282b50566151c296837b0286225444c8823106a1f6c18c807b23bd01ae00387770f0a15b46ff86e7185215bc2b6851b1839001e2068dd3026617ac0038da300d6383c25c8de90a4e218c27e8e210cbe130c007800508b243d41f944fd897237a40358e0f081a374c29380071b4604cc431936d1a7213f465682fb1759218e2f5887910f6218c427845900060fca5d6c4fd195a001c6d1806b1c1e12e46f4840d1ba6149c09985ad0bd600d41f98849109a433c43a88c108b24db403e8d391a2219c407e82cb069a35f439282750c2113f60038da3097237a4099803301e20fcc42987cb02320b9c6b044b98266001c6d1856f0ada0f9c87b8d39097232b401980ef27960fca25cc56f0ada0f9c87b8d3900d6383c09980071b4616b427e812309c6135c7108dff0cba1c7c90d9109109e231c16f869080d701ac6f484dd19ce32b2035c40d1ba64f4c4248133000e368c2d685eb07ba2eb40358cad09d2388432f88a90b7e4eb2035c4b9001e000c9e988530f9604540cd840d1ba601f4688807918ee13f45d6856f0ae237fc27d80371b76014c216806b0c1d12e69e98849219e04cc2068dd30bd6116425c8cad19ce4f446f44ce7800e368c01993d310a61f2c2b7856d07ce43dc26d8d3919ce388225cc40d1ba604cc2f580071b464f4c42490cf08b216b41ee8bad09ba37a46ff84b909f64f32880c05322014f4e09980071b4616b49e953d18266001c6d185ad175a12e49e8884927a74ec488453d18266001c6d185ad081a374c2f583dd219e115c24a93cd9b76014c88085bf1151001e0038de9175a37fc27d84071b7523d62f5852708a5001e09993d31c4216ac1f0840d1ba617ac1ee8bad0ade15b487b84e11a7232b433080ef05c2136470788f5080e235446d8dbb219e22a43e48409000e0462203c56f0ae24f42099ce1b080e31dc09984831b4504ce09993b1a43637fa099c3e9080e31dc70d856f0ada04cc656803327620f9c87b8d3901de4f2c42353b1890a13ba099c133081a374c102878509d2138c7078de90a4e00d49d84133880e31dc70d8133090a383a90dd39b087236ea099c5451c42101c63b8e1b0906368c2d8921b006a446c42788c702660b7c69c8295a77a13b2099ce1b080e31dc27e8135026604bc2068dd30ada0a5469c93bd1bd2149c5c742958efe07fc15186610d221c643918d7d07620ebc1b2808310060a54307521b9b4638842b7856d195a13d401990eb07ce43dc4298d390f96339e07782e10231101e67393d31b4600bc2068dd3279a383c03c83dd175a15bc2b6921b1bd20f9c87b84e31a7232b407781a5022a1f143e387a9109e0fb49cd84071b75486e9e693d31b4600bc2068dd31c1e2eb410287850a4e486c6ff84fb1b764e6c9d8c3ed109221d49b693b0a7a72eb42b7857109be37a46ff84fb1b764f46029844b08594f3627484fd22a308140fb817899cf386c6738e0f22a238842068dd300f213f45d687770f0a15b409a84e709ba368c6f48dff0dce00bc2d8911b10924f3425d93d1185215b4343855d18554f462b68b8ea79b15c42b78bad09f636ec2068dd307ba13f43d4804300de10b28a8ce210ade15b4656802b279a0f9c87b84d922a234e46d180ef18c643aa9e6c47f09e5339e673802b005e32b49e68da299cf388427e87770ade1e142b68ce7279a4f446f483e721ee34e409a8dff0dce0b7c2918b92a7a3151425b84eca79f163c16453cd881a374c5d684e11bd2149c3bb87850ada37fc3738c2925af0fd428b8c0299cf32b40d285b305e64b5c08e48e7a23646fc5e6440d8ade15b42b893c71a22339c6f4840d195a138407f8da309ae37fc2c7859508e2006c042910118ee36ec21c8269089a2c92206d3cd18ee15bc2b683e519ce37a487b8d390ae2103470d85f508ea11e42388da31c1e008447384d70cde3882206d3cd18ee00ac9e38d1100ee15bc2b683e519ce37a487b8d3901de09c42068da308e6383c0d280a50f7a1f1c08a440da79a31dc015856f0ada0f946738de921ee34e4077857107b21034238802109ae19bc710914505c2318e6318852881b16b41ec93c71a2217b49e68c77005601dc2b7856d07ca339c6f490f71a7203bc5d6858d0b2a135c00e91451706440442488531b761ea43e5840d02320aa445453cd8ade15b41f28ce71bd243dc69c80ef08fa386c23b8da30b5a00cc88d93cb90a61f2c16e8118a75b15bc2b88dff17d24eb29e3c56d0ae24f1604785ff08e14ece33882ca99cf13f45d68dff09f636ec03793ba89fb13f46ff47e1803602ca27ed3b3175a15bc2b884fd07c2139c27284d9090211fc23983f5195a38849e38de918ee386c6e98ce707be12ec27d802b00f2) (ReplayFast.packedGroup 6 0x382c40d885f2541130e42788c710a61fbc00385a909ba1ddc3c286e9268a32146b984c31a8d32160e4874d075e206c5c982e905be33f41a68d1c98ef001c27385a909ba364c2748daf1b32197c36b92b505d2353244ac06b112a02da609c5f704c5225626e84e9005a001c2d484e7112a4dc46d74895805a001c2d49371000e304c2738d931a4a03dc33382df09721f9440882b3112a333a61fc5ef1151304e27484e7000e16a401682330fd6231c3f68851277a446c2d48daf1b263534261c65f05d24d3a05bc06b000e327405b84c3192e169c017843b07e2212442a849508263212261c0070eee1e1460984e51972329437386d709b2130c27d8c9e982711046524bf98dae329243fc09b165902de64c80b7080e325a05bc007194a2eb42d3802f088e0fc442587ad271a323a035c0b700d621fc27b4bad8b8a321243fccb9000e1ddc3c28ca50dce1b5c5d683ef8882101c64c406b816e0fbc0358c1310fe138400387770f0a1b9c5fc84e1187e149c5d68441080e36c261fc56d18512fe62b68ddf0a4e30a243fc3ef016e01ac60984e1000e21fc36b8ddf0a4e15b42b883f5187e2fe424a84071b6930fe0038407087e36d243fc56f0ada382c6f9852725ae307240dc87f1036382a609c0071bb230fc60986d71b9130fe3bb87850dcd304e0038dc9179b11245d6c3f5180d2e0e2e28cd4966b15f42bc9274897712ec20587a894bf15e42f048b38b8a333a44cc8b311ad22561858d4c90ff1b6436b8d5a90bf1714678481b8dbe35aa332c56f0ada4e921f9c0fd05950fbe05b80071c2e16941f783f30cca367488d884b0f5a37e436b92a08ccb001c70b87770f0a13846f186e71bf21b5c33284410a59199626184fb0a5b101c6db44c38ade0fd460043f387de0004002802f1b3a13842038de31bf236dc32f84fb088233a21f7c5c519c1043e2fb8622816f024c00381f703fe02dc6538c9d039e01e40878cb307de130c29684df192e169c017911b1092214c3e080a503520fcc649452d994e327c293856d166d130e03c82cf098621d42d4802d09721fb43df8851014a446c0d48c971926137c17c8523993e103464644c3859e1f9425cc5a9005a08da1f7c0b7194e327404981f703fe073c0878cb3000e12e43f283ef059e00b43d543ef994e024c0fb81ff039e043c659800709861d241d7833f07de327c2918c8d069a09a464445238a4e03dc333936d10fe206c15a84fd85a2323a25cc4b9098709cc64944b990ea024c0fb81ff039e327465383f305f2323424484df193e1036293936c87e71d2443a90cf075e0fbc64f8527268e4db42f78c8d069a32221f7c7490b6e1dfc2b781ff0ada0f9c87b84df0cde0d9464b8ca5227e089c2fb85a7005e446c22386d30b3e188c42585bf0c921eb42ed410f80f2001c2d185eb07de327c26f8c97005e446c4248853109a433c3e088c108b209dc08743ef8bd60f740038527268e2194867887b109222f49b69145191a325c2dd83ef191209dc2d190d70e321c94649834d05f20eba1f7c671000e168c3bb878504e2435c38c872519260be437786b482c319c407e82fb0595043e03c933e816f13ac035407b8b5201ec88d4097888e37e203dc02d0b524412035c0930911001e03584fd00f631dc1f98007195a13a41348d11278e1222003c007016e01ec0fb81ff0ada04340b083ee800f0fcc05b84fd1b4601ec63b802f00d6001c04b85b504d2446c6888849278e433c43a8dd308b215f424484e909b632b46f4810f09850fce27e8da30b6a37fc90d92ac87df073c56f41658b6a2f3205bc0b71c1e05860358dff081a001a05bc4fd1b4601ec63b802f097202dc1f688530f9601ac2b7856d0a4e37a41f390f709c634e465680ef034a0b7408d40b7897213f46d1807b18ee00bc035856f0ada15c46e993c71a2201dc05b8de909c619bc26d8cad09ae383c0d2802107da11c442985f50f82386c13880a4816f01ec63b8dd3278e344403b84fd1b4600bc1ec806b000e30fc2b283ef1c1e13a46568dff02ca058407884791c360fcc42488530f521f0403b802f04e22e0c05280a1030a1c0c42f80b721bd0fbe03d8c77278e344403b84b909fa368c01783ed10a61f042918cad0a5a386c2d682710bda02942a383ee8a5b01ec63b93c71a2201dc27e8da3005e01ac003815f0ada15c42fa826908e2029400a8021033606a409f82fd1af9148e03d8c7709fa368c01781a504d24b8225cc4fd2762368a03dcdff00d6001c03d8e0f081b13a425c407b89fa368c035800702be15b42b885231092214c43a87ef00f614b420684e3007a37a427d8035112a36ec9dc813e8a5b001c291884f113e066c2a5854f097201ac27181c51bd235f429387251ba611f470d407b8a46214c3f7884910ea433c035800702be1034271803d1bd214b403d8895027e0714332847d1ba6149c25f84bd001e15f422c489589fa368c2da8cda80f701ac2718de901da03f403d46659c3615143bf87770ade35f43aa872504ea2cd2296c4fd006a368a291c4fd1b46486c967440d995a103400344fd80d6139426f8e0f1bd237fc2038dbb09f613f423b8dd30a4e4e9a27ec06b09be37a46ff84eb195a101c6dd84fb09ca383c2b781f703fe31dc0e781a515b5104e02685cb082501ee69c8667098101ae03d8da3000e1ddc3c28dff0dce)) (q (ReplayFast.packedGroup 6 0x13ec5ff4cc78ade15b41f390f709b6349a55fc4b5088233ac2b78bff0a8a00d425a84410b4e0fc442987cb021a0fa4675856f0ada13ec66c83e721ee330c27b80ef198e35c416e8abe9ae3295c08886ab170d331e077811502ce331a69dc021002e02ca69cc54715b5349e6618cbb19e133ae25a840318030fd42264bfd98022ff2668c1a515a1300625a84410eee15bc3c284e50dce332c60084d909f633625fec4b5088204342b781f703fe33846688cf117fa137c62381cf19b2069427d8acc99a311043bb87850cfe1b5c3738c0697fb11dc66a856f0ada139467083f509be336427d852717f9332e67886d719b932fe1ce8752896b12d46684c6da57a08d261fc0311a75176e3a48622896b15bc2038ccf19ba349c1f785a718da16442b684b521ee330c16e854c896b101c6678d2707de310c21a85a700660fc4425886b187e31b42c6858319b203c42ed80d701ce311c69d8ccb197e33ac32884b4997f035c3a486230c9212d22edcd2707de33640788c89080e333c66e8c43086a169c01983f110961eb442688c110a61fbc3e5884900a630fc63685930b2216342c18d39188e34ec6658cbf278e33546b88ceb0e92188c32485db0dbe331a6b8c27719e532fe8778cbe9a730fbc07890cf0066169c6528cd51a7232fc2f7807d08b2149c670848519d609ac6794d39806e08140ff80830052098c92e810b03360d3408d82ed1995349e6218435080e333c61f8c6d0b1a043403584fd188e33ac65280350ca2335488b826b04ea32fc6658d2181064432674c1c5244d30fe63685930b2216346448cf10b4a33a4668840700a6310c66e8ccf086a1b5c690810d187e330c01a82df22e134866788ce90ade15b41f784f3006643dc8b882e1198530fe1ec806b07de311c01c80fd194a00d40148cd507e2020c4248c3f197d33a62b7856d0cbe198466c90f7198532ce018939c993b03c49644c99902222a415a85e7271532262df85c50b8631b68808cd098bb135c2794c1f8d460ec25c1c0310231153601a84472621148e041826089fb0fbc3bb87850a9a0b3c27e84e91aba0b441718d331a7235da27ec54d000e16a41f7806b09fa148c23e8c5d183e363401a83f110961eb46a88b83059e16a416882e30bc2349c6b886d3247d317616784e30eee1e143778d5305a20b8c695923f1ae5307e29384fd0a9a0fbc2b68c1f1805310e2b785712731307e167856f0ae211345f488b3102e163c3bb878519d122ce1028785275d205e40b82d105c6348240bcd4705ae34722a6c54d07de001c27585a909c608143c288b31b26333c1918d4d214e349433380f706160acc4098817216a1fac122800104692fe69d08a5a975b13ec60f454d800e16a4989452398ba316a27ec4eb07df01ac0038c430b520fbc6598bf909fa120c64b803507e2214c3f7854d0a4608d22a6c007175a01ac62183ef19662fe42d48483192e00d41f8884b0f5a4d82291c47d193a120c64b85a917f200d41f8884910ea12146538523109e227c42987ef0a9a08ca291c66f0ce2148a2a6c2cf0b6e44fc35a8c930e320b5c1c48c8d0a9a4ef42938c9e97f332645fc44fd997201ac62183ef1966001c27e8bf98906325a27ecdd308fa32741ee85a9175a00d41f8884910a622a43f785e70bde32240418263046a0b7c1778de919190fbe00385a900d6310c63684fd19720fbc64e93c708ee322423d8c9704d6329c2228035265d0fbe00383ef09fa001c2d48c6d175a32e46e983dd0b021eb43288bf90bb513f600383ef09f932962b68571010a11c2636c5eb0bda32749e38c8887df326464b83ef194913f6003856f0ada31b464f83e721ee137c6468c970b52442442987ef006a13f411a4dff8b524ab2636c60300d6310c00387890eee15b46368c9709ca329c23b8c9d0a4e196c3288c269bd30d346494c6d8b522eb401a83f110961eb46364dd38ade15b432f8661193e4e7c6464dbd8d1e4b442ee4dbb8ca2302a6d8c5eb1151368e2d192ba9afb07141d84d6185920d9268ac7d10795340607b866726bd33de14e8622996b169c884884f1096231c3d690d48143111c63b92a080d701ac00380a11a0232d467b85c519d533de2b885a9278e33dc68a802d04661fb43f387bf10a21eb498383f10bbe035c6d4864907ea4aba68cc021027d345621a93bb1b7a11047024c99a73610ec64c4cb580d6028468080070bda4f1c67b85a9196a00b42d48d7c9a0301ac05093c7005a33dc68a80071a32342c68085a90f121ddc32d86511ac215d46bec8c50fde4d226b0c56d0a8e309a68cc0070b524f1c2398d07088a4ab2680c02d0b5215b42b88d010fda1fa43df88c1014a01cc23885e71969340601685a9269133de13b82691a290286016806b014209a413980070b5211d49e38d0725ee214c3f78d010eee1e1467e9345046a0ba41688d1919ee34e63388ce98dde44fa050c02d000e16a4674885325ee0282674c02d000e16a498140a18ada01ac2b885f508e201cc23a802d000e16a488188b3005a16a40508ce91a724af41194d398ae234462558b2c99d315c4673c4ad1659336e07e813e995b03dc15a4c85892a104a63bd21f07e1130e2d392f6816f0ba45c9406b898601ac05b8093112b139c245485f887e4302261c0b700d6225401684e904e609a463b80070b52446c42587ad0986) (q (ReplayFast.packedGroup 6 0x51de1998ba68b2f1e5c3cc8c0a8b2316442cb5475810201fc1055473807e02caa38c5fb04c151be15281488313022c1054187843604b40e8806300b6061c0c4802904520bfa9cac2b727fa4e52a36c4ef09ee19bc35a546b87ce4f42844c6d9211151a6113822913464f344c854678aa214eaa32cb9d25515056088820f0f1e1a1ca0a54638d3619f25a2c32f16891b962fd825e82db05b4372546197d21132a2fc01f085d191e2c785950c8d50560a186bb28292a661988b92952b2a6454a836d15ed2a661bf83691531517635a9096a68b0d7c9a28360a8b7064c13054598aba1d3aa2bd4510641515626485108b2f165c323545387ea13daa28c1f906c9513e266845d0a75513601e813ea89717c4311544983160e6415b8360a88f157c0ea544584520c7a915d29d06f605f49155443882e509a70dc6411c355106a1b859ea87f1df43c184c90d3e19f2a19c5d9286550f609a8b92a87714442868159085d50e658b832b160950de1f383e30a194bae99392eaa86b1dd43c186ee92e325bc4b8859e92d725a44b5859ea8670cb40535431967a145c598542f8cf613caa16d0b10a2550ae151867ca85313248a3542789921432a12c0d50415508e2ab8540a843054492d541d810e09823ecc7d90359240e3c78385042e240ca0e51bd828a46f2a0fc6fb068d50761c2833711dd506ea0d8337066628e2a0dca3f066a2be2a0cc387153d505e2ad919ca82b05b43715413869a097a925c56724955046010801d01a9503e15b90f8a81b1dd43c186e6a8172cf41978b06a4970ee4925540987260b34181540780a61282a02c39707420b2aa01c7f527115006602851d18610fae1f581709e2f3c3478b843b1e3d4ffe2548b2ca7fb07e419053fb8286487a281c6b90a054fe601a911aa7ef12a45f143fb87f61acc2de53f58d660ffc2de4d15842e04441bf8d1502dd4fce082820a9207240c41e4b338a322cca86cc6bb02864362475c17111d61b8a9f8c15b06454fbe00e8070a7db0e743aa53898b964e229d7d3af16794eee08293baa7d7084c1c388ee9127224c41e53e98abe463a9f3c02d22064c1a051c02d2206028a929c17f245a494a9f2c11102d106ce1a68302836306c40ec81b282e700c4119416f82e6076c0b753e385e6239a9f0c34d075927e64fe832913f14f7e0c78a74a7bb072c1d849d78f2e46f24ead3dd27be275419489d6a7bf0cbc19a89f6a7bb28045c9832713bd4f6e9ed8b9316de0cbc52e53dba7b60cd41948a66a7b72ee41938a90a7b329cc19a8bf2995f0be465751bd842e46f29c6c08127194f5e0e58486a7ab00ec03853d380a214529e8c4cb00514f360cb8364a797065c0c683aea7770d3c16553b98aa2131c27653b18f1e1a1c37147e180261f829d2d3a516120c9458d53af8a362cc29c6c1bb0165216e01e938c8feb1fd442d86f0a6df00549b753ad865a28ea9d3c35304c54e961948333160510162028502a74303f4164539d81f204fa9cdc6d921194e360e2813f004202ca9c5c10309ad4e0609a8306814f1aec37240a3814e000c051537d83160d8258ec8e511912c5658e838106d22c5258ecb0d06ea2c729b7c01b00e14da608082c8a6c3014c21750cd8b8a11142ef88b1117242cc42890cd07e14d7e07782b4a69f4e3c1f8534982364d1e00780a4a68b022c1304d0187be3402050c5a701414d0e2d79342902b199c40a52618ad2498299fc5a5269d2dde4538b76998700b4661454d8b4e1532883c2f1220d4cee16f937c998300c466052818f224a020a6c1f102994cbe073925ca62300b49a44bfd80622ff22edc5b70bb54c0e017911aa5ef17149c64d818056360296bc5a326754b462d690d699e7168c6794ccd8776333295bc26f256d47162af91c4849f09c412752c982ae0c8a94ec37b253944862ac9120a5770e7c502519f8426467a8cbc557232d471e2ac91c6a28b0f648a2515b8f3e456a855c56d21554ad61148227255f0ea41d8818b06c9239e2da88e6849f01dc2f6824ea543118406684a0a4eb169c9c052478d9e491a91fc2d126d1486e2aa921aa43f1aec18b521b898e45c288bd1171805477e88292aea2e3063429f5117943212ac60a442d80ae10b2886c1f903e2073a882d105095612bc60b5105942612a450e45f98bf211c287bc5cd085d438e02a820aa1bf2f8c2558bdaa1ab2eac2558ba2a18343047ee82f31dbd430616f82dd1e4d0c1606f8d5f1a1a34d4133834106160c125bbcb7718ad38868f682ca93a3084c10c821713a121e644e887885eb0a9417a4e1b8c7a167a707c77d0fed239e01a88e69bd3020c1314dd38eea1df43a74d71843e0f5a695c6ab0dd9349e196832b151932d636c82e9196933c633082b299d703c40778d2a99bb15bc2b68cd98cde135a66ac0f125b1333e33886b4999700c48718234998f07148b14cc384ee34a2652c34d02c1311e2db85f70bb52ff61738234966b16dc89f87490b2a188a55fc8a90bce329225ac4b519b922ce293936f268d12d625a844119d622cc6678bfd0ade15c403583ef188e138423b8cd919aa13ec24a8bf6916733ac25a844119121ddc3c285a7006a2afc1f788b319b2138c3738ccb180d22ce1ed84fb07e2212442a8875166a22a432f866719e222cc6614abf806a169c67584b5088215bc1f8884f118e2afc6708cc719b2) (ReplayFast.packedGroup 6 0xb32a83c5830b1a188aa82c42b26cb10c402a87f6a4a72bdc9b28afe904308441c7809b24a50c5e1cf8d7083b7076c0ec882083c320fc41d88231056078418b55038efa1dc432d54b1a1f22414872527b8d621d5a0eec36b04921e6431694b1050607740f1927aa963201c402882d10760d2c0ec917e896b12d4003411d8b6a335208bc11d000a045a641cc83045d2efea588bbeaa032b145f8854717d553fe6138c330a8e2b8255bcab71ff210dc80151078b56441a931c21524c551563639454a9031e54a4053fb865e4feaa13c6c7284d4c462d79310a82f1c24a0b54298d8e50a2932c6cf27e144863889120a4870e7493244bb87b612ea91dd2432475473692191cca9fb3a0473c843b1ced4f4e02993d2a9f71ac418354f9956e110c7fc54f785fe1d2418153afa75e2912a7ad4dd0ca253ca9fbd4f127ed396e13b826b1cb553c613a94f0a9e709dc1358e62a98f531c75954f184ee09ac72c54efa08e111481754eda62640ba87bc05321ed53ae74782691f1153a68a98488a9cf05c43e8c7d1078d53962e6849b26c1538e046853903314c4e2da9312a9c3099c1398e5aa9b746c4a6d4aa195422fbaa6fc26b1ef5537674182691ef9536e7ce82691d5947a603e91e8a9b309cc1338e40a9af3a2c1348f84a9ab088c1d0915ca9a709a479551bf82ca46fc96747518ea213943aa54d18b52424aa67c5a90b5e16d4833486390c64db2a66c6610d21532e32f8690a99343d422b54b386da52caa63c2691f4546c613591b0a98b3e441339034a8b3099c82440a7814e5162a61c5af046953062da93e6a97f09ac7ba54598efa1dd45dec6b128b12aee55d8ac3162e0ddc5de54bda5d628fa587c82b23652aee55d838306da2c3a55dca9d06d62aeaa59c17d24114eb697593ad148d40e681c90472092330c7454ff384ee409255bc445087e3fca514ca29156d52b68d98b5ea91b20c440591eaa86709dc74753f79d2209a47c553f38b5e4f9a514c33714514e5610b8a7a9a4f349ca56833714c94ab62d493e697ab1e641e74aa197ca146c53845918b6a4ab215dc513251905ae10b816a815b2ecc1958a8a814f01a4148829d0b220aec14c85f10f06029c9ca8323288a097c0f88201015a0184036948d154211842ebcbed27ee2f6a053c06d0bae0a7415d82990c0618945f78bd5014d4a5e1d2813b060d029e5388b99065e029a5eacb1d14e1029e5f68b9917b61e542ec80a6963b14745ed40a7814e2c7432a42bb85760e94057856328c92a86191947d03f2024215dc06905751ffe4658654857701b415d47018f3219522ebc7750f0652e22e9c5c519bd0aee15d82990c420a4414e85910c06157435894b3059e1df43ba86250f061ba43a98aa116c22cf461889c715c6301c9f98367073620ec32e943317aa20ac2e985d702fa09243ff834b013a1c0494b54b98d4a1baaa5bc45d094150ce3cc865511a245fa9f9c9c51c3652aa15dc06d0f2e52cc3c182bb079e0f3419b94b714624e54a5e42bb8da60a74a598621052216443be87750f0620fc3e782bb251a4fc4358855d296e1d4c1cd805901c603ac9f98303287e1b4c94694331c365246a488938a86704343c190f70a2605040b49492a7e74fcc17b867b09e10aee14e8621052216442f880d70f0650cc9ca944504be0c8c0fc820102a602b418f8a750576024470d847529720cdca49d493151552e680c8f771cfe3fd42d393e6815b02a405690aea7cf09a49f35433853a52dc41f88e5052217c4a5c943307063fa480c839b04be3ddca5f85d917a609245af54bf96ae09245e254b7866e0cb4532545ba2ce516c8af4aa1a96652dca569395154245fc61854b7878e0f3c3cc94b6a97b0e0c1b68a3ca977150426b54338f2e2ad4568943315c152e63cb8b07164a50cc59d54b795ce0e0c5a054b58bb21952a59c217042628c2a58d4b106de0e1c55e54b197ae0db457254af821213ca3ecc7d90e592ade55b832b14694fce9f982cca91b0184a4654ad9a4e2ed2a55cc31183212a46035441a852510241ac1f90402024485648219042487a413c3b70d760ca4152876f104e20d4a54d21f03c307841a454a78a3a05baa52c04d0489519609d81d4a6ef04eca234821a6ee20828eed46523b92b261b98375159152563cb9494a94702ec05c8b58a93750b49464dff888a37fa931c217041e2782504cee505ba3ea24fcd49b14dd27de4fb89f9141127de9318333065a27da931d2631725332615b93fd06c1280601b807093fb28046648337065e27f2500ca0913be0cac5004c5d8aa2317286fd0df140d510e3c194431c35528628d8b5aa93f03fc276549d920a058427743918e4a0e42a4dc33516f932b63308caca35f1df43ba91aea933479c118533588764cd2514ca2b065a28a2a4bc02d1c7152563c78bf0a92729ec2548a82a91b42bc3c587890f060c84a46820aa7e71e2c3c4810127e54f7e0c993de87971e641e554918a3a26b2a47c03500623c32a46c229020a29d2a45c797079516461f18590977f2b145df837b17e152266188a8b0a363082a43c5cd0865521633882c88b230f942c8948381921282a40c79717d9518e3be878309a2518aa3fc4cb0a2151f69649290a8f729540125479a48e4a329ecd3d9170150de53d8337180d50b6a1b942c95830da41bf83811581296619b833314b1))))) (q (q (q (ReplayFast.packedGroup 6 0x14f43be922e90b3437489547af832e46e2386c569136a15ac6078567183a26dc3be8e1b099a519a2d0c70d0e22167a262c6390fed11562d9872305de532a0b6c76b03be079c3b0816c88a70324252440f801e103c22986510ad615a422a87af098a168443c8ddd08921b5c2588de10a3d1ebe2b48d971b22112436b88590a3d131622a840f001e13142248ddd08e6371c25e90b918fd13162078651196a13142398dc6898b003c36b84c5081d16866fb84491ba11156207800f08aa1b5c22484c58ca21694466888d116e179222ac00f081e114c6cb845518d21314007840f08a6365c32885a50e3e343c23b8dc688ab1154651800f081e114c6cb84d91bee21c445187ef26f5131626c8df688ab003c207845309c2365a229c5a5088a233a207c00f08a6103c2d28da7088a2224701440f88a6003c2d2856b0ace103c242847d09ee00f42628d971b8e37dc22291091b5a212442780d7219e227c22a854b00e64c22262c5a50ad6112444488cd1b16366c443888b219e21b444e8d590966168468280d718dd103e229800f0b4a21943d7840f08921312432c453001e21946cb84451135219623c85f508a6003c2d280950ad6159c2248889119a366c445886d113a12c42a486490e32188a207c5a50ace12242a887af089222242078c031a9636123d7cd9718d2371c2228d7a88a7003c2b3845318c2120c23f847518d237dc6e387af10ca21ec44f854b097a06946ee84e119453186701845388a61124007856b0ace2334443888b219e21d4436889d097a12cc6f580d718c231ec01f8477090237547088d590a96344c637c19b0c1d31862b387af1baa11cc70884e10a960694658445388920254007856b0ace120c23f8475119a221c44590cf10ea21b444e84bd0962192422987af1b9637042a584e1034a326a229c56b0ace31bc630854908a61c642f386229be3034401444c5898a23326f0c86d111537466fb8de1119a216642c84bc9b2b17d42cf4d7b805e1ebc87a83f09ad3195c3c64d598ad6159c03e85ef08b5352e2b585670ad2307420b8c149a6f1bb46034d0f8bd631fc85b8608996b15ac63f84b110d62182655c63910df1e8432d45bd911a22da2d0c5670a9502561ff886f012a003c2de85a108f2362a2d0c5a119561ebc2428c589957219c3f7848518b200b49948d4a94bf09d489648cd8ad23652437c09510de3682448c5ed232121be04a800f1b3633bc2d0856b0ace15a44378da71b2e1b5c28f88871122222c44690cf0fde21b444e88b70966152c4668c59013612e41748d4a919b15ac2b3847d1b16297c229486f8ad61944258886f113e21c204ac00f119a0252467cd690ad6194425848cd8b4233bc444889b996a3562444c5690dae4424444851e8f5f15ac2b3889a83d7198416f82b0812b003c67780950c0616f204ad54b2a824b3c42488530fde1f2c86780951956168401a8df11bce13747068dfd259e213c44f888d0ace15a428f85490d0e4c4a04ac76d0ad6159c0ef81eb0ec2233432a88cf0f8603744788269012a09cc3d78d0f08aa35ec69b834d22a637426f8c3f1226212f26d6c56b096635a6a9f910899df33bc22284431bf933be6d084491b2d12f632f85670ad212f243cc5670ad2197c4388879097921c62b38870996f021401440e5810251d487680e5140121ce041802890e31c7c2a4485990ea221a007c00f1c3d13164468858801f33bc6d68d6910e6003c65b856b098a389432885a3096221c445c85e50dbe38226ebc07f010a1fda63fc56b0ace17ac229440f8ad615a4207489b80f2115225fc03307da44c425f4873aa9a382225fc5670ad203c425f44c58ad6159c2418c7f08fe11d470a8dd7034a01e42a58455219e226a007ce1f19de36b44398dd7001e221c2b48e090892147c36f8d68801f15ac2b38569219e21d422984550afa003c26284e11be121ce6778dad09ce21ca6a0c0ff005121ce6778dad09c221cc94f8e090ace0fd470f8449180521ce6778dad09c237c4704936d1c4a11dc63f88731a8255362248e1e9a8315acaa6487390d221cc43a87ef1a820b3c895554d8962194470f536d99de11d46d64d418ace15a425f84bd26da03b432e82cb1a81552e2b5954a99df33bc2228e1e99df4b3c42587ad1c3e33bc6b492f71c11552e967953f096555062b59540a19318e48648802aa9312b45c555478dca4b7c3fb554585e60b7c76b4e9f9d2e3a7c21d8eaaa5831b2c289525586aa495233bc5b3258119ce33b86730f19550e363878d0cee1452aa0d2cf2a7e12c25cecb9d069554fe436884c8cdb19b4335878caa7b08441c7809b035d513e386944eaa771c2c1b25539843254de1c283ccaa6b049c09c80ce9ab7049409b80ce9aaf356c6ab820aaa671b0435f859eaa6317dc6f4552f8f460c5aa96c6c30dcd54ae3619529882e241ca93c2010949549636291a68a07051428d8502a5074a0c150475d8eba0f3aa91c79b0e9d548620b9288aa3f31145c9551d9f5e0b7c80e551b8a0e015c21855198d86144aa8bc399236934561988d14aa2b04dc05881d4aa2717d423855118b9e1e3266cc4f719b213baa87c21907994e8e9d183cca77f00c49df51a38432468c06e5365a6ca127aa2fc59328bd5436a868afb162e0e04595550daa1a2df41c28b88aa1b0df41c58be0aa171bec0ee55098ce2) (ReplayFast.packedGroup 6 0x11a40b685670eda166c615879f0f3a2fac2358c268b371db4234876b11da2114470881f02da1dc42b381df03ce215c5f5859b2915215e0b685670f4a309c3028b368edb11a43b588e9119605b4007867f0eda1d9c2b381df03ce1d8442b94b5184d215e3ce87a51856215c5f5476b801e19fc3b587610dc6112437048578ee2238447188ed103e234c42287290b374ac41b3838706de2e3c56f8bd121365124151921f175d11ae007867f0ed6077c3b0865108d511a60b6859b08d21dd42b389bb137230a43d0952b184e300c44584af1432032420788870fed166e2b38569183911a642b800f0cde16742cd816d0eea1dcc2b38569183a11a420b8c030a2243948a381f903e208045d78a870fee1184858869f0d361a5c8e28b8f185630a456f83350a3a505242bc00f0cde05b43ba877108ba215a432cad114f604445c34857893e22243fb446990f212920b6c4690aa205b2234c16d08d2003c2b384db09ca228c20b8cef180505b6234800f0ace159442b89bb1372219443b84170846126c601816d110e222e00785bb19dd21de234800f10ee19bc451487788d2215c2b3887710ca26e44dd8e1b094a080422f88cc90ef003c2b385bb113a113460148658ace215c4dc89bb08d2003c43b886510f6127c3378e1a90cb215c2b38469001e19fc3b581df03ce1d8420b8c0310ca1a7c34b9429171e30a4543851d066a23aa432c85710ee159c4dc89bb1c36219243bc00f0b7616dc243486590ae159c23484171806108c4dc89bb001e1fdc0648a19095e309c25e859f0c2e242242bc46908ba131c432470d88ba48c2234c70d0ad226d44db8567183a003c42b944f08ba219426f84870b6e386c917846890af159c2b48c1d08ba159c2b48c1d001e219443884df083233bc5ff44698b42167c23485408e1b15a42b385511839154e22e84868a7308841eb44cd91fe21141e644bd8b6e196a235c3cf26c61b82207c641084612921f3c3e50b6e36520b6c66d0cde19ac1018510812b1dd43b99528801f103c445870d02da0254007856907ce12f41f18417083610644da85a109da13cc44485450aa615540868c2515b61334234846b0b3e14e433e953318461a1c5c6813d24d914e62b489b5224513362b489b503be1ebc3fb8bcb0f06386ca15922a897b1c34207844c87cf103c445816d012a15942b483e7097a131c4da84cf099a386c24f84a508d614e429881f3040e487427b44bd87ce222c386816d012a15a420b8419136a16842668e1b0b3e11a43fb81fb0aa21502207c88b0e1a05b404a856907c2103c25e8417083626d426784cd07fa00a470d846b019a1fda25ec3e10ad2131c4da84cf099a0ff426c8e1b10e212942358df0881f1c34207800f086a15a42258db91bce12f443b88570de23392630c775093d241e0c88028911715ac2b48c0f0e1a05b404a93b90ad626cc4d88569181e112c01d8543898e509c938850f0ef61b2c0fc90b10b3e11bc2a1470d82da02542b585690e1a303c4d889b31116154426388cf8d96134e2d084d30b3e118c29d488b8ad61c344458569181e49c40b644d389a6241a445c56b0e1a2fec4d88569181e222c46749078d8e50ea445c16d0d96222c01d855124b607e491d48cf8e1a4d8244dc46328cd1c360b6889b098e1c32466d2c10b3d227644e8d97086e36ca44ec43d08863612386c56917fe222c0b6845d11361c3426c88708e1b05b422e8569136a226c04a889d08620154386489d87ce190421387f7019a00ec8e5489b82da117444d470d8e1a1fda44dc16d0aa22192444c1fb093a150a0b6c40f012a15ac2b38569111226ec60e8c15137205b44518d4b0846300c44e889b119a144406487730d8e28642cf84af184e186432d489d8ace22242b48c1d0ad630544518d4b081e1e0c3ba86e7113923362b388890ad230742b58c151146108c0b689b91376103c04a87f71136144436388869137159c4dd89b90ad230742b58c150846352c6018565040605442859111150e226c61448a38a1e1434100888d8f0612920b6c567137215ac60a8569183a26ec444809502da352ca2195270a1d05b600788890ace30ac2b48c1d21ca2ebc4dc856b182a26ec2078c03111a30a43438b8f02da13c4279803b08e621ec212889d0fee07cc06480cd21fa01c244ec5671852300c2b48c1d0f06451c543889b8a3a37f20b6c567021a04d4543832f02d9223644485670ad230743618511137215ac60a89bb111a226c44e847309e1227602084612161226e2b38569183a15ac60a88890d86144410087f70eea54b2446c5671116300a0b6c51d02d9222e2078dfd08863682444c3e7012a15ac2b38569183a30544dc888b180622242128423111a0324066849d143212bc613889d1146226c2cf8617006e122a451c567137215a4a358c1c913b159c4dc8569183a0f9c20093d0911b15ac2b38c15111a1fdc2b48c1d1112108c4dc83e7012a117c264859e9137159c2b484c9183922362b38569183a26e42b58c1507ce025444648898ace26e42b58c150ad230741f3809511121294446c4c91c3522262b389b90ad630542b48c1d012a080496088890a25222e2b389b90ad630542b48c1d07ce02546a59443094a0804960890711131e0c363849f110f117c2cf487b893e12843c1887984021452438c49f09421df491248658a76)) (q (ReplayFast.packedGroup 6 0x80c0fa8d4906564acc51e456581be14b4453937f1a4500161df83c1160214b445382ad000a348a296c09304ee4ce49738da4800b00141e083bf160214b46b680df0aca0b3c17e82af1b56204c99d90b5000215ae12285c51b3d15961e083bf16ce07ae1688d48800b0f041df8b010a5a35b40f58d23000a35220f5c0ed077e0f0497882c505ee363c0788c94800b00141df83c101de0b4464a8b6705fa36ac2d98b5503d514b613a82671b4a4b9c68144c38cc642ea205c02b034602921a4c5af26824c4218cc5c50bbd0c561e293ac83cf039c50041e5842e08644ee41e18bda18420edc5c50616178445890b31022091400582b2812f01dc3d44047812e36742968047012e367423b8dcd03b615c424a8b2c8303039c8ef40978b6a00d40ed800704661fb4428809707e1052607e819b027d012e33284ec808f31c40f08d9d080e36dc0238dcd08ea384c98887e70f5a4b5c0034047808e16a4003404798e201e40f08d9d080e36dc01681db046601ac0f28e170302076c01682330fd6231c3f687c90fca21d4863807907b630f42b2857102920bcc3d88c3f25b2046c3488677009a012c0238d77041e06743ee81ed105a209418c933b1a664a749de91431bc6342c260834d08162f220f2c7ed080e36dc1ed831502921ec402684b483c331c401681db0b6a4dc20edc1db069236dc00391010b7e163c6fc81e703c236742da803503ca130c05082cf10961b4c3d685df0ca2384c27e913f05da35da1a4c1e703c2367401a8007096a01342b58d0b04d609a47098c7108fa0d222b5c4b5009a001c0f381e11b3a00d49e383499b9a1254261912f11b1079e0f08d9d088a001a0f0c1e11bf210f429641e183b60784709827703ce31c218ac4eb194d079e23b8dcd09be378c2b78571080e36dc6fc849509f60fd45fb41e183b6137c6f183df090631c4016826904e6342c6bb93c70bee176c6e68649000e12d403580790b5232242ef81491162079c3d441db9c2e0784685826b04d2384c63881db05d2357217ad4c9259d076e0ed81e58ade15c49898435086e4e646db41e19c2e16cc9e38dcd03ca00c417981e118e201e417a8d9d23824c0a17ac2f3006205242d990e1278e37341ee87a919c2079e026852c83c3385c0f282f3029207849e38dcd07ba06042d9808305ea34cc18a81e719310c5617980310b66438217ac08305e600c49e38dcd07ba06042d9834d04c6179c0f388a921c1079e644800683cb0784653806b1a4231c20f0ce170b6635dc13982ef04ea31c4709927704fa33840038c8903c2357436c875919bd078622281db890636720a4c0f101de05220c0c6610cbe052669993bd1bc5051e19482a50d761bec3c786870ad6207447088f305ea4ec437087290b46051c417929d06920d1c0f2818104d6209c32585c1006208cc3f687e70f921eb408a851d0bbd051e34386fb0f1e0a94194856b11e61ca439586bb11c21b842d1881d05ea04340f081db11de208c18a93fb243e05242e2814103ce051c41386250c9617a42cd911905362a2a2cdc03114e22fb44d38be50b361dcc8a3925b096e2fac334854711521f1408a459b8c06196a0edc329054a076a2b5c81f105652a22a5c7290eca19522a1c39722bd134e361850c87fb1a9c34b859e83bf0f0c321878c82db0bf40bc400f83be05b42b58567182a26cc4d88569181e150c269841d0b42107c00784c70a9613941fe853f0aaf0654483454b8ad215ac0b68c0f09a6159c60a84c70a86107c4d989b10a9606540c8802900721544277454b8ad215ac0b68c0f09a6159c60a84c703be26cc4d88543083a16842a8853e8a9300dc65b44d38ad605b45fd8cef02da15ac0ef89b3136215a46078567182a003c27284c70802134c91d86cb03f2496a2a1c1df0ad605b44d989b10ad2303c2b38c15001e150c5fd8cef09be139446792708a8705b42b581df136626c42b48c0f0ace305422683fd0a8514c636184bf8f461bba25ec4cd0e5111ae3e180dc882316841f38540853f131c29e41df8ad605b42b38c15001e16ec2db846b086a166c0ef849108ca0a7c7088da72a964b3c06b884f113e49740cd854a853f05b400785bb03be11ac21a829f0ca238346d092cf109e227c2b3856b165a18142a4429f8b3605b42b58567182a003c2db85bb03be1194248846b086a26cc4d88569181e305c258886910aa0a7c05884bd22e213540148043083e1044aa08d84897b1dc43be84bc853f16dc2dd932f0921077e007816d0ad6159c60a867f0ece077c3b085450ab2155c56c829f18362f8c1c393a2853f05b42b58567182a0a7c2ab8c1a853f05b42b5800f0b6e16ec23584350b3611ec3b58ad9053e305c2b38c150a621514596876703ca077c3b0838f0c0a1f646f584bf1b4d0a7e14f887f14251dae63d8c7518b21944aa0459b801e16dc2dd816d0ad6159c60a867f0ece07940ef8761090e122c2ac85450aae024c56c8c1b0b360e3c596459ba45a1caa235c00f0b76160c0b6856b17f64d8444e446995c212bc4f2416d88d205b42a8923288d3159c0b6846908d6166c601888b137226ec2b48c1d0eea1dcc007876b150e054492291470846109427184cb288205e40f980630fee11b4014476b8ace15a460e8773065e4fc45d7459b8ace15a404a8c1c88d705b42b38569183a11ac04a8c0288d7) (q (ReplayFast.packedGroup 6 0x319c15682fd047901160228e0101e60a043a4812d059e4b32096c04505523802079cd75047e03cc6968d75008a380414080350b6a0fa41e18c67055a49dc684834104ce04b211fc0f31a5a0b5c11f42818502381a16cd2e71a110aa69738d09054f09a4473428181e634b416f9386849f0d0457b423d877e0ef497240f3877e0f040798e07047a0b3c1799249194108f697980f307d20efc1e0823d249213ca11ec3e9114e08f417b8d75047f09cc473423da5e603cc1f484f281e70fa445385b5077e0f0433f81610ce232841638def05f230fc6ba404587d20efc1e082e11c0e011469688a70ce20b1c13b82cf11cd01160798093008a34242d683e9006a09ac156823d046e1fac41b823f033607140e38d751bea0d041c8423f808a342413585ad006a08f411b87e9118203cc04983e9055a0b8470381e104d61c6411f8d75068204b211fc3bf077a447a11ec0f301260fa415680451a1209ac01a85ad077e0ef416782d71aea07141d581638e32224411940f3808a34242f685ad07b2037c633802f04e201dc079819b25c21ee43df90c70fda322c127823d046d03ce0228d0918ce058c6ba807704e200bc2f685ad07b230ec06f8203040e0ecc0fa81fd047e431c645824f06860d14140823d2256464c3f687bf014a355c18580f2847b0aa415388a9047a1ea211fc3bf077a1f9445e823703c20b3c38c83aa82c74adc16b90c70fca44aa024c71907510116022802f25da319a022c0451aea0f0c1df92df1b8a0b8470385ad00924bb4633807904f217ac16b912b23261fb43df80a506f604b627188151bb501260228d7507860efc96f8dc519420b6497685ad18ce09e403c81a3014a1efc3f68236808b0f0c1df92df05c2381c30183e925da0114260874b091d01161e183bf25be371406f92ed18ce12ec650823f1876080c10383b303ea07f40cd8d57061614ac13b82d3061603bc03c802f0bd616b41ec80a50f721ef43e08811219e22a43d487c710522314157845919221bf43318049008a044c96881850c66058c09690ba847f0f0c1df92df0976328407792ed18ce037c2e3823f047a14aa2e3c3c3077e4b7c6e28079005e16b41ec801110a6446a295c3c107862d32260c3bf077a0eb225dcdc505c2381c5528df509c6376c293886285c316b41ec83bf07820f0c3ee8d0925be37142f592ed18ce00bc8a280791092214c42790cf0f96231c22c8c910fb2328425d82cf05c20bc46968d75058e1654a0944bb90ea17ac06f8c3b07661f8c69692f31bb6197c07884c1299614ac25d88a90d1e046435c85030e36171c96947e39022198407788a90f5208fc67847d98fde0efc1e0912b059e0b7c3ec47dd877e0f0413588e7059e1f6e17982df19421f669248d2c8fa70a947d447b58ade47c23b6d1ed0599186e32f80f10c351dae0c884cf0a790d3e1a782cc8ecf16cc87d47618072350237fc3b902861f6a346c1f906c119a63c9817f0a8e4822332c70b2269051e1ba81468c971e8c6b8418984ba021c0c446118d8a1bba2b2c5af0ac905be0b78217243117a62d482308b93099c73245c18912544c2484315862a52f22cdd5451f960b7478a456b8b6a16a47fc4565805a09dc42c452d844e0a32261c6c506410ae615c831c83d747fc0e6419f9cb63e441348e9a81e700b411787e5218e093c13f85ed0b5e1fa4460881121661fbc9f3935d04221e440798245001a012426187e281e715ec2e482b3115a03cc0f6412d8f261e3c19d4005878200140cf812d0a5a4cac01681eb192a1594691930d05e6166c57a456581be0f0416e85650ad62bd20f5c52d005a4cac0cf812d000a037c1df83c12492348c2b2856b03d62bd22b5c2ab054a08e44aa8c828acb0f041e18aeb054a2bb2296c19f025a00141df83bd18ae229c15692ed1a46340c1a092e51ad9067e00283c1078614b462b92ed0aca340c1248b4c825b0b3c0028c3901be0ecc1e083c3077a04b469185c115da2c0c0cf8c57055a4bb40868d0306820d0c13f8d6d05fa07146d58a970b661984109823103561f943e988110f6a03cc159419f859e00b411787e52166067c00585c10ad6037a0cfc7e5102200b499583bd07821704581895907862bb40968d23059e001406f8c3907660acc3d48cf10aee15ec37f8663017e01246d58d491b3e17a46818341033e35b417e8c948bd300b41df915325ce362486e8da4833f1f9c3d687eb10520d0c140819f247e17740b187992175067e3cb93270ede4efc0cf87da8b8304b4691937f01bd04b6167800501be0efc1e083c3077a4bc44538d8f005a0f7c2e08c9505ee4c8417d8d491ada19742ca8dab04be16cc1178d030fca1fac463812d0bd233b457845e986de0cb4346412d859e0f041de8b0306da0dbc54b868d025a4c9c51d45c187820efc9788d8f114e0b3c1de80f1264a35242e092eb277e45040d1930b1b5517061e082cf0b360ef458180050ef21e1c37482f90d4a35b41b78b0a8b370f041df92f11b1e0f7c06f88a7005a4cac07883c3077a08bc3f287ed0f521f2411c8af11a920cac5c1400581be0efc1e083c3000a166c64a82ad00624cac2968aef12ba08e42e082cf045e1f943d480ef01e2348c9788d8e8b83166c156852d192a0efc57b82dd2645166e00283bf078215942cd924915ee07ac691459b800a0efc2b283bd161a) (ReplayFast.packedGroup 6 0xd841ae8b9d8bfa148a5b9cfb11f6a1b5c7d74b6798122b442a38c0296ab0e740e84b4f8b8a16a42f04aaf8d8217424e1c03301e24ea41f849b38426084450349298452089c38a8364910f0f8410080cd01a21d840bc4095812a24221f1d01b04d63dda1f0c3e1110e24a41f189c29253221c4948aaf07c1221e14e892907c2221c25589b287cb1e8437443e387c60f94254948313652d2e3cd94b8968f1df43a94b2d876a05fc9bc4b0b8d8a0c8a3eac0b90faa54f2581c3951ae12c0611086f78f3e0e5c1eb46f5872e0a822c0c6f70dea160257bc77b0ea52bc60ec8b9c95df0db41e64aed842e2f52575c87525952b7e1ca88e295b7157c27a4ac98d0e2562560d1b50ee235c2557c4af13852a963d2831694d30e6453449d7866e275a54bc29b0c4529ce1ae835f03de1dc41eb4a67a80a4572334c3870cd128f6224905893cf1a8c37649bb826a0bfa4dbc6ab060126d609789af843607344d3c1f902f10f861f089ae930731841eb495d8d8a1baa4accf7f04d23a120d6c21302fe06b2395c6f90f261caa128c07904d217bc1284955a4f24a72483c09b241123be0739226881b00d42da840c91db09dc73f440d979e1032474c6c5063d238e0c5835c91c310dc222906c88b70b8c0b240118022219c22d48dd887e417a46cc55f09d91a3615b831f063a1dec34648cf89e61d2c27748cd838a02ca44ec4e9091d22463bd87710dd5222e2938cc48b97172ca52488986f207a21f0c3e107c61132443c3e307ca216243fc55d090d21e630292a890ef07bc1eb4873827613d2434c1f903e20742431c863209e09ac7c3486384ce09d47d048598c72127a42bcefb1e02149c77e4837a76624140828612836706cc18347438436472239cc7430e721e32417cb870a3a296a412c4790fed207e35486ec903b053c409c3230fc7173c36792f88fbb43b40e747db86de4aa23ecc08d08e11f2e2e786c325f11f1e31c90f68f7b154491d45f18be217cc3c647b9a8ea50923b3ceab24ee3e6a391cf2305be3b7238dc2e905c6412a37ec38313cd1a862c293188983132c277445588aa130419583271701198e17393128c23055411f460b8d8651fa170c0cd05c1171e34a86a10b3d14e69cd908a8a571e8c30844c194ba0c9453944bb864e2d3a236c1550a2111663cf8c8688ab2dbc53383311735109601783f087d7089c02983e3006e21ca1d9c1c528990eae0179222872310cc2c68470868b169c86643438b4e17149a742f18cde0f9a170c46d0fed0b6e28d814507d6140a16cc639290d0a0606484c4847f1b0c28841db8cc20b540ed41638b8a4cda096c08f0bfe0982079c639084a129204fc7a30a71012612e80cd2a8d011611f8e01008a35d40248c6725da342413585af01e60efc1de812d038a32840188163075101261de83c30502342403b802d047e380413b82db05c21fb43df809f01ae0efc07980451aea0b642d787e911820a8432480490c150b8611f93111c010a0611f8e0104ee00b42d782d905b601146ba80f3077e0f0c1de92df1b8a0ea403c871923ed08fe0228d7501e64c5c703828101e608fc57e42db808a35d407983bf077a4d4a16cc3bf078617b42f58d0925be3712140c0f3077e0f043ed412d81e60ef41df8045074e35d2022c045000a07d40fe83670502328409682db05b2069c2728df485b713940e842d985b203cc1df83bd154e2aa41b5936a85b30a041768ca085534b545608ac9157104b61408ca101e60efc1e083c31c0e0bc401885b3055208d43f287eb0fde231c16c8e010e42441c5bd898316e62d2c6ed92f31a5a03bc330834102590b661408ca11c0e0bc401885b305520b6411a87ed0f9203cc0228005077e0ef49a58d0904ce0b6c3918df509b2376c874838706f62dd216dc0f315fd0aa61408ca11c0e0bc41b38045000a1e043bc87190ea60aa426c8dda85b30a04650836701e60efc0fa81fd077a4b6c6334281808a001427383bf01e60f049248d2d0502381c16d83670f021de40fa81fd077a37d43a9872316f62e141a0836d1a122abc97681d2850301142758004825b2d1c68440f3859e03cc69692f31bb60a046fa82d91aea0b8465082fb1c0e11542d988dd0fde04b411842e181e634b49798ddb050237d416c8d75034e03c4167803102361f1c3f5812d254d0b660798d2d25e60a0417c82f709e10a060798d2d25e6376c1678203040e07d40fe82811c0e197c16c8d7505ee32846ab85b3006208d43f588c7267e37ea154c65f05510b6616c80450902001216cc2811c0e03cc69692f31bb601140028c6709ce32840158d810f8e1fac3b342a98b6600c49774281808a139400240f381e635d41678045000a0efc1e1812d0502342497392df04be4bb47008dc50bce319c2d7802d23264c043908df509ca381a140c0f31aea04b406f8203077e081c0fa81fd07820d04580830b1aad04b613a826705b23802079c203040e07d40fe80f305fa355c1408e01025a09dc1358c6725da3422140c1f503fa080c10380f31aae0bf4096823fa5ce3424022800504d2120c633412d8f0e1de437583c1077a04d418a40f381e6319c11f8e0125ce3424134812c847f03cc6338277025903ce079812d8546080c10381f503fa0f041de8d5702f20c0c355831481e74bb46848045000a09ac2418e00808b0fa414080f3008a)))) (q (q (ReplayFast.packedGroup 6 0x248464c891d06160a94611891a8307006401180b30452089c008916712ea09f41e2836d27ee03d630f82a0802325d41148023044e00641ba836f04fe0f1c47181b1038e20e405994f1127626944cc85250f261f4c1248adf0df620ec41e8f6b1cb2201441588d3005a47ac94c834b0e5224344a381e301ea060c99d845d050608e47c1862f0021071e2c5859903b2188c14e8375134a077411383c712ea0dbc0e382490b3207647c485a90b16188c30182291ed609fc37d8adf036215143c98313107620f4415880111a646cc1a5827b0e5203d40c18093005a0b7c99d90a3046a08e48ba87e512221ea20eec37506de25d40e38249044e0f1c0ec860304523dac13f86fb036215144d28793062620ec41e88051002234c8f5827b0e52024c16f81d5027625e20ecc375134a25d41b781c70492089c1e393f7015e3e2c13f81b10e3a024c37d8313108620ec3e1882b0696078c0ec80dd124d071e47189988363238c4cc81b1078e09fc1b789750b161664113824915be3e1c0e38f8b0c4611fc3248f810b6a3e242e284452721071e11383c712ea0dbc12482291ed6066c13f94f10c0e071c76580ef05ba332a0d8c8e3078e09fc1b7837512ea008c1138019036225144a182490df607744a68281187653c2140c6fb0f261f6c57891d6836314bc47183c704fe0dbc1ba897503622644124817d253220cc418882b0fae202c479953d10f224844d49161130106c613f836f12ea467c41d883d100a20ac4009299050209ac1b7897504fe467c41d883d10564a6446988430fae238c1e3822900460064397867f107202cc64381b1213e25da41cc3c706de162c2cc8227053a188c07393f6850314bc47183c706de25d42c58599044e3e1c8f5899505023e2c13d862322c2321a140c8e304fe0dbc011822700321814a78899b016611ec140452f86ea0dbc13f83c711c625444ba89451292250c37c8249236606140ee8833106220ac4a68839101620ec29791eb0fa6113c140894692a3238c1e3827f06de0dd44ba89511346265c3c9824923ba09dca59495191c60f1c13f836f06ea25d437c817f12a226441249299106620c441587d71072202c479953d0a5e21e4490844f13520a044c0d1eb134125460bf83c704fe0dbc3c98213241209dc8e948e38452089c1ae818b032e09fc471893b92a2252a471c229044e0d740c588e3012624ec13f879302f60f1c904894a91c7238c1b7893b04fe1e4c114822706ba0d7c379818b032e0f1c011801901661f4ca78883d11a6252c39689518a8e26e249dc3751349238e1e3836f0b1616641138cf727ed0f1e13f836f06ea08a41138385071e3164471894484ff0dbc1ba8229044e26ac13f836b0706267c471895084ff0dbc4ba8375135608a4113893b0492267c0cb835d1906062c4df817b131e25442b38213139e2604192827f10860f1a4e7c22912ea0dbc49d824904960c04355822906020bfc4cf84e3059e320c4c78375135625d44e7832d09d63ea479e8fe71fc208ec2da8d0092770dd44d58229044e3cb47b58f730616263c64d8be7139e0cdc49d499d930a326c4ce4c2b8de61be437d946884ff25d41dd8229044e0c947d48f3d1ee60c4413f81ec8627543c49342859076201442183bb01720864142831303d91f4e3c9950f233e245a1b7c3750452257c4b9879306de30e449e8213233e210c41e87d711a61f4c4a982ff0602043433f8c2b12ce065c4ad86fb02fa45a439481ab0a8a180c049920a8fa70dd44af897306de30e449e919f107a234c1149097194619fc4748c2b12ae259c3e9819712b530e6653895b06ea25cc1b7895f045230e44a98ca30fa623a44ab47d3864a1f4a653c229044e238a1b7c95f0452089c1b7838706ba062c49e4ca38b3a08a42c582cf28b906c611481b10e5e0434949436f86de257a650c5690d7222aa40ac667218a205264dc22911d1320e114822706be0d743bd93fc95bf25d4113824906f23cb21bac29912ea08a42c58599044e32644e58375053626346418adf130a188c4ab860506f209247c5437584520dd417f813b19070a6c4e5858b0046166411380190c4602cc4b48c8327ed0dd64be829b0b3a08a4013858b004616641138019212e1ad43d1809f1ae20f5c09f81ef06ba188c059837527ee28241938932993308a464ac31f063a1dcc648c1f107ad321e4a1809b123d320e1148227071e0de44cc8adf129531fe110915c98f708a44dd49b7845226da63acc7518f6256c1c4894298f70dc41b9893c98eb254c4bb8377127d0dd61ba895312ee0de44c0437598ea0dd41c5895a98eb25cc1b8899e98cf0dac48c448f87ea123a4bac975052627041488c6698e354ec1d34c6f8f2654e2634c79d24d1319e49389750a5a234625689b08e0304ec0e743c98e0223441e4436f86de256a1b6cc67127a0db44ad4c6786d60e0c4a14c6184322f5262cc95f13560de44c84c5786de543a296c0d30c8a14b2062c6c3018930fe2af813b28a530f61348f7298770a740594c39845204ec17f4c2b8a8e1caa611c2290b161664113830105363dcc358826b0c463fba5fbc7910c0a1ca2475c6b9028a146c3ca88ea925308a416f8ed290f31e4443c4197832e24a25f5c229044e0e6c8b347318c7e0a32397c7310eb61cba5f2c77b0ee60e4c43b8360979f13ac27090829797) (q (ReplayFast.packedGroup 6 0x18c44ba898b0492268c4c68329066a24d449c806f0bb226224d1c229044e0c7c5f3831d0ef6514449b498b8452089c1688f70926708a44ab8be7126524e611482d11fb924ae4958968919b00440118019119924ae31880110452008c1138019124a3ed44ac82dd0166071477a49258c6222bc00882290046006413482df05e639a44668928915f08a4113926b1ed10616008836712ea0eec1148227125618b4468892d0f2a24e449285671316247418f831d0d6e1dec0fc8365123e1c0c0c28919115e473a4c5c939124a24ac468892d0f2a25d4316863100220d9c13e8023044e006419486bb2496247c1508919072a0e5c0598ac9126124e6468892d032e247c31882291316245449c8335123a43e4491851b2a39262e318822917ce247419482a516e524e615289750452089c48a83271ed2092448c48d18c621bb2416c51b2379201e108894a8fa7086c8c7812f134d1c762a38c828c63004438e87d30b32176c64d82850b3a162c01185990b26089c00c863100de0fd42268417100e157c05989c112d6262c49c832729e9201e1428011004e008c00c84870922117405981c519b11f4e38e82cf050a1e8448480110e924e4c3bd829b078d1d7e00883670b3a162c2cc8593124e25ac14d89cb134a0f1c3c98c6f0de6474238ec2cf002216742c5913f0d6a1d2c3a0897504fa004401180190e3a18c41fa849101660e8c15046318c62270238ec909050918c649384af13590a1614289a2868f08a477182d11de90a1646889c1136218c40088927050a1c741ce897504320d9c2ce858b0b32164c4b58999049233c48f5875b0f2e201c497882d19360d1c152898a8e3b25d410c83c5059e02e4008859d0b16008c2cc85930752065c238855f136212ac4b589cb135a31bc1fa884309121f0c04980dc8c630a14011801901660f14167801107620e9c0118599032e11c430f855d09190a164be8cf700220a145f583a5136225a44cc89a5124e0864008836712ea33c4124875b23d6201c41691cf02fa252a142ccf700220a141cc89cb0fa626c2317c975049202e438e883b100a0a0c31786310c4a00441b3882b283e20f446986fb0f26086432d86030ebe1ca404c85b323ca335a3e9c927134a25a44cc82190f2633c2142c94b1396249c67b801106ce34040cb828510861f4c4d1ccf713490a16108801106ce1f5c142895f1346026c2a39176850b0a1404d8669137134061d6801099ef234414d89c099e300441b38975049240441e64b2d92b6065c4b349638492523494c463385360e9a142c011075a065c4ba80b90776259c49e897312c6257c2b386f902fe08448cf86330f262cb441d814111561adc142832312ad33be14d83b091a323444934ca78ab206346534ced8ab202ac232848899cb015c87148218a8e2082670c9a1039d32de10e80af196b157c658cc57039d2d560c58b54994f087488e4ca39ed609ac7df455b843e1e7c1d1818d2156156c8f94c9981a200a2643c55d0ead26a691989a8990705fc894889327d531ee28692470d8e0b223fad29f08f61eba2f2c2e30461178e3fa85ca8ae717942b985e298eb1734a884c67a1a24e2262ec4d10ce2042a2e3c55f031a09fc22e80b109110f861f085c68ec30f843b043fd87c20ff2208c3e1082115261f085488b430f842d0455787c2155a0f5c3e103d531661f0953498af0f848ff4c3b87c254ca61cc3e11ab5308e1f091ba906b0f8441a4af187c24f7a56fc3e1240129d61f0947c830f0f840c34a2987c2386a4e7c3e12549030e1f080c293930f84948412b87c204aa4dfc3e124bd26de1f089c893570f848a6414d87c205324d4c3e122f126861f0921c933f0f8487e461587c218524cbc3e122c924061f08900932b0f84878470587c21c124c7c3e1215d26161f090ac93030f84858497987c229d2014c3e10051167e1f0859e92ef2fe45c949518e3e15d24a6c3a112e5251e2228424922308a45f3490d84d609dc72048e3802226144c683970c0a263a43ccf3104d2394241cc21729cd20c62af917c904b1b0c9c947db8d560c0a38ec79318ad181e06488248a5f16a499443c7a56a0042079c0d101e50d3e082834e86eb1c24a11436f8b522ff215cc15305710db62a8944e86d3020c92a42e18c7a0b82067c3e104fa25d4067434b98ba13da13fc551239908e630191b083bb0f14514418387724982008c183002207743ce8563242507764b4897504720924113827f04523dac79681dd1ee60c2c4c541dd83ba060c0578183002208a42b190a506390c4e0c291a484ff09fc11c829912d20dac4d2428181921fda13fc239050209fc1b583690626159c0c2821912ea02e41dd822912a631ec4db893312de1e5c19b83cf108607b40a1814512ae43e44b24313847209fc1b4836b002207743ce818312ce45ac358895284ff09fc4d2428184fe08e4633892084ff0a6c0ee42398452089c0089167133107760c1801124de06c20ecc99102fa25120c1c969030608a4113801122ce25d412489988307060c4b441b192ea09f415041838452089c00891671332089c0c1837704523dac0088f7305a206c44be41c789d612220c1c1830452089c0089167038e0dac63a94d51289071e11382291ed600447b982d1127e06c635883008307008c00c80b30306252c114822706ee3cb47b58e590136) (ReplayFast.packedGroup 6 0x1a4613a872521ae0784348480785ba4ba23d8c033023644ec1f647a989f61bc23b2c54500961974705859d1b311d7e2b68b66868f00b433b43218ada15bc190939f068e327a354c4ab15b11a662d982df29991a466c693c71a0d1a262b7856d1a7a4e7c6f6468385de09d411887eb0fd2231c46086910afa44b2318c10d05e600c411a87eb118e18bc9de8c4f197631aa317c54509e1171e6218db48b6300c466f459d8b6245bc9fc45698eee1e1437745679b92149c6ef434785e637ca190c32119720b7c646432185e60b746a141a7834e35ca025c04b09ed0c462b7856d0a4e2eb2187c65f0cc2364c186d3bd1a490ace08684f084ff536479682691c8d06360c6827f0802171a155cbe519920c843b88c90850b19646b441ed9d6e09a47d341e98c2e18742cf41d98c32188461d41b18d521a642cf4197842e1e5c86c41858386183a0bdc3f5181103d606680d1137d02f607e83b2813b31ec0aa850e80330614008836712ea065c0bd893112360e845f583a51242247c48b8919042605f400c8833108644f48e7401992ea06c405e80bf02f6061448d8011032e24c41d2891717d6247c0be891904920e84490821300460064059890b06ce08a411387d7110a076407a809d055603dc48e90f91222326c49189150a0224b207ac17b032e24c40088185123624641d0897517d6247c124827d0452089c15082770c3e3dba04ec17b032e24c40088185123624641d28917044e08a41b3890b0046006405983a11242084c4ba8beb123e09240be81b1017e02f40ec809d0f6220643d487e504ee08d42bb82b301ea53741858f3081eb06140bd891b0022065c49883a112ea09f407a41d99caa06ac086803101de53dc3d48e650fca530a0d8c17b030a246c008819712620e9448b8beb123e05f41d08919061e25d4124892104260eec1148227036224740ec8f2919ea07a20ecc9750776089c0ec830d03d907661138cbd061633ea0d8c17b030a246c008819712620e9448b8beb123e05f41d08919061e24841098975077608a487c831d124605042b481ec82f706144be8185032e25d405c828500220d9c01180190ace0e845f583a5016606c40ec893d12860924188950f10762014415828323661d944a491cf02f6465a188c011074a1e5c4a786a50dd907661a3856717d626644ba80b902fa0c3c3e188f0836316744ba80b9077608a411381b103b225144c8809b04920c3c6258e551c8207b41888141063a261a2cec219042225122b3c19713950c3618683111e550c3e4ba824900220d9c4068833049b0a0c3b291ce83d307b41878f68836300444a9894d12bd065e4938185002206c40cb839f12f9065e14d8185002209340cb839303d21e444e041e992d22704008836712ea18b430281e91331065e38c801112fe254c1d7893f0f2218140cb882112f50936011801901661c64142858b0b32151449d845d152e12320d8c719030a0a1400881b1049a159c1d681971275159e0088567073225f22b3c54500220d9c4ba891312d226944cc862f04321e4c1e6923310762c3c4dc42a5898e10c2126c1b1050a159c12685592466471c37989a5050a00441b38219054a475a126c9a5137208643c9801106ce0f3441d882b12ea16742c585990b26474c301824d073226648d9896a849b09344844567850a252c0088719075a065c1b38229044e159c3ad86f318561be41b2896702f6241a2b3c0110e320eb41a389a5100e00441b38229044e1e4c8eb89070c0605ec1b2877112110d1e2ce858b0b32164c4b542d58de60d92152c603121106161678185054a09363d2824c854b061414d8185050a24240c28631059e180c30f83c70ef6272c3af86870dce2712126c7710f3a0f1a11dce8505be39a20c2c2d5030a18c4008822903620f4c2b38b03074608ec7da88e305ba23341a3423b830a08ec46682f3125108ee2c585990c4618c40c288af05aa25d4114892512ae256c4878973054a093434186891cd23ccc7d9823b252a4c422b3c01105aa06143188023003202cc2b3839711c62344492895a91c708a41138fb512b2255c152895a8acf008c00c80b30c62061445782cf0022162c2cc8623075e0cfc2b390291d0a322c89293108acf0b3c00883af067e0b540c289250ace255a468c8af12ea09244b442eb85e63b4a16ac309030a24ac31889750b3a08a42c585990b26089c64d8971115e0c7c18e82490ef607e41b2899c830b24ac0c2828500220d9c4ba859d0452162c01185990b26089c00c82d5061223a418f831d139a1dec0fc8365133a25c41898933137a471c05942d592560044011801911a20c9c198898712ae0b544ce839512690b56468832712ae057c31882cf002225d41148227049224cc4c5885b05aa0bac76348d1925618c447188d112ea16742c585990b2625c412482e91315238e47189370acf24ac4ba8185017218c400883bb04fa0a844b7896d12b62cb41e9862d072a0e5c2b3893d12e608440bf87910df248d4a968964926f06144ba827d00220a841e989391606266c49b806f095e264a49cc023003224d6059893385d218c44c582690c6208a41688e7291c724ac0c2863112ea09f4008858b0046166400c899d05d20a8449988e3072a0e5c49a80b30c463ada49ac97504fa004404d82a1072a2502495c92b05d224ac19483351266))) (q (ReplayFast.packedGroup 6 0x47ba25ac007217d114600387b28813001c3f840f9800e03e2203c00711ed0fbe003878c8417001c10543df800e19cc9c543b398761baa190c007036a4e720d3c00719ca10ba035c5a511321a3a023c5f704be04b48c34007808e01ac9aa8006830319c4657404b87d21132023c1a70096011c23f81a70096011c240847303020c82188cc210952303a0c0c311034e06043c487770f0a15c4003865b0dce1b5c1fa94aa86230c440d3804b008e11cc20381810f121ddc2b785711b7e389c6ec84fb092a001c32d865118210c460d3804b008e13640d3804b008e11cc240806b1bda370c2b28c64834f069c6cc430fa5ba12e2102c1cb265d07de01692dc834f069c2b8856f086a4e642e341a783021ddc2b78785034e07dc375928c83ef06046d781f70db635320fbc18100d608143bb81f70f0a1baca1e8178834f01bc0c087770ade1e142b881a7181e2a0c28d86e71831069e0c08daf061e01ac02580470eee15b40d38d87220216fc44b80070b4a1b5c4e3868f1852235446b88a90f5a114440a8d8d0ca211e46d441a78096011c24a8d8d278e11e41888d071b52316c2b7806b030236bc18785ab0bda069c13886d3275d069e1ed868f11aa236c454888f0812147a0c0c5690ade06041d9928d086a069c025804709d2325c03580071912353436f85b08767012c02384e922a10c860358e051b9215946354311809611ec02342b58cce0ad214ac435262508e613b8590834f012c27280468303012c02384e51b3102f6147825c80d702f411c8d6b000e1694644856d0ade069c68e939f1aa6197c1ef804b008e0bcc035831118a635340c0847b1aca4fe414a8d508623012c02384e7191d0c360108262852b36c44244239817a069c68e82cf0096011c102856f0f0a15c433880070646429c16382c9003a243c3a5834d19fa08e42c185bb0b6e10cc6a68d651a9e09ac21d859084731ddc3c286ef199d069e16e81a68413110448341a7817a069c64741ff802648da0d3c04b008e13a405e82df1ad506060258485008d045e01c806f19b502f625a80bd05ce0fba050c6df014102f608b82390f0a0814191811705a2012c02384dd021a0b3c003806b0dbe0ba41718c811be6350c6c180fd017a0b240af93ab0b1e36bc880844725ee36fc2de914a822f012c2748046809708143c281170ad20c8c0c0804b064e0cd45da404b83020b3c104804b0f0a081419190a7021a01ac08b815f18a6069c40b806d10b50606104804b09d6001c0c093551a9906063c28205009612d4191820909d615a408b815f000e15bc46886df251a2e4c21a82fd09f9012e2b4811702be15142b7804b030207fc27683f5251a08e61748e0a83ff0824025818105a20b3c086806b022e057c9de80ff212e0ecc6274181809615140ff8d6b09da0b7c0c0404b800e206c2a2823903fe35ac6a6804b0cba167211cc569000e206c2d4811702be32242a2856f0472012c3b2865d251a10d42f080070b5222e445b8851118e442499f8dae847315a408b815f000e15bc1fa928d0ace301a104c2090c5e4ef425b87850eee1ba400383210606206c5c94209822e0fbc10481670f0a08141918007191215b42d4803117fa0b9c3f392e90f5a36641fa84df080e159c11c85e1065e2e82104c3ef000e15140ff8d4d0b4e13bc9de88071a3907fe1fa81a7822e057c10482050eee15bc0fb81ff0f0a1bbc1864117841208143bb856f03ee07fc3c281a7022e043414a83f50dde05e4186d28d1aad0a560d38007022e330468e810d0ada15bc9cf854509dd045e0d38785040a045c19180070b5232241f7806b09d6138c8538c531a9a354c68e83d927f210343338849157e35420d3c785040a045c19180071912069c1f7856909d6429c41986df052a2e4c1688d25006a028214ac1170ada1ac409a93c0834f1e1410281170646001c2d48bfd05ce4b643f680ed0f92337467581a70ce2244a08bc0070b52151408b8295062204341738cc109ea4ba41864311852a045c2a2856f0ada0fbc31882e905a20c446a14631800e0a5408b87850eee1ba42d492e91b5e1b645c9813515190a5608b80070b5235346b5803527f2214c3f7829519ae347214ac54505290c469cf84ec83034ef468e41178a8a07dc0ff83f5080e0c441f781171a9e245c1fa87890eee15c4241865b0301045e18883ef080e001c2d482e706de330496c87ed0fd603c43e488c7022e066c0d2874f0c621b6424186930e3e1a22188c3f5080e1e143bb86e9000e15bc40d8311172604d4946856714fd0c463c287770dd21384086806b000e206c18882e905c61d3c64081c51b050c46104820503ee07fc6a78c531aa6355c23b83111aa11d3e1fa80070a8a1dfc3bb8dbf1902120c3a7843f0ebd245e62981cf034a001c21f8ad09167433c43a88b2922b00b411a4913970603b467582f90591243e4878c8f05c6324a487c2e705da351a0d3cb83022e03c40d3490b82ce00cc6318846920f13ec3d48ce325952346104820503ee07fc4688d5691c71aac37548d189d6429c419cd99106634ba466c5b505ce4ba2457c327173120ce2da82d125d1206601c813e902b32246984691868220522e3c43d1b0d159e21f85c6847336d42b393c708ea11dc70282391a5113f60038c890b522d3c45c88b510a223049678d6f0d2236a427e82ed0b61) (q (ReplayFast.packedGroup 6 0x110c21e8a3c8b7b16f4960859e9a8700d44b74d41888643ca69ec6cb0ba1325e0aa8c9697331b2c5cc4d339eea09a473b4d3184d23e32697c3bf041534b635195229a5309d41358f888ea31e7432d877d0ea130860e28c21076134963bc878b0cb5348e13582751e5934767b9826b1fdd344e22494da9a231dcc95c4d0f81f2040c2794d0b8b1a10ca684c3ad07620adc1b24d07806a0d0a667c2f9199d308617b8c208b934fdc13985c89037206c7454d058fe20eb2681c08d0aae11c2680d4591f3933f620f802899f717bc03e84952662321267bcf7d04ce3fba67acf3104ce3d42678c985005203e40bc4437886e067a675c4e70919339674f843d08863a5240bc8172091338e1398e8299c309d413b8e7499bb09dc7fd4cd7a9ba09dc1358e5691db23b480d4cd382a21b42154c2a907060e3c1bb8bc2974f2e9c53f8a63065a29ba65ec679060132ee15f83a8974f4cb41958337174d32e60a38a64963b29c458e8bee996717d43fb4caf81164e9a529c34d058e16546f44a4d864e2ed24a6c32f066a2db225dc94d149a0cd425d4a4d949a294a656c02104b9327e300859e992f132c2874c9387ea13ca389ca5129422d82387c3650e1e1c4a648c56d0ade13ca647c2b7075932363678a74975310245d44c898f0e080c2894c83825200a243eccad10fa4b2a635c77b18d5282e505818899031b647c742bb8f0e080c15d804498f71d242db8c758be2188a526c329149930ae2fe8c2a98d718043644c65a8022a2a27ad2f109e9318e38a93cc98b72adc5a28d5f088a0012629c60f01060e5412e4c4f8b8a170c7a04c4b8b6e1a843114c438c42186436445998ada49622c5c5990b16188a53bc01b14ed185634784310d8e1852615c35504bd30861b283ac983f11843fb4bad978a2e8c5d68b8698333aac36c8eae9823001c2184c0f843a073a5fac6c907dd2afe55f8ef297d71b145a5409d83ae0272457cb7f115e29c22f9c5f317531c3c2cf47b58f6a1b2c2cf4b8994b60cbc5b64a8197122a041938ba8928b25145f74be593fe0cb45034be1a0c63fd47e1905f03b63d4a5e5d0c1088a166a4ccc99917e92e6620e85d093972e644e58bee975b051c603415d8cfa040c264815c85870b0c1b287138e26167a29cd28f0a712e8674e86d91d312e7e73f86d71d012dce0e5860e968b1a3c21746c98d9a1b242cf435384fa25d41e1825506a626141054b2d99a627722a0c5570a812c3e2ca82cc95eb06fc25a4ad789ca1bb2564c8c7267d2afe16e8fb2937b26f474046678436199a54bc5f70b3d29de010815c8acb15940df81b71321292e1a9808b1825282e1a9820a93c31cec3a283ee939b2e5c1948bde93970cbc53849c7871e29da3d9c0a72895015e02b87b2818725e4061809093833f842238fe89347268c4e090550db6411a4e0c6d90dbe412a4dec4451ced26e636c9036936326c48198441205526c621c8447207526967ba84451ef5268e7f88fed0dae3fa20edc6d90b4a076a4d0c083179609724cec081016526665cf832f14ed1bf637e899892d725ac747499b83f607cc0e84971933625c4561499b870a0e0c56b46fd870a1bf24ccc9e1071e282a3fac0830bfe454c3fa847093270b9c96c499182ba082a4c6c5c51e99262610d90c2930f3fc41798ee492ff1a7c183497b806e280492e8631930a18c24b9c73d0ad925c61c78be092df169c9a7496d8b4e4e3c212496b8db23a4a4b4d3930dda16dc61d496798ae082a4b2c0fd005103a607480e10415257e027940692b716a42d78eb292af08740c581ce92a707ec100810a92a31aac60f494f930a444a4a6cb93168a292a4a5c4df0a1d252615f825b005125161948b9892874e9457a8af912830cb45c9492b925627b249fc3b127c20c0a499c9330fd924f64178b929277155c29f4939a48a201a48bd1df060e0a6c48b483390664bc249bc0ef126b0c2c3f9493380561f243df934892634bc4181492da5fa08ba495cd11164924a62d98cb29227244c8a949278afe254248fc02d2206247a492cbdb065a2e8a491c9810a1d24862fb9412923f00b468b491d8cbe4afa48dc2770bd60d2248cc08d011215a248bd0df13ee435419683251725244e94f93c4921f159c164470187521c041d648f7895230ca46dc4a915b1235e5c38b8b09522e4246ac8d51d4609a47ca48d584d609dc72e48d18432279245cc7250ae905ee0bd88b3983612ac510489b81e2069401588b30f8a046a44cc9051067461c9cf481b84ea205e1398eac8e471c8c17982dd1fb1205616e82e71f5d201ea188b248fe3064c0c780288fbb1bac35f82c88f731eb42b947b38a1648523c6c3c1029e082a155c2b707260aaa3c4cbc10bee122a3c2c4c711351dfe0a881788eef033c146476d81d6082a3b2c1b5041519ce01c86728ebf1c2c1cb87528e9f022c105474384260cc49f24739843e062c1ca81cc8dcf1b0c37746938f06173c140842e846316bc1184007800e3392347c00718e91a260038ce0850b001c1424673800e4e72336c0070f71199e00387dc8be3001c2f84631800e1d0a317c0070e71062600381888b8f001c3b641df800e077a072c00701c916f600395428b3b001c7104571800e51d22b7c0070ce515b6003866c8ad3001c8764567800e47b22b2c00724fd040e00381028a3f001c4d044fd800e) (ReplayFast.packedGroup 6 0xe0c4cc500f83e631640e7496f92de34ca7fbc41d0be61ed25f7d00f17de3fdc5384bef866a0cc45f75011852604b2807cb9316fe0cdc52d4ff786662a32003c127036a001c0144ff3899e45c27f8c21113b93f0e2a38c289f7f52fc7fd4fa7a6263fda68ec55f090d33de67b82751a393e869898fe09f3b4a347cdd26513953e5634d86ad0b3d11b616692f108d93e462d79341046d3e367d582df1ff93e2e180931f060d3e1e34f84c909e5249e2d7892704653e16100823e9f07117c3fb4f6f8b223fd27b5d00b0dae403a7a6cff31d013d066ce82c88e3716447f042ef8e360bba799c7a512113cb611087a507ad3ca668891a69e3b50d4437489d89d62272786c4e10a1d3b4e31c829d1bae489a75bc5ed06913ab61e98c2b07dd3aa64f0915c9d470bdc9da4e959122548a12cc259051915ce32885729cbf1b24191442ba4ca10ac21685cf064509e64018d4a84e3191474a426f81de0aba02bc31f00ae0c72136c26f04e23e74136904884e309e41388f8484df397c756826f1d153406680827504d63e1274fc26b1f193a56069828c9d1b34446114e65941e026c5684e618abe04ec27b4ceb99d6122a72ec3ef0d1e1b4270dc6c9063d338e26e8488952718145494ce199c2338c70d4e5b9b3a0b3272cc085090d395661a851b18493946302879110411c362a8870c990704f46414b9f973e3a12203c3f5240d038607084069c830a24a384e2794520a02712c5471431031e063941c9c4304141b142ef9fd20bbc80e4e1f9b3a0b2a70dce7504ee3fba70bc0fd09e13856514849e9c273c3416e8fc29c2309cc7594e0d9d5609dc8454e0ba866414a704c4490886381e74c827720cd3816224844320c936de2ca8db69c07239c82f4def9bde10c240dd4ef0886427240bc81704ee206a700c5c9275d178e27d85e29bfb412432890469bf700dc3bb4c6d8b5217146364c33986628842568c1a9a1f343c1a54df98b66424a2e4d4f10b9137de1aa83a885b30b6432d4df58fa205a26f9d09304ee3ad26f8cf0d1ea616c482f4defa2721a3a6f6c73d0e661e226f5c41908be167a6d7c1f91b5d0b0e0c782c2838708a462b416585da05920ddc1c30376082a6f3c3c11b3a493a635c78318d5378e2c191729b930b2c323859c9b3b04046ce4b338a0e1132521cdc914862ccc5234a438a2e14745214de19de20b747d84ddf8b6e17c439986229bbb52143388d2f820a040469782c69bb724142764dd98aa2495a6eac4db0b8137465c8954913f5347e5a785a91a3d0eae1d5842495330cdc54c4dcd81fa52ba6e5c747189516f68c085bc9b932c84520851b1651370601a8dc09b8f1e6c1d94d819b022c5a5fac79b0ea51e261e08bf483473aa40d18f1c8b0b16342c285950f113716a17834a9b870c1c64783029b8300b40188e329b7f0e64112467d8f061df433e8a289b734b7c24548db95a2236c5704d898f3636226dbc5870c4536d61f384888a6f28a425245338a6e14cc244482d8f2e20b26d9c6c91845029e05389e09b633f3c16e8f1a9b5f07c40e64aa7888a25b24a4c227129120b619b882c832f0cdc0cb488783e6221a072c07f01c907ae00881ea952b2a541be8aa68f670a743d94a3f8cf228fa3c2c7110f091d7e0a991aa8c171e7c3af41e99b5a07a20aac1550c1536b614e80189b57019c6d4c05f00da006401447d584221f526d3c9c52935039600d80e495830e54560434984ee0d224e4d445139116c62e285b09b4b265c2e84da185da0bbc77a4c9fa72e4e7a1c6c29d0032327a1c3c087011615a21a7c303069e0c1a1c0cda1071a0e041c38aac871b2dfc1c68ac49b432b945f8837f1729367e18e832304521b22611d4451845349e1988a7e939b27341929476938b52444e24cb994b62a345368cb9151d272e69389ca915f22bc6cf8a5b064a29926cfc32b06622db2531cb6b064a0cc453143e187c21baa6cec1050415345e68b91f5224d358601081931ac1366e0a892450f0e16f21aec2bd06b909965788264828f2d8c5a68b611692051c5a84bad975a30226cccc5d24b1365e4c08510993f265c64f451580c225e44c081030a29099604582649b2b13bc0818cd89b272c5c594833315f536465948b17065a2c1258dd41b148e2a6458d4d8f948a2cf419b8b188f6b1ed41f74d8d962a494a6c5c79d0ea9360e6c18b189273201c49c877b0f69362661d83b30e660fba51fc351058d28965128a3e9b0f2c945228519166136163be87549b07506459f4a49824a04dc0144a2594920e1c5124d8196560e1c54e4131826204840144d7b889210f481d46358cb618d431b83fc98e331c41d8430f805a0c3a682cc571a0906c631a8637036250326bbc443000935d63478c109ae7255c1d442db842e0b6a6b7d52d09be08fa6b6c01103a6075401c8c569ad7155c29e4d6984e6099c7304d659fd209cc73f4d5d86b647626adce8704d23e0229ac58f032a14d4014818f227135660fc8091131d33fe9738cfe9aaf0ddc5544d53856e0d726a8d3130009353e6a2826719f12a9e1b58383154d30f661e8e7486bf0d8c0c7890f06bd35367c382691d192dde5bb82ac832b06540c987169a97535c13982671cbd3526272844c99ff31541348cfe9a8f4c543d54839828620e24c8c4b5132128f6864880311c3006c21948dd947a238446e9056947b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c12c4459872e1162145c5fb051521de11489649073089c54b480d92724a1a0aec20102b9202621a8c5a8c2b1dcc30a47d5803225ea061c06101851a462d28dbc8d070eec3ea45358b1a14d2190c1ef064116ae2d5868285af0b5c34844118b6e104237ec3f52519189e19588388c17189c31488a883832cfc59b8547153d033e1fa80ce824b4764305810e819f033c09281c1060e0c0407e8b471b6e541c167843509da398409e86fd08fa458c3f0899d244e01fc226880913064ee45728ab290131f8423e913f1c1e10ca37ec125038239840678307060203f45a3828f091204b449690b11565033e0e08301060e049407e84ed1cc204f4979867b0dfa122415080cf044a458c6318b33027a267489b913e8dfb19ec15080cf00be36ac0478465051a4e7c3be92651201140e32283f38836307a0e0c12500320fcc1de945321a20704a26821f0a0507068689453038220621f9c2a10786049400c945321a20fcca2681bd0a0706d4055851e87e70a84092848909da4344a2985030dfa206409290a3214a0fcc0eb909712ee460c6e843f3a4ca45041f946fd97de3592281c43516363dbc5599521275d0fce4bb90970cf6327c1f941c1843e04e402f9144824b157423f86fd060e0c0407e82a3059e0494147848508f210d468c805f00ce36ac226840310ee091c08791d9055607047a2850313064a2c619906d071e268a281c71329122cb405c9133101220343e188f115c6140c51841c1a9da00946ab81c115c60e3c61a4877886a00647018f45225e4a2c60f918d0eea21da7a2d3af1676260c4414e039a963dbc6abd0831c061b6459e4d19987e1bf6033855d0abe1bf45c98d1913451bf64c38cdb212d04966ab82a10aba0c0418382cf08f2128c1e1848508fe10d400c95071b6e5184092926513963e848288ab320da026c37e4d578542157423c84a308fe541c6db946124ca3744673cd57130d26662f991b483bb26640ee4bd7a01240047bc8cfb1e89106e20d90ec95672cec441cce713d9140e41188830a064fec5594ae580322f5c7e18ae51f424c4c4dc4bd7803243d4572cae5071e0ddc6198c1f0efa0d8c5eb4ae5803241b460f877d06c62af41bc8ae49f873f0c57150b1860e0b3c21a892d186641b4945838f225a3e825a3d15d03e21e7c1de860b168e2bdc19185c683834c4c0e0409183f208040484c39968e512a5d0cc1f086524b609484611b5507064dc8273174104de016892c824b0704092926518720b348588255026d451662b81d295730e2454a837115713466556914515f92f0e00a8d1887170df41b8838b1785453609c81270051452e69d944ca28b0e3c5ca5141811e36aa710c2c91c420b1a89fc47d1a7652ea4c1d185082e07cc4c1513d8bee45b289ac61928b544c664c87f6a25f44b482882731f4144b698994e1137326e481951298bee516c8ec450b8a16082a186c30d07dd355e9d0909695f32a545ba8d5715f141469898e7685170a2ca0e4d698eee0a826a6cd691a9936861749050930f3c1c6d089869b071dcc6c150a1a1423faa892c5f306c53c1e17382e305d23c1a7b5cf6b200d408e81190170dae407a154c2a91345448e4d18b92a23f2aa419b8a26840f081c3c587f6a23b1064320849ea2271fdc25086410861444633d8109220543a68748b86a20f257c03851039932440651487f695a74eec0e749e393c62b4c2568aca9b9b03d42524dc59b9a371287ec1bf036e12d287dc01727dd43d69c39030a1e3133c6d550ed99321292874cb91095e27ea871c3bf0589307e0148c99183d43862e79202a1bb0af46d545cd8b9a4be286ccc990a92128226bc4ed21a2135a003c1bd000d015602a80d4a1a3527c27b4137826e26040dc4fc39f8630d20e6c1fb03e60732517c51d0a2e28ba4edc51d0a2e276a866d0a703ae13ba5f1c4ad17c543164ee8a83095a2a2a456c62d115942fe61986872515025e02680969933033464c4b478eea2d1a57bc77315ed42e62118d3ca16f360c28850b580ee102a0dcc1c10372082a858c1b9026e024410542519e1638cc1288ecc812302444c050af8e0a1d4a33cc679236942b62da85b30b5241a284fc1510a2242763b9877b0f061ed284dc48909361702083c10729c5420e8df9062a0db2b844f284ad15b1360e3bd87830f0e1ed25b4cb69000934be69782c896130b9c7804a3994720c9c19a8b08861b17f41ad830d0b8d24964928c0697e32fc46c150598db61b7c75a4bf1a0b22fc41c78ac4a0b30e141c18ae4928b25145c98b7f065a2db25dacb19167a0cb45834945928a0c941998bb48e9f1b248d3457f810e1d3a2bac2930a4508c62ba857f04613606a0e8a0a9a4f02c4055898498c715c491347af98c604b43d749c7938e349c51549c78706271a470c2e111c12dae4b88d8094df007406a8d9c85530aa46c64a6396d6298c5378327172d18d614e80190c69415e16b8d1a836306c432d49e98fee3854068843093a727a44e9498d8b86263225ec793097927ae4f58a449f2304b42444d27870a28da4f5cb1906562c1a4f4c9e913d532f6a1c8a4094b332f47c54a3b8bda3e424fcc9f914b2349c5c94a399476291c1948a3898cf319c2094bdfa86e2f6a558c09b03bb07745588a2b065e2b1a4fcc9f917bd356618f831d0d9208042fa8d58a09f08046ac4999871e) (ReplayFast.packedGroup 6 0x1fc427e4fd9805a09a49834fd3a86a36225f6c5ed217a4d7233ac22904161fc433a926517da0c8a33ace5b25e2163c33a851108653f46016827725ba4c427e6c02d1a3d3f2e4c38b929f834a3c5a74fb59ef63a049f990249ee316342c18ded1bc53cee17f84eb06013b8e3f891569ce704ec1814d3f8eda095415b87830efa515a624cc490d912bd62cf89ab04b129de53b857e92bb1e8c4ae498ba6c2237242fd09d0a19216e0f9820102f11ede30f8c208edb008400a82550eed04968278c6b064501367ee9137009a00d40168fcb1ce604942418fde8d13014c2258070824b01347ee8fb5005a39cc01a8fcb1fb21bb423b86df1fa2217c603844b1f9901360268f3b1fba17142d481251ce61a247ef86510bbe22ec3f7885b0f551a260928e731fba01342d484831f964c4c902885a824b3f7479d85c5009a16a469f81250bbe2a9c45888bb1f9621543f7803b1ace1eac988826904e63f7c7b88fc10bee32bc8b68fb517fa3b8c2b4876d09c201c47e9844b1f9a1ea47ec41259fba3ed479d85a9024a3f2c21287b7109504967ee86511fbe3ed434482e71dc6425c1678649009a006469f85b908fe262c6b382691ee217dc657916d021e386c2b48dc714aa0a3c092498b9fba16a479d87e70f6f1eb40b18fd88d133ed479d8fdd0b8a2bd466f404d9e763f742d491351f9a10fc02686890f561f943f687e701ce215442887ad1ce6321421292d71fa23f2c23a8fde809b0134344c02d01ce39ca026c2cf1fba44d47e6843f1e76013403480d70b5234fc07180e701d639cc7da909705ce1edc7718c85007219cc07c8e0f1fa207249f38f711316023c3445135a27e44d47e5513f9fba3cec2e284450b52039c739842510961eb48a78af51f6944d67ee9135226f11247ec51359fba3f642258fb50dda44ce36f8c069b9b006401c8dcd21f643b247ac49311e9216e01b82cf1a7e3ed484b836f271a3b8c42d8ce900fe15a2070c0e12295047e034811f1a75322e0e280e110b52bd636f8fd88ff7069454f47bb83fe013c0098321037a12d23b6cfb5059e00740098d3f212e0b9c77181ff1c1e2bd21bdc0e30ed9078603b87fb0f76230464580a506f607823dbc5c510ba21543db87ef1162091411a8329169d44be3da8f789f5b3bac16e8faca25b1e7432d4cfda85a132c67e51258e164fb2569cad303a9447e4d582a083c712b459341af87ea483206cc1e301b206ba87ac03902f106661c9819885530eb47c582a8a1c709a47bd50b996ce3e9a858d0d11b5542861c089a2a11307540d18a9e9e3f3bb47918f1f0dda4c6a374c6e90cb61afc36081e887ef11742449231223a0fdc2d04d1580d20a742eb94932956236c46b94811a2909e613c881699bb337473b5087891638fe0968cd68c5f18bc2444e2b9c5609ac71f495592aa467a6d0c8391b410f863cd81d90c320f8269cc00518a2530467c432b80d20b3c4c3909719b6157c95140ad853a175c034829d29260cac0568d391745420ea2a911294730b3c51c507fa816291282bc1a5026d36163ba8d849f0300b41194ad59422026c56a40d5809e035256ec51915b92e5e0fd8f8087730ee41da8b96a08b108c4c140e180d2038281ecbfb23d62d5a7eacbc31fa940265ff8ba328de2f1257ccb6b226a2aea2fec26104ba17f49be41a395f24a140d14af99dfe3a2c0d29044959b2f6c1c18ad09573541c0878bb8952b1d1439d86190f6921f643e8fc6945b43e40ad83590415146e56a8acd0a3628b21b9ca9515720dcc57c500180d229ea7f9c5c504893fc609581788ec71d8c3704f798d1e10c2681cd0309153d5ea0483069c933de413590209773004489241db9f9241ac8338f5703b63fea5b7ce4903b639b2561c2f90e1d0d66045835926ae387a323cd9d0c8d2a765618a9d06fe2c5a561c37d07122b0a192c32506662ee24a0c94116dd3f564018c709e831a6c29b4b0da252043a323cf410c8e243a21bc43711a92a6e6e183b086e72c341b98a9a9a17097412f801b1a153eee148812c9bbf1dec3b88dde95732ae457c4f99930a26fc0bc4e21a03e3bc40d28e80976f4e649b086cb228d2ebe36f9088961f2ad41929500956b2edc55a8547175d1a2e1a68b0f282516962d2868a85af3e648228fd5210e41fc2f682d68e234a7c8a982630e2214ea6fccbb31a7312a45d54c25a9e6531a60ec235298637e2345c6d70d1529c67a0941d1c41281e5b38fc30a2e309469c8c1c83cb07945388215140d3e06100810b19313d161078ff09ccf09ac7334bed8b9e10ca538c1e514e12cfe1358f8096232a7c59f837b1621132e01084cb1b2d0276923809c97c7281c5f18bec921f438c4874e0f836e04fa701c55d09ed36f603f80d48d9b1b340ef49d193a228aa6d6c5512471368604895188e4f1e3c3934d579fda3f8473a8f3d0b8a2a9a06ec21922f6037268cc3ef0ba2168262dd11f17250e1e1c389be987730ec3774953851a254c3bb4b479f760b447f54b15a1420b8c6d04ae592f6339c84b83bf0acd2b8e048850e913741148208e8b207a226c77f4a978b5252642f045358b2614d2190c1fd064116ae39085aa85af099c16b49839b0651024bdd27d130d259617190568587009c161418d9b5a06321c5c38b162924e6055923c925b0e548aa48a98c8242e22aac5551fe517ee3c9953684b3)) (q (ReplayFast.packedGroup 6 0x56414c82910bae02b4a408217079e20fc42187cf02e205a44e2851d021a1ef46018bfb16ae32dc666817f11b50666036829d02d634aca5580e301d6030c28980530076144426f84e10606311433a40c380da05ac36780c3053202b2061c299018505be1cf8198818701b40b586cb26c20a7436194ab0d8e1b3c0b784a90566120426c847309ce13942ae850f192e07e41548303036608a406142b3853a01b40b586cf0d8e1b2c9b0816f095201a4a4985d7042e1b0ca5594810f0e0f3c41f87cf09860acc1bd8f0d069d0ace0a08509056605a2261c83d11a620fc472806d053a236c0b586cb26c21b0ca55877b0d6e00ec03494930cfe137c35886e30a1e4a1c4e2851d280205641c1893b18122d9c94044a9843a02bc2af813b039e44344a5834e82df01b414e816b0d8652ac367877b0d6e235c188855f243612a4034829d2926175c10b948102de0bcc9ac44a9853a02bc03494930bae085ca559481250e1474a00837d07962fec5d18c03107e18ac0a1924b0f9e2f140b4810d12ad0c4614e88d70bae52ac034949311b6345428e831117451016288850f0b9e10ba188c14306fd05ae202806d053202b414e80692926175c19b94ab0662235c5f58c1b0952236c188814509861d0c8cf883f0f9e05ac0868beb0d56370a261c40500da0a64056829d00d2524c2eb833729561b1419888d717d612a446d8c09063e0a8c15b8955178912a6036829d0fa20a7403684a9135a10140349493062205141e2821706620cdc05688d72956306c5f58c0900b2018459285fb107e1f3c0b5810d196d12a60368069053a524c14c85d7042e01b414e831100d2524c28c80af043a10140a283c506620cdc05688d72956326c5f58743098617ec41f883b107a1f3c41588d302d60434914829d194e0e143c984a917a6309c14894ac8953329c057821d095218145e3872d00b201842a28cb089874ffc14e8b3a880b0a74036806929260c4414c85d70986085c28c91a10f9e20fc576829d00da01a4a4983110532175c26182170a3246843e7883f0f9a22040a28c170eba10121e5c3cb1809130e073806d00d20a74a4982990bae085c18881451d8a236c10e8def11ae369441f87cf1046295c0b4810d0dda157c4ab910d0d2e493416584c3201137be034829d2926085c6f783109d8b01b4034829d0532175ca498217062205141bf88d71bdf306c8d087cf107e36965768c0486230c445ff4c1b9a564a3247bc069053a524c19887d18532175a3a1c8f718350dfe10b837f0fa21d0a52bca572341190610d8cb08c5f1e8461d459b8d4e1bb2213cc070f2e2f6a103c6410fee033410081f3093e109c140911d0b26081c01d802921ce01c2103c59b1b4a19043fb80cd093e173c14082070b1a160c6f7862e9d533bdc72fc4451e0518be92e862f0c4537be0c6859b0b2616344b44da58c82127c213911d05021fdc06685931b4a280401b8dcf8256253a6d2c641093e109c3fb80cd03e607ec2c989b68b3719043fb80cd040207cc24f8427050244742cd8a0102f2164c4df459ba23a1904140849f084e1fdc0f980cd0b35063632087f7019a08040f9849f084e0a0488e8593031a166c5008ff124b929a61358f7e8b37164c2cd848a831b190424f84a3040e0a043fb81f30b9e16342c1818d0c463aa4150418d8b26190424f911d0502109c3fb81f3019a06342cdc03b1b4906362c1858d0b1e164c320849f040e447414084270b9e108c3fb81f3019a080472f861f050a196414d86490b7e373c500925d006e12140af812b0052266c076818d1bde29a41a886b5215a3b148608bcb2722166a762c94525b24e1c7734dcf8c82127c88e84230fee07cc10080cd0536160c2c685931cbe16fc6e7899f2519373e324899f13963fd480c8aa71cfd36964cf80709b1b0c1c6bbc13124a107364cd8485039935462db86229a8b4524a1a86009a4b0c0c0d992f09a3747a486d8fd8985f194424a8cf3185e22fa65cc27726e530be43584b09763194413b8b26971716a432890d306912e265c48f271dea3c8c376844922652e265c483f51e292e267938ec50b8a3bd401a80a11e452e16168804c96eb27ec2558b8a951307ec0f981ce949b18746d281e886e30dc418949cd96ea2a223dbcbe318660e14559424f849e32e41f2c94d1499093e5c48b92847b4d340498d25047a120c453423d9a4a0a7412783e5077e0f043db823d12cb25eca8f47b7a5da093c3c081fd077a1edc180424f939a10d41e090a700de4b1412782cf09d63542127d2ed077e0f041de8b8514aa346c6a28cf91a9e259412749cd808a13ac6bb83c1214e13ac00292ed0b2235441678b8507820ef496289cd1a9d2e1697681fd077a07146384b7b9b9e38625bacc2f065e2ec20b7c29d2926175c056816e823700cc08d913b22352bfe1c58b75170a2bfc1b58b7a96eb1c646c68379070a2dd239cc063043604bc0bc920f0dda4524100904f0e724e4c36080690032261412d83fc8e73018c097821b02f2483c37691490402413c89a89af0e7201a41a982a0a26b01a400c8d26a09f062ca8b904ea17b01a400c851ea13b0954150428b893e0a2c250504f9bba0d927efd3d709150f963c383e52679383e0fc81fd1415142e28583ee81f703ec70742238f3e088a4dcc9b91fc1088e11183d69fbb15746db44fd8022) (q (ReplayFast.packedGroup 6 0x34d400282d127061fb4428932516d21092017c00b00f6001410181f5078600bc16a8d5f1a1a0b9c153402f800a002c03d8e1904ee4f8c70e811d1a6a0b749c3400b801607840058005005e32e46b1402f801601ec002820303ea0f0c16a8cf904d237fa005c0df0b8a0014017806907b20ab411e876300160ba463e411d877e0f049ad402f81be171400283c1077a0474167800b005e2a9c222864905624cf4369806d174d002e06f85c5000a229c3b182ad006a1eac11e87e518fa3134859830b00150ac62d39220823b0f041de8a55258601ec1df86a3075101ee03d92e7023a00146af8d4f006a359c3f688510b5a0786156823d18a10476992800503c235e46868267006a08cc3f288110562229c9628d7905c600141e083bd062a4bcc6f2815f060a047465443058782429c9908e1d188a19741a342b185c6343406f8d35060a0c2c1a0857d0561078600281e101ae4b1433083bf0782229c3b1830112c91d7697b844718ed198606f85c507b34cf43248aa683c301ec30183d903c20014330875d0ef21e1c37780450dbe111c0378a108ebb0f041de89d28cc30f041de806900da111465e43d987820ef43b192c3114e0c0452a806913ed0786049875c80f701ec0f0809304ee1d720f0c2ad047a315413a8c7880f7037c0f085c5000a0f6403d88a70ec60ab401a8d67047a1f943f48c7d18aa313463c88c10e4219849688da318bd01ee002802f00f607822d6c5a7128d078600283bf078635e470c8b7b0b5a00d413a82330fd2230452f8e1d0ec6024c0f08db91a191d8e5bb823d0559044e07781128ebb09cc67f8d7e8eb70efc1e082f724911d0e146827121ed1cb613a82671da11b1e36394c48e470fd48ef470599321282371cd831b2d04569a381148d8f09d459f46898aba14221a7c6e5069d09163ad876280174cec00582448b4b1b5c2d2857b0bb919d62e184410bc119962cf87050be21d5231fc2f92765027604e88988c23184487282c885531d24154461580223b8a011c02315e917ee0fd8e0e8baf08f43dd45bd8b4e4cd2265c9110e9d0bc600b84ca803f007c178432183f60c82072c23d01c9143e01d86888a130e5c332435d831e0d7212cc63f04b1022e14e808a89a700f405984c3837a08f43b240e1847a0382254c3bf1fed10ae51489e888371e1c30a43cb806e4362003c03d000d0d7e1df835e869f0ef4756432b991216f2178c01308350ace114911084cb08f4631420f938e28920d6c5b71bd905762c88e76826704bc4a740c7a6e6384a053c20f0422084c4ec408b8532022c0878133044e17dc034806d05661bb40d6928d1b0601842658979011e02a497380a700b21d3439d8caf018e03ac148837b091228b4a09815d033205aa0d6c74d0bee32bc1b386ed25ce01a4113921101520a441bd91d9282605041cd91591c363f5452a87231e3e405c7d790191cfe2e4c0d28cc113ae2aa2099c08b021e157404582b318720a4409682f081170acc37686210b0616e42fb808b195e0a641b3806d018e4b9c0348059242202a4047848901d60dec148814123b2504c19f826514ee13e40b592a12a361ebc0d6832b059e04cc5e541ad8a8a2e9c0128b1d0abe13cc9ca83cb15a2043441f88430f9e1f5c0b481ad14f10cae376832b13960092195c4490886417443e906884cb01b4932911302d5022e14c82b3069e039c03085b90bee089c148826501160cac57e434f8b720acc730862105662fc42dc806d103e268c07382911036022c5944311aa6253a2178c28102d50b562fb92e71b010ace62385b70bee089c8b692e7021e1ccc39e82a910721a3c29b816a85534b9c4b98671051244a20ccc5b908ea389a045c2a9053201640b580c900da01a406b80eb00c2022c0108de7242e06640028d3919fe0b8c989419981f236740f58af905fe298c61e408b8532018407582a900b200440b5806d00d20a7460f89790eea1df43c592a11ef24994a1a8011183e1e2c3be863d174e022c61e89390331022e5d384610912476404583611fba15742af8a7112e20b3c7d042a9853201640b580c900da01a40b88803025a4a8488982810d2649943ba86ef103609cc4e589bc833300444b88ee3157505c60b894e104ce09cc2228e6282e353ac2228d5a82d701b4056c16b05660aa40ac80e7033205c4061829d01ae018414c8291015a0b541888ab7135a1bb406284d30b6e541c6db82f11b410c4621780c52a0d0b56843848b164a04b44de89a5255a3ed2159c0e7033205c4061829d00da035c1de87790f024b0c056805916ee357c69c880917624b9c6b142a981ce05c4061816b053a01b41bd805900c25464a2f842f0b1a0314a838d02833305ac0b8806d02b610aca8c417182d601b40b8842b248d05c6036829d295601a4a49805900c20a6414885d7290202b41da8217079e20fc41d87cf104606640b881431bf22e8a0ccc805053a52ac0349493001e4a1c4e294010a3a2d5c81e862d1746092412386bb27f62f1445582a30fe20b52061c0eb01ce030c0b5829d00da01a4a4982a90332235c159814102b20a6447b85d706fe085c46d855f1ada44341b3810d1be90ace036829d02d6030c154819911ae144c47b829900a6517c01d851109be13843768cb706210aa60ad842b0a250666036829d02d600ec69594ab00d2524c0cc814103f2) (ReplayFast.packedGroup 6 0x1b9614486e481bf21a44cd8340801f003c06f4a2d801e42ea341c00f0d051bfe00786fe904f003c41347df801e1f7a3b7c00f0edd22ae00788aa8d5f1d0439b83ee8d3b1a743578a28944b1c2c65f49ed93da2c942578b3a942301449284a0d8c3e477a505d0210ca2407a4fecdab25f127de23a865a93d31dc43ce92ae93c70a7400c89e18c2e25a24ecc38521bd274e0e28011000d27464df807082cb09d40b249c78b6e1cf430c868f0b3d12e613982ed0971130e028804f098516f63d685bc926706949bd82f3126526f66c19270869f0b9c473418984be0d3c0c4858d0b2a053c669406580ca01746e749a583b22d2a34cc71f0d311626a81858883a3062c1ca81d0932b4a24150452f8db24c5429749919e1211047884989843601a400c8201009e03347f8434180d20064031805b068125ee0a8821b21ea0d024b9c8f70ec108267348e811cfa39e41048e4492e328bc28d49678f12243a4b2cab113f9255e13b8e2a92ab1eac60e49499e4a09dc71e49479e4209dc71c46438c860a82175c2eb009b2e2416e804c85d70b7c17546438c860a3249dcadd1469199610392f910b1001600286649273001472d450b800a142a48cc0052179245e0028d0e922300147e948f7800a246247ac00521f9236e0028c8a8aff00142bf48d3800a44ba1bdc00506f5217e002885e9187001454a48ad800a3de21acc00506b1191e0028646870f00141c348a7800a3462186c0050619001e0028006837300140dc4899800a427a440c0051cb921f60028e1e90af00146ce480d800a31d2404c0051bbd06ee00281ba8fab001463d47d1800a36523e6c00513c1145600285148f6b00143da47bb800a36223d7c00514151e2e00289908f0f00144064781800a35d23bcc00519e11d960028c908ec700146084599800a16622b2c0050ac91d6e0028b448e7300144c440e9800a03a2339c0050ce50f7e00283de834f00140d3468f800a1a3a142c005050919b6002866c8ccf001433345f1800a17c20c4c0050311171e00285c68b3b00142ce4571800a15c22b7c0050add15b6002856c8e5300148614569800a15a22b3c0050acd040e00281028a3f001428f44b5800a12d2388c005132903e600280f887df00141f7420b800a082a228c005053a00642c484511f29198676482dd1ed110ee16882e71dbe3b5c21d8ed88b5b0b441738ede8b4b2ca419a8a408a4b0ba45c4446d800a37240108a6e883f25248f143d98e720ea21e1c4470cc50f06066914c877f1dec5d443bd85122c321c1c69d0d5e167a1a3c0050afe33c21a0c0050436259a182c00500c633c216acdeb22010a2e24e848a848b0cfc9af423d95860eb2119d289025a0a2a03dcf0305763bdc03d8f050ca208cc23984811df6246c718423385763bdc1fa807b1e0a16bc15d8ef71e0208cc71884771df617ac328823d17121c7c30488bf0f5a230c46385a51dfd08f615d8ef71e0208cc718847700f63c1426f8eff10ae112411e826b1d96020c3888c02847b0aec77b8eff0892137c77e82331c6211dc77d807b1e0a19442d78245185e449c77c88bd0a1e2edc86788f4846701ec78286510b5e00b413b823306921f9c2bc87ad047a177a15dce5f1d7e01ec7828f03055b194468342a784d64d72122c06d00f63c1412280e704ee38c2122c29d00f63c147818651164e08f62248efe80f7001478185a9014238c4016807b086a091477b82a707e216449898ee5109209a44c382d121663b2c2db8ddf1daa043c338873d047a20e2122c3f500f702847188011055a09142dc84751df6511c03d86590c2e0aec42c82070a1e260c97c42bb9e06004415d8ef90a1e4e643a78bb70a0e35bc77284df122d0aee21f8495141a2c7c04d8aca80f7028412285b9288e11d477d82ad1c623c0c008807b1d9644f42fb82bb1df20a2c21f849513c62c7c04d8a0c8577014c28791df03c74114889407b84d201ec95687e5219e47a425581e2848b0a9c12242ad814238c478180d701164ab476542a79dee0284718802d1e06192475483431d7d091677280051dee0284718802d1e0616a40088ea907e21644989884904d23c1c8598ecb0b6e377c2fb810f0552167c39e823d8b7e3afc34782b11df20ca42e540a1890a11f477d8f030b52120c77b8ea9006a0fc442490b3219e08f41228ecb23d2124c24a8ef900a610bc2df8ee501423bfa122c0e71e0654c40419277227a3afc13e87d50086432a11ec4831d523c0c2d48ef7006a0fc442587ad10a61fbc42490cf216611f401b8ee524ea0b3c78382d10b6e3b54338823d24ee20e475f827d0b7e4f245a7423d9df600447658cc523d2149442b8495120a4e7c77c841f083a1fc45dc41ad835a3542101ce3105ce39d20feca9d15f62df41c18aaa83eb010466d41e1848a1ca208ed02f0472412206fc3bb1159011602d80630fe1001608e81e101be0014101877903ea1e1c37784d90a2201140bc928c823b04740f0c1fd258a001410183bf03ea0f041de817909d604d40978c4503c22e4a0fed2c501be001410183bf03fa0f043c383bd008a0aec94694550a2211b426f84e10606143c49e80e7181e07861d3897a823b139c00240df87ea0012053d2bd00f716a41348f80805f029c93189d08017016c0318028800b002c00282ad047a31ca002c00b005e32a46af807b0eb6)))) (q (q (ReplayFast.packedGroup 6 0x227c2c89313006a3bc41a18b4f0c9208b23ecc4451de1199e77886670ed31124776466787ea1da477885a9090611d423f8e2f1dd609a41398ec91dca022c89e8a4b1d7a199c7748233190a215445891df0c920c62333ce2f0a1e199c7324769964a3bc42d487691f02120c717476988963ba43f2885508ea3bac6428ebc845b3bb436982cf0dae2e246e58b3518963bbc77287190712153a0e8c34d05d5054e10f81d081d30d346f4808314a6165411682cb277621f400b815301d206123adc3d907611d2e2ca81f90402260449c825b06c51d0687c84330b9e0c7a050c9e701411cfe3518e948dc300646218c2288a7114c0b540a18ac61b843a083a52a2a028496489c901565192050d1f901422bda39ac7350e7e0fba3a0d26f17dd1b869378a550d624a5a2a5c0af019d09360be8249049907863c8854b11ca078437088fb0ed21ffa2a5c791119223e42a5473783de269a37ac03911b6039c674938d00fe15a2372c221241d1b3e36b803105e624a466f87eb0af6231c97a46cd8eea1e0c47146ad89da15bc26b4673816202ac321466b8f964e4a321c5cf08520bc401444d3a6de2844928804f09a518ce14e8019183d184e00a801b11ee01c22fcc177068d14664ed89df0a32285a2d2c569044a19ca292c7eb0afa43fa1dfc29d00320ea41df92ae898f27947128a20891f4dbc01b8a01271a229425a447185ce1492237cc570cd911b62d28afa88cf2dd45c34463a7a6280221bc6e50b3a008411688568813338467b8407810649721becd2319e90afe40b9088838f1d2c17c8749080e01b41be90cd293a0afc1cb834d0d5a071c00387410e6e19c4204897500ce1dda204c06d04520a840338dab022e04944cb926512ce11bc66c44078e961d2439b8d2d0ce20be4203936927761d2c3a484372199101e35684090d5e0c6c33882f927761d24203843786f60df2203c4090ce20be4357831b27760dec20486af0e9208a43a582f9293a0d3463582bf072e1d0439b831b080e071c11487891026118c21b8ab71636018c02d84670051118e23194db19ae44cc61244639b26201c7b744098d5a1d24204837d05f21d2c3388229132e26ac37a949c881319c4114816b0d5a28a2203c2f921ca19c408494050e821cdc923868f0d9e1abc114874902b64eec3a586ad098e273c26f845114521d6c00d82a101d2426a1dec2a100c61dda1bec74106fa1cdc17c84070ce20b1c35785bb04520ef4204878908be3852204c44b0fc50ef617c837d0e820ef40038409051e0e9a204c46d07a20e9a203c67105f20df416582c70f06040419143df946a28ac1998a26877b0be41be80070c650df62dd867104520df41ef86af0ce20be49dd874b077a042430982bf0202007401083970b76071c3518229091a101c20490e10da2163451784708813360c22f840487bf19c41cb85bb0452447a1dec6710b76071c3a58741045212341de899713ed0ef633883970b7608a488f8397069a10046b4437d932e44b21a2c6cd0045071e17c87410e6e001c33881c7072e34ec164834505421b341be85bb004651ca1bec1c7072e19c417c80071a760b241a2834d05421d0439b86cd0e9608a43568f95139e008c3578601244e1b3c2318cd8868b071c3a082291a221abc20486371f29071e33882f9000e34ec1654007800e0e941ce8161120a071c1a28477119d0d16003839d038e454c33883a5059600840b0874b106e0e8c56981f3068a0a3489682a0868b19c411484910bf216ec51441c78ce2001c1d2839d058e0b2c0a98323000e0e7433883a5059600841638153038e06ec11682290d5a31aa116c28704b9071e0038671074a0e741658017003a05843a582290c82123c87d40078d5a001c3ce8561224a071c93d92e2838f1584003879d224a058443491f90645001e2b091f9140a001c0ea90a702c204e48fe92c9213a21da003c2a1000e11dc2518722800f121c15080ab1b0a19c411481c723fa44941438bc1000e4f143fa90f123bd001e9199289081e4e7c00384ee838f05848a9899b051902be3a3873d0e661d242db80a107de0a1405781d5038e19c40b08975125a456415041c78e921d1c05781d509c6071c3a487472546004456f41c78e661cf405083ef0e9216dc14283bd0e8e02bc0ea81c70d4642942888a5f1a9627b20e3c7490e661cf4050828500da071c6b882a0838f1ccc39e80a107de1d2400889ce815f1ccc39e80a107de0a143a48011015e49bc4e782a08143071c3a387490142428c30f866b0f06004439989c7068a11d4252822c868b1d243a380a103aa13ac3a380a10911071e3a3874901420754537866b0f060044399821d03a618644e384530fb2071a050c0af014213ac23e861f0cd61e0c3a480110e66271c24f822d889a477a050c7490e8e266c537861f0cd61e0c00885b70e7a186462180af0162360c2cf83df01422d5449c8de912a60f5c15040a18e7a1e0c30f8a6f0e8e1d244cd8619015e16dc0088d830cd6167c1ef8c4308fa1ccc4e384a70906083410d821f0d461ac452a8dd115660a8413e80a106fa2f8a050cab70e921a8c33f819b01423f8c7f68fe71e7a3f84116892f13860d14475940287bf4e7c1ef9243043e37a43214a6f8e921d1ca0b90ab09c611f40ea4a5f825e4a3252bc29d0032265a517c453132925d613e89751355) (q (ReplayFast.packedGroup 6 0x80411083d70eea0a3c3b881f9094d021e11083d70ee200440bc80450ad2147c0438362896f08841eb87750ee23cb403481f90402129e1b1812d094e477a24cc49904420f5c3b88773234e12dc0fc814b06c24f3c3b144b7851e08841eb8771002205e402292f90ad20d8c2c6941c893308841eb87710ee600448a381510a26011440e91da892f00444d78037129d10fe07a885a885f059c4c942838fbe202c14143e38fee3e1421543dd99023e4a1edc7490c4200644ca915d03e63d021d5c7330ccd0e3647b89be861f0884372885b1bb9094e33e913083ef01a400c80f5098904ce010876d0595029e03489ca812f26cc5624047804a35042248ff8804b406404b8ff5092e40647a185c5014e025c7fa90f3008e00947b78035259e341c98982b110a612b416786d30fde04cc73f8d6521de2cd47bb951d021e0d343a683108267025c7fa90f3259e2124867847d0a96401c8f48f76814f192404b88e51fe9025e09983ab012e11dc92e8483200e0f7480d4097814e0eac80c8e7f012e406c476892b0896330c7ff40978266029c03c83ab012e185c49582690c61025e03c802d203216a4099844b1ffe170c1ed84350c9236ac14985df01da200c7a188b1012e3dda099c0790c920eac80c813326de143c21a8fff0b8616a42ef88b110aa094c0fb8f43190a11d480342539e860eac099850f1ffe4dbc21a80790c9240642d48319116222ec42a87ef190a3e0488a4133814e01e41d581330cae07dc037892a8267006c09941f791da020c1f1413380de40640998fff0b8610fc1ed8079014e192402383ab1aaa24ac634829b02f6437c3c98c6f10763d0c2d4831911621eb442a90b30b021bc420985cb0d7a1264455413380f2029c02383ab08961f1c2179399176e0a6c63486cb284212dc27084d921be05ec88b885b0e6e405c38e87390d522d9a053c07900760eac00c8639014e04cc00d8021183d029e0fb8e7f203216a403c86490756143c7ff8233087e170c0538f7682670eac03c86390076006409984a503e603447cc413380f20eac12981f70c7200ec00c849d08ea31a4099917508e623b40e0901684a70064262885903e6267c28741f780f218e41d584771bae131442c925d1312143a03cc1f700f20eac00c825308ee120c4af84a314020a844f6822107c6020c4cf4253875601e473f82531eee09a44f64253804a07dc03c83ab003208cc029850f070e27b442d88ed08ea17dc0f141f780f20eac8ef407987561c8c22582331eee01e41f18269090639fa03cc44b04663ddc7ff843500f2406c23a900719f63d0a03cd3332031011e80c82531fea07dc2d48475200e120c73f891f0756094c7fa81f7008e120c73f8475003200941348f770bee44f403c91df0942257c88990450a1d01e612983f51fe9011e0fb82531fea120c03c81f704a63fd41d58e7f04d23ddc23f90170c3e11fc2fb83f505264e14023936f0fa6131a03cc1f704a63fd423a81f70cb2195c1298ff50756006480c90070906185c30f8e7f12d227cc03c89f1061e0b3c3438599203907de1298ff503ee11dc803901b00760eac1c6860f01060f762409017007600641fa813309a6123c11688b51fd10e3680c8f430b8a406c1298ff508ee401c2f583dd0ca2168c1d580251eee0f8c5f689ef23861974a818fff071a112c103892a83ef406480d86510b460eac73f88ed13de0d240fb93e70bce01cc318d3851eed094e80c8253092f406c1568f4284a700d487983e90756406401292cf10a6212c3f787ad0f8239fc23e90070c623ddc47286490ca6094c13e82a11ace4c4c7a1826704920b3c5a784851fd2280c37a86d3072e51b2129d0f3259e212486791e9092e40642f78cc500fa212c3d690b3218e237c12982670e063d0c5a785c52626209c12048e5a1e640646838f428c631f0473f854b810654c41d58407006e009423e90f3259e212486788eb10961eb400c9019227a3d0c3188d07169e1924369810f23be0e742a547c1a1e64b3c42987ef0f8240642d383e9004a024c7ec8f770bee3d0c6838f81262619246b2810f0bb61d34a8e834d06210eae80c80d701ce39fc47285a901163ddc1348077121a3fd487983aa921b23940458f7701ce39fc06b8475200e346c24980c291cb039c73f802d01ae406480d85a30ca223b468b900705224f9c47248eba00e124c25191e924ee3dda472c12d1eed06fe275822c836f06dc0df820a91c735cc0ea48cf92ae38ac1348ed08a3725c449d851a83ef07dc9884679858a19e416448c987de0d442ce48b5806209d417693008c8309ac51d437ba21a00ec029864118ae0dec287489f84ee24ca43ed31123ce2e2a43cc2f7274121b6404873d0ada271a434c2e91709213e5c986d721c62e7a41bc987060e42845c9480faa0e36dc6da47ff9a661fd66a190e28fb331ac18f47699a76183c3bb42b3856613c208ac7bf0f92069408a464383f6403a2bcc90d10f112c6407876e845b08b43ec8ee70af238bc24084771dd63bc48ea8ef30b46194401f80e700323af43b48319116222d442a88c10962321415384931dd23b249cc93610106190a2bcc22d1de63bc42d1865126220d243f385790ed24c123eccef1045a3bcc1568ebc896321b425847698ed23bc2156c4450559199e39e83ee845b3af43338ee70fb24b3c42587ad109e) (ReplayFast.packedGroup 6 0x101c66384c30379146e2d3875c8a3317dc9a2825e8a1b4f6454c8a5d06662a42192c32517362e041948bf2864b0c944a044fb946a0cc456344cd8b06163470d44c9872211320ecc79b03b20fba255c1751421023664c8029011a1fda231c0d1093a081c218437b86f610b220ac7a10dd10dee018802d1b821bb420a84e51c761a5c35184df1c6e08b471e8d2b229211245c389ad05c60b440358e2d2776184429f8bff16ce13ec1bd8e34882b00c40168dc100021b4c21a844b1c6a1bb471e85c30b5217844588855082a13ec26f8e36885b00c4a4b440587020ec403542ef8b7619c452b424d900a20ac126423d872636fa0b8cce90032497401b894f091d0236046820a82a31b14611401b8c7618e4a0840138036004c45280e7271a12d206dc2a1051a07ec321823c81870324964806124ca308c2309112815b1e4c266872a815353ac13382731cc501ae054806b01b6030c78e872280d70fd403580a9015a13ac4d184e709c2036c01d815102d64942035c03b01b602b427584e109ce268c0a880110036014c02c892302e2134c035417182762e4c52f82ee80d702a4008803b015a1384029801b1246016406d84eb09ce268c0a88405015a13ac4d180db102e01ac28d8ad502e21462202c9f1165212ac59741518eae00440ba8135025e016c1c689bf070e03945c98d6b0b922c5454f8b390a8e2d0a056c0a9007605442258053085a02b426f8bb700e10546054842d09ca137c2dd80db00760fd42028151015a118c01d80710a26344414d86fd2592272c0124463815a00ec06d80a9085a16ec26f84e5080a016c06f846282a300ec06d80a9085a16ec26f84e507ea0544202c0111246006c202415187ea10b427284df0152036c246903912260542231c03b0152036c00884771ad6144ca818d8b0c1e24ac6808a0710c510160088c41080a143442f81f10ef647e4350874b05fd02b605680a987ea02a20eac49f0e0a03f433e40a9802207542d1846307fe00ec23b84811452257c05484f109a2132464c9112815311dc4af87830076138433e80a901fa17341e5446383aa004401d847712be0a0423145a383aa00ec00884eb09be16ec23b895f094e081c97c80a90f061a4c231c7f7087e01c2054d1471b2e02a423141d587fe07522c2c987060e43a20eac58508e6036c2d184eb057e172c2d184eb002200ec2c28461130a446402d802900d2117c26f86e308e6117406d8db30e6e216c0858c5d0a6e167c2e781d5100e4e4c4f641d583aa17246709153270a0af44a290e90d462c3c58445cb802200ec2c2846108be168c26f86e309d611cc06d85cb057e361c7dd85c88b97004401d858508c2117c2d184df0dc6036c038850f009e14dc34b86fd2071168e2c28011085a0e342d1829d0c72143c6e6438d80b60e322d1c01100761614230845f085a138437180db0dda268c2d185c9046604b4029829113a1168e5948b41286237f22c2c0db19d61234272842c8a9710fc41a87f72226515451440db8a9600441fa80db08fe16e4a258c390d3628a4289454b80220fd406d84750a9610b4289895f05021fdc07a92508a970fd423a803b09d6144c4af82810fee216c038451382d6477a25bd0831c4d036e25b801107ea185c4b4847f0906075430f829d08ea16e432c8657085a137c2b6859903d20b3c103889b125605ec035829b21be036c26ccbb70a1d036e30b861f053a180c008885f149a35ec507877b01b6026c29d8acf140e474a25bc4eb1346004430b896909c20a7424184b71fda41547479043005a0ba432f8b930cee4ddc5b844b789d6268c008861712d213843248bcd209641047a782ef0cbe171434842878f7222fa0dec01122c6020c0da81bd10ee00a44d0828701f1129e70a84a10cde19c45cb442d860e10b224cc7bb0c4510b64d186ed1f95080ea1a8aae82e3026c0358816816f2474494406b9d1e39d42d4806b09d6137c03d82031d12059c66a406b9d1e39d436f8e930dda02dc1678e8f1cea1534743867f060e25ac0b88e470b8a01ac32f84e11d1105c62248e8e82a31724403412b80f60b9c50440ff9c1609d4708408780b6021c1108069002203fc0ba812b04c903fe0438f2d04420f5c3ba80690022216c07f8304825702ac095408789320884008808700720054009885b0609021e043805b02a1021e4da808682a308847968069002205440b88f9905c2477a0b8cf2d18fe4a6c11083d70eea3cb403480110b92477c8b687f708c21de20a8c221002205c446e858522da0a3c1a3812d02a2444c21644999e5a01a44f640ff9bae477a043c499010e00942a5822107ae1dc43b98f2d18fe0f14034815f00b6469c8238f4f01fe1cdc0bc807b02960b9c1b785b10fd6268c414833906163ee433882cd094e0d8c21884072a0e136207fc069002205d4132838701fd1266043822107ae1dcc008914702a205e402d87610afe039407fcd4b1649021e2a5822107ae1dcc04f8499228e05442898179103a03fc04392f109c6425c18091228933152c11083d70ee21dcc796809f18fe01a440391a7093204d442d8737270226ec4bf86b312722ae41b18409080e301c36f8e0a893308841eb87730022027c4cf91a700420a3c63f8bad010e126425b454b98fe152c5924581900e04d43bf454b95a20e3c60444d9902e2c92253cf2d00d2))) (q (ReplayFast.packedGroup 6 0x4ac2dc88d715fa250487141a384460fd430f81a284470fd411183df88ea0a740f183030256119c42c84c510b6143a111c47503c60c0c09585b90b1636dc1fa867d07ea068e0f183030345078e1fa819883ab22cc604419983321d2423a80db0cb2195c2b68367053a006427284830cfe16e4301861703d225a410384df09b234f42e88e1b0ef614ec0d387d3053605ec88b90df0df212f410988d0834f24a414d89ca8333036c14e801905fe195c32c861f13c2166206dc1990256036ca7b90e881b716e408784df03320064272848303aa541ca258c4b1e76036c79d85b9003211d46db840103c6541c087848307a60f444068223034e2b8c6ac86d0844700640fc8737063a143c57186d083ab066435581a3825643a20ccc12b034653dc34f858b0332144a0d1c4e500d2120c0ea8749015e1a8c111893d004a068c1ef41d58b7211d40ea80111b6e19f671388d683ab1394241885e82570b3c0ea804d12a604ac3a4848309ca19f442fc29911c519f600c81d5009a0b3c42f895302561d241fa84df08ea16e459a8db707c6477a0eac4eb07ea1bb484b82cf09c2010442f85b9090611d428981d500d20a0433e8941138a00920eac95f094600643dc804903a9258e14c872292af04ac4a9c2e305da08b242fc29d0032217c4f0895290bf21a484b82cf0c3e33bc42f829d009a04bc287485fa12e0134270829d082a187c30b80190b72255c09783f510be24a24abc2cf19dd254e32c8657059e187c2cc494185021e0c3d9940d063e1caa49dc29b21bd16ce037803b00d20064376943509d605e4028814b183e477a05bc5b3016d1d762d9875c92670ffc4c1492f80d2114c0b589cb050211843f189c892534a34012468b848e09ea0d9c303036632b4345491f9caa2a3a471c8e307610ad609780a081ef03dc15a41bd81ce06f248ec3f516cd246627586ec8a974f1424e823285df21bc177930e86b7071c9e1435586b60d54180426d84da422212dd429208a28a47c141e3972e4402024c54b087e485c024825b03c512de06484b69227338436f80fe8b630b742d8490da4ee3e4243cc27710db2afc17382d11dc11a7635880cf190d0ef600c869d10da0f6a1a3c30706060e4c978434380b605d40bb803900d20a848ef80690032034c1a3827085af1e6c1a1412380d2006416b9435013e1a8c09186a7104e27841de48278bee25a408742d7825e027c3518381024613a40bb84e309d65494853817500d200648a4882700d204bc0bb817504ca00642e482d703820e3429d42d7a99e0b5c8269031168e4bea37fc17f0dfd13ee43c885b1a5d0f7e62d83df066a13ea476c8ed150523de94590c5065e2ecc5d584ad13fd23d66808523102d23b65188a6d151e29444b18a4491d71234272848a91cb1cb403d48e1a516374483690c502220cd411648dfa70e3f82375c02d26cd0d0ea0686eb11220764589427f815209fc1a18d5a87832c7460491d31805034606883c11511230e7558c6d1c9922ee3f883628563171415848b5962e2cac8e98b22914b014c456489b8aa2445a14fc29f0549162693786a30f3616248ef8563144a4a0a2c4c5610c3e162244bc55f039e466ca2348938076441a446c335004921c67288c2890c71e8c61d43ef87aa0fba41aca692051209e2bf800a9033039c203480b83ae24149328c9e8d970fd42a943e18d461e6c365889707c120162af892c8fbf43ec9b7801900e229d464c805311191f064ee84af15151eee13b8e668f7343ec92888f510311dae2248dba8ec71dac3b187798cee34da3b5d093089242323b1c06f21261d8c835803520523d9c28d908c8ec740a403684350a1e423433b907521261d7433a88b1117621543f7836f17123d9c3d48bce8ebb16bca68474b977e354c1c04739802242ba395c0690532295238ec069053a3192386c3990d190b5616a853685d70f44150404d85d60ba402646e995222a4c523468382fe1a0a371d19f112646622a9c5510aa51b2e2ae873e807f00fc2d1899d06c91b0608482fe89eb0be427a446f803211ba2c4c6a30b111af62c688e08d534ebc67e92868c6b1e844f18635261d1056a0684148d27075c9d08ada8d231184245411d823a3a2a33bd28f0a720092333c445068506c614e80190f42278c0d8465fa59227221c5c367236a0e2a32ece9d16de3a62319c8692a3917ee31c8632854f16bc15345938d821bba29fc0150a7d13362c984cc86b3071c6674007815e001a0f7c1ef0bf50bc60fd8358804f009c178401f803a007a190c03d0641006e14e801a88371dec20d46538b263dc2321c011189118ee4348f8c86ff00646bb433186620dfa317c59b0c5d084621a898a81b3084406c46318c42230a308c011133116862cd8c3a8a5b0b3c673435983de0d621c3c227070d140e29685028b3b0adc18e41d183a2261a2c3c3b1075a0d44181436d87a60e8c18b8b030b3a0b2c32b858728950a962638b67095e53fa14fc01923be1174438836d0b060ffc244829f0efa471c29d87e105490a7e22e90a926ca07ec14f436d88ba1dac1b68a2922061c3420085a12a0e121a2f0c56d07cd172e4739062847721a411d45c38aba26a21f1ca29040e0f8a2d1c08328e514fe01080830eed130e3918486857708b41768fee836b0b9c17182ba823f02ac4a7821b036a047c48c41bd806e) (q (ReplayFast.packedGroup 6 0x41cc275819904e60d646bd427f805e187c46e847510b211fc30e829d0032185c4b486590cae009401d81e90536272c0c689451b3604d403583df10660d64278420d805e195c252829d003210fc012829d0032185c4b4829b17bd05e60a6817883d300643a7936f1b65069e9ba822f0bd200b474c418d834e0752079c85b12f500be04c802f053a006432b8659052603cc30f861712d2063497c8053273222942c790c90cca118423c845d2272135c2cc837f06ba33620c6c29d0032185c4b480f30cae11d4a82818d273103ce30e8053053a006407984ab24a205dc09782650c2e226427083cc81e7195c32c829d0032185c3da86f31b0600bc14d80f30c3e00bc93288250cb2195c14d829d003219243b281e908460a1441b8bf10cfe166416782ff11be0c341068dc1103609fc6c8420d80a6180c500877f041a0d7a142c673288d069e4ec892a81e7120c30f806b288e2fc2017c099005d012615c8cbb249d00be02987c701e60a7400c8293034e0a1401785b9090611d4287803b00921362079c29d0032106c3e6402f834e0a149328825052619643e3829b00a60d9c14e80190c3a185c85b88d3113207e40f884ab1856280403880f30b3247142778551005e272c02341a78526196414d8053115a4e6497c873b229230ac332846308ea11f423c845d22720d5c1a88057034e057c3e9856918e20b3c18082b32a023f0c1968ab485674e1c7e2906519823c3a142c5050c3e141c14e82b3090611fc270850f09be1f4c88c858705090ace28282b3053610a4211829d050a0efc500936f01e614cc6ea43bf8a0a0a1430f82b3053610a42118507053a00641df876101ca0f364b98ce2877f1bcc28383670032180c42d817912f608342c3867f06bf437c25e81d48603011c85c42b38f8e19642b781e8832b16a46a3402f859e0a7401787710efa15b40f485bf0132187c3248603032a08b482887ff0ff622d20cac0990d562e9a079c1950132187c14e801901e60eb42c3822506ae4dbc28f40f3853a02649b7809905660c042af877d0ee2170407986ac8603187c04c82b30e2a15642998873075103ce2af829d003203cc8a684f685670a74247419581320a7487d40998c3e10d41fa8293053601bc18085bf1802107432c868f2292065461580990b9e163c159861d13960c7c15c835905ee0d2a04cc29d0c9200943898b2d123e4ebc55080b90f260374049809912de438a0cacc0107ea0c0403386590d1e4524379841d084201bc15982cf05360a4c21a861f0c06065429a835f0abe0bfc6ae83be86bf185c32c830118021a3c30f858f032a0a4c14d83f500de0acc20e914900ce154438b84210a6a1bcc16784350c0604ec2748355077d065614e80190c3e10d41fa8293053601bc15983011802106432c868f084210748a4806706be2434379858f059e185c301813b190606541dfc3bf17e2237a1dfc3bf29da1d2c4e543bf853a07943898b2d123e4ebc55080b90f260e1425e91a30db62dc21afc2cf05fe13bc9cf81090e2a00a46768bbf11be53b403d816711d90c061fa844d0c3e017c14d806f0566196432b86170c3a0a7400c859f0ada159c18080671a0a0a4c1af83ad095217cc51e836486bf196432b86170c3a0a7400c859f0ace01bc159856d1ce50ace30b861d053a006431786590cae187c2cc83f505360a4c03382b306be0efc36487891846357440588d9178620da1dfc61d0c3e185c1fa86570cb20a6c14e80190c5e1664159835f03ae295457288df11b20e021afc567053a00641d883a906a21e2434942b387ea019c02f86170c3a0a7400c862f0cb2195c30f859905360a4c70d8a5506be167c15983b108020efa159c4fd05650d7e1e686170c3a0a7400c862f0536386c52a86590cae187c2cc83f5052617443bd84150a320d7c15944158cae0f342e8877b07ea0a6c149861f07624abc200c55f12190f3630b861d053a0064317829b1c3629541fa86590cae187c2cc8293086a192401283cd0b1e16fc5cc868f12ee1c4c596891f275e2a8429690991f1a02e43c991a31bee1fd21e6c06700be185c30e829d003218bc32c86570c3e16641fa829b0526167c15984fd095228f41df42b387522bfc57288de82f71f0453d40d181a20fd4200847508fe283400c85b902f638541ed849f0e0a518c2688e1682f703441fa8401141a11d42518483003216e4287895f0091034623a85b928960fd4a8391df26ca10046db80192206055423f80d1053e27b4087848302f63534275822386b206620fbd0e30dae2562068c48308ea00642dc944b08fe1c8c06887f682f716e423a8db708fe05ec0fb840105661c8a0fbc019008203f4881872282f70fd411181a3025611d40bd90e908ce07dc449417b8b72068c23a84e1044600642738041021a3cec094813b026a094c1b384750c061c8c506841502f6499c14d878f03ca437c1d683cd230e20fc88b87cf23a624749db8337294d088e09585b9053a01b423a82230f660a04289422380d20a7446b82810f06503418f893d0e5600920d1c22303c60c0c09585b90c32068c5c9897d1b8d068e262822307ea068c369812b03c60c0c30f829900d220bc29d85d90a1a009229dc9f900491316111847503460fd430f848303c60c0c09585b9098a3a044a088d6898b088c23a81a301160fd430f81e30606) (ReplayFast.packedGroup 6 0x17147af8d251e6102fe06e836f0fce1eb43f588290fda1f243f28811216616a404c811304ee0434167802706ce07440af864905f206540d885c50bba1b7405f8fd68363026413b815f19823ce2089c10d02b2006c06e80990226393c2bc81b1032a39320d8c10d059e394c69286d9016e392a089c0990036256c06e8bfd0fce1eb4018802706ce074432481130b8a177429786df03620be475741b182be0b3c5fe87e5216620443f687c90fd620a43f387ad0c9217142ee86dd017e1b7c73741138132006c4ad80dd17fa1fb43e4803102b20b3c01381d102be3094089931d1ce1044e08682cf05f234947538c9d1d5502fe01880ef02260c2c3f98ff3055e0ce405f824d1076084a0cac02705f20b3c00d80dd03a2057c08c80990c9206544ad8e291c5a38f42e2830b0dbe0cf42ee8829116d065604c864904ee00b476181951e49046604c8031036209dc0e58cc101de3d942178119061615dc71141cb8132192479c81951fb506c601880990c92256c96c80ef1c8639c40cac5c50dbe06520c6c1b3128906261108188830f0d3488780df869a10da013c1d11e5a006c06e809901fe18d40178449102d006e00d802700d6037414e80e5013207440ac80df0e5a0b947968751047a063418386391bae13940c3947281bf00dc14e860f0902037a013c02702b3074404c8f28804f0a7414d8013006e03740138d3b0bf618d4933828521aa2f92013c1d1006e004c149829d271a082c00d8477013217ec68880270cc9006e0e880991e520a6c14e8037003649743f08d3b010a17ec107829d01ba074404c8d11090e437c9c98159128a499c46e82cf2732451c26d853904d64e1c1ee401b853600dc06e81d101320a7400d8013271a072c149820b0c7206c4437802e8417086c14e80191a4e19b20d8c03711ba086c14e80190132349c243820b093a11ba00dc1d104360a6c107829d01ca03740d8801b12ae08f604c829d128a32ac233401b813219e442b801b10de25120d8c0dd053606c40f28099041e1b1c2218d00841f0a7401b80990c1e020c9c285ff1a39037606e81d58f3a0264a818d110cb618dc2ae845081bb083c01b829d047a074402d829b0032026408f925d080e34ec14985fb2a060ec40d8809901260a7406e8481008e437c0ea8ad10cd2226a06ed2391c92131ca808fc3292a528c06e423d83a2083c14e80e5013210242af80de841f0a6c1074235813221ba107c1d1041e157c3e9420f841e08d404c8293025a3384246848b0aba139449f4235853a03940e8805b070e083e04c8cd683a3026414e936f0c6a074401c925100a60d5c31a829b041e363c012420f853a0744072809929b60a740e880e5095618d4149829b26de026412e8025102e1ee42ce89ca83a318d414e829b26de0264324820f091e074411e802f13964994136928d299e37046c794db270a163497c8ce5046a09dc3f3906f211616f4830426d853a0a6c31a823d13964dbc04c803b1d1908f601281d1053a083c247863505264dbc04c893d250e335c12e812d03de08f425a93d50915074614e820f091e18d4149829b26de0264167826d06664a1c0e88cd686670a7431a80990536083c247826d00490746720938504ba074489686a084db0b3c52a8b1b24ca4a341738946841f18d414e8293053643ec9b78099041e09b41678987290a499494689291636205c47a803701660284350426d8c6a0a6c1af8f9d053a0a6c31a835f005e4dbc87d820f06660c1c1498019013234444e58a750d1a0c8c01b803b04ba36bc46e881b04da1f1c39a8bbe86bf18d41af928700490d7e31a829d21f64dbc04c8cf719c20fac01b802506af34446d34333853602645f7892915fa499467b82c90b2a4e12107c63505360bfc4ab8bef053a0a4c9b7809915fa10242fe8cf683bb0d9c5df8381041e33240ee92ea865b00e42fc432b81322422186cc2529b6110446a4301a0ce3f246608f12836706cc18342b3833e3094a6d851b0af10a0e04c829d1cb233a2072c0e509a509fe00c8541233a1f82072c12f0956039492e42238b760d62109c21315dd08361dd828283d3129428941e582b22f6a0bccb1702b324945ef814f00d200bc603833321d216745ef802f00d24a0c8ef402f97be24940178f2881330264017c15904fe0a7401780250032185c4b49267050a2e8c30e829b0e9e2f7a0acc02f04fe0832017c61d053a006430b89690cb2195c0178159094a080421f832b2519056614e8019005e195c32c861712d218743c3827f0c3e180c93381d50f1e07a40ac847d08f205e43e98a0f15a2208488b8465071a3764005417982b20a7400c861712d200bc30e928d137a4dbca89415983d20a7400c861712d200bc32c861d04fe187c3018179251a0a6c4de832b031a07941e081f903e208040ac854516ce471438880ab091105e60f4861f053a075400c861712d2499c3c7802f0cae196430e878704fe180c6cd8a0f0446297c10d8178844700645688821222e154424480370fc215043bd88a683d311fc241829d0032185c4b492670cb2187401786570f0e09fc30f803b03d22e8c142829b031a01ac18087d3056610145cf813504450c0600c928d26de260419542b38fa63992142c29d065a24ea13fc61d053a006430b8969005e2374241847510b224ac933827f087a112475090030db6))))) (q (q (q (ReplayFast.packedGroup 6 0xa44140812d08c2032407580e705320184046897901f2040c37780690f36365c0488d870d56225c1d885c8812301a4a6d89eb00490236036805900f2114c3e5829900221abc04587711a560f1a045c7cb0ddd01e6a1a805982d6023403c808b0ac603ac073806d00f2022c02c924d135a49cc4bc407980f202ca045c05900f2039c0368069125249941488299014e036c048849300da0a7406b8c0517b6301c5d184b315a217540a1908710d60cc4045884b20a2109469940db80da4002053c06d164901e614c805900da079446e816b00f2029a046c16b019201640368069053a023446e84530466520c3c180eb01ce0a640f28929164a335c2c584610a2902360368069053a0a6404680a701b62c940718c0b14fa2f745d28c0d0e3a050c1c289d681c7039c048829900da0ee4213806912520a743d3829101d605ac064864f14f62f6c4d68b57180e30245d18aed0d76542c41d88ab178a1bcc37c8af11806142ca7291b681b7029c059c059008d02360b5806d00f31f8c0614059811a0a6403c806917de01e414c816b00b200ec036892f0f06030a046c299014e01e6073829900f201b40348929011a0a649328091250e2c1c58c8a45032e2cf2048ce8121c6022c7a6408d8892009203cc07901ce024203cc05900d201b40f2829d01ce023458e8078811b0094036829d0b2e01a414884eb011a29f45208a7f149e2e7c316827704d209cc1e486770dae022c7bf408d821a085c1e7883f0f9e05a40a080e301d603e401d806d00d21384494816b138a14443c1808c81230164036803b012208740598961196902ce059803b043a01b40f28cd7044e32d2059c03b034611fc0e18c0e812301a403681e5016601ac0858291045a24a40b5926510ca01b414e809105f2139406d8e3f0919024601d806d060606cc1148cd708ea16e404884b6821701a40368a41162e2ca44168b2124ca2c149438626816701640758367007601b40f58b6b29f607f2054c06b2066042c035903301663a3c09080a90472414a090c06b103502a605980a902ed02ce0359033006a16d40a58011006e06340c3905308fa40fc09080b3090a183c039904d1f1205642f7843507e20bd44248493219e3314836854718660f84037869d01c205b2090c18720a611f481f81211f1217bc03e806b20663fb401b80350b6a052c0088485015641340ac843507e20bd44248495219e40ec4458053208600a4823876101da01ec0da890a8243061c829847d031a01ac819814b024249dc251910502d9061e0c3806b206634a40de810b821601ea0c6c187006e052c04c90531a520174307418780d6206c0bbc06b0b2240ca0b6cfed036a4c4a0a5c06b02da039c0a5416da066039c74780d7011653047c4415980d640cc7f680e5119a01ea054c1210151034604c80d0829701ac8298e8f2066206c11c4121837a026404580d1206644f4090881b2625048601c8099011603442fb8fed00220b3c16882e91f7a415417884e9214e16dc2b4880f1b660ad45e1411982a21a82085c8cd1fd903ce00c80370c1e22ea06ec81d0cd61f1c031805b0536009c04c829d225a24ac2fd8bb501320a7402e8d3b02960084a81829300c6016c14d8019016e048406e83ad1a0a0af41b2810b110e485a06ec29d00ba34ec05b864905fe0af45df806b1aad02de02e8649076210141c08d5680bb017414e806300b6037400c80b681bb01740378027053a24ac31c8063025e00646eb894e81ab0a74013892a80bb074402e80990c6a0354688829b14aa019c61180ab1061035614d802500ba074431a829d00320264418855f14360fd40558487052604b4688844d00be36ac67e8c230d520b648688cf7219a27a202ec05d03a20264688829d003220c450d83f5187e02ac3598cfd01a90176037821b00ba34ac2c0802500ba0a746958aa5125618e400c8099176a0ae440e8a1b21d901760798aa5053a03749328d2b0032009c02e89ca81e7009406e8027053a006402e92651a562a944e58293004e017c06e8099012a0a740798dbd004e019c02f80dd053a006404c80ab1a2236ac52489811b2e06ec36040f3827602640138435059e03cc225931319b903ce149809919ae33841cc825f01ba49940d9825d004216541668f4d004e10d43248c4f01e6136c272820912da3372079c099004e10d4324910d1296350c66e405d825e017407940dd804e0fd40138099106202641fd80d582760a7400c80990abe30fc055844d090e13bc34f80531bd60e442678548817f04ec1838303073213d205bcc5727d100be0128cd7275d009e0e88027005e006c04c8c25017e1e8406a80b7030e03744a482e702be046470640d5805e006c04c8c25017e1e84195802703a20a740978039095605dc376816d032a035412b8297074d044e73882771fb500be01781b1022603740e8829b00b60a4c0ac8387031900be0d880dd00360a6c01780991a2506c608986ec832b15fc06a916d06a6098a06ac57f01aa1eba089c0bf004e074414d8d2b053a25442c483d8817f0a6c0ac80dd128a02de013801b013202dc05f82fd032a251a05fc0b702b2006c04c8113017e233a089c13503a102de0ac801b013204340898277016e309405f8195211502fe14981b2816f0264089827704d200c40868159059e037432485a9017e1d8c36c852f016e) (ReplayFast.packedGroup 6 0x7ac19b8390817f157c05f432b92420a3c9e1428ba4e60f9a107c0990c46512c659409581321a54399842707b500be04c805d0811007e0378099012a3ccc6888639225a007c6558435005e113402e8419041e009410c8dc106561a44145432b804a017404c864929b6205c49f83b105f20b3c18f842911850a2e18a8b1b057227f210ccdd7265d083e01786390132083c6eb8690841f02646558095275e00bc02e801f265e122c22f820e81b30364478420f9b82026414993850566421a017c099012a3ccc6888639225a32ac01d805d089610141df835704660084017865f139503e679791e91eb5007e1fa806f06561e9431c801f0132113402e803903463b4c2fd828b01f1073e0db8d708297180c02e8395043e0e8c1b3855f0fa649340a5863f051e12a410581cf221a2a2412e93cb19ae0f4c18e8c25041e1a9c28980430ddd083e25d93db041e18144e68a81062617645ec414b8c0645f2071c2190295036e5288a8706e229b200cc01901c5024600c80da80b3006402c8090807f016401f400780b2001a068c05901a103ce02c80f289a70064499417b80b205ea13fc05904fd0cb600c832c89a3006441343bd80b20ef2267c05911ed0a7e02c829e84b7006412d44c780b22382262c0590fbd015602c805489870064431400b8032002a25ec05927a912de02c8892896701642c444ab8032203a254c0590f710a9602c82a4835b00640d6438380320e0a175c05905d5129e02c84c2893f01643db411f8032047a0ecc01903b105c602c8170871b00641c6449b80322e8224cc019094d0f8e00c83e2887f006421f448f8032170a241c0590b4511fe02c858488df006424c409780b2025a1d9c0190765094e00c825288d301643b4446780321f621edc05907b5102602c840888cb0164309446380b21692072c05901c9114e02c848e88a301646de443980b21b82215c059095510a602c8964884f00644e3442580322692032c01900c9108602c89ec860b006418242d580320b52022c0190089001600c8004883f0164391441d80321fc220dc05924a1105602c80191b19104600c891082630064098440d80b2143a203c01911a5049600c8124880300646e343f780320fda1fec0190c610fce02c8f4487e300645cb43e7803245321f0c05917c50f7e00c8c8c87b300642d043cf803215021e6c01907e50f2e00c8e1a8793016444140cf80b2033a1e3c05921d10f0e02c90fa8783016423443bf803243b21dcc01907950eae00c8c9887230164862437f80b242fa1b7c0191b050d7e00c8c8286af016469d426580b209921a9c0191bd50cf600c8f94867300643874333803210aa198c05916e10bd602c87e085e3016461942e5803214da16fc01912450b6602c8dd085af00643c442bd80b241b2157c0191b2d0aa600c87b485430064635429d8032310a14cc05916590a5e02c8b7285230164629428580b224aa140c059133903d600c80f4830b01640c2427380b226ca136c019110d093602c8ab2847b00641fe422980321042113c0190a91089600c8556843b00641f3421b8032316210bc0592505084e02c938c841f01644ea420b80b24dba104c059220907f600c89b683db00643de41eb80b24a2a0e5c0190a3d070e00c899e837701648b141b580b2183a0d9c019131d06c602c82a083470164112419780b227ea038c05900e100a600c8028832b0164501418d8032167a0c3c05913e905de02c8a1282db016450f416b80b2283a0b4c0591429058e02c8a1c82b301644ff414d80b227720a5c05913c9050e02c8a228243016450c401980b20062085d1e91cf503ae80586512019038e35182d6815b3c5c4c88439088e3c62021c05900321afc3e58536802330245ed80ad1805000600084e300d601640548011086a26c422389c109560b4440980e280230b3c01c806b01d602642db80431fce3f8479e92cf1092212c404885510ea1eb43d48b4f1fc61b4c0298dcb18963fac39e868f00223ea4338816110721852008c0112596103427c8fe50866126c2f040438b6e00e403586df05a2010c01a810b0a363cd2085c0390022429c338816101fa4994967884b0f5a453c2df898d13fa167c0298193083d010e2db80990b5200448168f4b1f6e058c853867102c222c418490b30bc63fcc81580430fe22ae440489c681d701ac81a8f51006a146c7f74001815201ac2248fa10b521b7c2a68f4b02c6174c458800121663fcc184830b01c7429c7db407d80fa01ec054806b0b52038c0758fe106de1f9c3d68f4b0892058a075c07b0152111c1e1807b006202a42d483f110961eb42db866f00d63cf49898b4f059e255c36984db1016075c41c890d0512194a071d03507863fba03ec07b00d602a4071807d015201ec07880e78b5210ba03ec06b01523fbc4e08fe1259e212486785b7013201ac02c84ef0e8e043c23c8f731fca01f42f78457092602642428c3d1565038e81683c31fcd036e40482a9138d035e22385908193023460240c388861092059c2df1f65029e3dd81ec8123086c0a6855f231e15c40b8408d804e2c9203cd3131ff1001e921839d000e1d5a036c27504e63a6a034c35916165212030c6510ccd016602c86ed02d601e4140845f00b201b422987cb01ce0a7403084750bb6181c1d58011101d01860b5806d00b201e422987cb0186)) (q (ReplayFast.packedGroup 6 0xac43b391e920ed018e7098df0800702d4031800301ce3f1c7aa82d106162db2073c0e71d823b5c16885d28007000c22b88610f5a00c47888b4f1d8102d62da91091092433c989866305a23b6c8f48ec6815f010c03483d301322cd43ea86c30b6e1d242ed85130bea02646db9507066501a6002800b0142010c04c85b700d2312ca838db70f461b9c1eb81f305aa5182034c09910121a6c213844c808716dc0058603008602bc3a480050c321044034837300de0f2c52a8025000201f2050c4eb03c501a60218005013206c439987490016459c1b08255031e36aa02cc1ff0835010e04c8c4b013206c42db8099021e50d4a83800507ea019c3bb827102aa518200bc0991b6d002e002800b002e0b24a4281d7013236dc2ae91ac802f001407e810101da002c0eb82a3013210d403780170da608fc37685b70ce24b8c4049435067e0764237950709a20fd42f385f509de12142af946109260b5405a804300b2291457e8327160d01666e0805900d20fb44248853219e1fbc0508e6323d23a92050c2b10b4e2ff4714406984023a640738e3280b3370402c820100c64bfc43387fd04d23e3c073825080c73c2c073905a80b30fb442987ef04d201644668ece80b30ac42d38bfd1d71010e6e0822d008634cc1f68849219e016487182b129a501660858e5680872a7c583815d07e606740c18b30802f002c00b809907ea372c866401781fa002c0eb8c9280170014021800b00b2018c00b80210202042407e810502a236646494063800a0264021800b00b2541c037926500c616dc2dc895d019e5184033836d07a204fc1d5891680c7002c0028043013201641658063161601bc0878ac12896019c08b83cd098d018e04c810f2a0e07e418d8bb907a6203202cc6210c32367c0f8810114cd002e002804300de02646db86710cf61574937800a8087001402c806f0085016604c81b10b6e19c44ba8067026606b421c81188087026493281b10dda033c02180591b6e0ea4195804906a2018c2dc83f928961dda031c55f1b8a04e426b821b036e48e40d940598aba0e740508905004a1bf42764043874e0ec4160870b0c42186414e874503be0632005c4ed03ea13c2002c099000a070c6db814f00160f0c254806307620f44021805927760b2425a9265097a3712021c00b041600140a781c300c60ec41478803075e0f0c04c95071b6e16dc59a852b05920ce40fd80430a25018e002814f001612a422983c30132018c2db8b35188e176c890855f15124434273806907a212fc0cc86c30fa1018e002800b0786053c04c81c300b20cac1b684bb0361016604c800b000a053c25483da80170014005812f0e6e0162005c005029e02640e195071b6e0ec41d7800b166a0f4427e8063008a05ec27d83c7009a03d42b4417b8ebe0eac3c6400b87a2026437691490a5616dc6238d6109f60b0c005414f842203440f3817b029e13ca0bdc1e702f6009404c81c32a0e084437682cf1b6e0f0c0f492f924ca3d5c4e541e9800a114c04c84210a26034411993870401079e0bd8025013208443768513000a00e409a83c30416106c26283ab03d2014c4e582eb296e05bc0e5417b81320a240bd813501320a240bd814f04220344279414f8422026428981c3000a04d40a781e6851302640e182110dda144c068815f251a39849dc9265054a0a240f384dd1c0a0e8c603428989e6228c029841a84230264210851301a20b3c0e180050b6e311c2ed82fd041e0b8442d817102f64e1c699820102ce38cc1348ecc840334c474b41e988564a24069827100a60cb420d41e781320d1c69284d8829f216c372814f06822a6a0e1c0990a26070c002873b0e8a186431092890c8a014c20341c383ce00143a486190aba188404c82eb036213f48ad86f7099603440e1802108c20b1424480e50851070e04c81e7000a0bac0e141e783ce001404c81b1074212a42ae874901a213da0f3c0050786082c0f380990975079e39d87450c3218848b68caf10060a24609828f07fa0b5c1ce809183461e2a002c09903ce00140d884fd04e24a24029809108fe0d0c20d40058132144c0f38619010e082c147826124de4cbc8ae81f10c420264261879f0aba00146a58420800b4a341b788a928aa0012021c09900861e8c40641e7813210542db8507082a16dc04c8db704021ad4a83821d03d207ec027885b1572079c25e83c309560b2c26d895707c608445c3420189ea10542db81e9013236dc16782ff0a1607ec0f98201009e216c55c84bd07860b341918b0b102651e43b988dd29da0f5c5b5450b813210542db8507841e144a27ac099082a16dca25810f03d2541c0e6861109ea0bfc283828d0361141e04c8db7010e0c5c10f877312724ddc96481e689eb07a40e680990b6e188c0878db70d6a192c273c731036110560f4809908fd07a604c8db7085600e4072841501a204bc105841b009e014c0dc84ab09121bb42fa862303d21e0c3ba877d1c82369c1918d71236a3e2ca3d4415813213d428386ed01ca034424484650a26108422e82a509ce353420a80530465141e04c847909fa128c4af81b1010e106a27ec0990a2513d6072809909d613a42554203840608f2273cb1507462e4a26cc271036112ee138851288530264a7b83db809a0f1a1dfcb9f20b230621d1d023175e424436d908486e3) (q (ReplayFast.packedGroup 6 0x16ec42d8bb704b6444a065c0d11e9240940128449200a321442e88550fde22c45a786d30cee16ec06584eb0f560aec1ac886c819b03448128f490b8a009422485a900de112c8028c8518ce215413e88b10bbe2d3c32486d30cee06c426f86fd1146258a065c031037d02fe2709014811f1914069828d0946085c047875f1b5500be1c083b1005e1c6a05dc005094d01e642d8078816b01bc06e40af866e0b6a050c0b1023d025e0978496812b026459a4007800a001a048c0992a0501f604c8d10805700ac08a407980b60c12031cd211841008e2d7912b0a4a465200bcad1013605aa002c017000a06bc00b8003000a01bc01180991a5601e433f8d510f0a499403e854500c6008c04c8603057a0bc412681eb07220fcc1c789030e5e0f8447e88ff051e1f5c3e180d902ee05640c3812101821bfa03ec0230132541c00283f5002e000c03c8db7043a30046a887850b6e512c404843500c60b3c244932f006e11a40d8809109de0bf403e88df1f4e070415e838f05e10246599850507de15c203cc07900fb000c69580050132005c0379265099d01e600283f5000634ac21a82cf013201e40f580250dae4e1c7fe40638046000c00b809900c60e640c5940f157216e42db80be80c7008c04c8db70006005c03181b1043e0e7c2af813b26ee47eca8a80ab07be0b3417f40638abe005c001802300c6001404c807d2896188c2fa813b07ea13046fd848880fb16dc00b85b90006499405f40638132043c2dc83108047026403e801700461c2c30c8621000649941b781b100c61cec52c407d8006186400b862106de026401181b100c601f43a280b5000901f60018619002e18841b78099004606c4031855d05521d4c0028023000602640d8862112ea005c03e82f7287d01f61fa80031f0e005a031c73d0e66077c1c1402380061ac400183a122ba07cc04c842522b61e7c310855d002e1ce4067840f0a25005e0018005012a0264a8383f500c604a409e80170b6e512c1e69460802f008c00b8005012a0264a83806f00c6025c09e813b02520fd421a82cf09ae151405a839305ee0a3c02f86ed089a126c312807d270e2f8203ec095012e026430193af123e0a64a4487130f2222245e888211579018e00283f500fa3714031407d800a026404b80952a0e017c03383f50b6e512c03e802119b20f342198d4880fb025404c85b7021e00146a880970046005ca83806f051e34ac1fa8435059e180c6d582b90da217c41e983d505fe0d749cf885709de07342428091275e247c03e838f06f22af2048d4ed04f22c4200bc095002d008e04c81b11a56025404c87a7000a008c6db95070b6e202440686d105720d146d5402381320254a838db70f4e02440118dab05721b4440685b91f1602fc1d640238142026404a95071b6e02ec0114091814202bc01081930eda032c12a8d3f0efa545c0378090815f026404a95071b6e1e9c05786d1101a02ee2dc9460815f0254386859d1b86055c1af40a181320254a838db70f4e034c32292890fee118410b827106aa27f415c8880812b0254057800307420e6c04c8216812b02bc04c809500060ef40508004812b188430c8095080102be057809900de144a057c6190c42000c05780bb013203340678512819b1ac400140bb8d4a1002057c00301320d9c1d083a5084a01a40668b3b07c20264057809915c2305c0b1809b0176468a034c27300d1033600183a101320f841b38003084a03341cd8097076a1e648bf884310761f5c41580e30c5612b40ca816d024205a43818ca081c7000c1d2839b06ce2b645e48177182a05f404d87f903560a8c08694f6819b026412640af8f2e30c204bc005012e02bc05ac09900de1bb406740af8aa2001404b80af0132541c6db8809045248e40c88daa815f000c358870901322fd4050c06f019d025e0028551012e0fd422680030132541c050877d0e2a2fa410b90a907ee0e7c066932e81430264a838be900ce017c22e83ce812f001404c87090e8a000c1d081b12316025c34783f528c1025e22684750076017c112837480d3038c04b40638606000a021cc35186221c40b6403387a62322005c7950ca9000e001800b0086425c0218033000a000c005806f009a04ac031800b0006010c002806f009a236c03380fb00be18cc11d812b009a10d4376809900d207ac59e918d07ce0cc2034c23b10d218ec0fb859080c717dc130890d03922f0a021c0d1008611340024043800a10d404c80030dda2e4c989806f0016112c5f082d9082e2fe2019c0050006002c04c80330bee45b4068844d00a6010c16c8741212e01346578569051e118c46c8565166606da021c00301a2128c2308479216100ce04c8033167609c41e44033806611d422680530006002c23c847d008621a404c827105b1010e001800b0dda00944ac884f12b20264026823b21c61b5c198828b03d500ce00186ed0016026425180d1049a0b6484b804d0dea21a424489590e9a0dfa001c043051e002c05780a1089a02bc02180690132017c03387492a0e002c0508435166a0f4c3ea86c30a561b4c2ed85f50bce16dca2583d1188e10cc10786bd0936124c0fd80ed05860ebc0cd83e703fa024c0318003045a00cc79f8fab0b623fe2019c22d108e00cc3d888491bc23eb486782b123d23caa031c063291e0fb442490cf01f2) (ReplayFast.packedGroup 6 0xb3c03980a912363a04020826b1ef603a46908de0808316bc8938041118901ce2f585af04ea449c9a188c505c601063f79375005500b63248041015200b413a807300ee402c17182310e421c9483e84e920f101de03b802d008202a43249011011a0b8c7408eb71ef502368088041015200b413a8649268608c42f68725019a11cc7cf407780e60104054802d04ea0a6c32481d500ee404423b8085019a024447785ed07164d0a03bc041015200b413a85af201617943f488c1019501ce02080a9005a09d42d78649014a402c78d82e30bca00c49a187ed0fd219042f387bf11823e5c06580a91d4a01cc205402d808202a404c902520f60b8c8088fa304ce00b479292a70fda1efc03b90b51d6501de95387e9118211dc47380c0805b02640168eb3010a0174477402d813240447d18267204a0b8c0168077045e04dc3f681a910a2423c23994cf0166419a020c0990082409483d90111f46030c2398477211e01f40588eb300ee0344792829b013240949c980d307ea0232069c43508560c8c5da40d185ce415a061c0990082409483380c3119a3c92061c0410132419c83d901101a202c49b940b38132030c84540418c92010480880a50166034405880cd054e17b446283490fde4dd474c40d188f60a0a066d01126e63e3a059c0a520221924239847700fa02c405985ed1f3e398c016892709d63e92059c29b0c920d249a18e81059e4e4c58d91a7128502968088649014a11cc23b80b1016617b41a493431d020b9c71e40b381623e7c7678e63034a017454f40a5a0221924052826b1ef63b3c4668f8e814b16bc05282a7118a1fbc9ba80b2814b3dec767834f1f1d01062d7900b008209dc1358ea51f2e0a4c9638d21067e0d3478d8db11f9e2ff43f2881104de0c2c7ae4041a01616bc32480411e360b9c0188bfd268619043f2857d0bce3e5c40882932826097c1228fce8083010483c80990392024414d889500c7075401e828100c50106020937320b501060528f1b0536151404c8041012212340ea821300c5029680585af0c920b9c0188bfd268619043f685e71f2e1efc2ba8ea5034a0294039c0732709032e324935d224e183445c85e7019611ec2ba8f96819715d47cf40c18132419ca67864926ba449c7c7901120b502ce0b98f10816302646124089a04a08e4740401d8a2602ac0588da90abe0074093851307ea02ec2608dd9099101d666b8dc105650156044800500aa093403a851300de0e44059812d014646a2059cd0111ca059c67b40a3810643749634089859e0934289800500de0e4414780b3083e0224051816719c10226289806f0166001412683910112028e1f08209004a028ca7640b387c20154116807b01470dc4351849e8113533c226816719ee102401183eb033603b408d407585fe015628984eb09d202ec0028491010a11344e9932e808f022402a402b8032008c7fc8047019219440028ffa804700147fc8ffb0ca210d42b5887d1cee00dc0118fbf04ea06f40da8fe1045a3f7c9a880311f563cfc16e8c6c8047194421a8023045a05cc3f487e711821eb4869860c804710d443e8e770ca206f47ba82a7117e1eb418c8f3e803302cc00c80a308ee0fd4051802508e6008c224843d0a2e400c03a840d01ba12bc104816908be108c2694023814611cc1fa802501a203243288a0b1e9a3a049888f470fca1fb442a8023204e137c2759013045a1ea4015900302be1032011d3110fd6231c3f688a10076227c38f8699045a008c2a78fb1071a0b3c0a440a38146030406888ea81830efc7b5827701a5028e01d84810146024402e81d5036a0d5c17a827f0bf6030421a844b123a2f5a060c01b0509028e240803b01a20fd4289895f040e12dc05080a3019e10c41d180c10c7a134a060c5130fee375c0fd826d0a7a0abc58982a4814710fc25040198166032c01280d1003203ac06c900a803302cc23b801908e6033403ac02501a2112421e8f4d1d02407c801802d124e103405a90270fa613ac71083c0803316bc06886511e9a3a042398019095e028c710891902d9006601280d1141619447a38e8126221f9442a87ed0f7e42cc32686490b5e006480186f12712104c27f80c1095a3f647e880a300ea06841064019889610343e9829f0032301a065c02501a2032c13b80e31e9a194422485731162391442a8c851cf2112c06440e3819609d4035826b004a038c7bd808307ea05c2071c65101b31124066c3f50191032e06586ed1679032e01280cb01a63a042d7844f0076033486b84e5203e1c94035821309be404c29e8527166d034e2d786ea819b16bc46287ef02e606fa065c65108920a1c67940bf85e608b2059c0d1204a009422480cb201a0fd405f8053081a02cc11686cf0ec6139423b90210fa6334474140b38076034405940bf81a23d2401d9005017e016c066822d016713ac48c8465026221dc3b1867701662e4a066c0d1204a00942248f49200a02fc046810d0d9e216c3b185bb09ca11dc81087d30a260a7c25291af05c902fe0689025004a11242d483c3017e13ac26f84e508ee08b480a90211d06178c48380f1034a0c247d98ccb059e521205fc0d1204a009422485a90ec619dc3678675045a22c442a87a9017d032e06880cb0896033424a90048197034481280250892113c0658779019f103402984eb09be)))) (q (q (ReplayFast.packedGroup 6 0x2400288af14ca05641f284ad0f462eac03386ed286a15b4014c59b07ea30041ec8353005235148d4855f036900a61a984868027002421a801307ea11c401486db0dbe4c4c834402988e200a436c931320c500a6238804a802700242388005086a004c1fa802900974c4c82f4029a91e11c466f85d312aa15ec3f58ac91ec5004e1fa8013001211c43768b93060600143ae843500424c4c78840219726001421a854d1e263b042e285d3152e37043ac826b04fa028c95540138012001421a83f502ce00c423886ed17260c0c183804b0052004c2e98020805311c4989401380621d74703906920ce00dc009861b04d641747c78109010600a2025c167006211c43768b9306061d7411b91bf0fda1f244478c9d1706148407684f90096417433d834a809700c468f80218d9e3d62004c005009604c403a82bb00420b3c43680e91efa00ac21a8591259e212485990251e9217141f4822d05e61d8c0e3884b0f5a2d3c3698089061209041258ff3001249946f190cf089a2fa4249855308ae4e7c806847b09dd022633880e9147e43341638d61040901d614a802a8043012c21a8131000a3a0c01592cf10a61fbc116902509723fbc03a82f300421d8a03ad31300550086167886d038e00ac1f4859100ea06041a693c3004202f2025c435000a012c08180890055040e025802b086a4b3c42987ef026208b40b28103262602a416780e91bc1040e02584350056537c2c8404b805610d496788530fde04c41168165109a23041f480050ca2341c153804b026e00dc79e8f2b030a0da41f581b5052e121c08785550a96040a09bc435005619446838e4504ee03c2025c04b005504c6015813100de001421a805f197216449898137059e236c72282ad1e9904c6037802b000a10d4098805f0b224c4c167802b07d213a409b88db092104de2048cf719c2020c1f34131886a0014012802b259e212c3d68f491f824092095c41d06c9032e07588e9019504865a48a51064e2d3208fcb9307ca2a3208dccd705ce233a08ac28f0259008e57e8b3d00460cd45224023886a16440114065810a019200dd26f0232045400d8005106104662b1800722a5045613880a4821f157c277408d946e181404641019812181406440d582020352085cbbb064e03d2082c7730cbd0076257816c8037006c00e405580360152021c01b0085040600d8370811f006c04740fd803616ca07cc01b099d03de00d876a81eb006c37440f180362cea05dc01b017503ae00d850c81cf006c19240e38036108206ec01b083d036600d864681ab006c1f040d380360f1a068c01b0721033600d82d88197006c22a40c380360932060c01b042d02de00d93da816b006c10440b38036144a058c01b03d5029600d81b08133006c545409180362e42046c01b146501f600d8b6480e7006c0a1406380362d7a02ec01b1859010600d8c30807f006c573402f803630da013c1b30639007e2d585ca80370a6c01381d5012201f402e806f2726006c00c84051396077418f8c8f00d5006e03e9393004e01bc02f805d003e10d40ea809101320a4c226802f003600fc4e58bef03ba1d0415b8d0b075a380408e401b83aa00bc00d80b700c600aa017c05d004e01bc21a81d50036010401f802b005e018e01282cf0a99010602e8027003e017c04c829308a2019c1408357103201bc0d1807d272610d40ea809100361924a30878b0b7e34243a58d43205e1b1c9d7402781aa18e411a801b0c920324222807d004e00aa01fc8251f35009e0e88027005b469c5da401b803600b4227809909160264020864907ea03240e880b520e210f4845401b81320104812805d00e6006c69084831e4a2334833401b8536017404c80411f4601cc0ea83b1075a0b3c031801b05f200fc240808c807f0174016844f007d02369c39066807f0264048803f090d006e02080991e4a00c40ea807300ba0eb419f83b1059e00b484989550fca1fb48638851228643ac83383f50035018e048806280e701740ea80990082409401680a905360b8c0398fa304ce2efc19f9143218e1f9422d85e5254e419c3ae84eb1e4901ce02e88188083017404681d50c9200b42f58041268609ac03980a9004e00dc40c806f04263dec03e809105364e4c68489ca811b192401685eb00824d0c03980a9123616bc04c80b11d020a6c0468e3d17fa1f943f488111182182438c805d127e0ec41d682f9067e044c137830b1c9d0236324802d00e602a404c844f011a0724246408d805a17ac324891b00e602a40209343016202647408293011a029414d807702260bf475a85af075a0cfc05987e50fd2204446080f70c123a9c38f84dd1d6102ce324802d0bd601049a180992706381c1fa8026814b30ac04c879d17790236324802d0bd601049a1809900e602a4058891b1d020a6c03b81130b5e023438c82b50c120e9c45e88c5067e20443f780f727063a9c2708e06811b01741d840779d460d3417b82b507510106324802d00e602a448d85af00820b9c1748077224e23143f79375011a3ad471e84eb1d31023617482d105ce0b3c04c81d5011a2e2476f8f110ce216ec17786b4811b0b3c0e281d519dd01de324802d00820ba416882e7059e01cc054891b013209ac03b8f6d01623b3c7d2829b038e35f203bc07712923ad46528e7080ef34840748ede8083) (q (ReplayFast.packedGroup 6 0x76080855d01662f6c00886d303ca09c4251928923160324080811900d22f5442187d70bfe03040028c03159a2b440bf81ab021a194400e80a926a20e6c08982dd001d007623b835719b2380c211833c802301ec00e800500a20104049875b0e7e2b5c35188910f36031400888a511b9024e695801c811b00147eb82771cdd022e0028fc904ee39b2040c005129101fe0028e0880f7007403d86ab00820144040801d00f61a8c05283a904ae01fc206820280ff0104229800500fe3824008407f80820074008807f0786082c040808d01160d34131858d0b2a0b3493286c525924be425e88dc811b007402082fd0dd9022e00e87db00fd021673789371c9901fe0208005001e01fc2298081010a20544a3408580a2010400e93c309664ed2040c051014a004413880b480ff12a4020405180820f4400e807f01fa004400284bd081a114c028804f051e1ebc186407f803a1e8c04588dd002101f63e5843b156d01ee376801c80830104072801d008600dc37694350ce201ec052805d0a7e025c0a883c31a560b2203dc7a3013e005429583c30b8d01760728043015e19c401b932f06ae0bd4234820b0f061df48d38900806701ac0194041800a205c00280ff08920042019c0051d0e09dc81a401d8022007402040118022301c0198d2b014a12cc0808005001e543402e886d00f64f0c026407b9fde01ce173807a80bb001421580e5025e2c2c2548a6319c100ce3d18b032a5e192c2598101000a00cc00784a9078601549d9886c8067003c0029525025e0154971886c8023301c0028d370cfe1a8ca1a80b3043223ac019845f16ce01740348b6b002101763d185930479015623880bf2051013613880b2808f09ac330804584d60b441738ec680870bfc4ab800e807f3a7c830403d86060134007403388ba02ca017c49d008d008e011802f01c2049c017802301c2087c19080ab039500be097822102ea0992011c02305fa00f409d910b010a00140da802f0f461b3440f88910c020eca017c13b00460bdc09a800508a600240178135007a442c04281b520fe4fd4233402f804604d42298435001204ec1ab803d2216021417e82f700660e8403f8005036a0a0416783d1051e09949fa814108ce1e2c0f6803f1f8600bc61a8605270e076a01fc677262609ac1ee4033807a0ffc270825301b9008e69581350276001417a802307ae07c401983f5097900ce09a803d2216021403f81b5059e00cc06180e323061fdc9d78783064641fc01240339a021b1c2219312804700f409d910b010a01fc00281b5059e1dd401187f7016a030c98986c6804712043fb80ba802b00541ca839306ae0bd401187a3229200cc40c83650a5652143ee4033806e1072011c01507261bd4011402f807e00cc01740238086088401180150726003c1ca82f506ae01bc022932f044e013403f86e5051e0f4c394911301b1010e01180150026114a019c07300fa1a0c02e4023802a0e54997802307a215c2011c015072a0e4c1cb8055061e114c1a8932f1b5a0d5ca428223012a0d9c0ad831b19b215140198625001219fc00780230086026419a80408087010c040891f05ce3c82040c791250223ec465865504560b9c7908ec30a363c4a021c6050085015600a8393072e378c1ca82f506ae0154110806f0efe4be41dc80b280ab00541cb83930d420e5417a8055051e148c0404043811a0cd40218ae8811b028c0464081806e0c7c3bd812a80ab00541c9800f012a21b41cb805508a6002405b860502160cd41948a6a80ab00541c9800f072a2a7c51c822d0222291200ac01503162c0c3b88363037a00540a980af09ca136c0874015802a0d5c0dd88ef01020d8c3b883d70442513415591490efa0bd401e841b02620f3407c4015815e0a3c1ab80930ef61dc43be8b9d07ae29cc0f88221265e005405c820b079a015205cc3570646243a057c987060e003a051c14d151e3944543409385ea03ca048c45d082e4a8443d84d51b550226358845880eb123c06840658d96034200dc56100e9003e0488197019a006c0078b9301a600144f383f50d962e542438b8f0abe028c556401b801e2e4c00d87a3019a117c1ec401b819a034c002800f17260fd400d855f1436029424385032512117c86884190479006e00280d3019a1b2c5c7800f1726279c5ca8b7f0f322ab4371817f089e0192007c197000a034c06686cb019a034c0d7800f00362e32032c3f5078a001424391a910fe151404983812411006e06983c5019a02949448403015e01bc52d400f971e034c0028b7f07ea0224007801b0abe20c403284868037034c5c783f5000a2ab457e8e51172a21fc903855d010a23bc1ab8cd8801f2e3452d8215028a003c5568afd02fe0014728828f172a2d242ae862d01720834284824916f1003e0a282150d72034c002879500362bf45ca86050df20a3c5a483bb0c5a02e400788ab145a221447985010a521c9a044c0d307ea2dfc5c686b9171e00143ca867f0112006c2af8831172a024c37c80bd14b608541478b49017211ac00740bd825e13da044c67f01a62dfc5c78005155a02245ca80a39ca22bf2044c3f50f3e15746e986ac8037158c00d91d480eb2f9c8d381c71625012e49884f080530024457894d023e1e8c02580290199012e0048327009500a637694350ada019c00280288097) (ReplayFast.packedGroup 6 0x154003811b10f206246158b010f02040421d94fc80ab002c007803d007e012c187885b0e6e08843948051009b201c063404b807e0144021801b0083010c005800f05ce250c0bc881d015900fe005800300a2003c105803d007e0f4c14780410236006c1e1800b001e11b41738a39015a49943f185cd1192015a020c3d107a6037c130825d03de150c350403f8016010c58d801a807b002c001800f08e20154116802b05e632e47424033803a08b41769094805f1e8c36980110016003c18786ef003601f416882e70b223b5a016c00b001e00ac17182d11f6d00860058003071a227200fc41b0bae014c00186ed286a1a9c34b8aaf1782227200ec2e300e5004e2d68de08017002c09a801d07ea002c00e8009059e10d498980211a56008c002802d002601b401940138016007421a800500120b3c98980211a5600b483f8023059e069c3f58829078a0c249328c9506764ebc17d8013003e26e2016c02305ee0bf40ed8be10cba09dc9d7926520fd008600e800b014a002401c8d2b0252140c06a401d801600742758019000a106c02780e5041600f414780e30166485c03f401d800a002c20d805301ca0b3c00e803d09160454032401d87d200b2005c01d07ea002a009d0610dbe419a005c01d00de34ac00e8067086a0b3c98980050012002c1478017007e01040b386df0162007400486df089a0014a678013059e0fec34f8021005e0b52020d48f20c23d4c3288c6c8017002c052804101a900fe82f81671e2100f60218d2b059e4e1c6c7802a805b2374989401d800a00f401f84771a5600b400e82210e6e216c02d8729222602ca00ec01500760f0c1058453051e0974183801d0b760a8432f402d803200ec02180a51b1e02842348783005900fe01e804d007e34ac110828f0e6e021c03c83930312463406e403f803200ec002820b081a0a3c01f84df09ca1aac16f928d057e0e4c17c825d004e536c83f403f897a082c1e1803b000a0c1c1cf839307a2097425a816f07fe1544278804b020e049201ec00500f6057c03a804d002a038c0038011258e00f4167938700561b1c17c8301007e09ac36f8f8e807b0054031803c80f70f0c1058075006e4cbc229804d002a0c5c082801c80eb0b3c026828f000a122c096938700cb00140cf80e280c73714279926525e1006e9b9802a802f01bc00b8099148a018c00d8a3080c7053400292bb0ab6158c007850901b5006e38c800500c6006c3448a6c802f01bc03a8a4500c602640a68a8f151a01949328a650d76005c5368015100a28c472880d101222a1a032c099151e18140a68005150a1ae400b8a6d002a019403d8805146101ee04d91e080cb00141ca806480eb018c0378099029a00143d18a450dde1adc547801714da2c0c032ca3100ca028a031c07b16a601d40c3806315e602041ca839715462d8c72884ad16ba46245ac4081810a01ec5a98075002a2bcc0c3800501022a8c04d8e9107120e3c007808916c50216579807b16a601d403180050c0a1a245b1408180f62d4c03a8015043e062c2af81d280eb01d4528806f00c602040c3407f814e309436c801080eb01fc5b18af300c6061c040807f010a2d8403a83a1001e0cd4004407596a249bc551837700fe02145b080050f3e0f5c05481f100ea1c1c2ae875480eb001412f8cf7065e1b7c5a680750c860c8a042c9e716c501fe5a88af306f2018c3c886fb02be0edc03f86d30f46004429886ed0a561bbc5ad867f169a1adc5fb88f911e6208c455862b16b20214551952f001e0484a374085830e18143c8800510421b2c5ae407f830e2bcc03186050f22001403f8aa3104212b45ae8b590d9602062578b5680ff1c645b08b5115e60de40318605000a057c03f839f20923fbc389832f24ca2d3203fcb61001e01fc19a94a1004901fea58814680f70f140524075911a003a017c3f1005e136c243406988e2009202eca4316360092028c6d30022038a026c0e30087001c052401d803a02ba020c08f06290076a84804280372a3c1bb814d01320c4c03a8a86802f18b41dd87910df612c4920400b814a001c06a808f1395001e00b828f00221b4c003827d000a007400594db1c1a176401286d90082006c02680cb17ce039a026c0110da60014a6d8e0d0bb2009436c80410036023416782fd128e10b4077804d126a3d82026c005128e10b401282770109006e17c801a808300143b18277077d006e00280eb01ce4f0c00d93b4801700740038005001600ac2238f4c8017004400e80070a2e147400b807f00221b7c36d800b0da60014275822309be020408980ef05a610bc5c185af0f8a2bac840401d802e05c4059808304e1005e0088017006e00740388053251202ca00ec011002e028402e4017800a244c40b400d800a3b8413b8e2c801700146f94007851e002c5ed838518120dac5668bc50ac6001a005cbdb02d6007400886d303ca0324630883d1002002c60480b304e2005c345400b80221b4c0f280250192002c327801102d61b4c0f28c61108a12b41da87950daa1dbc37c8bfb2316300a005c01d0192004436981e502d6318442088cb04fa001400581e10c521a0434280410fca42cc305800d04863d92020c0110d0a1a1c0b580c90da60794630883d1002007402082470099010648a827a803b040400e80178aba005c00380c10165))) (q (ReplayFast.packedGroup 5 0x24171800700d6047400e82d10dda00040068011805a08e4735400d8dda50d402f8039022e21dc338864b02660292003c00707ea000a003c00300de002c00386f500720064007800300120b44002800d051e005c19a801310d20044115808d0116044c00a8029016d005601c80271786146c0a58f388023002c007800905a210d42c880108027045c0e4839502c2376a006c0fb001e029458d8a6104560034434831d004e0c7c26684e903e209643c1833d0eda1c02006c0770565001e001806f00060024005800f08e20b9c1688005086a019c00d828f002e0cd400380150522003443680131dae3aec02280351a3d00360e38905021e0eba003c0030012002c007801b051e005c19a83d307a20b9c1688005086a001c08d80df0019006e001805f0012002c007847100320b9c1688005086a2c6c530822b0036007c0098ed71dba3aec36f82b0803f499405280e906b2071c138858300924f742198227013a13ba00dc00f02360d6c006401980161bb400c86f5000a13a42484019800601bc00186ed286a002c007800905ce0b44002843500ce006400d80150a560a3c14892e310da3b5c02285908037029429f8151115d006600189e70da6002c007800905ce0b440028435000e046c00693c3069a1e8c1e8843680233f1c7368fcd1e6d001e2c88e331e223f3476040038016003c003803701ca000c00c847708e216ec06784990165000e00380e50016000c0078011003a08b401582bb00620bb405480611e79004600380e50016000c007845302e2020c00d801100860c3c023886c8023002c001800701ca00440b880830036114c01b885b0426003c00f8221061e1ca4026401f800e05c4041845301ca216c00880a500821d0c015802529f2164200dc00b001e11c4034822d00560bcc813883501ad004600380e50016000c00786d3002203c4019800701ca002c22986ed13ce00bc3ad40078036001c005801f0042002c00180e300220efc13b8676803f00e4215800f041601c402c84a9009e014c0dc801f0076073c496926f12521dcc611824e8077010c02e401fa48e515416f84e30a59006e00380390856002c8a48b0b003604bc4f386ed0246429c1d7805b070e04aa00dc03900e20164254801f286a013c325828d0149001e0058003001e001c00c82d105ce11c400e801b044621b40098edd0dbe03da00dc00b001e006400e837b13ce006c07e82210eb5006e36980110016003c00c847105ce0b4401d83c3041610340a8948500263aec76e8ed90882347a003c00b0006003c003801d19c2006a003c03d00a2002c001800f007e216c39b804b04420f4c187872910da) (q (ReplayFast.packedGroup 2 0xdf2006c00b001e000c0048007003a00040de82e300d60b440028435001a00b465185908003000c004800b001e001c00e82e3015201ac16882e9000a10d408e86df0026005400080110012045c15a8161214e13a407a892d24ca2a64550401580d6001421a8e930ec608e481b4013800610d4002800b001e) (ReplayFast.packedGroup 1 0x601bc005800f00060024003801d05c601ac00280a9000206f4011800d163608ac3638d010a36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37222 : (runProg 6 (evenMask 217) (s37222,get4 s37222 0) p37222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h68 h84 h86 h88 h102 h104 h106 h108 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R Z7656 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4836,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5777,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2750,(R Z6682 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3716,(R Z7840 u116 116),(R u65 Z225 65)⟩,⟨Z1142,Z5020,Z1142,Z1142⟩,⟨(R u102 Z1968 102),Z6100,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2966,(R (R Z6979 u92 92) u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5340 u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2212,Z6308,Z2212,Z2212⟩,⟨(R u63 Z3139 63),Z7124,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4418,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1513,Z5539,Z1513,Z1513⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6530,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3256 127),Z7434,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R Z7683 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z790 79),(R (R Z4900 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1801,(R (R Z5857 u48 48) u112 112),Z1801,Z1801⟩,⟨(R u102 Z2796 102),(R Z6708 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3747,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5086 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2025 u104 104),(R Z6150 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3002,(R Z7006 u116 116),Z3002,Z3002⟩⟩,⟨⟨Z488,Z4006,Z488,Z488⟩,⟨(R Z1390 u92 92),(R Z5376 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2266 u42 42),Z6408,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3195,(R Z7165 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z686,Z4522,Z686,Z686⟩,⟨Z1539,Z5612,Z1539,Z1539⟩,⟨Z2541,(R Z6559 u116 116),Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z7484,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R Z7718 u108 108),(R u65 Z70 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4942 u86 86),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1826,Z6030,Z1826,Z1826⟩,⟨(R u127 Z2849 127),(R Z6917 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,Z5137,Z1274,Z1274⟩,⟨(R Z2107 u42 42),(R Z6242 u83 83),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3049 127),(R Z7058 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨Z1452,(R Z5415 u86 86),Z1452,Z1452⟩,⟨Z2345,Z6447,Z2345,Z2345⟩,⟨Z3216,(R (R Z7334 u83 83) u92 92),Z3216,Z3216⟩⟩,⟨⟨Z710,(R (R Z4710 u48 48) u112 112),Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5661,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),Z6607,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,Z7587,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3663,(R Z7761 u108 108),(R u84 (R u68 Z179 68) 84)⟩,⟨(R Z1072 u86 86),Z4980,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z1901 102),Z6071,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2921 49),Z6942,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3858,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1298,(R (R Z5187 u48 48) u112 112),Z1298,Z1298⟩,⟨(R u106 Z2171 106),(R Z6280 u83 83),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3093,Z7105,Z3093,Z3093⟩⟩,⟨⟨Z569,(R Z4274 u86 86),Z569,Z569⟩,⟨Z1496,(R (R Z5504 u48 48) u112 112),Z1496,Z1496⟩,⟨(R u106 Z2393 106),(R (R Z6484 u92 92) u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3235 63),(R (R Z7390 u83 83) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4757,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5716,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2671 u20 20),Z6659,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3465,(R Z7633 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3539,(R Z7663 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4857,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1782,(R (R Z5785 u48 48) u112 112),Z1782,Z1782⟩,⟨(R Z2774 u38 38),(R Z6687 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,(R Z7845 u108 108),(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),Z5050,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6112,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2983,Z6986,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R Z5350 u86 86),Z1341,Z1341⟩,⟨Z2231,(R Z6330 u108 108),Z2231,Z2231⟩,⟨(R u127 Z3153 127),Z7128,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4430,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1517,Z5550,Z1517,Z1517⟩,⟨(R u113 Z2528 113),Z6538,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z7441 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R Z7687 u92 92),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4908,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1811,(R (R Z5864 u48 48) u112 112),Z1811,Z1811⟩,⟨(R u63 Z2811 63),(R Z6885 u83 83),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3765,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1242,Z5104,Z1242,Z1242⟩,⟨(R u40 Z2036 40),(R Z6158 u116 116),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3006,(R Z7027 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4036 u48 48) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1398,(R Z5380 u86 86),Z1398,Z1398⟩,⟨Z2302,Z6426,Z2302,Z2302⟩,⟨Z3199,(R Z7294 u83 83),Z3199,Z3199⟩⟩,⟨⟨Z691,Z4542,Z691,Z691⟩,⟨(R Z1548 u86 86),Z5616,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6564,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3317,(R Z7567 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z7725 u108 108),(R u1 Z102 1)⟩,⟨Z1025,(R Z4951 u86 86),Z1025,Z1025⟩,⟨(R u40 Z1835 40),Z6042,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2859,(R Z6922 u83 83),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3828,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1285,Z5147,Z1285,Z1285⟩,⟨(R u106 Z2112 106),(R Z6250 u83 83),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),(R Z7070 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R (R Z5427 u48 48) u112 112),Z1470,Z1470⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z6454 u92 92),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨Z3221,(R (R Z7341 u83 83) u92 92),Z3221,Z3221⟩⟩,⟨⟨Z716,(R (R Z4716 u48 48) u112 112),Z716,Z716⟩,⟨(R Z1628 u24 24),(R (R Z5683 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6612 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,Z7595,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3689,(R Z7767 u116 116),(R u84 (R u68 Z184 68) 84)⟩,⟨(R u18 Z1082 18),Z4989,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1911,(R Z6083 u108 108),Z1911,Z1911⟩,⟨Z2935,(R Z6959 u92 92),Z2935,Z2935⟩⟩,⟨⟨(R u88 Z393 88),Z3862,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u18 Z1303 18),Z5192,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u106 Z2181 106),(R Z6286 u83 83),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7109 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z586 u4 4),(R (R (R Z4298 u48 48) u86 86) u112 112),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1501,Z5510,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6491 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7411 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4786 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1712,Z5742,Z1712,Z1712⟩,⟨(R u49 Z2701 49),(R Z6664 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3491,(R (R Z7638 u92 92) u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3553,(R (R Z7673 u92 92) u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z760 15),Z4866,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1787,Z5825,Z1787,Z1787⟩,⟨(R Z2778 u38 38),Z6695,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3732,(R Z7850 u116 116),Z244⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5054,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6126,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2990 u42 42),Z6990,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z471,Z3955,Z471,Z471⟩,⟨Z1355,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R Z6340 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7134 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4470,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1525,(R (R Z5581 u48 48) u112 112),Z1525,Z1525⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z7451,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3594,Z7693,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z4917 u48 48) u112 112),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z1815,(R (R Z5869 u48 48) u112 112),Z1815,Z1815⟩,⟨(R u63 Z2824 63),Z6890,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3793,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1257 u17 17),Z5116,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),Z6163,(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,⟨(R u106 Z3010 106),(R Z7031 u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z499,Z4046,Z499,Z499⟩,⟨Z1406,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1406,Z1406⟩,⟨Z2326,Z6434,Z2326,Z2326⟩,⟨Z3203,(R Z7305 u83 83),Z3203,Z3203⟩⟩,⟨⟨Z696,(R (R Z4634 u48 48) u112 112),Z696,Z696⟩,⟨(R Z1552 u86 86),Z5646,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2549 49),Z6580,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R (R Z7575 u92 92) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3639,Z7729,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1048 u17 17),(R (R Z4962 u48 48) u112 112),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1885,(R Z6054 u92 92),Z1885,Z1885⟩,⟨(R u40 Z2871 40),(R Z6930 u83 83),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z1290 18),(R (R Z5153 u48 48) u112 112),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2119 106),(R Z6260 u83 83),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3068,Z7080,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),Z4186,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1480,(R (R Z5450 u48 48) u112 112),Z1480,Z1480⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6464 u92 92),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3225,(R Z7351 u83 83),Z3225,Z3225⟩⟩,⟨⟨Z720,Z4733,Z720,Z720⟩,⟨(R u88 Z1646 88),(R (R Z5698 u48 48) u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6619 u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3437,Z7611,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3694,(R Z7794 u116 116),(R u68 Z189 68)⟩,⟨Z1086,(R (R Z5008 u48 48) u112 112),Z1086,Z1086⟩,⟨Z1923,Z6088,Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R Z6968 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,(R Z5316 u86 86),Z1307,Z1307⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6292 u83 83),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R Z7115 u92 92) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4308 u86 86),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1505,Z5519,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6504,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z7422,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4797 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),(R (R Z5749 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2727 113),Z6671,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R Z7642 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,(R (R (R Z7679 u92 92) u108 108) u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R (R Z4894 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1797,(R (R Z5833 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u102 Z2787 102),(R Z6702 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z259,Z3741,Z259,Z259⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z1983 40),Z6136,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2995,(R Z6998 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R Z483 u42 42),(R Z3986 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1366,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1366,Z1366⟩,⟨Z2251,Z6348,Z2251,Z2251⟩,⟨Z3177,(R Z7142 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z669,(R (R Z4498 u48 48) u112 112),Z669,Z669⟩,⟨Z1532,(R (R Z5604 u48 48) u112 112),Z1532,Z1532⟩,⟨(R u113 Z2536 113),(R Z6552 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R Z7479 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,(R Z7700 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨Z934,(R Z4938 u86 86),Z934,Z934⟩,⟨Z1820,Z5915,Z1820,Z1820⟩,⟨(R u127 Z2840 127),(R Z6896 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3799,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1264,Z5127,Z1264,Z1264⟩,⟨Z2095,Z6168,Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R Z7053 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4106 u48 48) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1415 u20 20),(R Z5410 u86 86),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2339,(R Z6440 u116 116),Z2339,Z2339⟩,⟨Z3211,(R Z7330 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z704,(R (R Z4694 u48 48) u112 112),Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5650,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6591 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R Z7583 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3647,(R Z7738 u116 116),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1065,Z4969,Z1065,Z1065⟩,⟨(R Z1896 u38 38),Z6063,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2900 88),Z6935,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u40 Z357 40),Z3847,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1294,(R (R Z5168 u48 48) u112 112),Z1294,Z1294⟩,⟨(R u106 Z2167 106),(R Z6272 u83 83),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3086,Z7098,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R Z4263 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5484 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u102 Z2383 102),(R (R Z6475 u92 92) u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3229,(R Z7361 u83 83),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z726 15),Z4740,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5707,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,Z6628,Z2664,Z2664⟩,⟨Z3458,(R Z7626 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3701,(R Z7812 u116 116),(R u1 Z201 1)⟩,⟨Z1096,Z5016,Z1096,Z1096⟩,⟨(R u102 Z1958 102),Z6094,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2956 113),(R Z6973 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R Z5329 u86 86),Z1321,Z1321⟩,⟨Z2189,(R Z6302 u92 92),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z7119,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4390,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1509,(R (R Z5528 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2514 49),(R Z6522 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z7430 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4815,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1751 102),Z5763,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2738 113),(R Z6676 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R (R Z7649 u92 92) u116 116),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R (R Z7657 u92 92) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R (R Z4845 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R (R Z5779 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2753,(R Z6683 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3719,Z7842,(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R (R Z5032 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u102 Z1969 102),(R Z6106 u83 83),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2972,(R Z6980 u92 92),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5341 u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2214,Z6310,Z2214,Z2214⟩,⟨(R u63 Z3140 63),(R Z7125 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4419,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1514,Z5540,Z1514,Z1514⟩,⟨(R u113 Z2525 113),Z6532,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),Z7436,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7684 u92 92),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),Z4901,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,(R (R Z5858 u48 48) u112 112),Z1808,Z1808⟩,⟨(R Z2801 u86 86),Z6710,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z271 u38 38),Z3749,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1235,(R (R Z5098 u48 48) u112 112),Z1235,Z1235⟩,⟨(R Z2027 u104 104),(R Z6151 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3003 106),Z7007,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z489 106),Z4026,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5377 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6410,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3196,(R Z7166 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z688,Z4534,Z688,Z688⟩,⟨Z1542,(R (R Z5613 u48 48) u112 112),Z1542,Z1542⟩,⟨(R u49 Z2542 49),(R Z6560 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z7486 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7720 u116 116),Z88⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4946 u86 86),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u40 Z1829 40),Z6032,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2850 127),(R Z6919 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3814,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,Z5138,Z1280,Z1280⟩,⟨(R Z2108 u42 42),(R Z6244 u83 83),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3050 127),(R Z7066 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4142,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,(R Z5417 u86 86),Z1464,Z1464⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨Z3217,(R (R (R Z7338 u83 83) u92 92) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z711,(R (R Z4712 u48 48) u112 112),Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5662,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6608,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z7592 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3665,(R Z7762 u108 108),(R u84 (R u68 Z181 68) 84)⟩,⟨(R Z1074 u86 86),Z4981,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1905 102),Z6078,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2927 49),(R Z6943 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z3859,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨(R u18 Z1299 18),(R (R Z5188 u48 48) u112 112),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u106 Z2172 106),(R (R Z6282 u83 83) u116 116),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3094,Z7106,Z3094,Z3094⟩⟩,⟨⟨Z577,(R Z4282 u86 86),Z577,Z577⟩,⟨Z1497,(R (R Z5505 u48 48) u112 112),Z1497,Z1497⟩,⟨(R u102 Z2394 102),(R Z6486 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3237 63),(R (R Z7391 u83 83) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4758,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5728 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2672 u20 20),Z6660,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3467,(R Z7634 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R (R Z7664 u92 92) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4858,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1783,Z5786,Z1783,Z1783⟩,⟨Z2775,(R Z6688 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3727,(R (R Z7846 u108 108) u116 116),(R u65 Z237 65)⟩,⟨Z1171,(R (R Z5051 u48 48) u112 112),Z1171,Z1171⟩,⟨(R (R u102 Z1973 102) u104 104),Z6118,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2986 u42 42),(R Z6987 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z455,Z3895,Z455,Z455⟩,⟨Z1343,(R Z5351 u86 86),Z1343,Z1343⟩,⟨Z2235,Z6336,Z2235,Z2235⟩,⟨(R u127 Z3154 127),Z7129,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4454 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1518,(R (R Z5562 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z7442,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7688,(R u1 Z40 1)⟩,⟨(R u18 Z881 18),Z4910,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z1812,(R (R Z5865 u48 48) u112 112),Z1812,Z1812⟩,⟨(R u63 Z2814 63),Z6886,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3767,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1247,Z5105,Z1247,Z1247⟩,⟨(R u40 Z2037 40),(R Z6159 u116 116),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z3007 106),(R (R Z7028 u108 108) u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,⟨Z1400,(R Z5381 u86 86),Z1400,Z1400⟩,⟨Z2312,Z6428,Z2312,Z2312⟩,⟨Z3200,(R (R Z7295 u83 83) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z692,Z4550,Z692,Z692⟩,⟨Z1549,(R (R Z5628 u48 48) u112 112),Z1549,Z1549⟩,⟨(R u49 Z2546 49),Z6566,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7568 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R Z7726 u108 108),(R u1 Z103 1)⟩,⟨Z1027,Z4952,Z1027,Z1027⟩,⟨(R u68 Z1848 68),Z6043,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2860,(R Z6926 u83 83),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1286,Z5149,Z1286,Z1286⟩,⟨(R u106 Z2113 106),(R Z6252 u83 83),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),Z7071,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4174 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,Z5430,Z1471,Z1471⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R Z6455 u92 92),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨Z3222,(R Z7343 u83 83),Z3222,Z3222⟩⟩,⟨⟨Z717,(R (R Z4718 u48 48) u112 112),Z717,Z717⟩,⟨Z1629,(R (R Z5694 u48 48) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6615,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7596,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3690,Z7768,(R u68 Z185 68)⟩,⟨(R u18 Z1083 18),Z4990,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1912,(R Z6084 u108 108),Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z6960,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z3863,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1304,(R Z5313 u86 86),Z1304,Z1304⟩,⟨(R u106 Z2182 106),(R Z6288 u83 83),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7110 u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R Z587 u4 4),(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1502,Z5511,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6492 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z7412,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4788 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5743 u48 48) u112 112),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6667,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R Z7639 u92 92),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R (R Z7675 u92 92) u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R Z4879 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1788,Z5826,Z1788,Z1788⟩,⟨(R Z2779 u38 38),Z6696,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3735,(R Z7852 u116 116),Z247⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5056,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1977,Z6128,Z1977,Z1977⟩,⟨(R Z2991 u42 42),Z6991,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z480,(R (R Z3959 u48 48) u112 112),Z480,Z480⟩,⟨Z1361,(R Z5361 u86 86),Z1361,Z1361⟩,⟨(R Z2240 u108 108),Z6343,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),Z7135,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4474,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1527,(R (R Z5582 u48 48) u112 112),Z1527,Z1527⟩,⟨(R u113 Z2533 113),Z6548,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),Z7452,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R Z7694 u116 116),(R u1 Z44 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4918,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z1817,(R (R Z5870 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6891,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3794,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1259 u17 17),Z5121,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),Z6164,(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨(R u106 Z3011 106),(R Z7034 u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4058 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1407,(R Z5406 u86 86),Z1407,Z1407⟩,⟨Z2327,Z6436,Z2327,Z2327⟩,⟨Z3208,(R (R Z7320 u83 83) u92 92),Z3208,Z3208⟩⟩,⟨⟨Z697,(R (R Z4636 u48 48) u112 112),Z697,Z697⟩,⟨Z1553,(R (R Z5647 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6583 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3326,(R Z7576 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R Z7730 u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1049 u17 17),Z4964,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z1892 u38 38),(R Z6056 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2876 40),(R Z6931 u83 83),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3837,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,Z5154,Z1291,Z1291⟩,⟨Z2121,(R Z6262 u83 83),Z2121,Z2121⟩,⟨Z3071,(R Z7095 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R Z4258 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,(R (R Z5460 u48 48) u112 112),Z1481,Z1481⟩,⟨(R u106 Z2380 106),(R Z6472 u92 92),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3226,(R (R Z7357 u83 83) u108 108),Z3226,Z3226⟩⟩,⟨⟨Z721,(R Z4735 u86 86),Z721,Z721⟩,⟨(R u88 Z1647 88),(R (R Z5702 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2653,(R Z6620 u116 116),Z2653,Z2653⟩,⟨Z3451,Z7622,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z194,Z3696,(R Z7795 u116 116),Z194⟩,⟨(R u18 Z1093 18),Z5009,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u102 Z1955 102),(R Z6090 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2952 113),Z6970,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3873,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u18 Z1308 18),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6298,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3124,(R Z7116 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R Z591 u4 4),(R Z4310 u86 86),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1506,Z5520,Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6512,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z7423 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4798 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5750,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),Z6672,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z7643 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R (R Z7680 u92 92) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),Z4896,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1798,(R (R Z5834 u48 48) u112 112),Z1798,Z1798⟩,⟨Z2790,(R Z6704 u116 116),Z2790,Z2790⟩⟩,⟨⟨Z261,Z3742,Z261,Z261⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2015,Z6139,Z2015,Z2015⟩,⟨(R u106 Z2997 106),Z6999,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z484 u42 42),Z3994,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1383,(R Z5371 u86 86),Z1383,Z1383⟩,⟨Z2252,(R Z6402 u92 92),Z2252,Z2252⟩,⟨Z3188,(R Z7149 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z671,Z4502,Z671,Z671⟩,⟨Z1533,Z5605,Z1533,Z1533⟩,⟨(R u113 Z2537 113),Z6555,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R (R Z7480 u108 108) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3614,(R Z7702 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,(R Z4939 u86 86),Z935,Z935⟩,⟨Z1821,(R Z5935 u108 108),Z1821,Z1821⟩,⟨(R u127 Z2841 127),Z6897,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3800,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1265,Z5128,Z1265,Z1265⟩,⟨Z2096,(R Z6234 u83 83),Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z7055 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4118,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1416 u20 20),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2342,Z6442,Z2342,Z2342⟩,⟨Z3212,(R Z7331 u83 83),Z3212,Z3212⟩⟩,⟨⟨Z705,(R (R Z4696 u48 48) u112 112),Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5652,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6592 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z7584,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3649,(R Z7745 u116 116),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1069,(R (R Z4975 u48 48) u112 112),Z1069,Z1069⟩,⟨Z1897,Z6064,Z1897,Z1897⟩,⟨(R (R Z2906 u104 104) u116 116),Z6936,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u40 Z368 40),Z3848,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1295,(R (R Z5179 u48 48) u112 112),Z1295,Z1295⟩,⟨(R u106 Z2168 106),(R (R Z6274 u83 83) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3087,Z7099,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z557 79),(R Z4266 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R (R Z5495 u48 48) u112 112),Z1491,Z1491⟩,⟨Z2384,(R (R Z6476 u92 92) u108 108),Z2384,Z2384⟩,⟨(R u63 Z3232 63),(R (R Z7372 u83 83) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4745,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5713 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2668,(R Z6654 u108 108),Z2668,Z2668⟩,⟨Z3460,(R Z7630 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3703,(R Z7815 u116 116),(R u1 Z206 1)⟩,⟨(R Z1100 u24 24),(R (R Z5017 u48 48) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u102 Z1959 102),Z6095,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2958 113),(R Z6974 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R Z5330 u86 86),Z1324,Z1324⟩,⟨Z2191,(R Z6303 u92 92),Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z7120,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4402,Z618,Z618⟩,⟨Z1510,Z5531,Z1510,Z1510⟩,⟨(R u49 Z2515 49),(R Z6523 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z7431 u92 92) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4822 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1752 106),(R (R Z5764 u48 48) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2739 113),(R (R Z6678 u108 108) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,(R Z7650 u92 92),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z7658 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z4847,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,(R (R Z5783 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2768,(R Z6684 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R (R Z7843 u108 108) u116 116),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R (R Z5043 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 Z1970 102),(R Z6108 u83 83),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2976,(R Z6981 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1339 u82 82),(R Z5342 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2229,Z6311,Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z7126,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4422,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1515,Z5541,Z1515,Z1515⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R Z7439 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R (R Z7685 u92 92) u116 116),(R u65 Z30 65)⟩,⟨(R Z810 u112 112),(R Z4905 u86 86),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1809,(R (R Z5859 u48 48) u112 112),Z1809,Z1809⟩,⟨Z2806,Z6711,Z2806,Z2806⟩⟩,⟨⟨(R Z272 u38 38),Z3756,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1236,Z5102,Z1236,Z1236⟩,⟨(R Z2028 u104 104),(R Z6152 u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3004,(R Z7013 u116 116),Z3004,Z3004⟩⟩,⟨⟨Z491,Z4030,Z491,Z491⟩,⟨Z1395,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1395,Z1395⟩,⟨Z2295,Z6412,Z2295,Z2295⟩,⟨Z3197,(R Z7170 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z689,(R (R Z4538 u48 48) u112 112),Z689,Z689⟩,⟨Z1545,Z5614,Z1545,Z1545⟩,⟨(R u49 Z2543 49),Z6562,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R Z7487 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R Z7723 u108 108),(R u1 Z100 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R (R Z4948 u48 48) u86 86) u112 112),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u40 Z1830 40),(R Z6038 u83 83),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2852 127),(R (R Z6920 u83 83) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3817,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1282,(R (R Z5144 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2109,(R (R Z6246 u83 83) u92 92),Z2109,Z2109⟩,⟨(R u127 Z3051 127),(R Z7067 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4146,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,Z5418,Z1465,Z1465⟩,⟨Z2348,(R Z6450 u92 92),Z2348,Z2348⟩,⟨Z3218,(R (R Z7339 u83 83) u92 92),Z3218,Z3218⟩⟩,⟨⟨Z714,(R (R Z4714 u48 48) u112 112),Z714,Z714⟩,⟨Z1606,(R (R Z5668 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2598 49),(R Z6610 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,Z7593,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3666,(R Z7763 u116 116),(R u68 Z182 68)⟩,⟨Z1075,(R (R Z4987 u48 48) u112 112),Z1075,Z1075⟩,⟨(R u102 Z1906 102),Z6080,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2930 49),Z6944,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u68 Z390 68),Z3860,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1300,(R (R Z5189 u48 48) u112 112),Z1300,Z1300⟩,⟨(R u106 Z2179 106),(R (R Z6283 u83 83) u116 116),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3096,(R Z7107 u92 92),Z3096,Z3096⟩⟩,⟨⟨Z578,(R Z4290 u86 86),Z578,Z578⟩,⟨Z1499,Z5506,Z1499,Z1499⟩,⟨Z2401,(R Z6488 u92 92),Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R (R Z7395 u83 83) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4764 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5739 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2673 u20 20),(R Z6662 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3488,(R Z7635 u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3542,(R Z7665 u92 92),(R u1 Z11 1)⟩,⟨Z758,Z4860,Z758,Z758⟩,⟨Z1785,Z5787,Z1785,Z1785⟩,⟨(R Z2776 u38 38),(R Z6691 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3729,(R Z7848 u108 108),(R u65 Z238 65)⟩,⟨(R Z1181 u83 83),(R (R Z5052 u48 48) u112 112),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6120,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2987,Z6988,Z2987,Z2987⟩⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,⟨Z1344,(R Z5352 u86 86),Z1344,Z1344⟩,⟨(R Z2236 u108 108),(R Z6338 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7132 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4458,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R (R Z5573 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R Z7448 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3591,Z7691,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z882 18),Z4911,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1813,Z5866,Z1813,Z1813⟩,⟨(R u63 Z2815 63),Z6888,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3773,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1248,(R (R Z5111 u48 48) u112 112),Z1248,Z1248⟩,⟨(R u40 Z2040 40),(R Z6160 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3008 106),(R Z7029 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z497,Z4042,Z497,Z497⟩,⟨Z1401,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1401,Z1401⟩,⟨Z2318,(R Z6430 u108 108),Z2318,Z2318⟩,⟨Z3201,(R Z7296 u83 83),Z3201,Z3201⟩⟩,⟨⟨Z694,(R (R Z4574 u48 48) u112 112),Z694,Z694⟩,⟨(R Z1550 u86 86),(R (R Z5639 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2547 49),Z6567,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R Z7570 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z7727 u116 116),(R u1 Z104 1)⟩,⟨Z1038,Z4953,Z1038,Z1038⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6050,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u40 Z2862 40),(R (R Z6927 u83 83) u108 108),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,Z5151,Z1287,Z1287⟩,⟨(R u106 Z2115 106),(R Z6254 u83 83),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),Z7072,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4178,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,(R (R Z5439 u48 48) u112 112),Z1478,Z1478⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6456 u92 92),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3223,(R Z7344 u83 83),Z3223,Z3223⟩⟩,⟨⟨Z718,Z4722,Z718,Z718⟩,⟨(R Z1630 u24 24),Z5696,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),Z6616,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,Z7604,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3691,(R (R Z7788 u108 108) u116 116),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1084,(R (R Z4998 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1913,Z6086,Z1913,Z1913⟩,⟨(R u113 Z2943 113),Z6961,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3864,Z406,Z406⟩,⟨(R u18 Z1305 18),(R Z5314 u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6290 u83 83),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R Z7113 u92 92) u108 108),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z588,(R Z4302 u86 86),Z588,Z588⟩,⟨Z1503,(R (R Z5517 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6494,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7420 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5747 u48 48) u112 112),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2707 49),Z6668,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R (R Z7640 u92 92) u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R Z7676 u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z4890 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1789,(R (R Z5828 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2781,Z6699,Z2781,Z2781⟩⟩,⟨⟨Z250,Z3737,Z250,Z250⟩,⟨(R u88 Z1216 88),(R Z5074 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z1978 40),Z6130,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2992,Z6992,Z2992,Z2992⟩⟩,⟨⟨(R Z481 u42 42),Z3974,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1363,(R Z5362 u86 86),Z1363,Z1363⟩,⟨Z2241,Z6344,Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7136,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4482,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1529,(R (R Z5583 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u113 Z2534 113),(R Z6550 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z7459,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3596,Z7695,(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4919,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1818,(R (R Z5871 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u127 Z2834 127),Z6892,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨(R Z1260 u17 17),(R (R Z5123 u48 48) u112 112),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R u40 (R Z2056 u38 38) 40) u48 48),Z6166,(R (R u40 (R Z2056 u38 38) 40) u48 48),(R (R u40 (R Z2056 u38 38) 40) u48 48)⟩,⟨Z3013,(R Z7035 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u106 Z501 106),Z4070,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1410,(R Z5407 u86 86),Z1410,Z1410⟩,⟨Z2331,(R Z6438 u116 116),Z2331,Z2331⟩,⟨Z3209,(R Z7321 u83 83),Z3209,Z3209⟩⟩,⟨⟨Z702,(R (R Z4678 u48 48) u112 112),Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5648 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6584 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3327,(R Z7577 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z7731 u116 116),(R u65 Z127 65)⟩,⟨Z1063,Z4966,Z1063,Z1063⟩,⟨(R Z1893 u38 38),Z6058,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2881 u24 24),Z6933,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z3842,Z349,Z349⟩,⟨Z1292,Z5155,Z1292,Z1292⟩,⟨Z2122,(R Z6264 u83 83),Z2122,Z2122⟩,⟨Z3079,Z7096,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z551 79),(R Z4259 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,Z5463,Z1482,Z1482⟩,⟨(R u106 Z2381 106),(R (R Z6473 u92 92) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3227,(R (R Z7359 u83 83) u116 116),Z3227,Z3227⟩⟩,⟨⟨Z722,Z4737,Z722,Z722⟩,⟨(R u88 Z1652 88),(R (R Z5703 u48 48) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2658,Z6623,Z2658,Z2658⟩,⟨Z3452,(R Z7623 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3697,Z7796,(R u1 Z199 1)⟩,⟨(R u18 Z1094 18),Z5010,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u102 Z1956 102),(R Z6091 u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2953 113),(R Z6971 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3874,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1311,(R Z5327 u86 86),Z1311,Z1311⟩,⟨(R u106 Z2187 106),Z6299,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3125 63),(R Z7117 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4354 u48 48) u112 112),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1507,Z5521,Z1507,Z1507⟩,⟨(R u49 Z2510 49),(R Z6514 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R Z7424 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4809 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5752,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2732 113),(R Z6674 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3505,(R (R Z7647 u92 92) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R (R Z7681 u92 92) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R (R Z4898 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1799,(R (R Z5853 u48 48) u112 112),Z1799,Z1799⟩,⟨(R u102 Z2791 102),(R Z6706 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z264,Z3745,Z264,Z264⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5078 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2016,Z6140,Z2016,Z2016⟩,⟨Z2998,Z7000,Z2998,Z2998⟩⟩,⟨⟨(R Z485 u42 42),Z3998,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5372 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2262,(R Z6404 u92 92),Z2262,Z2262⟩,⟨Z3191,(R Z7163 u108 108),Z3191,Z3191⟩⟩,⟨⟨Z676,Z4506,Z676,Z676⟩,⟨Z1536,Z5606,Z1536,Z1536⟩,⟨(R u113 Z2538 113),Z6556,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R Z7481 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7707 u108 108),(R u65 Z66 65)⟩,⟨Z936,(R Z4940 u86 86),Z936,Z936⟩,⟨(R u40 Z1823 40),Z5938,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2846 127),(R Z6898 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3810,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1267,(R (R Z5134 u48 48) u112 112),Z1267,Z1267⟩,⟨(R Z2104 u42 42),(R Z6235 u83 83),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z7056 u83 83) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4126 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1418 u20 20),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2343,Z6444,Z2343,Z2343⟩,⟨Z3214,(R (R Z7332 u83 83) u92 92),Z3214,Z3214⟩⟩,⟨⟨Z708,Z4702,Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5653,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6596,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3376,(R Z7585 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3651,(R Z7756 u116 116),(R u68 Z176 68)⟩,⟨(R Z1070 u86 86),Z4976,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1899 102),Z6068,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2912,Z6937,Z2912,Z2912⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3849,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u18 Z1296 18),Z5181,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2169 106),(R (R Z6276 u83 83) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3089,(R Z7102 u108 108),Z3089,Z3089⟩⟩,⟨⟨Z562,(R Z4267 u86 86),Z562,Z562⟩,⟨Z1494,(R (R Z5499 u48 48) u112 112),Z1494,Z1494⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6480 u92 92),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3233 63),(R (R Z7374 u83 83) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4747 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5714,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2669 u20 20),(R Z6655 u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3462,(R Z7631 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3704,(R Z7816 u116 116),(R u1 Z213 1)⟩,⟨Z1129,Z5018,Z1129,Z1129⟩,⟨(R u102 Z1960 102),Z6098,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2961,(R Z6976 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1333,Z1333⟩,⟨Z2192,(R Z6304 u92 92),Z2192,Z2192⟩,⟨(R u63 Z3136 63),Z7122,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4406 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,Z5532,Z1511,Z1511⟩,⟨(R u49 Z2518 49),(R Z6524 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R Z7432 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4827,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1753 106),Z5774,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2744 113),(R (R Z6679 u108 108) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R Z7651 u92 92),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R (R Z7662 u92 92) u108 108),(R u1 Z7 1)⟩,⟨(R u79 Z754 79),(R (R Z4855 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1774,(R (R Z5784 u48 48) u112 112),Z1774,Z1774⟩,⟨Z2771,(R Z6686 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),Z3725,(R Z7844 u108 108),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R Z5047 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6110,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2978,Z6982,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R (R Z5348 u48 48) u86 86) u112 112),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2230,Z6312,Z2230,Z2230⟩,⟨(R u127 Z3152 127),Z7127,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z5547 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6536,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),Z7440,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R (R Z7686 u92 92) u116 116),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4907,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1810,(R (R Z5863 u48 48) u112 112),Z1810,Z1810⟩,⟨(R u63 Z2808 63),Z6712,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3763,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1241,Z5103,Z1241,Z1241⟩,⟨Z2029,Z6156,Z2029,Z2029⟩,⟨(R u106 Z3005 106),(R Z7024 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4034 u48 48) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1397,(R Z5379 u86 86),Z1397,Z1397⟩,⟨Z2300,Z6420,Z2300,Z2300⟩,⟨Z3198,(R Z7171 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z690,(R (R Z4539 u48 48) u112 112),Z690,Z690⟩,⟨(R Z1547 u86 86),Z5615,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2544 49),Z6563,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u112 112),Z7488,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R (R Z7724 u108 108) u116 116),(R u1 Z101 1)⟩,⟨Z1023,(R Z4950 u86 86),Z1023,Z1023⟩,⟨Z1832,(R Z6040 u83 83),Z1832,Z1832⟩,⟨Z2855,(R Z6921 u83 83),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1283,Z5146,Z1283,Z1283⟩,⟨(R u106 Z2110 106),(R (R Z6248 u83 83) u92 92),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),Z7069,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4158,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1469,Z5420,Z1469,Z1469⟩,⟨Z2358,(R Z6452 u92 92),Z2358,Z2358⟩,⟨Z3220,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z715,(R (R Z4715 u48 48) u112 112),Z715,Z715⟩,⟨(R Z1627 u24 24),Z5682,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2607 49),(R Z6611 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3417,(R Z7594 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3670,(R Z7766 u116 116),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u18 Z1081 18),Z4988,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u102 Z1907 102),(R Z6082 u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2932 49),Z6945,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z3861,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨(R u18 Z1302 18),Z5190,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u106 Z2180 106),(R (R Z6284 u83 83) u116 116),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7108 u92 92),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z581,(R Z4294 u86 86),Z581,Z581⟩,⟨Z1500,Z5509,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6490 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7397 u83 83),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4767,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5741,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z6663 u116 116),Z2700,Z2700⟩,⟨Z3489,(R Z7637 u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R Z7666 u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R (R Z4864 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1786,(R (R Z5824 u48 48) u112 112),Z1786,Z1786⟩,⟨(R Z2777 u38 38),(R Z6692 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3730,(R Z7849 u116 116),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5053 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u102 Z1975 102),(R Z6124 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2989 u42 42),(R Z6989 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z460,(R Z3911 u86 86),Z460,Z460⟩,⟨Z1349,(R Z5353 u86 86),Z1349,Z1349⟩,⟨(R Z2237 u108 108),(R Z6339 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),Z7133,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4466,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,(R (R Z5577 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2531 113),Z6546,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z7450 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R Z7692 u108 108),(R u1 Z42 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),Z4915,(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨Z1814,Z5868,Z1814,Z1814⟩,⟨(R u63 Z2821 63),(R Z6889 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3774,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1256 u17 17),Z5114,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u40 Z2049 40),Z6162,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3009,(R Z7030 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z498 106),Z4044,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1404,(R Z5395 u86 86),Z1404,Z1404⟩,⟨Z2319,(R Z6432 u108 108),Z2319,Z2319⟩,⟨Z3202,(R (R Z7302 u83 83) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z695,(R (R Z4576 u48 48) u112 112),Z695,Z695⟩,⟨(R Z1551 u86 86),(R (R Z5643 u48 48) u112 112),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6568,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3324,(R (R Z7573 u92 92) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,Z7728,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1046 u17 17),Z4956,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R u40 Z2865 40),(R (R Z6929 u83 83) u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1288,Z5152,Z1288,Z1288⟩,⟨(R u106 Z2116 106),(R Z6256 u83 83),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),(R Z7079 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4182,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1479,Z5441,Z1479,Z1479⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),(R Z6460 u92 92),(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨Z3224,(R (R Z7348 u83 83) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z719,Z4730,Z719,Z719⟩,⟨(R Z1631 u24 24),Z5697,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6618 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R Z7609 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3692,(R Z7789 u108 108),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1085,Z5002,Z1085,Z1085⟩,⟨Z1917,Z6087,Z1917,Z1917⟩,⟨(R u113 Z2946 113),(R Z6966 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u18 Z1306 18),(R Z5315 u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6291 u83 83),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z7114 u92 92),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4306 u86 86),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1504,Z5518,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6496,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z7421,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4796 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1735 u38 38),(R (R Z5748 u48 48) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z7641 u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R (R Z7678 u92 92) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z4892,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1796,(R (R Z5832 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u102 Z2782 102),Z6700,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z255,Z3739,Z255,Z255⟩,⟨(R u88 Z1217 88),(R Z5075 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z1980 40),Z6132,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u106 Z2994 106),(R Z6996 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z482 u42 42),Z3978,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1364,(R Z5363 u86 86),Z1364,Z1364⟩,⟨Z2250,Z6346,Z2250,Z2250⟩,⟨Z3175,(R Z7140 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4494,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1530,Z5598,Z1530,Z1530⟩,⟨(R u113 Z2535 113),(R Z6551 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R Z7465 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3602,Z7696,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4920,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u40 Z1819 40),Z5872,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2837 127),Z6895,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3797,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1262,Z5125,Z1262,Z1262⟩,⟨Z2083,Z6167,Z2083,Z2083⟩,⟨Z3018,Z7036,Z3018,Z3018⟩⟩,⟨⟨Z502,Z4074,Z502,Z502⟩,⟨Z1413,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1413,Z1413⟩,⟨Z2338,(R Z6439 u116 116),Z2338,Z2338⟩,⟨Z3210,(R Z7322 u83 83),Z3210,Z3210⟩⟩,⟨⟨Z703,(R (R Z4680 u48 48) u112 112),Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5649 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),Z6588,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,Z7578,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R Z7736 u108 108),(R u65 Z129 65)⟩,⟨Z1064,Z4968,Z1064,Z1064⟩,⟨(R Z1894 u38 38),Z6062,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2889 88),(R Z6934 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z353,Z3843,Z353,Z353⟩,⟨(R u18 Z1293 18),Z5156,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2135,(R Z6270 u83 83),Z2135,Z2135⟩,⟨Z3085,Z7097,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z555 79),(R Z4262 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1483,(R (R Z5469 u48 48) u112 112),Z1483,Z1483⟩,⟨(R u102 Z2382 102),(R (R Z6474 u92 92) u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3228,(R Z7360 u83 83),Z3228,Z3228⟩⟩,⟨⟨Z723,Z4738,Z723,Z723⟩,⟨(R Z1655 u92 92),(R (R Z5704 u48 48) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2659,Z6627,Z2659,Z2659⟩,⟨Z3456,(R Z7625 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3699,(R (R Z7809 u108 108) u116 116),(R u1 Z200 1)⟩,⟨(R u18 Z1095 18),Z5011,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u102 Z1957 102),(R Z6092 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2955 113),(R Z6972 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1320,(R Z5328 u86 86),Z1320,Z1320⟩,⟨(R (R u106 Z2188 106) u108 108),Z6300,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3126 63),Z7118,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u68 Z602 68),Z4374,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1508,Z5526,Z1508,Z1508⟩,⟨(R u49 Z2511 49),Z6520,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R (R Z7429 u92 92) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4813,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1750 102),Z5762,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2733 113),(R Z6675 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,(R Z7648 u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R (R Z7682 u92 92) u116 116),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R (R Z4899 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1800,Z5855,Z1800,Z1800⟩,⟨(R u102 Z2793 102),(R Z6707 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z268,Z3746,Z268,Z268⟩,⟨(R u88 Z1228 88),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2024 u104 104),Z6148,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3001 106),(R Z7004 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z486,Z4002,Z486,Z486⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5374 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6406,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3194,(R (R Z7164 u108 108) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z682,Z4510,Z682,Z682⟩,⟨Z1538,Z5607,Z1538,Z1538⟩,⟨(R u113 Z2540 113),(R Z6558 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R Z7483 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R Z7709 u116 116),(R u65 Z68 65)⟩,⟨Z937,(R Z4941 u86 86),Z937,Z937⟩,⟨(R u40 Z1824 40),(R Z5942 u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2847 127),Z6899,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3811,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1273,Z5136,Z1273,Z1273⟩,⟨(R Z2105 u42 42),(R Z6236 u83 83),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7057 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,⟨Z1447,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1447,Z1447⟩,⟨Z2344,Z6446,Z2344,Z2344⟩,⟨Z3215,(R (R Z7333 u83 83) u92 92),Z3215,Z3215⟩⟩,⟨⟨Z709,Z4706,Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5659 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6600,Z2594,Z2594⟩,⟨Z3378,Z7586,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3661,(R (R Z7760 u108 108) u116 116),(R u84 (R u68 Z177 68) 84)⟩,⟨(R Z1071 u86 86),Z4977,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1900 102),Z6070,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2920 49),(R Z6941 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u68 Z380 68),Z3854,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u18 Z1297 18),(R (R Z5183 u48 48) u112 112),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2170 106),(R Z6278 u83 83),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3091,(R Z7104 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z565,(R Z4270 u86 86),Z565,Z565⟩,⟨Z1495,(R (R Z5503 u48 48) u112 112),Z1495,Z1495⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6482 u92 92) u116 116),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3234 63),(R Z7386 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4749,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5715,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u20 20),(R Z6656 u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3464,Z7632,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3706,(R Z7833 u108 108),(R u65 Z221 65)⟩,⟨Z1141,Z5019,Z1141,Z1141⟩,⟨(R u102 Z1967 102),Z6099,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2965,(R (R Z6977 u92 92) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5339 u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2198,Z6306,Z2198,Z2198⟩,⟨(R u63 Z3137 63),(R Z7123 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4410,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,(R (R Z5538 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2521 49),Z6526,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3255 127),(R Z7433 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4834 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5775 u48 48) u112 112),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2745 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3527,(R (R Z7655 u92 92) u108 108),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37222 ok37222)
