import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s34334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034801) (lf 6789068426640514777096) (lf 57349)) (node (lf 6509830173) (lf 107212853329948) (lf 127555966140476) (lf 6509830173)) (node (lf 11806492703664705601568) (lf 819750793317302296) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 1004406080123928584) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3391797) (lf 91268860657676) (lf 1138699)) (node (lf 24741897609229) (lf 981891933365026870) (lf 8117540277710028996676) (lf 24741897609229)) (node (lf 1663173) (lf 6863008536317934354460) (lf 1663173) (lf 1663173)) (node (lf 15906676909) (lf 945837291984273428) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 3408225) (lf 8560172037099036901396) (lf 14161207443)) (node (lf 7852204053) (lf 136352529055828) (lf 7852204053) (lf 7852204053)) (node (lf 64327672045589) (lf 963864884700430380) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 891806191083634730) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 100066497314832) (lf 1098999263142838308) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 864786790262095888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 9298140903429819285568) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889361469) (lf 1004418178241675324) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1204363) (lf 3285391) (lf 91268592222216) (lf 1204363)) (node (lf 1466531) (lf 878301994438541356) (lf 134153975529546) (lf 1466531)) (node (lf 1663171) (lf 100063074762776) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1099000913752653832) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3408193) (lf 9002893890470824935436) (lf 1155085)) (node (lf 103365704237196) (lf 102265521045562) (lf 9003002015344788996178) (lf 103365704237196)) (node (lf 15906414733) (lf 9298023790048298139676) (lf 15906414733) (lf 15906414733)) (node (lf 13577380161132323242088) (lf 1564708) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771907383428) (lf 3342701) (lf 846767993437601828) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 1117012567442522202) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9150449847353957941294) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943320) (lf 13154115652) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121506572230805) (lf 13087014928) (lf 7231952430489609371686) (lf 121506572230805)) (node (lf 1548349) (lf 105558753935376) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 138546787385422) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 1062957271447494724) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 134149546344456) (lf 4630814725)) (node (lf 7046750245) (lf 1116999921515298860) (lf 8707691962986127622194) (lf 7046750245)) (node (lf 12027736550504384708614) (lf 5637783576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355080093924) (lf 909804096918732812) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11611119757) (lf 3162443) (lf 97866467393556) (lf 11611119757)) (node (lf 855780147877691534) (lf 105559559266368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020456222141603906) (lf 1134992876326617116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 115455096930340) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870385950048390) (lf 3449251) (lf 14764703780) (lf 963870385950048390)) (node (lf 4362543159) (lf 100059182202896) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882073) (lf 981884780768084022) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641238713) (lf 16375513183) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414155484147122316) (lf 105557411520536) (lf 111062083518506) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 1117010363385823248) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 981902372954128470) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 990902975072010314) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 8117450172732132589576) (lf 10134560903)) (node (lf 32438747488267) (lf 95668451147822) (lf 8117450201319434911804) (lf 32438747488267)) (node (lf 1908953) (lf 1117012562409111576) (lf 1908953) (lf 1908953)) (node (lf 16846250187) (lf 12819005460) (lf 16846250187) (lf 16846250187))) (node (node (lf 1224988445433233416) (lf 3424597) (lf 7969795161945964691476) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 13087014990) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610195) (lf 864785692092792876) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389566549) (lf 1004400584578973734) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378259) (lf 3539327) (lf 990895278289027108) (lf 1946378259)) (node (lf 8120705081) (lf 85767544340496) (lf 8120705081) (lf 8120705081)) (node (lf 51133398212635) (lf 105558754050112) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332411) (lf 1098983324385181746) (lf 8255332411) (lf 8255332411))) (node (node (lf 1564833) (lf 136350381572120) (lf 129754318340146) (lf 1564833)) (node (lf 1135012671898730668) (lf 981870486713761816) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1990891) (lf 122609103093823) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 1062968266563772504) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 155655) (lf 8657969217) (lf 8117233999950018412552) (lf 155655)) (node (lf 4362346513) (lf 981874339434151964) (lf 111063828348996) (lf 4362346513)) (node (lf 869299194305118368) (lf 95663149137944) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443613413) (lf 909801897895477256) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033271307) (lf 3408183) (lf 97865930522636) (lf 5033271307)) (node (lf 59926403964941) (lf 107214598438966) (lf 8707908145663846449220) (lf 59926403964941)) (node (lf 14832722117) (lf 837755298235498524) (lf 14832722117) (lf 14832722117)) (node (lf 7584211051) (lf 1004421474092253204) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 3514795) (lf 8560235087493820203028) (lf 1220629)) (node (lf 7852040213) (lf 981902379597906006) (lf 7852040213) (lf 7852040213)) (node (lf 102762974726248130400518164) (lf 981879284283686956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130775) (lf 1062942977796333610) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237069837) (lf 105557411520528) (lf 97867675353126) (lf 51129237069837)) (node (lf 138001394393267) (lf 95665028186128) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 1116998268758130752) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 1062972120223285308) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597587) (lf 3457287) (lf 8560036922513145774088) (lf 1597587)) (node (lf 1368103) (lf 107213927071788) (lf 120960775323736) (lf 1368103)) (node (lf 1459212463387459588) (lf 102260219002904) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577781927) (lf 122604942032908) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740152582149) (lf 3522881) (lf 9932406804) (lf 24740152582149)) (node (lf 1062952877763674252) (lf 1135014320964337722) (lf 9003056064037875679324) (lf 1062952877763674252)) (node (lf 12322920488879339946054) (lf 1116978477548552220) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200706664) (lf 122607894986788) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10470203524) (lf 3441009) (lf 1062940778772611108) (lf 10470203524)) (node (lf 135802102669491) (lf 13087146080) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 95665028448302) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445145505848) (lf 13557555274) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914654638229) (lf 138549404860432) (lf 8117414160427787976742) (lf 103914654638229)) (node (lf 68723839311931) (lf 105560632983568) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1117010363385823316) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 945864779774967878) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 6936804508817045258248) (lf 13221601413)) (node (lf 3825508361) (lf 878301994572759086) (lf 9002857882564526833714) (lf 3825508361)) (node (lf 1035945575395639430) (lf 117653516222488) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 972854491702034444) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973575) (lf 3293515) (lf 108861583835156) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 1116998268757737507) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 7084333445201925619756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 122610042732580) (lf 16846315699) (lf 16846315699))) (node (node (lf 48930482233365) (lf 3219847) (lf 828760191729549348) (lf 48930482233365)) (node (lf 4362543159) (lf 5637341200) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769369) (lf 8043645209526441345082) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956054201) (lf 1004406082942500914) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 270351) (lf 13086867480) (lf 129753781469226) (lf 270351)) (node (lf 68723570745373) (lf 136347495694352) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 1117010363385905238) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 1062972121162809418) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355835527) (lf 3522857) (lf 8117513223126915891208) (lf 13355835527)) (node (lf 96218878664843) (lf 1116988376039227438) (lf 8117540273311982485564) (lf 96218878664843)) (node (lf 1044953874094915720) (lf 138546787385368) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1941613) (lf 801722103908155412) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3178841) (lf 7748461254658811691028) (lf 1204243)) (node (lf 7852204083) (lf 136352529055822) (lf 7852204083) (lf 7852204083)) (node (lf 51132995624981) (lf 864785693971841068) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 1004410480183771174) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107127827) (lf 117660831105059) (lf 945863679390810148) (lf 6107127827)) (node (lf 12886417590) (lf 1116978477548142608) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825608357357895706) (lf 1116998268757852224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 1004410481391730744) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 774708756574732316) (lf 108863999754296) (lf 1564827)) (node (lf 532543) (lf 1134992876326060056) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 666607518017028104) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 1044956066809110620) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138821) (lf 17249018049) (lf 801715503818375176) (lf 1138821)) (node (lf 12886220956) (lf 107212853477404) (lf 127556503011396) (lf 12886220956)) (node (lf 1153027620231119008) (lf 1135002771930857496) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449944167) (lf 972852292678778888) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3359035) (lf 118756651761676) (lf 9597722763)) (node (lf 59927477723149) (lf 864793393975787578) (lf 8117513259410799607882) (lf 59927477723149)) (node (lf 1810629) (lf 9297996768450533867548) (lf 1810629) (lf 1810629)) (node (lf 7449960527) (lf 1062930883168428052) (lf 7449960527) (lf 7449960527))) (node (node (lf 46731190542357) (lf 3309923) (lf 8560262109091584475156) (lf 46731190542357)) (node (lf 11363716799950563344404) (lf 117660831318102) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 48934106587159) (lf 1135001672419639340) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 12348547128) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 10939383824) (lf 111061815083046) (lf 51131384569877)) (node (lf 102816351084699) (lf 864791188308672528) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 119852807913550) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 909834883244310596) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 97865662087176) (lf 1409359877)) (node (lf 127005875298439) (lf 963877534184423468) (lf 127558113624156) (lf 127005875298439)) (node (lf 1876165) (lf 105558351282200) (lf 1876165) (lf 1876165)) (node (lf 66528037642343) (lf 801717705861644300) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652997286160605194) (lf 3227973) (lf 882786895388770324) (lf 9887652997286160605194)) (node (lf 61026049810471) (lf 107215269249088) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 85769423847452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896979) (lf 107758515421220) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838659603) (lf 3539313) (lf 11945787428) (lf 5838659603)) (node (lf 135801968418983) (lf 138551552344160) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 95665028497454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554745) (lf 14496292952) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386137229) (lf 94568939094040) (lf 9002956955159259398182) (lf 103914386137229)) (node (lf 33539064438813) (lf 6443089936) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827035) (lf 1117012562409111636) (lf 1827035) (lf 1827035)) (node (lf 139104127525053) (lf 1044943972181205062) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 9002839845076273135624) (lf 2617319431)) (node (lf 1333096278577676296) (lf 107214061289518) (lf 9003056040948131495986) (lf 1333096278577676296)) (node (lf 1630345) (lf 136347495596056) (lf 1630345) (lf 1630345)) (node (lf 7181262891) (lf 1044912086343999500) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723147) (lf 3490127) (lf 120956211920916) (lf 5301723147)) (node (lf 102816619585683) (lf 1135014321366990912) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361344659) (lf 7084369473998944649260) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329415253) (lf 127550328922148) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48932092846089) (lf 3441021) (lf 1062947375842476068) (lf 48932092846089)) (node (lf 66524279136281) (lf 7516389392) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900407449987481624) (lf 9298023806540972556346) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 9445854497302812229816) (lf 1004411580500721714) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 778267) (lf 117658683621400) (lf 101167015591986) (lf 778267)) (node (lf 103916399599773) (lf 774704900767711256) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925349) (lf 136347495825504) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 1004423677276291154) (lf 909407) (lf 909407)))) (node (node (node (lf 7305658333200028598407) (lf 3391789) (lf 9003001974662858768392) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 864791194952532022) (lf 7748524331441874059332) (lf 129205167055019)) (node (lf 12175328519692063694914) (lf 6862963500321660567580) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 1004403881905946644) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5570224147) (lf 3391835) (lf 7748479269057321205780) (lf 5570224147)) (node (lf 3422855189) (lf 119852807913507) (lf 3422855189) (lf 3422855189)) (node (lf 51133264076869) (lf 94564443078700) (lf 51133264076869) (lf 51133264076869)) (node (lf 138554908754148) (lf 1062972118746890278) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537361555) (lf 136352529055779) (lf 1062957271447273508) (lf 10537361555)) (node (lf 136352328261814) (lf 94563234840592) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003407855819) (lf 105559559405632) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 972882535221231672) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826967) (lf 878301993364799516) (lf 127555697705016) (lf 1826967)) (node (lf 1581247) (lf 94563234840600) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 122604673597448) (lf 7315726437) (lf 7315726437)) (node (lf 1958079) (lf 5460866824533992112136) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 990866690986508296) (lf 1138823)) (node (lf 352291) (lf 1134996726765027356) (lf 115462009143366) (lf 352291)) (node (lf 614467) (lf 100061195714584) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1044909887320743944) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3506491) (lf 134149814779916) (lf 11476787339)) (node (lf 103915460059277) (lf 963877535123947578) (lf 8117540285406610391122) (lf 103915460059277)) (node (lf 1810573) (lf 8043645193033766928412) (lf 1810573) (lf 1810573)) (node (lf 131407344877742) (lf 105014500835364) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1946329093) (lf 3178861) (lf 8707908119275567382548) (lf 1946329093)) (node (lf 65424633258023) (lf 119857706958938) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 837765193840148526) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 12819333180) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663781805736280084) (lf 117660831105040) (lf 127554489745446) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 102260219002896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492372788973043740) (lf 117654187327566) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245757) (lf 972885278027612228) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 118756383326216) (lf 2483134469)) (node (lf 1035927981061849222) (lf 94564442988588) (lf 134155988795496) (lf 1035927981061849222)) (node (lf 47834057990151) (lf 105559559241752) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121098345) (lf 1004406080392364044) (lf 8121098345) (lf 8121098345))) (node (node (lf 10537246859) (lf 3162439) (lf 1098959680723779604) (lf 10537246859)) (node (lf 96218744414351) (lf 963875884313002048) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033483997203) (lf 981870487116922908) (lf 50033483997203) (lf 50033483997203)) (node (lf 111830139851395719213236274) (lf 111063492804644) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429642899) (lf 3252619) (lf 13288128548) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 1135043458626453624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 864791189650931766) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283625) (lf 15570821224) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6936696433977169445004) (lf 100066497314840) (lf 9003056034351061729318) (lf 6936696433977169445004)) (node (lf 4362575901) (lf 7516880912) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517664) (lf 138546787385428) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445872513899808129212) (lf 945866978798223434) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 8560136001704948105224) (lf 4764917767)) (node (lf 25841543503883) (lf 107214061338670) (lf 7969876246530466807864) (lf 25841543503883)) (node (lf 1777861) (lf 1117010363385823256) (lf 1777861) (lf 1777861)) (node (lf 15906726091) (lf 122605478903828) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 3227987) (lf 6789203541226405904404) (lf 11745222791)) (node (lf 837769598262853778) (lf 117660831105102) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1089990970752647314) (lf 837764094328520748) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306045013) (lf 134153237332004) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 1044936275599491108) (lf 84628054252196339615170568)) (node (lf 466969) (lf 783712100156669968) (lf 466969) (lf 466969)) (node (lf 51133398278219) (lf 102261024522298) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1004421476105519154) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614215221262) (lf 10939531288) (lf 115460666966066) (lf 86441664369572614215221262)) (node (lf 139101174472877) (lf 864776894657298456) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925351) (lf 14965792804) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 1099000918718709842) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1140924421) (lf 3457327) (lf 81373255860236) (lf 1140924421)) (node (lf 8633913990596238000266) (lf 107214598209590) (lf 8117513256112264724548) (lf 8633913990596238000266)) (node (lf 99740291233317385788735498) (lf 774704904257503260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314358828) (lf 891794096455729172) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10403094675) (lf 3277149) (lf 9002857866071852417044) (lf 10403094675)) (node (lf 4094107669) (lf 10939531348) (lf 4094107669) (lf 4094107669)) (node (lf 48933972254741) (lf 94565516869676) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 11409285162) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 107212852920336) (lf 1098993765584617508) (lf 12550627475)) (node (lf 32439015923739) (lf 1116987273641295888) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 963875879816708160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 1004410481660166204) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 864780749122306076) (lf 111063291478076) (lf 1318945)) (node (lf 1581121) (lf 94564442800152) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 9127583752) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 7231754255613330292744) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 90117) (lf 8658034785) (lf 6936642379230459625480) (lf 90117)) (node (lf 2214797329) (lf 89620667334684) (lf 129754989428796) (lf 2214797329)) (node (lf 11806492703664705568800) (lf 837765192095219736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 882780300131205128) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3424565) (lf 7969741114352389636108) (lf 1006739467)) (node (lf 59926403964965) (lf 100066497658934) (lf 9002983993249698086980) (lf 59926403964965)) (node (lf 1810635) (lf 7084369465202851627036) (lf 1810635) (lf 1810635)) (node (lf 16980484269) (lf 1004418175557320724) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013756563) (lf 3440993) (lf 9002893894868871446548) (lf 12013756563)) (node (lf 4093943829) (lf 138546787287075) (lf 4093943829) (lf 4093943829)) (node (lf 64327135043605) (lf 963864885774172204) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1004411579963850794) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 107214597963792) (lf 1062977062656868388) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 95663149137936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 105560633245760) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 1004421476776607804) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335435) (lf 3293443) (lf 6789149491433807593480) (lf 1335435)) (node (lf 368677) (lf 837764099630121004) (lf 118761349382226) (lf 368677)) (node (lf 1728707) (lf 1135007169977434136) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 666609717040283660) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559947) (lf 3440961) (lf 7969939272735994298380) (lf 15944059559947)) (node (lf 129754989961386) (lf 107214866874426) (lf 9003056058540317540434) (lf 129754989961386)) (node (lf 1062970471896088716) (lf 85767544750108) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657386792662171752) (lf 1826852) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10470203538) (lf 3285391) (lf 882796790993436708) (lf 10470203538)) (node (lf 93696104730989123407757334) (lf 1135026963804553306) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 9298023799943902789678) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943288) (lf 14966882372) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186381) (lf 10939662352) (lf 8560118003799113007142) (lf 103914386186381)) (node (lf 4362575931) (lf 963875879145439248) (lf 4362575931) (lf 4362575931)) (node (lf 16980353181) (lf 981902372551442516) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719069) (lf 1099000917779185732) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 6789203534629336137736) (lf 9463472261)) (node (lf 3825524745) (lf 1135001675037114412) (lf 9002839868166017318962) (lf 3825524745)) (node (lf 98531217821735768159698950) (lf 6443089944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1004413776973873164) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 3195211) (lf 101165002326036) (lf 774704907278172292)) (node (lf 1071961176664260774) (lf 107215269396544) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102157552558725185994768402) (lf 1116978477548830748) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 122609640030244) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346069) (lf 3506553) (lf 15570108452) (lf 48929945346069)) (node (lf 466999) (lf 102258473893904) (lf 466999) (lf 466999)) (node (lf 66526963769429) (lf 864793388271534138) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641107641) (lf 16376389748) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8117414157133615890572) (lf 105564055535640) (lf 115460130095146) (lf 8117414157133615890572)) (node (lf 4094009373) (lf 119853210615824) (lf 4094009373) (lf 4094009373)) (node (lf 876645) (lf 9150566962934502342742) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 1004423676739420234) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 9002893888271801679880) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 107214061436974) (lf 8560172059089269456956) (lf 90068884478223274941366282)) (node (lf 1777801) (lf 1135026961187029016) (lf 1777801) (lf 1777801)) (node (lf 16846250155) (lf 9932890132) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224996691971784716) (lf 3408215) (lf 9002812830075578630164) (lf 1224996691971784716)) (node (lf 4094107699) (lf 10939662414) (lf 4094107699) (lf 4094107699)) (node (lf 48933972369429) (lf 7896071249239915102252) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582389332) (lf 860288695038050342) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3959660571) (lf 107212852977692) (lf 1044938474622779428) (lf 3959660571)) (node (lf 66524816023577) (lf 981870486713761808) (lf 66524816023577) (lf 66524816023577)) (node (lf 50033349713947) (lf 981890277923471424) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255266875) (lf 1099000916571226162) (lf 8255266875) (lf 8255266875))) (node (node (lf 1826977) (lf 136352529055768) (lf 134152364916786) (lf 1826977)) (node (lf 1135012671898730652) (lf 85768349646872) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 122610042732607) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 1062972122102333528) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 155659) (lf 8657838145) (lf 9002677715489687502856) (lf 155659)) (node (lf 6509830161) (lf 981891931620196380) (lf 115461874925636) (lf 6509830161)) (node (lf 1153027620231151800) (lf 95663954444312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 1004413776705437704) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885902347) (lf 3424567) (lf 101164465455116) (lf 2885902347)) (node (lf 33538124849165) (lf 1116999922186387510) (lf 9003056050843736145988) (lf 33538124849165)) (node (lf 15906463941) (lf 7896044218846057807900) (lf 15906463941) (lf 15906463941)) (node (lf 7584211047) (lf 990873288258060308) (lf 7584211047) (lf 7584211047))) (node (node (lf 46730922074131) (lf 3539297) (lf 8707809040083765051412) (lf 46730922074131)) (node (lf 11363464596172407341076) (lf 117658683703382) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1761367) (lf 9298140892434703007788) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 1062972119015325738) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129505521677) (lf 105564055535632) (lf 101166210285606) (lf 51129505521677)) (node (lf 103916399583387) (lf 1116988373152940048) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 1135012667536048192) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 1099000917242314812) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 8707610875103090622472) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 94568939421740) (lf 127557845188696) (lf 3691372583)) (node (lf 1459221259480481796) (lf 102261024309272) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 747674510333100044) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 3547567) (lf 801722100888141844) (lf 24740957921293)) (node (lf 129754989961356) (lf 105558351282211) (lf 129754989961356) (lf 129754989961356)) (node (lf 12322848423038629232654) (lf 963856087936303132) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1990771) (lf 105015977410596) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 3457393) (lf 11408850980) (lf 1237015)) (node (lf 101717107859607) (lf 136350381572192) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 963865983540953134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 13556768842) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506840682645) (lf 138551552344080) (lf 8560136018197622521894) (lf 121506840682645)) (node (lf 4094124077) (lf 1116998268757737488) (lf 4094124077) (lf 4094124077)) (node (lf 778331) (lf 1135024762163740756) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 1004418178912763974) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3473689) (lf 7231952413996934955016) (lf 13221666949)) (node (lf 7046897701) (lf 837765199141748782) (lf 9002893911361545863218) (lf 7046897701)) (node (lf 1630405) (lf 119852807913496) (lf 1630405) (lf 1630405)) (node (lf 7449960523) (lf 1004421473555382284) (lf 7449960523) (lf 7449960523))) (node (node (lf 3154255887) (lf 3359055) (lf 111060607123476) (lf 3154255887)) (node (lf 1466419) (lf 1116998268757762112) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 783720898397323308) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 120959097602084) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 3375485) (lf 846774590507466788) (lf 31337759285257)) (node (lf 35737953558553) (lf 117653515730960) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691900407449987498068) (lf 864793389479493690) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136904835801273) (lf 882803389875388466) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 778273) (lf 10939432984) (lf 134151828045866) (lf 778273)) (node (lf 106115557187757) (lf 138546787385360) (lf 106115557187757) (lf 106115557187757)) (node (lf 942115) (lf 1135024762163822678) (lf 942115) (lf 942115)) (node (lf 1007711) (lf 1099000918181838922) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 9002956938666584981512) (lf 11208417415)) (node (lf 129204361732267) (lf 1116999921649516590) (lf 8560262131081817030716) (lf 129204361732267)) (node (lf 1663051) (lf 136347495825432) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 1004400583371014164) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1812111379) (lf 3211609) (lf 7969822183543728963604) (lf 1812111379)) (node (lf 4094058533) (lf 138549404860494) (lf 4094058533) (lf 4094058533)) (node (lf 64327135158341) (lf 9150449846254446313516) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 1004411579695415334) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959644171) (lf 119859854393379) (lf 972885277557686308) (lf 3959644171)) (node (lf 136352328261814) (lf 1134992876326060048) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733439179) (lf 1135012667535769664) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 1004411580903374904) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 878296495806578716) (lf 111063023042616) (lf 1826971)) (node (lf 516155) (lf 783720896249823256) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 1004384089891045384) (lf 1597603) (lf 1597603)) (node (lf 2023647) (lf 1062970465587028060) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204357) (lf 141304157634752) (lf 828737101985251336) (lf 1204357)) (node (lf 1335331) (lf 89620667564060) (lf 129755526299716) (lf 1335331)) (node (lf 1597507) (lf 837769590141796376) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 1004421473286946824) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3391803) (lf 120955675049996) (lf 10403029131)) (node (lf 11068316684945203691532) (lf 102265520767034) (lf 9002983996548232970314) (lf 11068316684945203691532)) (node (lf 1941701) (lf 864776895597117468) (lf 1941701) (lf 1941701)) (node (lf 7449731119) (lf 1062972117538930708) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677893637) (lf 3342691) (lf 9002983966861419020308) (lf 1677893637)) (node (lf 1499191) (lf 1117010366271782998) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 1116987273641852972) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 12819300408) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 13086867472) (lf 115459861659686) (lf 51131384569869)) (node (lf 138001260109995) (lf 100061195714576) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441861204) (lf 6443139150) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792886373586534460) (lf 1004413780731969604) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 101164197019656) (lf 2483101701)) (node (lf 819750800901554310) (lf 981879287706239020) (lf 129757136912476) (lf 819750800901554310)) (node (lf 1613957) (lf 105558753935384) (lf 1613957) (lf 1613957)) (node (lf 7584161895) (lf 1004400582834143244) (lf 7584161895) (lf 7584161895))) (node (node (lf 9887652997285959254020) (lf 3260741) (lf 945837291111481364) (lf 9887652997285959254020)) (node (lf 11142112669538808283150) (lf 105558753935395) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 1116978477548601372) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 122608700391460) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838659591) (lf 3539315) (lf 12348489764) (lf 5838659591)) (node (lf 135801968320663) (lf 136352529055856) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1116988373153251374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 14967046232) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506572181645) (lf 107213926793240) (lf 9002983976757023670310) (lf 121506572181645)) (node (lf 68723570860077) (lf 117653516222480) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827031) (lf 1135026961187029076) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 1062958370959122502) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 7231970428395444469768) (lf 4764803079)) (node (lf 1333122668064702472) (lf 95663149137955) (lf 8707709980683172020280) (lf 1333122668064702472)) (node (lf 15638143175) (lf 138546787287064) (lf 15638143175) (lf 15638143175)) (node (lf 109412288176133265261412394) (lf 1062926485121916940) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5301723143) (lf 3539279) (lf 127553281785876) (lf 5301723143)) (node (lf 133603213631667) (lf 5637783587) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 819749695819005996) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389566579) (lf 129755190755364) (lf 8389566579) (lf 8389566579))) (node (node (lf 84626873552489231146975240) (lf 3506557) (lf 1098976173398310948) (lf 84626873552489231146975240)) (node (lf 532537) (lf 136347495104528) (lf 532537) (lf 532537)) (node (lf 16711885015) (lf 102260219166778) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 1004413779524010034) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 188431) (lf 117660831105048) (lf 103366038880306) (lf 188431)) (node (lf 139100906021037) (lf 783712100156669976) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990885) (lf 138546787516512) (lf 1990885) (lf 1990885)) (node (lf 909375) (lf 1044950569250971730) (lf 909375) (lf 909375)))) (node (node (node (lf 1122313) (lf 3457325) (lf 8707908112678497615880) (lf 1122313)) (node (lf 6862972516324592599178) (lf 878307492667850806) (lf 7748542345840383574084) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 7084324429206577840156) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429734148749317144620) (lf 1004406080929234964) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5570256915) (lf 3490139) (lf 7969840197942238478356) (lf 5570256915)) (node (lf 7852154917) (lf 119857706909780) (lf 7852154917) (lf 7852154917)) (node (lf 64327672078421) (lf 963864884029325356) (lf 64327672078421) (lf 64327672078421)) (node (lf 138555110105316) (lf 1098983323579875366) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10537361547) (lf 10938941456) (lf 1098986069003108388) (lf 10537361547)) (node (lf 16644571321) (lf 94563637493776) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029675210) (lf 105560633147456) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 1004421476508172344) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 837759151358033948) (lf 129754720993336) (lf 1564815)) (node (lf 1564859) (lf 94563637493784) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1004393985495842824) (lf 7852597349) (lf 7852597349)) (node (lf 1827007) (lf 630578717038575624) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1044909887320260616) (lf 1204359)) (node (lf 417827) (lf 1135014318951071772) (lf 134153707094086) (lf 417827)) (node (lf 680003) (lf 963870381587218456) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1062924286098661384) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3522875) (lf 7748515293456293724172) (lf 11476885643)) (node (lf 130304812884139) (lf 981891933633462330) (lf 8560262143176444936274) (lf 130304812884139)) (node (lf 1941645) (lf 864776896805077020) (lf 1941645) (lf 1941645)) (node (lf 62129856946281) (lf 122606686879780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704491029) (lf 3244397) (lf 9003056024455457079316) (lf 5704491029)) (node (lf 65424633159703) (lf 119859854442586) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 9150422825756193669166) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077785) (lf 12617244732) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280076) (lf 119857706909712) (lf 129753513033766) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 102261024309264) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441811996) (lf 119853210615886) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 1004421477313478724) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630618117) (lf 3490065) (lf 120955406614536) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 107213927219244) (lf 134156257230956) (lf 8486322024707295297670)) (node (lf 12027736550504854511682) (lf 105560632983576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 882782499154460684) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11610988683) (lf 3211591) (lf 91269397528596) (lf 11610988683)) (node (lf 131403384971431) (lf 981890282822516800) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026216531) (lf 9298140883638609985564) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 111057050353700) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3375481) (lf 13556596772) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 85763786211344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 100062001217590) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956283609) (lf 15571083368) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8117288054694580748428) (lf 107214597963800) (lf 101166478721066) (lf 8117288054694580748428)) (node (lf 8389140541) (lf 136347495596048) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095537184) (lf 136347495825492) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9335178535360133824700) (lf 1004418179181199434) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 9002857859474782650376) (lf 4765048839)) (node (lf 58827026571307) (lf 963865988708352046) (lf 7969939296925250109496) (lf 58827026571307)) (node (lf 1908933) (lf 1135024762163740696) (lf 1908933) (lf 1908933)) (node (lf 15906726059) (lf 860278798225293332) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3277139) (lf 6936777493816350752788) (lf 95667109314694)) (node (lf 1089973376620322978) (lf 119857706909774) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 837764096207568940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131093) (lf 134155384815652) (lf 8121131093) (lf 8121131093))) (node (node (lf 84628054252200188107210760) (lf 3441023) (lf 1098979471933243428) (lf 84628054252200188107210760)) (node (lf 991289) (lf 819740897712504848) (lf 991289) (lf 991289)) (node (lf 67626206978131) (lf 1135009369000935482) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615707) (lf 990889780932476978) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319067) (lf 13087014936) (lf 118759201898546) (lf 1319067)) (node (lf 139101174472861) (lf 85767141687320) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 1826879) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 990910671653404760) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1677860873) (lf 3506479) (lf 7748299120674179547148) (lf 1677860873)) (node (lf 8633913991695749628042) (lf 963870386754863158) (lf 8560235113882099269700) (lf 8633913991695749628042)) (node (lf 15772377291) (lf 774704905331245084) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 1004411578487455764) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013707411) (lf 3342685) (lf 7748515297854340235284) (lf 12013707411)) (node (lf 7852236857) (lf 13087014996) (lf 7852236857) (lf 7852236857)) (node (lf 64327403610133) (lf 1116987273641623596) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 14966669354) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 94568939094032) (lf 990910671452045348) (lf 14698111123)) (node (lf 67623924949035) (lf 1135001672419213328) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 981890278326222912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 891816086688284732) (lf 2072701) (lf 2072701))) (node (node (lf 2214830105) (lf 864776894858919964) (lf 115461338054716) (lf 2214830105)) (node (lf 11806208975238779568160) (lf 94565516541976) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1004400582565707784) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 666607514057605128) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 155653) (lf 8658034753) (lf 7231790284410349322248) (lf 155653)) (node (lf 4362346521) (lf 107212853379100) (lf 134153036005436) (lf 4362346521)) (node (lf 106115557171361) (lf 864786790262095896) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906709733) (lf 891787499385962504) (lf 15906709733) (lf 15906709733))) (node (node (lf 1812045835) (lf 3506485) (lf 93467883945996) (lf 1812045835)) (node (lf 33538124898317) (lf 107214598307894) (lf 8560280149878373056580) (lf 33538124898317)) (node (lf 1941707) (lf 819740899725983772) (lf 1941707) (lf 1941707)) (node (lf 1135037413930598572) (lf 972882532805312532) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161240211) (lf 3473761) (lf 7969939277134040809492) (lf 14161240211)) (node (lf 7852236837) (lf 138549404860500) (lf 7852236837) (lf 7852236837)) (node (lf 102762974726248130400632900) (lf 9150548925446248644652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 1004413778987139114) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286173) (lf 102265520603152) (lf 1099005860212703268) (lf 1286173)) (node (lf 103916399648939) (lf 963865983540641808) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605909) (lf 1116998268757999680) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 1004423675799896124) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597579) (lf 3318163) (lf 6936723444023752441864) (lf 1597579)) (node (lf 303109) (lf 864785697394393132) (lf 120960372670546) (lf 303109)) (node (lf 1613893) (lf 864793387331960856) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 105012755988492) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740152582155) (lf 3473729) (lf 9002956940865608237068) (lf 24740152582155)) (node (lf 129753983303820) (lf 1116999922454822970) (lf 9003002018643323879512) (lf 129753983303820)) (node (lf 61028197556295) (lf 85768350056476) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 122607492284452) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10000416900) (lf 3375473) (lf 990883183660941348) (lf 10000416900)) (node (lf 101717107957927) (lf 1135026965952036954) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 95663149400110) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950812216) (lf 13288333382) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121508719730843) (lf 13087146000) (lf 7231970444888118886438) (lf 121508719730843)) (node (lf 35738222026797) (lf 981890277923356688) (lf 35738222026797) (lf 35738222026797)) (node (lf 138553297944732) (lf 117654187327572) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719037) (lf 909835982755938374) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 6936777487219280986120) (lf 10000343173)) (node (lf 7046897703) (lf 1135014320024813612) (lf 7969840214434912895026) (lf 7046897703)) (node (lf 15503909063) (lf 7516831768) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 945832893937762316) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3244363) (lf 103364025614356) (lf 1171471)) (node (lf 1071961176664260750) (lf 105564055928896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 1134992876326748188) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 118760074313764) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346057) (lf 3539321) (lf 15838576676) (lf 48929945346057)) (node (lf 3825655833) (lf 105557411430416) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 864793388674187322) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185305) (lf 860288695843356722) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 270363) (lf 105557613084696) (lf 118758665027626) (lf 270363)) (node (lf 8389107757) (lf 1135026961187029008) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 9298140915524447191126) (lf 942181) (lf 942181)) (node (lf 1056863) (lf 1044946171204460618) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 9002902895471056437256) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 95668451278894) (lf 9002893916859104002108) (lf 90068884532266470469812234)) (node (lf 1908873) (lf 7516979224) (lf 1908873) (lf 1908873)) (node (lf 15772246187) (lf 14966489108) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224996691971784712) (lf 3424599) (lf 6936804515414115024916) (lf 1224996691971784712)) (node (lf 3825623077) (lf 13087146062) (lf 3825623077) (lf 3825623077)) (node (lf 51132995625029) (lf 8043645201829859950636) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 1004403883113906214) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107144219) (lf 10939383875) (lf 1062952873400696868) (lf 6107144219)) (node (lf 8120639513) (lf 85768349646864) (lf 8120639513) (lf 8120639513)) (node (lf 104575551798932480008470554) (lf 105559559356480) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 1004406083345154104) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 138549404860440) (lf 103366441533496) (lf 1269911)) (node (lf 1135011022429847708) (lf 85769423388696) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925283) (lf 630578720997998600) (lf 1925283) (lf 1925283)) (node (lf 2056415) (lf 1098997069152944216) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050873) (lf 747672307484622856) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 89620667432988) (lf 118760409858116) (lf 6510092321)) (node (lf 9445602264933595545760) (lf 95665028186136) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008067021611204) (lf 945830694914506760) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 5033385995) (lf 3473719) (lf 103363488743436) (lf 5033385995)) (node (lf 59927477723173) (lf 1135007172595253302) (lf 9003002008747719229510) (lf 59927477723173)) (node (lf 13624713357) (lf 837755299040804892) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 1044940126843371540) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946329107) (lf 3162467) (lf 9002956945263654748180) (lf 1946329107)) (node (lf 11363716799950966112292) (lf 117660831187030) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 48934106587207) (lf 94565516967980) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 12819251250) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 105557613084688) (lf 103365233573926) (lf 33537050976269)) (node (lf 138001394393259) (lf 1135002771930857488) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767837) (lf 9298276011418640646208) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 891820484734795844) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1089541) (lf 3178765) (lf 9002758780282980319240) (lf 1089541)) (node (lf 100617059360903) (lf 107213927120940) (lf 129756868477016) (lf 100617059360903)) (node (lf 11953940565910645915652) (lf 102262098051096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 1004393985764278284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887580933094851559428) (lf 3178821) (lf 828743699055018004) (lf 9887580933094851559428)) (node (lf 1433647) (lf 105564055650368) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339945998) (lf 981870486714220572) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 122608163455012) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691192343) (lf 3482023) (lf 882798990016725028) (lf 3691192343)) (node (lf 135802102669479) (lf 136352529055840) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 981880382318870574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554793) (lf 14966931530) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914654638221) (lf 89620666875928) (lf 7969876236634862157862) (lf 103914654638221)) (node (lf 4094124061) (lf 1135012667535654928) (lf 4094124061) (lf 4094124061)) (node (lf 778327) (lf 119853210615892) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 1004421477447696454) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 882786900221427845) (lf 3490073) (lf 7748461248061741924360) (lf 882786900221427845)) (node (lf 7046733833) (lf 864786796906020910) (lf 9002983983354093436978) (lf 7046733833)) (node (lf 1777863) (lf 6443139096) (lf 1777863) (lf 1777863)) (node (lf 8255266891) (lf 990868890211549196) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301739535) (lf 3408207) (lf 115458653700116) (lf 5301739535)) (node (lf 3959873587) (lf 1116999922857476160) (lf 3959873587) (lf 3959873587)) (node (lf 120410953375891) (lf 783720898799976492) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 120952655151140) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 3391869) (lf 972875381952888868) (lf 48929945329673)) (node (lf 66524816023607) (lf 119852807421968) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691792317210438565912) (lf 864793390553235514) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445854497302812360920) (lf 1004410480989077554) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 221207) (lf 5637693464) (lf 8707746001783609655338) (lf 221207)) (node (lf 106115557187741) (lf 138546787516432) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 1117012562409160794) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974959) (lf 1004421478253002834) (lf 974959) (lf 974959)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 9002983960264349253640) (lf 13355901063)) (node (lf 129205167038635) (lf 1135002774548742190) (lf 9002983988851651575868) (lf 129205167038635)) (node (lf 58829979639883) (lf 138546787516440) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 860288693830090772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3422724115) (lf 3277145) (lf 9002839851673342902292) (lf 3422724115)) (node (lf 4094058517) (lf 138551552344142) (lf 4094058517) (lf 4094058517)) (node (lf 46734814781461) (lf 9298023798844391161900) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105330) (lf 1004413778718703654) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 6107389979) (lf 13087014947) (lf 990899676335603748) (lf 6107389979)) (node (lf 136352328261814) (lf 783720896249823248) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003542139091) (lf 963875879145603136) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 1004413779926663224) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 783715955829489692) (lf 118759604551736) (lf 1237135)) (node (lf 516151) (lf 819749693805658136) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 105012487553032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023615) (lf 1099000919389798492) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 846751500763168776) (lf 1335429)) (node (lf 303139) (lf 107212853608476) (lf 134153572876356) (lf 303139)) (node (lf 565315) (lf 864791188308672536) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 990866691188293640) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3440955) (lf 127552744914956) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 107214866595898) (lf 9003002010946742485066) (lf 11068532865973856059428)) (node (lf 1613965) (lf 864776895999770652) (lf 1613965) (lf 1613965)) (node (lf 16040943791) (lf 1098983322371915796) (lf 16040943791) (lf 16040943791))) (node (node (lf 46730922074117) (lf 3211625) (lf 8560280123490093989908) (lf 46730922074117)) (node (lf 31339772796951) (lf 1135024764781297750) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 1135001672419770412) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 12348809272) (lf 16577650871) (lf 16577650871))) (node (node (lf 85835946946058649289785356) (lf 10939432976) (lf 118758396592166) (lf 85835946946058649289785356)) (node (lf 138001260109979) (lf 1116992771199516688) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839366271999406669852) (lf 7516880974) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245805) (lf 945863680263340100) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3408145) (lf 103363220307976) (lf 4630585349)) (node (lf 1035927981531652258) (lf 981891932693938220) (lf 134155183489116) (lf 1035927981531652258)) (node (lf 1630279) (lf 963875879145439256) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1004403881369075724) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887652997286160605188) (lf 3293509) (lf 972858889278357524) (lf 9887652997286160605188)) (node (lf 11142328850567594852366) (lf 105564055699520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 1134992876326518812) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332435) (lf 108858027065380) (lf 8255332435) (lf 8255332435))) (node (node (lf 5838921751) (lf 3277173) (lf 12616957988) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 138549404860528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1135002771931168814) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 14764728412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719730837) (lf 95668450738200) (lf 8560280133385698639910) (lf 121508719730837)) (node (lf 68723570860061) (lf 119852807913488) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800609) (lf 7516979284) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513900345131196) (lf 1062972120894373958) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 7969840191345168711688) (lf 4764852231)) (node (lf 1400875) (lf 95668451049518) (lf 9002857885863061717048) (lf 1400875)) (node (lf 14564253833) (lf 117654187327512) (lf 14564253833) (lf 14564253833)) (node (lf 16040960235) (lf 1099000914021089292) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 3162451) (lf 129752305074196) (lf 5301985295)) (node (lf 133602945163411) (lf 10939433038) (lf 133602945163411) (lf 133602945163411)) (node (lf 981902380672499858) (lf 819749697698054188) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867093) (lf 129749620613156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054144109948558278664) (lf 3539325) (lf 846777889042399268) (lf 84628054144109948558278664)) (node (lf 4362543129) (lf 138546786795536) (lf 4362543129) (lf 4362543129)) (node (lf 16644776150) (lf 102261024473146) (lf 16644776150) (lf 16644776150)) (node (lf 9445854497302006923448) (lf 1004418177570586674) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 778263) (lf 119857706909720) (lf 107764085456946) (lf 778263)) (node (lf 139100906021021) (lf 819740897712504856) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 1135043453861691488) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 1062964968028889170) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13745036271623) (lf 3359023) (lf 9003056017858387312648) (lf 13745036271623)) (node (lf 8633913991695816810658) (lf 100066497511478) (lf 8117477227315245695044) (lf 8633913991695816810658)) (node (lf 12175328513094792527882) (lf 774704903452196892) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314407980) (lf 882786897200971796) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5570453523) (lf 3178845) (lf 8117414150532183326740) (lf 5570453523)) (node (lf 7852154901) (lf 119859854393428) (lf 7852154901) (lf 7852154901)) (node (lf 51133264076821) (lf 981879282807242796) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 1099000915765919782) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 13086425104) (lf 972892974139195428) (lf 12550643867)) (node (lf 1531963) (lf 94564442800144) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 1116998268757901376) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 1099000916973879352) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826959) (lf 878304192388087836) (lf 134152767569976) (lf 1826959)) (node (lf 1564855) (lf 963864884028997656) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1004396184519131144) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 76974940848136) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1062924286098178056) (lf 1335431)) (node (lf 1368227) (lf 783720904101576748) (lf 115462277578826) (lf 1368227)) (node (lf 1614019) (lf 981884780365135896) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1062972116733624328) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3350935) (lf 7969876222341210996748) (lf 13624500363)) (node (lf 130303739125901) (lf 102265520914490) (lf 9002984000946279481426) (lf 130303739125901)) (node (lf 15906611397) (lf 864776897878818844) (lf 15906611397) (lf 15906611397)) (node (lf 70926084186217) (lf 105014769303588) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83418980732527781374738436) (lf 3260781) (lf 11140382756) (lf 83418980732527781374738436)) (node (lf 93694038668630720082395158) (lf 119857707090010) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 864786791201767470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306077753) (lf 14966816828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 119859854393360) (lf 134151559610406) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 102262098051088) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 7516979278) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180221) (lf 990899676537126980) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 127552476479496) (lf 2483200005)) (node (lf 3825524773) (lf 94568939651116) (lf 6936804531906789441586) (lf 3825524773)) (node (lf 12027664488512300269574) (lf 1116998268757737496) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 891789698409218060) (lf 16712016103) (lf 16712016103))) (node (node (lf 10537246853) (lf 3227975) (lf 7969741118750436147220) (lf 10537246853)) (node (lf 131403384971407) (lf 981891934036115520) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618214931) (lf 85769423945756) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 122609103093796) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3408249) (lf 14093533220) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 94560952975376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 100062001266742) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283577) (lf 15838576735) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117414157133615939732) (lf 102265520603160) (lf 103365502009386) (lf 8117414157133615939732)) (node (lf 35738221912093) (lf 138546787287056) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450695200) (lf 138546787516500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872510601273245884) (lf 972888576562495562) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 79187223900077411688054791) (lf 3408159) (lf 7748515291257270468616) (lf 79187223900077411688054791)) (node (lf 32438613270539) (lf 963877534318641198) (lf 7748515319844572790844) (lf 32438613270539)) (node (lf 1613961) (lf 119853210615832) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 747678908379611156) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3342675) (lf 7231925398996240449556) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 119859854393422) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133264076883) (lf 9297996777246626889772) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329300565) (lf 14966636582) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 84628054252200188107194376) (lf 3473791) (lf 882808885621522468) (lf 84628054252200188107194376)) (node (lf 8120639513) (lf 837755296490422288) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278171) (lf 981886979791339578) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615675) (lf 1044940128856637490) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319063) (lf 10939662360) (lf 120958225186866) (lf 1319063)) (node (lf 139100905906333) (lf 85767544340504) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 122607492390962) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 1004423677678944344) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9739988966106397196292) (lf 3522863) (lf 9395535884) (lf 9739988966106397196292)) (node (lf 1417261) (lf 963877534855512118) (lf 8707809066472044118084) (lf 1417261)) (node (lf 14698504331) (lf 9297933718055750565916) (lf 14698504331) (lf 14698504331)) (node (lf 15906726061) (lf 909808494965243924) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 3318163) (lf 7969876226739257507860) (lf 14161191059)) (node (lf 3825508373) (lf 10939662420) (lf 3825508373) (lf 3825508373)) (node (lf 64327672045637) (lf 1135001672419541036) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896983) (lf 1004400584847409194) (lf 7986896983) (lf 7986896983))) (node (node (lf 12550627467) (lf 107213926793232) (lf 1098997064119549988) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 819750793317302288) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810525) (lf 981890279399964736) (lf 1810525) (lf 1810525)) (node (lf 68727732019261) (lf 1004411581171810364) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2214830097) (lf 878307490923020316) (lf 118759872987196) (lf 2214830097)) (node (lf 11806492703664705601592) (lf 1116987273641295896) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 860288693024784392) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 81372987424776) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 90119) (lf 8657969249) (lf 7748299118475156291592) (lf 90119)) (node (lf 6509830169) (lf 963877533110681628) (lf 108864805060676) (lf 6509830169)) (node (lf 141300197728441) (lf 95662746484760) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 1004411577682149384) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3359031) (lf 7231889365801174908940) (lf 2885787659)) (node (lf 59927477723179) (lf 100066497790006) (lf 9003002007648207601732) (lf 59927477723179)) (node (lf 1663117) (lf 7084387479601361141788) (lf 1663117) (lf 1663117)) (node (lf 1957999) (lf 972858889748545556) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 3490145) (lf 8117513229723985657876) (lf 14161436819)) (node (lf 7852236821) (lf 138551552344148) (lf 7852236821) (lf 7852236821)) (node (lf 102762974726248130400632852) (lf 981879283209945132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 1004421475568648234) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 107214866432016) (lf 93469628776486) (lf 15944730714125)) (node (lf 103916399648923) (lf 95663954444304) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294557) (lf 1135012667535917120) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 1062952873400983612) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1335443) (lf 3326211) (lf 8117315064743311228936) (lf 1335443)) (node (lf 827429) (lf 94568939372588) (lf 134154512400466) (lf 827429)) (node (lf 1459221260487139394) (lf 102259816349720) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577781959) (lf 76972189581324) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559941) (lf 3506497) (lf 9002983962463372509196) (lf 15944059559941)) (node (lf 1062952877763674252) (lf 1135009371618508858) (lf 9003074076237361938520) (lf 1062952877763674252)) (node (lf 43435743043599) (lf 85769423798300) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723048) (lf 105015708942372) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 85771907383428) (lf 3408241) (lf 1044926379994693668) (lf 85771907383428)) (node (lf 101717107957911) (lf 10939662432) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 95663954706478) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 14966898758) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521223348365) (lf 136352529055760) (lf 7969840207837843128358) (lf 88521223348365)) (node (lf 35738222026781) (lf 105559559241744) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 117655261069396) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1004413780866187334) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 9002812823478508863496) (lf 10000375941)) (node (lf 7046750217) (lf 819750800632234030) (lf 8117414167024857743410) (lf 7046750217)) (node (lf 14430036103) (lf 138546787237912) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 1004418175020449804) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973579) (lf 3260747) (lf 107762072190996) (lf 1140973579)) (node (lf 1071961176664227982) (lf 107215269527616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 9298275991627431346204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 118753631862820) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143619751945) (lf 3187075) (lf 16375513124) (lf 18143619751945)) (node (lf 8120639543) (lf 5234688016) (lf 8120639543) (lf 8120639543)) (node (lf 66526426865689) (lf 7896071256936496496698) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956185273) (lf 1004403883919212594) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270359) (lf 107215269134360) (lf 120957688315946) (lf 270359)) (node (lf 8389107741) (lf 7516979216) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 117655261151318) (lf 942183) (lf 942183)) (node (lf 1007735) (lf 1062960569982378058) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 9002920909869565952008) (lf 11208351879)) (node (lf 102816082665643) (lf 107214061568046) (lf 9002956967253887303740) (lf 102816082665643)) (node (lf 15638143113) (lf 136347495694360) (lf 15638143113) (lf 15638143113)) (node (lf 9224444023324234301610) (lf 860285395295158292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224996691971768328) (lf 3490135) (lf 7231952420594004721684) (lf 1224996691971768328)) (node (lf 3825623061) (lf 136350381572174) (lf 3825623061) (lf 3825623061)) (node (lf 64327672045651) (lf 864785692898099244) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 1004406082137194534) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959644179) (lf 13086916643) (lf 1098981670956531748) (lf 3959644179)) (node (lf 136902151184567) (lf 85769423388688) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 105560633098304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 882806688410271800) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 138551552344088) (lf 107764488110136) (lf 1269903)) (node (lf 1135012671898615964) (lf 1116978477548142616) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990851) (lf 1004379691844468744) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 1099000919121363032) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1106053) (lf 17249050817) (lf 9127100424) (lf 1106053)) (node (lf 12953329821) (lf 85768349966364) (lf 120959433146436) (lf 12953329821)) (node (lf 1153027620231151776) (lf 1116988373152940056) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 1004418174752014344) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3522871) (lf 107761535320076) (lf 5033517067)) (node (lf 59926403915789) (lf 1135014320695902262) (lf 9003074066341757288518) (lf 59926403915789)) (node (lf 15906463885) (lf 837755300114546716) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 1044916484390510612) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946361877) (lf 3195235) (lf 8117540251321749930004) (lf 1946361877)) (node (lf 11363716799950966112276) (lf 117658683834454) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 65426915254355) (lf 1116987273641721900) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880247) (lf 14966734898) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 107215269134352) (lf 107763280150566) (lf 51129237020685)) (node (lf 138001394393243) (lf 837769590141796368) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 117653516222542) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 1004411581708681284) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3244301) (lf 93467615510536) (lf 872488965)) (node (lf 127005875364007) (lf 963864889196724268) (lf 134154915053656) (lf 127005875364007)) (node (lf 11953940565910645915652) (lf 1116994970222805016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 14966423564) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 3195205) (lf 846758097832935444) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 105558351306816) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339913230) (lf 85768350105628) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 107764957872164) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838675991) (lf 3506545) (lf 945849385739436068) (lf 5838675991)) (node (lf 100617327796375) (lf 138549404860512) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 95663954755630) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 14966997074) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121508719763613) (lf 107212852920344) (lf 9002893904764476096550) (lf 121508719763613)) (node (lf 8389107771) (lf 5637783568) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 119854284357716) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 990900776048754758) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3244315) (lf 8560117987306438590472) (lf 1105927)) (node (lf 7046897673) (lf 95668451000366) (lf 9003001997752602951730) (lf 7046897673)) (node (lf 1908935) (lf 7516880920) (lf 1908935) (lf 1908935)) (node (lf 8255266859) (lf 1004423672578670604) (lf 8255266859) (lf 8255266859))) (node (node (lf 3154239499) (lf 3457359) (lf 118757188632596) (lf 3154239499)) (node (lf 3959840787) (lf 1135012670153392192) (lf 3959840787) (lf 3959840787)) (node (lf 133605092909203) (lf 9150368781461153497132) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306159701) (lf 122610311200804) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 48932092846101) (lf 3416479) (lf 990889780730806308) (lf 48932092846101)) (node (lf 3825655833) (lf 6442647568) (lf 3825655833) (lf 3825655833)) (node (lf 12691900403601495457816) (lf 9150449853951027707962) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 9445854497302812360888) (lf 891810589130145842) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 221199) (lf 13086916632) (lf 9003001993354556440618) (lf 221199)) (node (lf 139101174472891) (lf 1135043453861691408) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 1135026961187078234) (lf 1892581) (lf 1892581)) (node (lf 974943) (lf 990907373118521426) (lf 974943) (lf 974943)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 8560280116893024223240) (lf 13356032135)) (node (lf 102816082649227) (lf 878304194132918326) (lf 9003002003250161090620) (lf 102816082649227)) (node (lf 50033081278475) (lf 1135043453861691416) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930605) (lf 828743701672427540) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570207763) (lf 3359067) (lf 7453331363877431509012) (lf 5570207763)) (node (lf 7852236851) (lf 117660831105108) (lf 7852236851) (lf 7852236851)) (node (lf 64327135158293) (lf 94563637772332) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498596) (lf 1004421475300212774) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 85232590957988797898440714) (lf 10939531331) (lf 1044942872669356068) (lf 85232590957988797898440714)) (node (lf 16644513974) (lf 864785690750451728) (lf 16644513974) (lf 16644513974)) (node (lf 138003542139035) (lf 981890277923520576) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315739) (lf 1004418177973239864) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 819744752848519196) (lf 120958627840056) (lf 1564823)) (node (lf 516143) (lf 864785690750451736) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 74773166325768) (lf 1876069) (lf 1876069)) (node (lf 1958111) (lf 1062977062656868447) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 882780298319003656) (lf 1597573)) (node (lf 319523) (lf 1116999920441557020) (lf 111063962566726) (lf 319523)) (node (lf 581699) (lf 100060793061400) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1004423672310235144) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3473723) (lf 129751768203276) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 107214866645050) (lf 9003074068540780544074) (lf 11068532865973856059404)) (node (lf 1941725) (lf 7896071240443822080028) (lf 1941725) (lf 1941725)) (node (lf 16040911023) (lf 1099000914557960212) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704458261) (lf 3506539) (lf 9003001981259928535060) (lf 5704458261)) (node (lf 30239992635415) (lf 1135024766928781398) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 819750795330633774) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 14966784056) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 13086916624) (lf 120957419880486) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 864793387331960848) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 105181121531399715726983196) (lf 138546787287118) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067245789) (lf 1004418178778546244) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1409392645) (lf 3440913) (lf 107761266884616) (lf 1409392645)) (node (lf 1035923583015338118) (lf 94568939520044) (lf 129757942218856) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 981890277923356696) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161893) (lf 846753702135431180) (lf 7584161893) (lf 7584161893))) (node (node (lf 95118293049483) (lf 3342661) (lf 990873288056274964) (lf 95118293049483)) (node (lf 11142328850567594819598) (lf 107215269298240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 963856089681149980) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 122608834625572) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 3309941) (lf 13153894436) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 138551552344176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 95665028595758) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 14967079004) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121508719730829) (lf 107214061027352) (lf 8707908129171172032550) (lf 121508719730829)) (node (lf 4362575917) (lf 6443139088) (lf 4362575917) (lf 4362575917)) (node (lf 12987084341976450695256) (lf 136347495694420) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445872513900345000124) (lf 1099000917913403462) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 8117414143935113560072) (lf 2617434119)) (node (lf 32438747504683) (lf 95663149309998) (lf 7748515317645549535288) (lf 32438747504683)) (node (lf 15637995657) (lf 117655261069336) (lf 15637995657) (lf 15637995657)) (node (lf 16846266603) (lf 105013292859412) (lf 16846266603) (lf 16846266603))) (node (node (lf 11745222795) (lf 3195219) (lf 134150351650836) (lf 11745222795)) (node (lf 133603213598867) (lf 13086916686) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089988771729391762) (lf 7084387488397454164012) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389599349) (lf 129757338239012) (lf 8389599349) (lf 8389599349))) (node (node (lf 84628054252200188107210772) (lf 3359103) (lf 882806686598234148) (lf 84628054252200188107210772)) (node (lf 8120705081) (lf 774704900767711248) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 981886979388637242) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 972882534818578482) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 778255) (lf 119859854393368) (lf 111062620389426) (lf 778255)) (node (lf 106115557073053) (lf 837755296490422296) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876131) (lf 1135043453861691504) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 1062972121699680338) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1140924423) (lf 3408175) (lf 666609713080860684) (lf 1140924423)) (node (lf 8633859947400709554314) (lf 107214598160438) (lf 7969939303522319876164) (lf 8633859947400709554314)) (node (lf 12175328519691862294538) (lf 8043555121041219354652) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788191944845590572) (lf 1004410478975811604) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10134659219) (lf 3244381) (lf 8707709960891962720276) (lf 10134659219)) (node (lf 4094107685) (lf 6443139107) (lf 4094107685) (lf 4094107685)) (node (lf 64327403610181) (lf 94564443127852) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147495) (lf 12819185706) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698127515) (lf 89620666875920) (lf 990907372917112868) (lf 14698127515)) (node (lf 33539064487979) (lf 94565516541968) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 1135012667535818816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 882808887433527356) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627507527822) (lf 864776894657355804) (lf 107764756545596) (lf 8191210140627507527822)) (node (lf 1564847) (lf 981879282806915096) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 12818907144) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 6936606350433440595976) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1098953083654012936) (lf 1597575)) (node (lf 1400995) (lf 819749701120606252) (lf 118760812511306) (lf 1400995)) (node (lf 1630403) (lf 100062001020952) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1098953083654234120) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 8707745985290935238668) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 107214866743354) (lf 8560280157574954451026) (lf 130304812884109)) (node (lf 14832672909) (lf 9150449837458353291292) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242088) (lf 122606955348004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771907383428) (lf 3309933) (lf 828753594659684388) (lf 85771907383428)) (node (lf 93696104730989123407855654) (lf 119859854573658) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 864786791604420654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621024345) (lf 13154902084) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 103914386186389) (lf 10939531280) (lf 6936804525309719674918) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 105558351282192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 136347495694414) (lf 14832853149) (lf 14832853149)) (node (lf 139105067049149) (lf 1044942872669577284) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 129751499767816) (lf 4630683653)) (node (lf 2617548809) (lf 107213927350316) (lf 7969822200036403380274) (lf 2617548809)) (node (lf 12027736546106338197510) (lf 1135012667535654936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 1004411577950584844) (lf 16712016101) (lf 16712016101))) (node (node (lf 11610988677) (lf 3260743) (lf 93468420816916) (lf 11610988677)) (node (lf 131403384938639) (lf 105564055797824) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227757748243) (lf 1116978477548699676) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662547) (lf 115461539381284) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 3424633) (lf 14496235556) (lf 14429905047)) (node (lf 1515577) (lf 95660598820880) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 100063075008566) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905641238745) (lf 16376127604) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8117414157133615939724) (lf 107214866432024) (lf 107763548586026) (lf 8117414157133615939724)) (node (lf 68723839311917) (lf 117654187327504) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450662432) (lf 1135043453861691476) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056891) (lf 1004421477716131914) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 7969876220142187741192) (lf 9597689991)) (node (lf 58827831877675) (lf 981880387217866798) (lf 7969876248729490063420) (lf 58827831877675)) (node (lf 15638143173) (lf 119854284357656) (lf 15638143173) (lf 15638143173)) (node (lf 16040943787) (lf 1004393986301149204) (lf 16040943787) (lf 16040943787))) (node (node (lf 18143082815497) (lf 3391829) (lf 7748434233061047418900) (lf 18143082815497)) (node (lf 1089973376418857106) (lf 10939531342) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48933972369477) (lf 864785691690139692) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566565) (lf 860285396503117862) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 3506559) (lf 972880879511109668) (lf 1269787)) (node (lf 4362543129) (lf 864776894657298448) (lf 4362543129) (lf 4362543129)) (node (lf 67626206978123) (lf 1135009369001033786) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332443) (lf 1062972119552196658) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319055) (lf 13087146008) (lf 127555295051826) (lf 1319055)) (node (lf 864795044787617948) (lf 963856087935844376) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892515) (lf 122608834625599) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 1044953867785855064) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9195012228) (lf 3375413) (lf 882782497342259212) (lf 9195012228)) (node (lf 33538124898341) (lf 981884785264377910) (lf 9002956971651933814852) (lf 33538124898341)) (node (lf 1053962173196812426) (lf 783712102706954268) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980484325) (lf 1004413777510744084) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 3375457) (lf 8117450179329202356244) (lf 12013723795)) (node (lf 7852204069) (lf 13087146068) (lf 7852204069) (lf 7852204069)) (node (lf 51132995510293) (lf 8043744281021662281772) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 1004406082405629994) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698111115) (lf 95668450738192) (lf 1044956066809085988) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 837765192095219728) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817045) (lf 9150566950839874437184) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889558109) (lf 1004413780195098684) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 4362346525) (lf 89620667285532) (lf 120958896275516) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 1135001672419213336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 1004403881100640264) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 6567707497755597504520) (lf 8658067521) (lf 8658067521)))))))
set_option maxRecDepth 524288 in
private def p34334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb129fed2c90472188423453fba28e1e0c8a0485d90ba07629fcc03f0859219e4a0886691cf2424473488b9282222a9fbc07b20654fd645a8936a7e7048c9f8c20f081d1d5e0318756a7df1fd415f81f6a7db01bc3158448a7d7036406b802a885b105421653e98bba007c11b53e78b52202c2dd53e5a1a247fc0c69092a1f74f9427084fb09ee43ea9f2d3e509de13ac87e53e5a20a140c93b44d78846135a9f1c16303314f8640185ad27b212d447788f112b2253c47f88e326c6071c28f53df9006150c2c693d327bb08049edc90b033221664558858a77b08349de53d982da1d9425a8566a6531db41cc50bda652065a2dfc5a90b7d420e85e91a7031a420a9ebc5470a8614e462a53d5920624fe4a0893ea7a716a4100858d0b754f463108640a79f018c9e6c04500fd4f2e881928309c649fa9e4d117250e13b495053c78fb21f843d944d78d96135a9e2c5b30e22111429853c39d2e3f642768fa2a4cf43e493384ed24c94f0690a90d709da489a26bc10709ad4efe4f1807b134d4ef62d4880b0b764c7c20053bb82ca12d42b253b98bba007c11c439b87e60e6a9dbc06300fd4ed632480870b9a098c489886f913a21ba9d9c0fd09b14ec600b801f00fd4ebe9cf93a2a75b011409093ab803601fa9d4d3a909ca13748b553a9a2ea13c48b453a5a74a3b3a9d3c5b30aa94e9676184dd1d914e8e0318238a74316c42d984d2a73f18a431287f4a73b099c1cc539b852241f29ccc42301fa135a9cbc76d07354e56407840ca727108c26b52e5843a188411a4875a5ca21d29c8c0cb056d0e761f9839ca71f0fcc3b6839ca71b05d40df538b8cca027413c53898ff21b5c3c742c787ee0b1a9c3c3f1041e10229c2c2c327071a5c34a85eca70314342a74429882a10a29bfc219010e0992435c28910d54df62248468a6f717d42165379a18640cc0a691eca6ef1f843eb8754a6eb1fec3c7537387e61af4360839ea6e300ec217536f8432023c132442f8bf610ba435c5fb0c92105410c808700760994435842e916b23f445a536d8c121eb437550718f5e1bb2834c8b7108722744215061a0d241c42759060a6d717642ed8778a6d317442e98778a59318ac9645367823606629b2c6050c424cc29b1c5430b754d8640787b8a6bf1a3c1f780cb0569249e4a6894f124d4d761ed935b901e103a9acc68f0cde1a929abc7ff07fd4d562d488070b794d4e20a85fb0855236e2fc88daa6a34cc440687f4a69f107c2d98448a69b1cd43a387f4a343023c1315157a18e05349065123a2ae09241219122a2af468411f9156a69744dc11f918e9057041c26d432187da0c8203ec035085601f441588aea63b0fa498e5349806a10aa9a3c32525914d1629b853f18a54d0e01592cf05aa0ce29a0c89f267f256443a533d829a4cee854823f21754ce64809337929e214a99ac8070b521a3425786a726674b9446553318ed21d9c2f6532f8cba1a6211bc21d046d4b2610e92c888230fc4408836708214cb61f88410a657181c3a08640a653073c071532782ca15a2992c68f0d4d4c8e347822b056d4c862d4820d263a16f498fc8a7120f2424483531d841a100a98dc04701f200aa98cc76502da0e0298bc5b107e61ddc3fa53158d96041c16e41c38d7617b438386ee838307040ed81c2a61b17349868676a627186402d844090572524415531181f6246e02381b1023d1d5e03784688ea71d5c3ec8752903f1e0c33b4673903e246c339530f902e22b2986c919128e2432985c0c3033a069c0fb5309871607da983c42b0cee4c1645893039272246a97ec1ad018521ae97e886aa60306a408f52ff8e2a04fc19c48c191824bf64a388aca5f717fc01f8503085d4be6364877705bd4bde38a813f0a5d4bd610081d90b76216c4ac88fe9083248c42052f381664bc6460894710594bbe39687390fe94bb64268909128504a63b58576824704a400981228e8b025406147338e661d143fa46798c420cac03582388ceb19e42e18674a5d703e408f52e98c8e19da07cc0f901ee07da3dec3f705891eee3dd87d70f794aee11092ba9193232443552e78faa1a9c4ab92e592b2249245cc9471181205e40b88b8a5c7251c43552e19176230a96ec64925b9236e3c286769043208446d49158c2610fa40dc81b122922ee40d88baa5bf231449c88d8a5bb246433b52db904a21b296cc8c11193251c48c42c187ee0b02412c82511914b5e07e8126a5ab039c969c905107324b441c52d1827204f401552cf827604dc015440f87e2103a966c76b02ee15da965c0cb01c94b260378238a58f0f34107840ea58b22444ac894a88030fa420046f381f60b72376c6f30ba61bb2961d085051e4722960d07d228a0a2489552bf843a0ae413952bd851e426262cc5450a8614dc62c52bb81f61b0416e52b783ba07940df524383be079c0df523da48648f495b916705ca4922921d24305f60b8c17b9152a5674acc17d82f7228d4ae63ef87d702ea0e6a95bc2e905fe452a95ad13505e6474a91ed23d2487490c17783052291490e8ad82eb24854ace899830523e948f68aa923d05e64952958c35506ae278a6e1cdc30a8614e46e04dc39b9a14dc6e152af808e049a83bc4df09e2441a7f8d2af1fe200bc01990769fe34abc7fd80391fe14abe0188037007a3fca956c287051a44aa955c20d07fd) (ReplayFast.packedGroup 6 0x201ca0793eca90302aca40546b901251aaa42c2c1058e1a5413c5483a5a616faa40c0cb04ae038c9af947fa67e20caa3ec26b0ccd51ee06a84aea8f3163ca3a54778eee15ea0b0c161033151d610080ab27da510448281cf1072038aa1cc68d287151ce200944501c551c63b8817905ae0e7aa37c68f28d551b613387bca8d75124a34c9310d49519e0c0857892ab4cdc42e485990b22552a32c16d0eca0e0aa31c16d0ad151860318236a8bf503c2de545d8c4208daa2dc12f02b551660bb8578a8af1a34256545582ca1624a29c75b0ad15146066868d01ca0934353544184025102a14c75d12ae1a3c12b8925267e2244a1482b4a89f074c0a9544d925e1a9a3e1c1810eee15e2354c2550f791a8e35487c30d45512e10085bca89307fca23c8090801511641d88a6a887202c2005441a7da50fe99c819aa87b202c200943ba63e16f2a1cc0cd095950de41c80e4a86b248c353543382c6066a498c8a9126150c699b8846a85f507c2df542d909a229aa15d0410f0640faa14c1cf0705509e0b2875b284b12d42b354238d1a1a9aa10c5bd283f241c497541d919620caa0dc693056d21a64348930a8330394a0bd39b0d4d505641088b2a8271d6c2b35411924e1e42a07c791281b245c480540ba7da502696980e4a80f091c8a153fd88564fbe45a885ea7c321bc43053d9841e4cb29e5c05f00c207da9ddc82310bd4ed63028640a5ab4b549f653af83b2243a9cec0e30d4a4e6e41e8930a723006403f53858c0a4f429bdc0cd01c94d9689b85ff228d4d8e3fe858f0b754d6627590c6a6af248c35253499136242a9a1c1070d960b7a993c00f0036049a990c3f727dd4c2e023930aa60f08649da52fd87ea4d0a97ac5a925e94b2e20a9306858b087416252ab843a4ff28d0c6f927c125861fb938492bf08749d7407d882a01f24aed0fb2795256e2d593ba92b3200c9b149578ff64d6240fc5f9103d253e1f49320929b16ac9ec4949806a4dea4a3c28d273525061f7939092730fdc9ce4935843a4d92499c3e926ad10be20a842e925b10549a4492b8ca2468248ac5ab264d242620b891491fb010c97e440387d2100a15ac3ef0569099610c826484c708641314479883211e2479c209259516f62d485bc8877105c21d4441882e1102191c3ed06450ade1f782b685670fbc1594475883211d218fc3ed063d0c761f6831c86ff0fac1bf48ab87d24aaa1ffc3e907fd0ff61f483fc87f70fa41fd442b882a10aa213c415084d131620d84c4887b105c21e443f882e10fa221c4170885130620d84c08993106c26444c38836130a2b2c5ab0ac915a62d58568895b16bc256484f9156213a454c8ab1151226e455889a911f22ac447487d915621f2434c8ab10d120f6455883c83b324240ec48579212215a468c90911a1227648488f29077242441d484d92122132006c89d001920c644e8830904723f4411405d925a0172491c92d1255233e49688ce90f324b443c4873925a21ca470c94111c1220e4a0888291cb25044724917929e2532478c94f11e1237e4a788de9127253c4494881929e2202438c94f10e121964ac8864904f256441348ef92b223ba465c959119522464ac8890910f25644434913924624d247cc92311f123b649188ec82df24e40b748f7927223da462c939118920be49c882e91d725244754863928e218a40ac947102923564a388d48fab25743ea491192c21f52487c95f0fa924364ad87d490cb255c3ea46b992661ae2329c9170ca5173648785cc90c724342e648619226173242fc9110b99076643181d890b721840ec484f90ca0762414c85f03b1209e42d81d882df213c0b7405d90520172006c8270019208e411800c903b207400648199032003240ac8150019214e10085a90b7a24044a7885302c606644a6875d0f1e23fc4ac889105ea0e021bec3eb06f90e061f5838087070fac1c145678b56159a28ec5ad0a39147e2d6851e895716bc25544b18b5e12c2254c5af095112be2d784ae88e710642394477883211da238c41908e1131e20d84c68b7716a42dd45b78b5216da2dcc5a90b7141de27c9076a7cf08349f3532987e64ca2094c5b102514e561f89394a74708749d1539787e64e5a9d9c42327654d1e3159346a7db082c9aa531d90164c729b7c65126dd20ae365882aa5f7105497d52f984424be298cc3eb26314c4e20b9312a59b168496642c387ee0b0a164c3f7059109ce10f827284ef087c13b4275843e09d22b9c5b10ae511fe210847e8de70884379433787ea0cda19dc3f506750cf61fa833c89a7108c269439f87e60e7a1ccc3f307310e5e1f983968473087411c4235843a08d211dc21d047509e610f8278a57f026495f42d984420b6216ec22105b9136e21184da89ab108c26a4233843a08ca299c5b30a6514c62d985308a5f16cc297433587ea0cd219cc3f506714b1e1f992c685c3088417042db84420b6a16fc22105bd09ee10f827a8893107c22444d988461362295c5b30a5514b62d9852c88170fc4205440d87e21032204c3f1081115ee2d8857a8aef16c42bb45758b6215d22bcc5b10af14ee620f93eca743108c9d0538b843e4e2a2f5c5eb27714d76107935ca5ef16cc97b531584424c5297fc3f525fd19e610e8678a80b181c375540380ce08daa00c15727ff240c424c94110910b1611982390c4a)) (q (ReplayFast.packedGroup 6 0xfdc1f8877b2c0a0f7c0db92cd1d961ecc2478eb90ab2355c696825719e9581613e829f1da6192448fd605123e19da755ced91cae0c1c75555ff9cc2581c2ff8eae9cc357fc73083092c0f580c79f5605916a4beab01c3f307ea5712affc3f307ea545240fc649103d3ce6044855908ed396e7508f39049a396cada8df69e7357fc79c56018166248497455ff9cb60fd41fb92e4abfb1afc9c955fb8d7e17b2afcc2ab0542196c13d55f78ca24f849b755d387e60fd41fb82752ba609caafad2ed02ad57cead98875128157c62ed8234abdf178437555ed8d7e4e62af5d4e92b8157a6007801b0249579e3d686f09d330fd41f88e98abcb0fcc1fa83f72bc70b6c16c85db2bc3006c11d55df810e02baaeec665013a09eaaedc4c52bb3208445f4bbf8a8215245df4bc197822d4c29f8bc8abaf0fd41f88368abab16bc06a81d8903322ec40c55d38bb2006411d55d18c2610eaae7c08f0ca211daae6c0890165572e4268156ab931afc37455c787e60fd408386cb05c1571636082daab87248405955c1810e02caadfc1b3255d56f604a8272ab77184cadcc053088156de35b80f509893bce0228ee381fa049274cce9906d53b7e35f93b29d331f7c1fa87ed07e20da43a74e5b9cb63b7c1fa83f11d320b941b48ee29cb70fcc1fa82db2a2a1b0472d8ef306123a62adac3f507ee018c11955b38d1e1a92ac7c5412b1d56c61dd8932ab5f0fac3ae8864ab5b2024a39c20928e556ae10f821d058556a626785328d8b1b2436255a78eba1e42a5cc0d5297156962c0875b0ffa0804a5183c72a1d547e10580cd2a3e16faad1c12f10065686103956faade055aacfc1810eee15daa88c7fd2a215116a228402ab3b058c3ae8380ab371c4c19e55998ffa16042de559787ae103aacac20b299d564e16394850fb64b1aac8c58f0335563e09786f90a3d56364458894ab1709248a1540d8c0610b23c9d40d0f25562681991f1049a44caac3c903120a24fc49187290f9a1a7aac2c68d0d494c6e04a821f2635560e2c485871b71560610081650b0650fea1f85baaaff42541479142aafb422c1479132aaf715042a38da4aaf31be4ab38943120e239c2df81c70a3d31de63b8d0b0b0631f263bc5810b1e31daa11c639284555de337945eaaeb44fc916828f212155ce125922aaae304fc2995487840e521aab7d3ff0b7d55b62c08be8aad71d6ca2f5569840e056aab3c6f90e4955962ec82788203041408081f6aac7200c1038549290d558610283bb0ffe557e1aa83feaabb0fcc0ba81f6aab705d41ce555982ee11ec2bc55578b1615149de53f58bfe10ac9fa86e2aaab44d484682812379541609a9504aaa706a407c544384ae0e943b2816d28860e0caa8c8931141553e32d8276aa9b4d0415a54c587aa5312aa5c20d2885518e3b29462aa93168c3dc554787ba1a0c06082aaaa8b05d49cb55438d821bbaaa0c0ab20f954fe0b2858726cd54f6a81818128ce0e72a63c865298d54ee0fe88070b1a52faa9cc0cd03fa54dea519535a5a6038aa4cc80704165262a99c821098d54c6a6480e28287082c2d480e5106620e44138905028616faa97c043018520a6414884902a55486a90817b05b154b630486eaaa570b040f6833caa434c54a9082daaa53198c13c5527821e07ec0cc55258eb61e42a7ad4f50331548e1799040aa431b242bb551f895a54764678904aa3703041e8938caa330b3498c5517859a0e02a8ac0fb05b1544e09f8530a6eb1b842c5875d26ea50349f655118b76543ea06878ea8bf1ff4a2f550d859a4782a85c423084215d2a07c25726be503c1c15509844644caa83c1d301c954163818320aa0711f40bf8578aa031b8408d9116a86350c40ca54ff8ff607f433794fd81564e72a7dc84f11a553e6a0e80e4a9ef21640cd54f590ae2262a07c89310ed4d5e33787fd27da503c48287c926ad53ce0238744a9e3011c06148538b1e214aa77c07b281153b61658338a9d705942b34825895e12b4309882508ed51b61e5946ca9d320c445b4161916e10aa086c10d02c1539e24b82aaa96f0fcca5b54e5808a4f2e9e5807ea35350342dd5057a0ae46a411f9160a9c721244518402a9c3181c37754c18402151408894c127a5537e106943ca9bb17442f086eea8cf09dc139866528cd536e12a839ca9b304440cb54d791e22402a6ac07b01c9534e200819b29a3215c45354cf819a038aa4cc68d019a4e72a36d46d04ce103c0ed81df293153360ef840ea92b058ca4a417182e205cc0155495876a5252a65c177037d532641c885a919b23c446654c7924a1a92a62c175271d530e2df94c1a7fe0572a58c68f019623fc482933f1072248c9af94b101c524864188920a97f52849f654bd84ae46f2a5dc70d0fe952e634984aca96f1dc41cd86c58d8a1fd2a5ac693056952ce107938ca9630a24352549b914e241c2df485f82ea526a412c82510bd52be01d80b2a95b1a3c47f8905267e248c9af86a504aa19a415354ab81961a3c9ce54a98d761bbaa53c0cb01c552963f482c8a947163c3fe85bca8db099c3eb87db073a079ca3654a1920a248c41c88ff267e032c347949fa64a52764a0824701c9526e1339499a8da525e3f1839ca92b1d741c154938cb609d2a48c7ff291f10043c8948d922e2282a45d42f0d49522633484a2a90f16fc9ff815aa81f) (ReplayFast.packedGroup 6 0x38822e3cfe70b6616c47ec85b58ab236b429e8da28abb13f42788fe68ab700ec2fa85b10b8e1854309851709fa10b46d88db711661604b2245178b663bd49dc8fb682c305847e58fe709e258642d88fd90a2315646d844bd8b6616c4b0e44bb8b6616c42e486ab1e7258747ec4161807617d43f287dd0b6213f421688ad1166244c0b08db11b6e16042c186e31b7e32cc35586af0d5a1edc1ea96751ea9058627e85f5082a16cc2d88423105603f426d86ab0bc2174c371877b0f061e1c0b0821505e6218c7af8f531e92194477e843985361a120b0c5f5082a3af476b8ea51d5a086c43186510d0a0a6c74f40d19e76145c79b80d102c2139426e8f9b1d664e841258f61274d05869d08f2e81e300ec059883102c1034606893a101e2156479740f38cb61a12078d3a11e5e028425180d103c607ac2d880f101e606fc7bc8193195903ce2d885b31b462bc46c88609011210643d68eb30de200e42ed86c11e9a59dc07a88dd001a013c21c934f1f1d03c62d88d911b5a028425186090cd2034404486cd03c607ac2d385f5007610b445688b7116622e446a883111f23ce4b3b85c90c9a131c07880f3097632b42cc80ad037e1dec3fe80cd04160e843c686f112a61b046ee81d88977034432586510b6236b405084a30cd24e840c28193031659e42c796550f5a3ab477f8daf1f0a201c29a948a81a34e847dd8fc31f2617d401d84e5085a22b446a8de31f9218240688e6d1ea61b0437887ad1f5a064c7bf40d19f864e847dd84e51f9200ec2fa842d115a106c2d9855d0ab616d46d28d9315ee12ec25e80d10a223efc2268fa70c2610e443188150d22021c25688d10ca514466c985b31b4a37842d385110a1a3e9c255845111a62edc70580df109d16d69d08fbb1f861574304841b1bc216cc2d385810b063eb46d58b031b2e12f40688ebd0de21bb43608f5305ca3db43a18fbf0a2214342da884f11a612aa7d6c0a103c607ac34187ad037e3dfc75e828b18e9378e05094888a2f4e8479d87e50fba16cc2d8849308b2117422585171f763efc7e18fc92ce63e9c26e850d1b4a368c67985810b0658c4b168caa8a2f4e8479b8de30a2e13747994de39c1e377e1268ec28a2f02242d985a70b6215646d68d9115e2368c5da8daf0416033434688070a2e377c7da8fad095e191c288850f11a6233c79c884f0faa231c07986b52a65145e20c85a70a1a145c6f18fe30b7e17c432388ff1196219435a8824acf316c4b3c8dad19ea163c3418db2acf316c42c685911a0e1a0c6e756778ab239b2b3ac0fb05bd59ce1478ebcace30a3c761561f864a4aea7c2c0390bee16cc145961f1ef23e147c18f811efe156421688ad1172235479c85c9098214347be93b904823b9ab0fc27d0cb61824b0f566f851259b6ae094e9085d59ae2d9957b8a9255eab34c7dd03c6103c1b4443f80b6186421f5667a7aa1ca2b32c1b50245598e09782070a7e1ff4b30d4010b75597e460842eacbb01949a7565b915a109a979d2f308ed59663c18db2acaf02840f181eb0b6204240c781bb0ab213a4656481f8512207ab2ac5b1196a36cc2c18db8aca717ec96556518b62593e04e866508fd593607d964b8d820b7ab24c7af0b49591e3bd85a48a33146428b84a7094a4eba069c0190185034606880d31029591648986e2a91b52343c65643870a0f82b1cc5b12c7159062d985b12c2d58fe1c283deac7b012c092563b81f604925e0cbc12c7631742c78c62ac77160c2c48c68ac73312c626858317b958de36086f0a96b0354a5a5635840258942de56338b6616c42c0858b1b4558c62d985b11b5615fc6e25069a0d20472b17c54d11d723ac457554d81aa1a4caa6562d87ba1ee2b15c8090d1a0824b14d4350805589e40393ed2c4b507c353482f905e2072b11c80907f950d6a1a88a4ac430834405875b0b020eecad8948d0f1d587e3d68684ac3b03f426d561b864a0da2b0cc5b30b6213529d0c6bf2741135607e84d4ac2f108c4154e3f8b661c5c2aa4e2d9c7e4ee47165615996a584e2c08cacac231ddc0c0839ca91f1ffc3ad948eaadb16a42c586d512b22f869ea872497832f84ab68be2977f2efc5e050118c42534a449c89307013ffe7ff82f305ea3fea7ffcfff06124042b07c385271558361c2832505b1582e3b58572ac13176c11c560782ee15eaae3c0892b8d581630995ff80a610faae3c64708e955c6324828926fd534e1928238a82b1db43da540d864a0b727fcc7152ae13d867cb8f6909ba1d0c7cd4f5d807200cc7fc4f45a82a10b22b5c56b27653b66020940c928b202c2de47df900a0ffc4a2872486d73a843ef836a9d2b1d0c8384e8d8c0e1afc39f86ee9ccf07fca69436b86d63a3473383091ec13a361b582f305e23a521b5cf4506d6399a736c0f51db10dae72d83f507e20b941208e6d06d61d047464f4585e2396c1fa83f105fa09047a2836b0e823d7276cc6b7098d3b4eaea890e9d971eac75fc6090de13ae6301804108553abe32486769d571d0c3764e9d900a1c94201894591522512730c5c50859395e0d881229c4b03f49574d578ba257ba3f3c559098d1f7e73095ff1c4a571c75783f307ea0fdc1f882d92a2a0b6c0108e570bc21b0413d8ed91d3a3aac3ef83e307c206dc14f96051d961e0c76947df9db23afc7578e5709da1f9c1f987f30fbe))) (q (q (ReplayFast.packedGroup 6 0x37cc2fa803f085a22bc40d8073029222b440b85b5088201542fa85b50b6659ac6d2863b100e16f4482883901ca2eca7b5cedd1c0e018c791882b0bea00fc21688b311da04242d981e303d616c42be966b1ed2152c6d18583195606ec05e807e9ed337cc7b0c50d1e5d381e77a8df3086a381a7afc6c128193d4636086ea9e9b58546574ef59cd63bd2785c8032b013bf677e8ea506063d2277ec2f105da3ab277acf1704963a8a774c1b302453b86000842c858b1fcc0fa830906060bf41788ee11dea3e2c7ba8f6300c60c94a6985db05893b8617882fd060611747748f791ed23d3436087ef03ea018c192823305b60e143de482b9dc23c2c41593a106060bf477e8f971ed2138c7358f9a9dfb4e8427c84ff09da3f347e88f811d2a3dba415cf0b1dc220ac1848fa290573c2c77081090b6616c428193c3084620ac77e4f0b9dc23c2c75985031db53c2e7858f47a7423b0a785cee109da3aca770c49108b23b8277fcedb1dfb0bc47b14ee19dc24e8477e8fed09f63f7277ec50109ea3f9a770cee11dd713d42748fcc9dc33f442718fdc9c0f18bc234455d8b6615726f9c5b31e4e4ee476e4615892a11a2162c2db070a0b122dac62f0c1e18543098f0b1be6597477080d11cca38b42da8eeb1c0e0bac72b8f7c9dd7183c30a86131e1637ccb2e8ee11dd63bfc7724eebacba3bf2770c6150c263c2c6f9860f1dd616d417882fd1c0e3b847724f3980360b7278ec0fb1de1381e2d98e069e1709342da4eff8c26185431780d11cca38b42da82e505ee3d449888f7c9dfb3bac770c06329a5381e7a893b91dc137ce2d98e07277237ca772c5b31ed64ee47724e2d8b6638b277dc241049a37ca778c047024916d62d985b49ddb025413b4e938c12579a735c743274d38fe71f82e505ee3d2271fcf6505d63d1a70ec32505b5025e2d8809708fd382e10592d49beb03040914de386aa31860ab942d07fd122e7e485591fad03460688485091521ae0c980b28917122c72c8c610916034479d96511d3e120c767886b09023aca435c6490512021c2f884150076207c76d96191d8613949b8886b115a22dc458837511aa20c4981964d016619dc75285891cd937862c48ddf8b1e36b26eec7830dc5207e20a84fd103e4c149b84c6189163b5a578c021024d122e79d848b15e231847494db1804200440924c61849a090470e93cf1de12bc65788e6496070c941194af196060344b28848b15e23cec63096191e5d318610a85f7007216cc6308f272772090476e4c6188361924309848109063c8c79b92cb085613943c188ad10d63d0c43183752c9a1adc7874bbb916e20c4aef4b0381a22bdeb288efa95e30a3c1408f0a89170344b28848b05023bea245c0391e7617dc57888b70856122a578c5b101a2196423f80210102004401c88310166061408f8e64891703442458f2281a303447328ea31e762bc4b328f1c95e3078c3ee83a1081e092c12082eb1e2e3b74b0d8f0e910b03ec08f477f808a4eac0924691836a16c4b24464b996602ac5dd45c78cb609e22dac6150c26157674d93b91d6d156e3608eca8a2308344058403263e4f9a0b0d4c901c903460688e64826339ac1798e5881a3034479b813102c2156c22c96190fba1fac2d8874d0a2215742ac84dd1b6115763f287dd0b623f642798db11b6e16046df84930f6514462d88fe71f9a139c288455b9e6e034409881612c3238fc2d985b10ab63f9c7ec84dd0b69156e79d87e50fba16c438d8fcd09ce156424987b32cb23f8a0b0cf3b1f96156c0b0871b274e3efa2adc7dd0fd611643a641619f9658647dd84e70b6605842aa8fbe82c358647dd85b308963e9c2868da882633cdc0688f3b02c2586479184150bea00ec098855b1f763f2c27286ad085a22b42ae8863042a3af22aec5b30c2a184c77693b91f4d156e79d85f52c32156c01d84e51e722304216413182c23cecb0c81310ab7156c2318e0e8ab758646ef41319e7604c42ad8e0b049a3af20c5d4fb095902b601d818b01be02b22adc46302c104c606881611e7604c476d824d08c63882098c5c91e6e058479184e500763cec2fa842d115a23542ac84c7098203a445c808908e659dc3288647116623e448988b71062190c29a813108c615743718787049a37ec7008df51c3a156c1c2829b002209e22aec5f5085a22cc47c871d0a6a157436b85928abb16c4ad1863918bd156e371877f023e061405685950a2f033410584bba9060392098c16108c6034479b81611e4613942e4803b1e7617d421688ad11aa156426084c702620224b3b88b3122622dc41885350fba1fac2d884bb0dc61e1c3bf85170e9e0cfc6258dad0616081cae588848a2f16c46e68c610b1e0d64a43807b015912ee79d871d0e2e59dc7528ea91be2091c1b783251d35058679b80d11e761f743f5874d02c23e4c7d18f9b0e3613cc25d85592c323e5a25dc5b11b6110fe2b0855f275d05863f580d10fba1d3479b8f3b087e058438d84bb0a2e091c7094517808a3b24179963b1eb112ee2d98eef2772194a0b0c55b02c110fe79d843f0c2a184c28b443f9e763f9c01d85f50aba10b445688b91f9612ec40b84150fd61f743a685b30b6205842e3864b084620ac21a8f630436218c21f8ef50ca74f3c234443f8b624c4c21f853d0a8211b462e464b9e76145c7db8451048e) (ReplayFast.packedGroup 6 0x1c92a18c16328611a7e34f96730e555b5640396d4a7931b6c9e456dd821e3eb2b6dc7fd0b1616eab6cc4b50a3d5b5e09c84d8adab04b4a4356d383ca0cf2a19c201076250cab68c5790ae605ec9c9543b901650ec4555431821e50c2b67c8070b7d5b3640385b6a86307eca188156ad9703ac0fb4da78a7e369a67dc5450a9233eab64c2ad04755b1e08181f68c330ee49f344438c32110ab62c18102f21362976c5491006056c9768724ad8704fc19d56c187aa1ee2b48d6911a09446e081911a9fff3ffc80582f1208d5afeb4f8578ad7b12d494e415d8b1a33e20acc15d038e0562b5dc1cd0331214e3fe8852ad73000421556b7a2920bd48564b95972a0d741a38b40972b2e541a28b52ad6b0d9461d56b380d608e21c5cc5907155a3e049968ead633da41e68744ad5f4d0c19e56ad82e605f41f2438b871636eab55c59d0f655aa661e8d850a8a35d2b53c181073d5a960378236ad471d0c1b9568b80d65a2ab50cfff203d05be0b7838b871631942a18c4e871715242a38db482df374463585451b75044e37d956c81d7079c1c582c0811b1b5c3fc80cd0b5e080c39289431276213446881d92b5e21940ab815b095a03ac046875b021e044c03a816f10395a7e0c0817707c9446e1c382dea20344047ee911aad3b1fe436b8724ad37018c030833cad33200c10385490b7d034e00780d2ad2f0d741ab8beead2b2fe429e8bf4ad270e147b456918a9215046804d0597fa343c29f8d04ad1f068c061568d8ba2173c34c567d808e59f2982d305085d5a2e1958238ad1300d4b29549b841a526ab43c031202d0e2e1c5809b29095a161c58278aadf043cab75683822e055ab40c5bf022e5002b3fc3cf05bd4f9e9f3931f1155526e405949b115559f60d8811f2cf7008406140b5822e31d2058c0b5000602c2b3cd3d50b7d59ce49f8928acd70eec68a565d85761a6266ed65d07760e8c66e565d99ae0ebc6765659825e521a9e1c0fd27853ce61928f3929a54ede02193b6abef1064afb54c3840e530aabcc53d2af14c1e1449306a5fb179c97e55138e1a544a70bc57f1c2d37762fc8ddcacaf00ec215556d8ff255b2ab5c5812ad557ce34795f2ab2355fc91b553d84025642a37c7772a7950a6404946e87670ecca1455018b2254028d0c53d2341214e1d7885292bf56d44af564989ee577a4e9c20113a531669eb8c589f0b082c7c24e4f8b06393a329c4e90ca54fe62fa93f8ac6700ec2165631ac6658c2b22c5fb25d157561f795d4ab07160cac1485f87a2217ab16c209294d51e61e49478a87b082ca1e54278b0e509a4adc58712b525662d48958a6470fbc9915615851258527aec0411eb956a638695a8ab3b0ed4ace55598b3e5562a51c20129454dc620a9370929310544a4492b843224aa455c80b11554b362d892ccac3b5874b168aa7074e2862b16c3a9078227cab0eca91159e0ed44fc492d8bea24b2b0ac0870c92098aaf3c4f90859577e2ff842c84e7521413955138bd2179c968802b088e14c230ec7152a25186e30d861d0fe9565e1079596aadb150cab655cb8df60c82ad1c3d12b17099cb085581812a02443de55338b7a547425754fb82ee15da265c76f099553260f281dd0375132e0bb84cb0b3e15daa44c65d08fd4f0e2cf84d8a69f01a40fb52d580e65624965c24f2b1512ae06684aa9fdb3fb487082eb21693fb618182ed22993f7627e850322293f4672d823f1bed3f0e36282de9f7f08140ab49d38b0616ea4e8c9d113a617b2595c1ff0412081459d482b8a7a20aa46cc59911ee2362589cb130a7e2caa7d6cbe7022e32ca7cdcf9b0236043c6194f9b97b2045c64a4dc9896a161c8834c5998b2319c62c853b1b913e4e166830e9f0b032ca9a93ec929f202c4a74f6d8cde1fec3524f6b819a1a342574f69812a09e27b0c7db0fc61eca791c80d0e993c1e03d8b729deb083c2064ecf8d1a589a727c1651be5385e29b894d29ae16e2707c2010331381e10595989be708040cd482b9006559a3f3c90b11524c72162c30905ea3a920a4cef502924e843f382c51c963f34248862f01a23f74b2b84811f7d0b160a493a11c0e0b142488fd0858b381c3f381490c5e0b1408480d10922393a162cdf3029214342488e651056052470384251c1e0b147674e0f8b66385c0a68c489c0f37cc3f381490c5e383c26e850d0afa16cc0f181eb1e0e32ac0dd810901a2381c2ac84811c853c1e26e850d0b66381c2c18da49c1f15f43f381492742078c0f5862f1c8e0344084882b03761174707814d2c71381e2d985b10a1a13746d147e7892a0522329c0ef0fcd052631781491cca3bd46f98edd086a194a6edc50d2b6d210e0d88095053253c226dc045024905260a48ef509b61c7e7ac82f11d91136e76e8e0700c63c8c4158ef50bea00fc21688ad25c616c43608ec9042a0bf41818f731f060c94a69823305ba0b6c2ec82ad00420e1423f82231e0e24ac7df414982923c8c4158df30bea00fc21688b311da22dc42188ad11aa205c2da85a709b615f49d08f610882153c2a6800900b2015438f811d040216f447f8f2f098605946ed88269ec34e847b444db829220ac6f985b31ed6136c7b08c4889b716cc2d886bf09b53dae0a48f23105617d401f842d116e210c074811d030a58e479b4149a7423bd47998df31ec23dac7038f231056)) (q (ReplayFast.packedGroup 6 0x40a6827824b047a40a2827d365209d447e88f824f04860924893511fa346447c1239158a347093411f91a2afa317ec2fa9182a51317dc2fe860325115f3e3128236a6cb0904811500ba6ca18043019214a00b5f3c802900709d6402abe7d7cf0a0613b483557cfa0c613bc82e57cd850642fa8e2d1c5050648b2a03d22f0a06433a890d215241a13ec863503da80e40f4890900ea80f5f34a03911caf9b093411f9198af9740f4125900ea35722b445c8476a2c74f042778503241544861268241204141668909059202a09048125121a356458c1239120a35708fc12691aaaf93230423a502fa07e403c141902eaf8f40e48ca823f227d5f1681c913f049a48aabe1c2bb2ec15f0626f84f720d55e163659784af6700f48025755a55a5d52bb5d1bf050644da956d2ad239209fc8a24a73af6629cabaad1bd24060a0c89a5743900e5892a1ac809286a5122afac3512be95aa6b5497552e8529cebba976a869729cc1a54e0f82ca160c707577b9012100aba1d743187129cebbd836314e55efe40486a4a6b34d64866541fa83e1a8aa45c80729155ef610697bb901616fc98f954aaf7320243504da99b5214fc62857b79262511a9ebd57b27ae5d76bae8c4cae674ca4b999396af6b107c20e8468af675dd410281ff17c55ec63ae81630f215ebe3ad81650b12159a42cc7e302f25b1c1cf479190b21e429a4d4a3269252521a5c34b13c55eb63118698af57220c7c957a98dae59e6401853d2cf220aa444c8892b95226e1f586fb068e0b34488888f11365e9eae597a5839a0e02bd1c2a5070a0aaabd0c6d50a86162ca88579f843e0a82bcec3c7175902361ae85410df204bc0464d4d87763532a9ec3dd0fc61f6c2d1978a91270d74a9e488991262222962d2c529295e6e9e285ecaf330eb41d78ca09abf0f1c6af579783ba103abcac5412acd5e4e0fd9791821e2b32bc7c58119315e3610685beae9b0f64ba64d4d875e3532bc5c6830f715e2624c87b8ae9b1a0c9b056e3840e16e4ba696e2af0f06b41085785820e1362221c05b08855e0e3fe9532af030eec1dc8b6aaeff195434c577da65a077419d577b94e60d344dd4c2f98de214c6174acd859a53d21a5cacd06962a2abbcc3ad1a9d46a62c791a8aeef248c44b56c78fe21fbc07f96c6adbb1b0416e4c8f991e35341d68c9c9f5b5b747d65775841a08041038bd8aee7161c6bd56ddadba046c62857718db61b5c629576f9942160c6c05709ae325c22958d2b1159a0d744e34c9187460ee41dd8c90aedb0a9415583d104f55dae61c81fb19355da610f82a4aecf4df43118468aecb03ec957573b83fe0ee4b9d94d10329323e1dc83a3191d024e049809103ed012602480c2ad971fc43f782bb057a5b2a984c7f10fde5d3cb7a9308aec7040c1c382d8aec3197c13b575f859a5412baec53d18915d6e08d8be2aeb304fcb8b833caeaf079c1cf57558a92151c6b85737843e088455d96a715215aee08885910ffa1514b5d55a7ae6e2112962d2c52b4d5d4e095833caea3160c0b292f4aa7b1524b984fff8b1e3ffca9e574f8cbe09d2ba6c901039a4cdc0cb574b825e1be4b8dc54706ba5c6aba4c10f022e3212ba3c5472e355d1636b869eae87150c61953dfa802073408893de94e7271c1a88a72aa57087c10e82212a555d069d88468ae7f0ee4a9f573d91a2229ab9dc1ff07720ffab9cc20b0b7d18661ab8618ae6f059441355f5825a1becafa53db90160d549ed4a318846107c7fc8a3098e30ee41d18c70ae6b0ce419b813b046d5cce0be8276acc31ff4b3057318ffa043c2c796baa7b70ee49ed571583b6103ab78c5912de15c1e226853299f75c1c5fe8cfb1a1d5c1eb83971519ed5cbe3f187db2a914d9e0b183ad26cd59861038545022e162cb30572d91225462b95c6550d095ca610e8221066d5c9e32f8eecae4b4f5439356f7878e5bdab91c44d25ed5aee0fd85bb1206240442493372d76055ab7bc58f0dae5bdc2dd54f5ab3a0ed40b194f4a7b7081c08794010b1a4f4c0e693daae43176c2f08698ae3f1fe436a8724a7ff163408885b927fe0552630c35518c15c761e38c7298c30814630571b822e1b6cafa556f825a081c1a2956e98c3043c1dc8c60ae33108c20f852aae2f088421186cb0bd95c56b838cfb17e52f8636d8be0ae2726c44d985ec947728dc51d85ecae234bdc1b4570f85ea4532a00c545040e0444a0093d2ae1b1d940b68566ae1702d45f9811b17a15c269688530ae0f151c2a18bf8ae0b1afc377472ba6ba048a393c72b0f821c9ab81c38505b15bb603d96ecae0305dc26c55b186a656c2b7fc0db03ed5be636b88032df15bee2ce857891030b3437d830d110221fc0e696fa91030c3443f8881112224f41c087bf0e455bf608d8506adf7221cae556f98b6e5bde4818901127e245c39287c727115b5e29896d70a555bd604c8276ade7081c09696e2ade31e3c42cc85903315bbe36b86e11a6546a68d495a6ace71b5cb3956ed8ffa521ab75c1770b3e15e22d0c5a128b120be41780b2abeb57d439256e990762262b73c8030b7d5b9648188e10a0d5b8ea0085b8adc304fc19e479390061b5c3c956df826a147a3c9c58f29460f1c3c956a1821e045c65840b5821e02d29eed3dd0b793ffe99c85ba909b3ffcb5048478dae1fe4423884d122e250cb39c78d0f8e) (q (ReplayFast.packedGroup 6 0x177c2eb8640911f087cbf0488da5ee4b22444c61d2d225a5243fc70b067121be84391cd22e20a0484f483f81f2136a35cc20504122d3a339c3490456462a0c9c19320f2064484646118432021c40a405b842e016a2e6c50d2b750ff6be48eb8863f1ffc33797f907f905ae35684c680bb0d1c16686fb0eba1fe436b97a52f4e222443f893b129624cc7c9830d2d3a1c8c3c7878d021200f410a84f50be215f418f88952b3a4c641c0837f039e07340e8815f02ce05ac32482832b96226c446888f0d361844126824100ba0474339883e80bb15242a0886f00ba22fc45d88210d721732437ca0f158228e410783d70379017602e88dd10c21ae626186b880bb21bc006826300ba1a4c21d431f8dae1d743fc82cd068e5e9c37d893b0e4621fc186888b04820c7a444c347059a2222bd3c88711225e9abd5c2cd2b3a046cbd58894b08f163c1009510a71b5ce498f977a929b16144a64f1daa8a05d49c68f1d037953ae2c394eab08b077499658438e1214aa3e0c7c10f7e12d428f856711c723c447155a7ab4e055ac1dc3f70d2e1fd2a1fc201287d05fe0bf983aa9ef53dc3c7584186ce3bd2c1ec18128ee135cc1e583f830260f63bb839ab07705ec0155477830251dac1cc59d0ae51dbe3b787730bd960de2a98d9eb06b0054013812095e3004457840038b5e16ac00148c789fa3f6a2cad825031e231c47c8594b06722ecae8583180766094460842ab05f16bc2d5808f0ca211e2c10d829304260aa46dc28d11b5000e45e8817118a22b42398003085560962d785ab304960b627e982b8b5616a43c18592b05316bc2d5864708e157462d785ad2ba1609e476854cb04b022423958238b5616b407784c2b04322e447a579b81fa00aa218c41d08625e6a132c0530879022e971808b04ca059c40a57d18b465f42c0fc80f081560763238476b0371a342c69634a34708648d1543b841a50eac0cc3f50e161fd2c0bc7110a6154a61c69528b013602416158158d8a0b6ac09d813160e1b6c59c58138dc21b5c580581180f62132361c6c70d861fd2c07c4e722d160362759176b0171d04a70580981ae09e2c03c6210471601635e86bb0fe941c63a09070b00707f41e480ab033560063b6839e8f171d6c2c2878aa9fb07f4a7e57ff84120e94200550f8ffa162c370875d2837543c2db4f7381aa506a7b8cf731ee207dabfec69304562502bfdc7070e0a17b2bfcc7c90f1950b61af942ca88b0824a2257f7841201eca22d44501c950b603d9569285a4c72bf8c63d2fe15fd63b587670fc2154c79186e72dae111499857f3845642eab9cc8072e715fc631f9330afdf20343d957ed8c722004065932510ea4c8abf5c8012e72240c482893f12461c843e686a6afd30d8c98e57e78dca3c8a191c22b06455f963848530a33348bc91a84f1242936a66d491990496091488e57e38c4e1fd2951c4e509fa4a8abf0c21d05915f7e1049158afbb108420e84a2a94b529419e57db875e0eec6a255ef84121002a03c6092bde1a12896c6bf09a54486896940722414f869f0920f246a140c86857d989fe482abebc5cf0bb21a126d4d1f11b5244cabead20b0ab24822be9d20f244a13b486857d187ba1a0c3dd57b58cae1a12444c1c7038a2222bd2c8a3113e222c44897a506415d9e111912aad5f04fc30e92f72d225abaa34c0a1054d05260a48f3a87fb2024a3483fcaebb18142ec8657269a1902b1ac8072c69064e0c7819321895d661af8349183d350e6498d43076a35aaba1c2bb23495b0e40387fd1b15579e2c6857f193100c601895e6acaf17ecb2b5443841a510a8d0c57f234141ce32f9072ad4b180cbe84e2583663892a3dc69328f5592601a96488b431dac2d056958e2a5b0ab48c62b2d4956a609c95a8aab31dccaac554587aa551221fc5ab087d14662d78518831716bc0c5537daf6a4df2b2ed7b52ecd55eeba196cea333466411e9142aae755cc89f4da98482462a682cd052d225a525ddc8030b752c4e01d8bbb08552c2e6d48db693c32c2c58989e0961755ec4ec8541161555ee2a4853d13a14b0eabd975ca5834b0481592c30502425a9e0cbf319ee14fc679512da24213dc27c90d697eb14dc2a28bf4945f17b4b898a3b0a7e28ba24fc49f0555421e843828f051244b2843d087050641fa935d75925ed21a64348252a21b257487d84f909be44326d3cda71b69469e93591a70482457a915d13f245609048ca53599ae232542c18d6ea4c744fc9178309219d469603197ce91ef23dc458515da34a45741209262a2c7458c9ac93c0a84342541209080a36b46d490053e1a7c2435c27e90c6a7c3140427f9214a36b44d4120918ca24b0d846335019a0324494126823f23694d963128234a2ff45fcbbd4da79b4e313c8dbc53718ad369e2a28da6a0ab469c82a823f22bd468e32893e11255461640394210d4944a6894977aa3073fe42aa50738c4a5972815d2c105064b0a814d03f049a451280ed01d236e460c11f9072a03b40a480e8241205540a61269028a2ff24c4bdc5159a88e44a649897bea0df138c27a92a0a0d713ec27984e1220d409e27e84e520d540668139019048241ba893d07d2152063c8a0405b80b64eea892d17f048e449288fc21f0545413e2ff9184a05344a41239182a0430924810501b893e1eca806d11f2052406c80682452025) (ReplayFast.packedGroup 6 0x107c211812d025e43c2c30c5350a7e5c64577585fa5724fc287ac41d0842128c334956aa1e329e47fc8aeea1df00a400b90f521e22c1c87783c5018228b2877d0ef15f5617609281bca1df179c2ea90f10de22c1ca858af50b0249bc2c08029002e108421191610612049487750f18bce175487886ef0f76126cc2d514d860a4532878d50b15ea179c014801721e229e416e9545152e0b344e78125068a06f41078ab715f60e8c45595512631616e014801721eb04940e050f1939e5ad455b841f08463fe4577812f132e2bec29f942ca1df43bc87a855921e16166b259343020604a2c2bc367081561561b3870b0672077420846c78d8e134ac29c3a92f4161460098011034a060a8a9d153060a438a8a9d15321720bbc855515385da0c1c8a947a78fea15c4c28479b8f4e1e6c3fa58518d8613629b5d69f071e4daac27d5dd09456136100858327b9517e2c7820128bd57eea4c8368888b107c22295fb2a915bfe32a86570fe9024e04996fe91270f1c44954f9a9f2103ac25c7db058549ae222871524d561263048e66a16b444c85a82f321c16106340867d0bd9609eb50811b17c94b163fe858f25895fe6a9484070fe95e6e08392f6af1745ac8ba84ed2169371e2a28dc6a2ef45dc8b6578382725522b7bc755101a1bc2b52c6bf09b14a263f487db0ea945c694496a522e217c48b756e78dca1b9c2f656e187ae4e1aa0ac81129014ea627c84fb24c945ee1e38d50a207203ca0a50ffa20613cc87f50a39582428c27590a6a2ef45dc85a917b01fa4ea28bbc4df09e245dc07e90b6ab1b1dec37646278c4e1c2422455498e1214baa6bc65b29ad53e60ef82c6899f107c22281390a5e133c2f640b7816e2bc2619c05b1865535e2e3827501320b1aa5dd34325fd52b610085830b79249e10596e68d43249c3504947928e45141459096a9331c54b70546fa3c60bc486b5441a476426414491caa6df0ebc16695192b1a541225fc0530836205c40a84bf2b75223644693b8a6c3609c45f535584724b9403387bca1b70bcc182830921b5438e87182f106064922871d0f905d6438a961c4b50f9253aa92dc5390e510a1e143867711924dba0cdc163076a066a7f2c80f07b655227abc5d10bc21bc2762c77b07c13a166489799190d21ae044886a9ccf1afc37841ef89fa58ca0f0c3f307ea399c7f281e12b8a3d5a0f0cec503de07cc0f081e905ca575c7b84e679d8a0fcc1fa830905e63a14a8a8f569be716cca5d4c518d8a0b824e6c12327c1272e1b992fe91bf03e409240e7808a5e6a070c0e10392039a440c3ed025a213a380c5bb0a12237c48046ff8ffe05942c48e668dbf0334ad64569819a53e47b5431d8b7a535c2b442958446403a02dcc4f189a1b7c5f9805b17ba2d240fe880711021bfc3809355014252b4604946d1852016c5ee885318a60eb436f8bf311020a54628881108160c741b382cd1831220602d8bdd07b20f2c629885318511c065a486df17e6016c5ee81fd0dfe4d547c2890118124cdca368c2902c60eb46f946ff852a3144408805b17ba163c37f8c528dbf2d2402d8bdd04fa02ac3808c09189a51e47c28c5321d61b7a380cb4900b62f743808c5328f23132380cc4d052a3144408805b17ba0fc44e589cf0e0215f42c18c4b0b621dac44087b30dce1b949c187f50e125fec23d96d09103016c5ee8b49015619a4a4c47019692016c5ee83c328e90a565a48c4f189a18e43808c4f0c722d2414a8bf300b62f74626947918a6203c055857d0b06312ca4c876b0cd21ecc3dc86cd07420f3cbf58c290a6a4b0c1ad82231102306430e84351882033499a46df985215f42c183cf28de312a14acc4f0dbe314c407829500b62f745a48639189a1bfc380cecf18811bfe2be858318961dacbc546df8ff21dec14a871700b62f745a481fd06b65dc41e386ed24aa0dbc626858f2dee1b7c29a92c318521874a368c41086a302406686932f050a561ec83cb18a60a5461446df80b6214c5ee437f8eda4d8218ec05b17ba31345a48683063a15f42c193610ed6312a18ec16327da510447f80a111220a9c12a837c861b0f64c0f429580b62f744298c4c84bf0bd48a3425dafae4ed20e2ce59058a3b6a02dd35d18a6496c628820f1022565c5f9932d067e104460c92c718524fc41d082cd0eba088c14a825d04be31041bf8381039e07340e281671692313c2d782cd139a1fec337868d2b0a4e74494892f124a02a4441888b11a256bc186831d1ed61bfc38086df00b50dfe9ae8c5324b63144408959717e6310444b8923189e1a347b64295a6ba314c92d8c51041e2044acb8bf3082230649638c2927e20e84166875d04460dfc44b8873052a19bc62757ed8b9e176c37857e1878a4d5aa4cd4991881507ea0f93eca4b7496c5f9935d18a61b5c38b86ed2f93088c8a3525b96920f5c38b935d18a6496ca368c290dda1b5c1d79204af4f0ebc02e525b841e313c604868f189a565c3ec86392fda589c92d8c190afa14d4961951b2d5d5ad64089840ab9708ac065868f128251fc07254e3847a08fc8195021a042462aa40c3670e161d5292dc68f24b3201cb129738a39b201ca589738a1d707f4a4050a5af0a3fe284fc4b52b1d421e0ac820529c5413e2fa904e9583137c27b90a49473496492d84ed21d5283e1b096b491bb17642e886409137))))) (q (q (q (ReplayFast.packedGroup 6 0x102c0ed83a1079e1ec43cf857b04f24b0451f8a3514765c4c4038165021e61324aac98f101e0f6420781dd061a0cfca36851b0bd607f42be85e70baa178c2ee841f08462664050859d12aa16a44bc80cd1356275c4ef805b137e385c3b288070d1a4fb41f5897c935726ac57a8aff152e618cc308165100e0fac97a49ab82221514b71495583fa2b8454f89db15f616bc06683eb02c6261c4aa94d89333263c1ec86830555261e20f8423025a04bc4c1ca851ff22c324bec9d111fe14cc37a886492f3107c2118a9515c22b744e48ad71c2e04442a28ad92de63fe453b45eb934226942f589790402264c2be868d100e16f44808907266e43d44d3898312fa26ac4c383c308461084a3b899d02ca08042be8998935708042be8163076226660cc8997022225d24c1c811132616bc20f842328da261c4ba83eb02c626ac48786f52902615c207898303ba1c0c2998998a9030e84a9353c993063fe44cc49ab8842108c3ac875d0eca26ac4ce880f07b25c542bd50f58afa17ac4bc89930d1a18e4b1a45eb932616bc2be8421084617ac4c183ed21ea269c40186fb134a1a34c2d88ff10ca1d64b03899d0eb6168c4d550f59022168c2ea80250bc6565c96393f112fa1a1413c81b7258117ae10785eb0822269a2f5c41f08463fe44cc86f90a7a200c1ad89a50c72599c2db451b931e146c4d293c9134243d44c194810a6a265c4ba85eb2d9a240499b88110822615c0ed820f0742542c4bc899d0222383aa40c41f084643d44c18ff913324f244c989a51342201c408868d290218bc4ba82070a7e5894b6750f5934a4f244ba89a1025a0d3c4ba8811100e081cc2e90f526ba565c96393f1133a26ac4be898707421d942c09576b0bb25d44bc9401132d616eb4c8974a793616c4cb89a70bce00a42ea841d002e108c37781252791616e4cb89a10bd716342bf897921ea267228dc98f0bd6146aba0d741165a201c59957419002200c59454cf939256144ef501daf4e2a1280cd2d32b292af680e90190f124162500c20f07b64e5242ad243059117ae2f5935d21ea083c2f38029003e17542ee801710aa08e420886e91579215642a80252b2617542f1935d0d0a17ac87a85e7083a108437894cf140206c425154cf83ce083c014801730b917aea67833f0d9a4d7442a90f5005200942f1841d002e107c211981310220d9c96381250bd609e4ac982c303da1fa429993e1152e2bd453c8b0726de2bbaa67d35d041e4cb44089812957b0494500c41d0842108c9f09221246a489c2ac8af490ab03041eb985a8a37263c01280170a360284061946d1402533c42a97412fba2af4583841d08464ec44f3807b20c15f762f385d50de15d062f3801f0baa177440786832e9a0c341ec840f0fc61eec0ef82c704720d9c3774abdb0e22cc242acabd10a9533ec3d829930cd21560fe885503362a7ca9c8a9490ab07f442a933710722404a5194cf15c14b16166959c9403280428d4ad193e23fe45034a018142280450a868d083a107c50888072b2a20e441d8905125e5ce435385350c5e5d0228dd7dd30de146c50d8a010cd2285434687fb0d4a24bc4838a11041624542de451b83fa61bcbee86690baa178c342946d258a0a6cc338ad130e6146ac33c4210846542c2b981e70fc61ef228dc1fd083e108c5708b31153e16bc066868d0ff60fac0b186a5125e249446881d92b5e3dac09586f50a36619a962d87b258961cec398a9515da2b741da956aa58b07f41508255258961ee21084232a1615cc0ed98798fae103a962d879258a61cc59b8853154561ce3469872a58b2a5457683b5258961e65988abd078e47fac39d1850b1e61c62c18b24b0df5f74341986f0bce00a4c3887ad2cfe61ccc3c8a3530f6477491a82f3228161ee2c38a2cb0f302acc3bd09930eb4224179907cb0e7108421189eb1416088c8a0913b0ab244f2c38d7dd0d06203c20e86690bba107cc0f840f276207e40ef98730f6e4cac234853530ea61c45008a1530da2842c38c0ab30e161d62f385d50bc617745148a3f30da28eac38d871212561ce01285e30fc61db413c87bcb0e300a400b811f032561be21084232c1561b6346948aae3302ac111907c95a32a8c59b885316512b1e1668a1b0052005c4f3811f021e4302561c80f079e5c549cb4abd957a16242c78b1a957b28442c08a0a922b24542c8858f15f52456502858b14212336a2b88cd12292ade2a98ab18e125c624fec2912b29271e08d86e12de1263e5588ac7131e2adc56889c713fa2b0a55bc98f138e2b1c55880cd158660e455e820b01ca20e448293ed0afe2adac1cc42108461dacc1c4e078b3e43d24fec0cd0416039441c890527da381ca51857d157a43d44fe49c7931e01ec4e3586ba5324a0427592a4b0d3030425158678a662c32bffc25728fd43d60bb950aa1df281457d986921de05dc57a8175152e265c10597ff156e4d7458383af21e95ffe877899730ca61a4bee817715ea05d454b815f30d65ffc3418b06afff202c10585ab152e0fac51697ff114e619c0ec586b841a0ea487a5869a1de05d454b8afb30d22adc4cb880b014261940608a2d074a51caa3fd59528fe52d2c34d0ef132e619457d8175152e0fac0bb8af502be082c05085ab2a62618c02d5867b0c6273ac32c0cd15ad61862a4853f30c22c043848aeeb0c7) (ReplayFast.packedGroup 6 0x240499b8e0f2792407a4d7c33f15621b5c1ae89db2dc226bc1e398470eba1d6c4bc4fbf825e3efa4ddc5e70baa178c2ee841f08461be437d89d11ff226eaa0cd1bb22660a048455409841650224c1c41f08461be437d8982961316b42d58b08a7c7033457049798842108c4bc53c9876a4f8a53bc41f084629dc7fc8ad8a77f107c21193c882d305a4a09482b90062ac420f84230e4a20ac4f5c6fb13d5297620f842314923fe452e4ad1883e108c37c86fb15a13b4e3498ed2a7632c247fc8a80a7132ac4c23951125eb081c4d752eda6ba263a962d67f2729471634691588aa315444758428a35713dc905509d87d20fbc02e8a62a0cf2c6ca3b8a9ea0cb202435350438d1a2b82558d09d0a6a419c558904313b641944f15043a086618457d518b8782549ca689560a22720449f8510d8b46284287ac07b2b95427684e8afb30c2273a84ec5370a76276a833c5e70baa178c2ee8aef161a15144e850658a86273a828c68f15c9410e29a8ab10a8e15145964a2d8742265c57f9475287a28b41ec898ea05708fc818501f954a51dc5905019a38a44fa809c1eb0fe93d1602086031e893fde851909c9e8b3d14b3b4e1f8e160cda58bc05d14b12b1e0ba839695474064b9c44c98b5a16ac2644a8f8052005c0934a8ba762007a522c185023d2906408840a803f107420f8469207244fc00f85dd049208fc8f691951482534c8ed4a418bba4cac51dc2f3245d28d63468ae894634c3c2164a298fc21f5c3a84651811e19448d54a21883a108c87d9283140f444c276929c93d72a3c7fc8b1693af028428dc66920550c4e29a910c811b058c1da875d138d01764c7851b00ba023418989d68bd70f34c2f4409a1b6438a189c3130bce00a416e85eb0afa27ac2d180c1081127ae2f589eb07ae539a4f5c5e70b460c4c01482dd0afa10262f385d50de2005c01493b108120494c0849d78bd6179c189802905ba007c2ee82390686275c6d4918b22661194a7149d7802e00a42ee89af2762047c03d903d265621324d5c0c32581214610194d4852b200414a408d80ba263c046851a852b033434686392831056e31c9626811b17ac2be85d5004a178c046815b135e0a5442881b7079a0f5c13c89b312ab1a149604899865a08e2428c5e70baa21444d989bb06ce279c4f186eb078a1b5c111916690a3083ca36840f1022276c105889910a22a2244cc20b27da240448b8851151e29bc545875d075e4e22428c33f0bce17542f185dd083e108c7fc89d113ce5ea44f142958baa178cb70868505291e7e10591848813179c2ea85e30bba5c4c4f389df2fc2276a14ac0250bc64e1c0db83cd04f24b044d9415b811a4d744d7408d8bd602340ad93b108121e7c1b382948f3f005c0148a01023e01ec1ac900120260c0c18490490f5e4142204d35d142d056e04685eb040615f420f8423052a3fe49ae8a0706ba04bc2a0807b02b621244818bbb14210a569ae89f0811b17ac2f385d508120a5438b86eb0f3e0d7438b93b1011a28841b7807b0446404a046c07b0dae107c2108e1f20ce419480f82150446104c5148a31094a02323cfc35d0406107c2118aed151e03347fc8b17025e150403d815b286e212a14ac4090bd64ec403d8359052a179c01489eb144229041b396b5202606d41e6900105be0bc482144098bce00a4a3682df0afa17ac2049855083e108c7fc82030f3e2aa454c8aa50dae04bc37c807b06b24bb454f479f8bce1754014946d05be15f420498550dd64ec43cf8a1716724efc1eb83af20b6411417990148f3f179c2ea802928da0b7c2be85eb081261543758017083e108c7fc879f024a26aa3cfc35d0afa0ebc3ae87f90dae4e244a8893f0f3e5e54503479f87ae4812204c9f1151e29bc107959707ae0ebc2048a8510220cfc54585492df101764c7851b0bd615f42f38029002e107c211818503fa1e7c4aa946d00ba226416f811f1356275c53b8a6f0b5e03341d7810f07d6058c3ae819910a2215c4138953025604bc9c48a7d15161c2429949d78bce00a416f85d530aa4ec4375807b002e0614014811f0bce0b7c42649ab8bce1754547985527621bacc08499980f640d244cc05d12aa51b42f580290bce0c4c170818511322b1c554489991320f1c1a28a9f2d762a5a44cc1fd0afa5e4202ec5eb00ba03344e4405d92aa51b42f5805d1376279c0c285e70052175400b82df023e61544f186eb0dae51bc8a3405d913251b402e8163137d22662d789c880bb51b41f681fd13ce26fc1da805d03b22264962405d8bce17542f185dd083e108c095813513a214cc384805d13c525f63f482c292ab17ac4aa8a450bce17542f185dd147628a406681fd2946241441c80e500f626ca4bcc9d728ee26fa4aac5eb030a009400b80c32e311e7e0c2898f0a3617ac012801712aa030c4bc80ab27621e7c4ed807b1fe91e7e2f58185004a005c061879f12f24ec405581fd0afa26641b397410b7a240448293371072248ca1989ab079e0f0c4be49ab83fa2a8c54a94512a81266640785e70052007c01285e30bba0b7411c8ac3290a09e40ef92c10f62103a4bcc5eb0bba178c2ea85e7147607f42be89788f3f0614012801701861e7a4bec0ab28ea3fdc03d89de92f3179c2ea85e30bba28a451f9713019a53bc9f6479f901e179c2ea80250bc617742108423265a)) (q (ReplayFast.packedGroup 6 0x1c6425386d50ff220ac44085af0bce1754374834d083e10842118a9f213a260ca3b8b1b0b0a1e2c487894b13c6129437b8497252d1df64158719069a1084211877d0b0a419a3bec77d0e32129c36a87f9105622042d7834d156210842118a9f213a260ca3b8b1b0eb61e3c4a8894b127e278cb8f869314c60d5c02e477d8e32129c41588810b5e1df44868915213a2a144718b28922b107c2119182921f4a3424b928e90572ac425387191056162c36e890b1152240c49f9813069a179c01484210846407c4c7890f05ba24545379477150256942f589f0922b1bec1a3971e921f107c2118ff90e32179c2ea86e9156200a400b8555024a2882415d8130e320d342538ab10842108c5549477164a15fc36e8903127e20ac1ae89e691031c6425388810daa2bb2486cab11515220638c834d094e2ac4210842315da2a5457087f928ee16a42c586dd15ba240c47f8901120e1d6c472893f11de245c3c5888114ee1be425a851f039a504a440c7f915620fb437d8721121e1a6c572471995ae1d8c583842308420d3454b947715ea1d6c2d584a70ff21c645588afb0b021b7447f890b115221943498a59203e0172427c8632cb51d8e1f483ef162d1bde20e8421084649d494884eb25291b7640185b68c6309dca6244b7883e108c54c8ff914dd0dde3f087b6869b22043ae8763094e0d345088a05122a1b541d79388869b24341a68881094e0ddc4c997a714f10dde25388810ff21d742f385d5096e1ba41ba8ab1005200942f186d50b1625344c9805d05c209ec92791cf06ee506a1a6c57d094e22043fc875d07d62ac44c986310e322bec53c85a9069918c62be859f109e264c25388810ff20fac558841f084624342d4894d00ba18c437a86fb0dba14cc524816d025626ec10385bb11fe209c54480cb0ded18c62be89690b521fe43ae863092d3253402e897120a229424a6c75d041a614a486c881094e264c80e48e393061fe45589043121a24fcb8f835113b5213e4c98881094e2ac44ce8969161a260c58d8a85109e238c4a649699102129c4c9899d12d25e9c53e499d9612129c44087f90eba0fac558871915f629e41a6cad7133a229c487869314b201741d4834c933b241c2db4993883e108c7fc8ab10aaa2a2a4b4c881094e0ebc8d0875d2f42082c4ce4881896e2cc425b87631436220425389eb160e0fac2d4880313262c942bf896911fe2194576868d166d264e25b87631c0e286a1a6c34d115525a64ac820713cd220621084230eb21d94b038b248ec712dc2538ab10ec62c1c4408b31100608044b448818b1a2cc23b1c185122a1d8c4e787630e320ed425387f90eba058c1f581fb30c6220452c8ad70b5e3b4a440c4a7156201741b193e715f51d8e20e83b5094e1b542f385d5096e1ba42118029030a005c09092670ff21d743c7895310ae254449f816306ea2ac41f29527135e26ec39244b7b07212da3b0c41d08421a0cc344719894e107c2118718896f129c558841f08465d0425b8aff16522c7c8d0857f16223fe454487610b6e240c49f876300ba299c3498ae48ec71bec558834d27ce1c941d283a70d9a28fcbe88a148ec3107c21191a116223fe454486fb0eca16a42bf863187d62ac443288ff0b6d12deba084a7096e2bd458d8add0b521b741f58ab10d1a220443287610ec618c4505896b840216344b4d3d312024cdc9b346318d1a25ac3bd92ed15625e3448588a9120a248c10684130802522c35383a50c6218d631a930c91032ac447f93d32f1a4bb450544b7ae820fac253841f084616ac3b2816d096e260c57d9043121e239c4408a851ff22c3425a958f13b522062d597412086129c4c1891113424f8c4ed82031101213e25a96de896f5d0425b86f68e331be437d90f08def1d942d583eb094e265c8d093bf0df61bdc43288ff30b51bde3468992896f05b43b285ab07d6129c558820b2e7223fc25b86f91c2e1bda25bcab12e7223fc2d584a7083e108c25b8aef1ff229e437d86f790ca1a3456b44b795625ce447f88ef041616ac3bd857f063a159c25b884f12d21bdc37d88650d1a2b6237bcab12e72241449188ff0416104c50b88650d4a589c37b86470c6a1c64986938d239a017452e484f95625ce448588ff0416107c21189a7142e219437a85330256213c0668a76942f1a3453b49a795625ce447f820b0df62194346868f14a201741a6938c92e31a343498a668dbb107c21186f90df64ec2253cb2d16665d0436e84a712e11bf637e95ba894f2cb436e8b33146a242c45489051072129c5908b0100ba2ba44d3820d0afe5dec0669627049e03924b8ca6b134e209610594a08dbb2cb458084a7164215fcba08ab10b6d129e2538e07142d129e5808b2d30722ce42c58423084251dc552875d0aae2ccc51a974112e22ac4209841d083e08049e983b502c623fc480951123523ffc44888cb266e1b74368866b292a4f24545808709de140c230927b24e649c457484a7104951460b189c69c1f043c70747e78fce5e32a1bca01131d274e40189d2a5630cfcc0f4f0b867e280495841979006274c48093370402160c0b28f0b05f2065a4f5c41f08461be44f55433879a2b1a8e6c20b2399407e1dd83571155278e210842310ca56bc3ad9066935f2ac42108423067e4ac44d789e32dc22cb450b87fd040e0f1c2c7810f0b76) (q (ReplayFast.packedGroup 6 0xf5c1668a1d14ca1a14337924105fe454237bc2210686088c8a446e984461594525822106ce291c326c2cd226118d63168631a6ba27b2316c9b5030a009c00a810f023e42a411082f32181178e08789b48bbb0e5c0ed987907311596110821f286627b42f485d70aca4ca41cb8a6d03b6079c0f583c70bba178c37885e78442438c8b345e387e2005497545dd93da0f1c1108027002a26d408f810f0bab436c8574565879e29b4110821f286627b42f480270bae005452a86f1024e046c370946f21710d2e0c0834a8a6718e4299429782da1d941c1829710e6225a299c20d0d1a007a28ec53f1f7d12ee397873b0fe912de89f84e32279129e30185f5228512963f487db0e9911d6383862c886f00fc077906908590c4e87d895d0626281a211d2b52409107e27b84e124f1107627984f109ba49fa209c5870b2216346e7419383264f921a6c20103fe07f45d3434b8442087c3bb839e864707fc0fe898a80bb052c0a7903880532cac1fd401f901258a200bc017069a2ac41a58b0d15f6276c097811713424f8c1018157109620e4428401795622a2c00b807308c210dc02e93e92079005e5588a8b069a007c014841d002e108c23181250646273c802874320964134276900086470c8c403834d1562521ca61811730c50c8e4d2841315620d2c20f834d16222ca44ef8703026a50b4ab4805d108a299c44383228827104c5444437869a2ac4210441f93be01ec4d244138826007c558841f06ce263c2118ff9069a277c5888b2915fe04bc08b880b2b41108640587e68827277c20f84231ff22c440978413040a0d345588b2910165a0457f4413803e263c408805d27d2611403e43518b1a4d9a1a6c3591562276c4ba820b13be201cb9c89051072248c1a689b3239a26dc02e89c9299e27f4bdd434d86b2273c19f8029083a005c211834d131e0c3409297dd22c50d36558835913b6082cbdd8359139e178c2ee834b0baa179c4e88029002e108c09283a305f225e425a90cc86972adc00f4197819a12ea099d4e3204104863f187b680fb1c2c19d40258ffa16ea00fc4a700fa065c00f83630265007e2118421032e51dc00f807d004a081c253880315620d2c5028ad102422f844ac434b832e007c25283d50696168c877434b832e1294aa28ab10bce00a42ea8017083e108c377812505ba460c5104197803e01f40128207094e12941a68ab1152e27d40cb9839153615fc4ac890310925a0c03e84a5094e0cfc1b19436803f129c012880300fa12941a68ab1003e2a5c9e9983912062a6c472819728020d4484f84b6832f01f41a6812d025e12da00fc4a50eda108c2109477094e0094401807d1562107c0cb836306964f7ca00812b151615541d085330fb2007a1a5c4a700fa0fa4012880315622bd4c31975130ca265a0cbc4a50eda108c2109477094e0094401807d156201744c7880f079e04cc00f876315ea618c52c975101aa2b5a00fc4a7004a200c03e84a51562107c21193d3120624fca0094c1025601cc00f85550a661bd439286cd0f6e125c3da4133894a263c1e792b0804b01f425284a715622bec84e898730722c6c4d0820327c600941ae8132804b065c02e834d153e129401285e3142244343b08630832f268403e8203130e129c4c18afb100a0d8cba341338b561ba203ec34d137e276c252807d0b461d8401285e3298a09dc02e8ab102663c2c2884133894a01f42d18133069a15fc4bc4133830a12941a68a9707aa43ba03ec4a5307201f40908af5140a160c57d4121824215fc2c68a0a824328442c38b1a80fb1294c1c84a700fa04844ed8ab1100625649e992f48243129c5588af5140a274c57d407d939e048403e84b5069a25e2090c133120624fc25389db1006129455885e70baa178c2ee841f08460482099c34d137d01f61a689bf120624fc25284a71562179c2ea85e30bba107c211807d13b6200c090c9d113763fe40908725067e0d2c1e7981e824304844e7407d91fe23bc481893f11c223942529839094e2ac420986f90a3a01f457d896d14222c6c4ad94eb0c9a1efc3af81330e42141c28286130bea00fc9fe413395f6048636d84a680fb129c252983900fa2bd450586db094a60e457a890311c22ac4b7e407d894e200c558890311ca1be428f81cd11fe23bc0148017084615942b3864d0ebe1bdc0cb84370a0601f438e812108c2049c88441219562108c00f8465253501f628184a70db22ac448188e50df2147c099851d127e00a420e80170846496c309807d024243ea03ec4a50ef6104c2118463151e441c8038497093200d403e892d221641ec456965310c602ac4b144379562142c20e84230aaa49da0cbc8ff11de2ac448188e5094e1be428f81cd0ace1d7c2b2864d0a3a241441c893f094a1dec209841d0846259c4cb8a05032e49e493b8461145a125c57f927b15ae497493e861313fa18d20cbc967094e200c37c8ab1082617fc21388ad1172218c30984370e5211d404481968def23fc4778ab11206239425386f90a3e07342b3875f0aca1934401851d127e104c39086130dee259c38c85f5109d1c662f385d5083a108c377927e8def2ac425386f9120624fc40188e50a3a1c8430988ff11de147c0e685670ebe159432688e10826141c282803f0bea10ac45688630236258a374c1112b4d12964158b310efa) (ReplayFast.packedGroup 6 0x87410f82c9127a028424c849b090e245449495ab05821f8c06281e701c615e441c89050efa4fb249ec2c9127a245410f83d9054124f616480eb100e098c105821d043e245415083d72ed256ac1608669092e121434387e3018a079c8c286a50af224bc41d8851178124c631786a7125e26c441d8850922b005c13185350bd2175c2f2821d0bbe087c16081ed111e226c22797e5145d223e00e821d002a01fc81e4845843a087cc2542c98bae179413e826305921a14075880704160884011821d043e005496080a10186126424394332b560b043f486870fc60314a95939d28b2038c3378833154e2c8cb968a8c8e43201c34694172b290b2613183f7043a177c10f8721108a083c7f285a307b60b22422c72104fa008c10f801513551c860758807041614d4334849b092e121448a872113fe51d42c68ad48e43201c2d482630442087410f943307b628042d08a932486070495b833f15b60fac44794a502121d943438a75298e1a9437d8925108a2b9c4488720922b124c2428669019a1a34ac294fd125e249441d88d1112221449bd8f6b00e610d4234889b135a1c86110821f28660f6c2d096b513aa26f4a8c89b881d70c544c589a3122a25ec2eb85e5043e24c44aa8315131624544bd89310e42179c403826313221a3433486a5125e241c2428915043a0f6c3ce8977295a266c07596fa92630c544c5891512f6008c10f80150186126c498975485931eec50087e50fc64cac164905903ce53940de493187b626a411191450cde268a48ac263043a087ca3695ab058226143ed81df081e565c1ec897710a626a221fc62f0d4d0c56405820d04c6087410f95ab05821fa434387e3018a079c0f6952b2a96229c452883b12460c540728073122a2b8c5438349087d245610e86a70c5e40f218ac2632b561fa4a95821f043a0b040f380c50fc61a1c4c889a3062a2602486c2a309365e7a18ac221043e0e7c4c2820d121a26a418a8977122a24a44bd866f22b124a60609768922b19a424b84852ad615e44cd490da9be552c45388d1095a11ac48696fb1335243e47b8426921b15fc4ca48558b16265218ac75d041a0fb42d481632946163c47f943b1122209c18a8380895f087410f85a32a7a030442a443f90160fa4455943b2936229c2be853511a212bc256843508d614c42bc8b0f163a1c0c09a843e8633088410e821f2b560b043f1975715410c5e1bd831706324eba471c5432db5225ec0083de91031bd419e4873957e270c29f8ab8909f0334a224845925e20ec4948849040601eca2788509057201c41583a713fe033419a89ac9057201c54980cd066a26f2402c98b130a0e9c4bb47e78fce20141d78ace900b44a41d4868d15d51f9e5498a910d1a44a23c6c58f29bd1e2ebdc89312c451df63be8b19141a161c57c477d8efa28242bf8a028efb160c2c68af28ec70ea45114761944e0e94549471d947a2b141d28aa08c9f088410f83970732079c3f1888e8c6b007400a807e8bc708248e2433586be5fda131ca650e3a178c19a8a4d0c6a0fec452892304c619a4527868d2f7d098e1318a1d0c9e1c8610f92c08c9f298419a8a4d12fe178c31a871d07f6229c41d80a12b2a293a31ac335149a08144da462d85e206522f3c21f2aa9178e1318a1d066a0edc5264159821e01ec0ac437d8cd25da2131c62d0bce098cbe889ec861749bc8b082f3248d098e2f18335149a0ee40ff8a6510121c741ff88a51246227c44888a31106179c38c8a4b02c61dec13e86352e760e04185830f06fa1f243278601010e098c97189191d5e5efa38cc221043e0f4c9944635859a291c5308221043a526452d8335149a0ee40ff8a6510121c741ff88a3109214744da45e78c5a0cd45268a6d0e3227b41e08635114e227c42b88910ec2297c1a58a4b07c65674390810905ea179a3b0c335149a05942c4918b13691c8619a8a4d078207fc0b1819501425e7a38ec335149a0d544da471994da0cd4526863114960ea44bf8a61287a162c52a46eb81825e7a316c62d0dd317a42eb86f08c6b0cd45269561136918c6110821f07a22b1a316ca650c6227b42b283d30f5a292c0b18335149a18b440489b50c6a0284bb44635866a29340ff810f032a4cdc450955e8c630f742b2462d866a2934110821f07424ca41d18a4a866b18d450e833514da0f642b2c21f0d060a8a19ac635143a0cd452386310c5a159452585e90442175c3bd86e913da0f5c16686f124911ba63748335148e0d144da46e9866a291c318862d0aca292cbd58a548c6b0cd45238565149618d43748335148e1594525836f0c690cd631685e90bae0cd41b387190dd61c74be48a1c8e3b18c419a836714d21c6453687f90c5a1594525875d067e088410e949914b61be44da85412d3a24f448b878d0cd204bc88f83d72ed227b405094308e3326d410e833506ce18c431685e9003a005438c8a1d07b225fc03f807b20b2538482d4719936a009c00a822326ba27b408f810f21510cd6110821d066e0cd43ec98448def1fec337878c8c6b0b3437b462d8c5a18c62b28a4b075a0ebc3188a6c82a7080c03d81528c5b15945258221003a005431689ed0c6a29b436b8a6912fe1c641b386e9148e26d403f8a1d059a01ec1eb90448e3318d453686d714d218b44f686cd0aca292c11085d70bca087470f923d148e)))) (q (q (ReplayFast.packedGroup 6 0x83435c471d84125dea37fc7052fcd1bae40596c28d43005c15680eb27d519c63fc96728c9f0ed4bd8464d84024f7231ac7fd2351179e0fd93fe8bcb197c9844565878e5cc21fec2992d61086610c95f6874b200cabc437b8e1e4bf21bcc4fb20dd0c661d19798862f07fcb9f425b826644748998243201d096617891dc845717ec338401d874a00749ae821f121a0c64115825b04b203ac1f78221043a087c4bd8a3d144a032c34782091012511c8de918d1e36227c1bc837b104e0c5c432812b1102287a12dc259063203ac10f94bc84b30c64110821f003a4ca407589850aca288c55085e5152244d4baa85e7237a082433484a1091e096c12c91c523ee0ff48fc4631a10a09fc83e4319874a00749ae83188bcb00749ae83a486331794110821f003a4ca40758631130a2a84104868f076e0d4c51183192ef518c61d185e5874a088410f801d26522a441d586eb1449177eaa59341056d0e961d2801d0d06447c1d2c3a50442087c00e93290e3915962b2801c8baf1a3c403935f10ea1a9200ec01d04fa175c2f28685003a087cbaa45d58bbe163c2ea45df9412160450645d58b122c62257c5892a4d0c664528923114e20ec075821f2f7e1d84b1642af8eb21d6c3ae9736845708848e9401d803a0c641158acf15220ebc1d2422b863200742578a43144625ec15787ff041257bc78d822a895f0074bcf83a501825872158d18d226a46d411f846520690abe3b18a248457229c44f80eb07de088410e821f231a46f48e9822b05620abc1bc8a1f2b5e076437a9752887f54d42de4319887e0c645468221043e0e5c0ba8a1901d608ac00e8acf043a0ee48c6443f8442087c1cb8175003a10fc25783bb13f112be1e3843f803a03ac21f822b095d10fe110821f072e05d41cc875906320d2c5388a1f14fe27bc0ff8589087d12be10e8319003a0d0c1b4919e887f1bfc3b094908753088410e864c8633088410e821f07320e5c3f096d2803b03ac110821d003a0c644d48b350416201ca50973913ca01ec29f95cb162a526454643198c6a193c00e843f13460c6458e834b154208844ee807b06b20ebc82283a9059a2a1a18cc20b01d6032c2d482210bae08742ef83190c82277403d8359095e408c70f822b150d12be4ee85df0bae190407583ef0442009c00a932b06ce21345438109023e04b4414863102da2a8221fc6350c9e007421f879113360c642c0875b01d61a3c3fe8221004e087c00a862f12e612bc10386a10cd20aa405080c112ee047c0b2810f0baa53da350c6a12a491e4600e864f0c6a10fc3fe821d0bbe087c1a589850eba1f9c402882b055219a424e859f12ee265410083b502c61e448d493a909f20c64995912320a520ae21f834b130a1d743fe8973095e081c060897728a22652402c21d095e415a3f3c57d0b1e25dc060877c887f03ac34787fd043a032c10594a127da528cacc857d0fce0284a5580e30cd220ec55e892f087d1f9e07580cb0d1e087c15486690d4a24bc41d885113aa26b43bec20f29951d8633494688c9f00741f880eb0bae179410e821f0d0a5d54521897b147a1ff4065820b0d1e52849f694a32b3215f44f48a33041e16c40bb8931037a539481e464d86ce387a257c221043e0ebc1e38985286625da00ecb2f003a088410f83af078e2a74a198a0c803b267c00e821d002a1934257807f204912be4cf864d003a0054257807f2029193603d89d8895f03ac00e8015045608f411f8a8300fe0ea62eb85df063241241b38640874b007410e8015226a463403f8263847e40d2075c0eb04c60e9455f8b270442008c10e821f002a56ac160864d0fd21f8c0f3952b073e2a0c54e83a9093612bc51b80c307b62cbc337950c895f03ac13195ab0fc6087c10e82c103ce0e9455f83a9090e12642bc8b1904420e7c54e87e92a562a0c32683d907ae2cbc5068589059a47721d4c0eb0442087c10e82630582079cad587e3073e2a743f4952b150612bc51b83a9059a4222257c0eb0442087c10e82630582079cad587e3073e2a743f4952b15060e9455f864d164e2b7c1ec83d72ed22cbc50686690ff60b34ac297772b390ea60758263133e0e9455f864d0bae179410f827d258202ac34283a787b628321d2c3a504c603ac56f821f074e56ac4cf8687164e082436f89d722b10e9e1d280eb15be28dc4cf8209164e1a3436f915906fb02841be43a581d6098c1d0864f153a1d8455f83a507520e9c51b8b2f095e2832075c0eb003a005403f831908c240e489f821d047e4652164c6390d4d065e105807b032d03ae16480eb0ec3098c1d0864c8e3b1c7451183c313e51c761d583ad13d1193610e821f2b560b043ed94cc859303ac16482630742193c3268c8f04c60e8432784af1a9a2cd2326c2630742193c38e431584420874a4c85e90bae17942ef8e1f13c10b2607582c9003a005403f82630742193c10e820d062a1d8434695ab207a1fa4317952b003e0d7c1a489b8862b098c10683a10c9e088410e821f062a20ac06084af055219a424b87e7256e490c1af8349294a26e218ac3a10c9e20144c284af075226a2075c31501d60b2218cc21d20790b264e18545156903ae13180eb108a0b241318a3d044256ac18c87e92a562a1c111864c8593098c10e821f05820c64acb81df1426103c1ec8853166903ae13180eb0416) (ReplayFast.packedGroup 6 0x82c08c88070b5203ac2f48027043e4734a5885bd0abe15842ac8257059e0a3c14484d9225d0b3e29a843501d61a3c1f78221043a57cc35294c7125e1bd428995d50256098618d833d0a6229ea12bc37d0e41062608f811900ae008c07588070d1e06241d342199d5e4b64ae74195803a03ac5758aad07b20f6c1e78a2713fe43ac5494189841603ac065801d1076038c0c48aeb155a0f641ed8a27015627fa0c4c20b019620ec07180e5100e241c2de97390b520fbca1c8f6b0112065428a853703b206242cc88f511726074ae785d6832b032c3478195124a4cfc9af82b72b9e4b8498941958d1e56cc353981d25c256ea08fc0570046007407589911352047c4c583db07b20f3c4bb897b130a095ca5a887b10ae0d444ca411f80ae26a44c8802301d60464347801d0742537caa5820d22b2229c44f88a511a24cfc49194b9296a213423585f104c225dc10c8583130a573c12b88b925b9015e08c8023003a0e8408f805710aa537a02bc0eb1316015c4bb94a3120a248c4ab897b059e214c4c2411f8232008c40380eb0d1e032c105811f06461a94a45892f124a20ec99f819510a2223c991889b075226e20cac0eb155a0654bfe8a7086470c8c075820b100e5284a5143238cde03ac34780cb100e0c8c1a583a7a89a0df6317888e869719ac337820b120e20ec468959901ca038c017943901124bca191c01d13fe2ab41eb8a26855f1a3c10580cb114e227c41d933f2939047e07581190d1e008c065801d0742028eaa585df114e229441d892311e6091c426402381d60464347801d0742267c06580a300462afc59797df2b5a19a433780a12ed228da011c0a30046046400e80eb165e28341eb83cd135a28da051c023003a0e9c4cf8119004603ac065868f003a0e8410f8abf141a5f7cad683dd0cd202849608a3680af007407583d7079a0ecc4bd4023933e0464011805703fa03ac06580a301c620cc99f935f01d628dc12b8a9c814702ac51b4057803a015c1ec8119157e03ac065868f003a0e84051405783fa0464011801d0742015c5758a930ff625fc56a4057830a009c00a80570dd2047c15789e480af16bc0fe80eb0d1e0fbc110821d0ff62a740b1875d12de015c05097690cd257ccac294c7125e1bd4aea812b06360cf454142af8442043c061d0d721820bcc85440a3afbe0df4ad64023823200741d080a30432008c1e5871910ee2b3c40495ef114e215c18b8b04804728dc08c80a3043207f4075834b003a0e8405594a7106a4cdc0118b232a7e2c12011c023030a0054061801d0742088410f862c8433061400e83a101d6008c10f801513520f4c1e780c312f6262c28d9428814704643fd834b06ea03ac347801d0742028c10c80cb03fa53fc40e81650eb6271c51542198ff600741d080eb133625ec3ad85890cde50444ab40a382321fec1a5837501d61a3c00e83a107de09f41e58323014626444cd898b0b5e03540b2875b0b12523c20088cd0cda229c44f889d11a24cfc432941328f652d430b821881470d2c0c285d50ff60d2c1ba801d0742028c55d82af02ca271c55a42198d620862051c0eb01961fec347801d0742084cbef95ad2bde19ac05180a7114e227c42b883b11a24cfc08688f326be0adc028937f10da208c20b8f6b12c921de1a58719164521ce99b9802903b288c1a58a32859f0d2c4cd858302ca00741d083cb0e32262c4d4880b28765694180984c84c3007407583d507ba16844c2897b2886266a0cac21d0442526443941198232284c0758ae3164e00741d08195166a1ff41308ac507ae0f3451e8aa10eba095ca5a8877122e243457e4261964e2b8c0ca8b35003a0e84a6f858b15f9065600e83a101d60f6c1ea83dd158a2a8451e954b04ae553208cc9a3164e2b8c00e83a102322cd40ca8ac529be163457e4195803a03ac1ec83cf147a2a8405597fe823300741d095390b1e02aca6f8a3d158a0f2c4298aa080af058c0fe85af01d6032c00e83a107de084c0719531106620d499f889111964cdca5a8f732b3a52e40cd819504c2015c16785890232207446295ce8c5b60040af907d0c5a42221d9c3b3130926b61d98a9c9357181c37849a78c0a1a124d2d3c117ea2fe429d8d0093434f5c62c8b0a80db01b49a7499d8c7e18f42f64997900e512a4c9c1810eee567c26b839a931f02aca39498784524e7c31081489307459c17a914a9303082cbd0439f873e07dc15c940292ff1d74a2849798f5e1afcb62939692eb082ca05470d8a56187438682dc898f03bc263497380963b8a4b8c621043a181c39c92ef300a198c2f6496d8c465f8a00bc0172dcd25a600b984081cf005c073476f802e1dba0bfc01702fd05c600b817092cf005cbf84963802e5fd24b0c0172ff5257600b931a92b7005c9c14955802e258249ac0171269254600b93508387005c0e1494d802e4cc24a5c017259d24f600b92d08057005c01545ed802e17b2498c5452d0524a68ef82f32471097e12f9130922b0bc48ef490d8dc2162c3c7488186860d644dc463583d2404a2f3c2010c6914ce2a285e686a308041a8436186c214ca20fc4f3083d21d62728f44909b1a3c83248458742454a415c03b085120a6106938c8bcb5b2c2f2437b8bd20dea402c80b2f191f9e40898568f233f4475047638ed65bea0f7c5ff03dd1d86301904e8d73)) (q (ReplayFast.packedGroup 6 0x143e2be85de839316c42eb8dad0dd258642588db90eb616cc6d28d9307421ffc6da83e90b4e1a340e444b18b66175c6d285b11b5a364cb0c86e902120e842d383d507b635646b883eb0eca36d434688090dea072679785590a1a143c43287d5113e233c20081c909611bd62d98da5032b065462645d7ac321ba40d881090bae0f5431680d11c8e13742738e4b1caa39ac3908e348c5b586437481b10a7215f431684dd09ce11847258fe70f5a3f8c14793a48c5b586437481b10a72391c2308fcd09e63f643d696711fad175eb0c86e9036204242eb87191c8e03443168f6f0dea3f6427984fd1f9a117c7cb46f5ac3226ac76186c105ca3d52316c5b310d9175eb0c86e90362042429c85b10b0a1b8431683cd1aba207437a85d706ce54546a082cd04463a9240ed6190e4220747ec84dd09ca3f9c22f8fa2903b58642be86ed2c9a1cfc9d282e51eaa13747ac4721821203447148e5505ca5934719462d8b62161437481b1074235ec41e87ff0b0a1b8439045d783ea07c40f181eb1ede38d47ba84dd01a21cfc7b845398a72175c41a85850c5a1ba41d0857d03c607ac0dd80a101822dd46788d1107b6339c36f8d0c8a7318b42eb86e9021206c4b0c885507ba0f6c40e8ce71c8e034429c8f6f06aa2fe229cc5b31a0214e468787410e963f642798fcc8a7314e436d8fcd1cd63f6242ad6190dd206c408485d7106a161431685b31a221c641eb8e4701a221547b7886d90da3f3443bc74b0aa921b62d98dcb0a7213cc6ea87411fb121566c3835518d120d631685d70dd20e842be81e303d616c468380c107ae0f740dd8d7b106a20f61aa8c5c906b16c46e786e10ffe1c86b0c81090dea1c8426e8f6f1c8e3f643a080d08e4304242d885b31b8231740cac20503291bd62d985b11b861bb42aa8fe68c5b175c37485b10b1615fc37a862d0e42342c1eb8d808e430f741ed8ce48deb16cc2d88dc507ba33fa316c5d70a6e15fc37483a10c5a0f74a4d85b106aa2fda316c5d70a6e15fc2c586e9074216c4a4d835518c5175e374857d0b66078c0f585b10bae36b467a8da301820f5c1ee81bb1ade36cc084820d06a656c445188490a3a312a2ebc6e9074215f40f181eb0bae1bd43168cfd01820f5c0dd8d770e420d5462947219aee16cc6d581091156228c424851d18a518b637483a10afa078c0f583dd07b633bc670862d037602845b980cd2b5a33e2316c6e907ba0e841ed8ce10b6633cc2eb86f510160f5466c8765041a18b466981f10fd60424390833905964c64448889f2a951c862d98cf3067e22ac45188490a3a2fca37accf707ba36e22ebc6e9074206142be85b303c607ac3bd858119ee3694060951b07ae06ec6ac8d710dea4dbc69e88350452586408485b31b4a175c7b787210a1a3b922ebc5b3277208a4b0c81091ae2175c41e8fab1c5a15647d39651090212142ae8f031f1e3ed4112966c907b16cc6d28d930a1a391c068862f176e58ac6da483583e21fac19e82cb2632224444f95611899175e0848229064a175c0a480d11c5239541798e328baf208c76485d70e821bb2411c74b06e51c860fa81f103c607ac71a8f7108c2034237ac35518991ba62be81e303d616c40df80c10dea1ba4390875f19fa160467a475f8b1615fc685472183d615f40f181bf037a030437a86e90e421d7c2c5857f0fba078c2d883b7081e36023afc1eb0afa078c0df81bd01821bd437487210fba1d7c2c083b7081e35da3afc5b1078a36ca390d6190b623e0424a848709363de47bf8f8909ca15646d98cf50cde36ba374c1eb0afa078c0df80c10b621c8440e875f092a121c7bc86e91efd20762d985b11a02341c25a8cf68ebf1bd439083c50e311c8637a857d03c607ac0de9619037e03047c08721090e126c24587891a220a3476147218b62341c1e28dce8e3316cc2d88dcb1b9e12d46dc470d976a162c5e246f58afa078c0f581bf0fca1f7424d87b88dd315642728dac8c5b1c0c1a082cd2f4a0ffa30bcf7f1ea606c41788e7e8bd33af42ac8ec28baf175c7f341c58b6616c4b0c9641225a07122efc1e303d606ec717810901a1175e1798f58858b3f641848ec282630b140988e968bab1a342b3c20d22b10b161628efe8a3717cc2fb8eda8a2b150c9e9451389b21afc3b387b6895f1b842c8878e876700449c843a780864f2a1bec37d18121524699437d8a861514607434b8a8e15146cf4323853206b43a2431b8e1a04e429642cf8c0e1d047a842af914a248c3fd868f055e1a9a15bc0ab2a6d098618490d884af1dacb554213905a57020cac12f1bc506260b284ae823f47d489982f323a1046610580e28147201c3534057a01e548c8184023803a0e8407581190d1e008c08f80cb0116028c02b408b8416032c403868f11a6232c43e883d124a527a02bc11900ae047c0ca8023041603ac40385a90d1e50e47b5818904ae022c8c2948b0abe1584167408b81d60c6c236846f0832032c109826127da25d47c28ecf11fe00bc02985f10c2623bc33b930d12321d7c04584bf0acd09862af8561041603ac065880704c25284b674261886a201c2d480eb0d1e0fbc110821d0a6a0df435392e7125e249437a85132baa4cfc0958261056d0c6e237820b0196201c347935f28fe21ec99f890710762494a5680e52b661a9c01785f12c01095e2ab8023023e) (q (ReplayFast.packedGroup 6 0x4e840a4871f1d86138c2cd822b08a23ada122c1090596025c1228f36881b2d3c5a5853d16a507ae16581eb03e23992122d071026107c604b96651e6d07ae0f5848f1d5907ae0f18f650b6639ac7c181eb0e8226820f5ce73012e3cdc0688ee91c71078e24681e31e7609140a441e3891a078c25885d70acd078e24686070bae0d4c1ac833f012e3cdc3f987e503e21f740f181eb0fd6185c348972906720cec20686c101f659342ad9543130e17b4adf839d0e7e392c1368f831fc60a445f745d7812e3cdc24693a1067e07c42d987eb0bae19442ef86a505ee185c3488f81067614349dc8f7c8d4b12349d085d70ca2177c17e85b30d4a4ee4741850d1cf519461228243047a3cec7618df10a1a115c75b45d786a60d6419f87dd0b66078c9968c34891b19442eb848d01f6136a2efcec30a1a1572246c6510bae03ec1ad80971e6e177c76d82fb1d5a06d404b8f370b621694093877b005a012c24645df85fe0924710448dac323b0c76d8eb3091a13ac9fa45d78bae177c7b146a59cbe0bf474d46518ca23b6c1808e588ca30bf417f8e968c2f0cfc04b8f3725761a4471f8ea505c63ab22f4c2831d5d169e2d985a68bbf0bfc75245d785d20b9476d45a78c3e11222cdc50d0a1e5764adb45679d920bf4744448f891e3e2c1758f628abf0c941b745399dce08fc700450f8a1a4c4a25eceef047e384a21cc65b0f5a10e2247c2f3060a3d22162c5b10b6604c4b0b82c51d05122e35686af09163b0a246c6ab0d5a12f4761448bac823a920cacb6b16c616045b24097832a025c0e2c149038a3cea1fec5b3134107161208ea2812f122c2328195012e07d40f881e303d6118409181c507fa0d647b8448b832a181c3a086ef032a176c99543fd8b6626843a083fd1ce205446f543fd829a053c6ff41c5838a025cb1c4383821e32ba14bccaf195614f4659422b84523bec0e4c2471be107160e284e9012e048c73241c5832a4e8404b81c51f2e13fc0e441c5832a4e8404b81c50393048c74141c5832a4e8422c8eea832b1f743f2857d038a1ecc2428194838b025c0e481c52ca907262d88413039215fc2c28cc0839316c42098cbb0b1632e20cac195052e0724b0c822b0a023992115ce9709fe08aa14bc4e709ca08ae2498fa283933f6427e84931f2d065633480970afa1f943ee85b1038a59543db83a1032a07246578ca3195a32c42af85610d1a159c9ac83cf19120fac651868d195e201c2d98cab03e2169c3f586a5298e249437c8703112232cc642838106ce53b20e4c6690b6207242c182011b5e201c2d885b31b4608ac49789070b7e14fc625422b8b62364434688070d4907263f287dd0afa025c0e296550f6e0e8433485b11b2636b46da855f0ac21a340e4946b1ae107265db8097038a59543f287dd0afa1edc1e78d590d0633dc6da85b11b5a0e8433487ef03ea02aca0782970d5234ba0cac097038a0654b2a41c5812e16c40e29613195d07162d88de0832b025c7e581c51c861a0c0ca8caf19ee02ac5db41c59d7a0c241798e7f2eca3d4a0cac6690b6206542c18d911b5e02f45da41958cd2025c6588ca316c202f6346880728724ccc3524097838a025c2878fcb0bbe0c2475e4097838a177c2be81eb03c606540dd93a1012e13a427f8fbb091a3e5a04bc57d03d6078c0ca81bb0dd207141d08097091e1eb475f8ebd0d82185a04bc57d03d6078c0ca81bb0dd24e840e285df017a028429c81c90456175c2cd8721012e121c24540978142175c14183831eae35dc04b83fd1e090e0e1d083d507b635145d08d610eca05b41c196e92b29166e2be81eb03c606540dd81c5090e3af2115c1c50bbe15f40f581e3032a06ec05086e9074206142d88bb71b2636b46dc859b07aa0f6c47c8d591ae224743b2816d0dbe1c6475e8ed7012e1234321822b1d6507262be81eb03c606540dd86e9038a14e413e83a10ef63d5c04b8ebd1f920a0c78296930c2d07162ef857d03d6078c0ca81bb017a028437483a10b621bd40e4881d038a1f546c88bb50bae03343bd87fd1eae51cc24a849b1ade3acc76b83fd007e17ec21686511d3d071637a81c5103a1bd40e4846b0afa07ac0f18195037602843748edb0bd2175c3c1849b1dad207637a81c90bbe16c46d685590faa071416241c98bbe13a47a381c88fab1bd423593a10bd11c861d082fd05e222ac453889f1076224498c87212b2a2ef41ea8b988e43365c1ea8d528e330e845db8db905fa0bc41ea83db1ab235c41c082092aa20fea37ac2230a7118b6066868d0cde4e722efc1950a72088c72c45d7874216c46c88bb51b6603341ed8d6f101651ca287c1950afa07ac0f18487037512c639f93a6839315f40f581e3032a06ec732850109fe12547d141958dd206c42878195039218b4b18853708c23cca0e4c5390dd206c40ca84b1039258c4b0c8461089e3ccc797850d1e4d12c62be92c12ca2116c25141c98dd20f6c29c81952c3206c41d085b10cd207246c88d6f0baa36ba0e4cf2f1d4638bc2ac828115ee3cb20cac5d7096236e42ef8d710ffe042437481c90b6636941d081948bbf07242eb84b11b7216cc6d285b11b5a1ba43ee81e3079a3564996833f26de34f42088db70dda155436b8fe68393175c37481c91ae20f346ac84b11b7216cc6d285b11b5a1f740f1932d067e4dbc69e84111341) (ReplayFast.packedGroup 6 0x26b6029861327751c466f987110bd91f9685a87e52e1e45f24d4c5e104f107260e48c331ada14fc6b841c98392151429d8d789303082c4c087c72ad9268e2bf858b1b011c36386857f0b022ef24cfc2071689266e9c584a2932b203412b410182024e4a4c8cdb71b7e163c659498b998e162c65f498789f213ec27a9286930b1c4c38785ec881b2efc2064983901a0ab407587310b4e005a330c66103e925fe398873d03e925de33f897692f7535c1614141804205024bbc2ad01d60fdc32d82bb12c925c65e78bc90aca2da24abc4bd0352067c4ab496fad42609c02d496d8f3a1ea40fa47038e06494a2f3cb67173a2f1c2f38bcc913318a444c4965921a1a124afc23902e2252c0f84453812a114ca78495da15a0c1c8ad4453812a114c0d3806b0919255e0a081f092a3495418490e4923b0b5c2f6490d92c20b1247ac55b0bd9237e1d9954e91a70c048b348cf95e253c243bc0fb00551e263c187892409097e43b825e919b182c73348af915e045c08d8b3a915f2d240878b60913b487490b919123ae166c90f489b85fa0c048a3488f8ede207243ed147257a48ea0bfc17f0aed21ee3b78572813f0a6c04f4877861251ba141d141238e0a0c919486daafa47ca41ec27d258220f49c54855927a14b241fc8ed0a95106e20b841b243120f6acf964e906b131416e481d8cc211fa143c649050d206e3b785788feb1dac0c147f3a27e433c17891da8ca71ab432947efa6861f0cb0b47eb86060c1486b47e5a16a0c24178924c8fbb0c0c86147d585e20bf491f47a7ad324c7cbf444098812260c857479b8a8a4f6a137c26f02fa525c3de4733857207c2390c38526851c7e035806703e11c6608386cb28191c0e87b82fd22c91bd627f93f88dd314c4bf294a88dbf1db41e787b68d8b026c0f846c38eba0ed4c2346a9841e05d41e681b88d4b451c91c824d208107160e281f0873f1c242a98754812f025c1cf406d812e01b2348c09727950e9e04b83a68ca3025c4b8463b812e25b225dc0970975186e04b98148127025c0494617812e5bfa2efc0970f4d175e04b879a8b9b025cbfc45b5812e237a2d9c0970e6516c604b8c508b4f025cc1d4567812e20fa2b1c0971f85157604b86c28ab7025cc024547812e5d7228dc0973031131e04b861a898b025c36244bd812e554a258c0972ab9123604b895c8203025c080448b812e52da22ac0972641114e04b930a886f025c9cf43fd812e257a167c09726990b1604b8950848b025c97741f7812e4baa07cc09701f107d604b87f483e3025c0fb41eba5965f2a0f1c5472be9072661c85371869071604b819d25d5052604b821d0f2a1e8433d939f0bd9051e1e0943a82630594c2641278ba61902068c3d706e5025e0f580971e6e5994068814903c60b1409381311db639640e2874b1e76146c38b814708b23aca0a3c5b501de13bc6ec848b012e3cdc2d893f9115a22cc457881711aa244c40d84c7098a1b8c31d877b0eb61fec2d28185086e118c2418df11d7a58140a385630a3107169d380d0826304c41848e64826303440f185b310ee052479d824d1c42118c068412781a216cc09381312772115476e823f0389049e0688eb70aba114c22a81c91e7503461fe812701a23adc6f8855d089e07d2068c1f1024e03442278131829239ec1848fb681a304c406841f5848e3cea093c14903d6025c79b81272cca0b120e2c1491c420c246f5413182920b3a093c1eb012e3cdcb3280d107fa049c09885d702923e8c1848e768263143421a80970b66109426f84691b1e36943178da70d1a589c5d9412781a209140a481eb012e3cdc76d848b1d8614342708127117e208426280ef2cca3962093c0d107fa37c402982451d8614340988ea503d6078c3f781f50a1e17342208e9b1e76183c1929011046a006cb8187bc81a30ff40f581e30262025c79b8f591d92071474481b501f656fc0938e4b001e034480884bc83e307c40f543fd83d6025c79b96651cca11940a481c5059f1f743f5874d07f907160a48fe706123b220a4c1eb03c6025c79b87af02920b3c0e2414982623a94258814904823cea21cc609087107ae246855b02923cec12081e3091a159c0988ea50d82156c0f582450292025c79b8ecb0b4e175e04b84911e6d169e7618e6b1d92138c2288ec31d6e3b5c759850f0bf600fc5184567891a078c09880971e6e159c7008df11bf60c0c3608deb01f656fc6f3980b01a1159e2ad8f3b091a091c0a4455b891a12c630381e30e8204c4aa18f0e891b3d0c24681311e923ab41848e7301f6136c258453980c64042258c48d1d5a04c47a481e309620c9429c44b1acd2078a246c131012e3cdc18283071d4a396407d848d01a256fc714448d891a0c142588eb309d60c1c72c81311d4a078c2b385d7115a205c2d38e9b2022003c2ad45d78bfe04c475280971e6e59246f88045110a06ccb198e288b4f0c142b3848d0ab6003c2d3850f1d6d159e0f185b310ee3b222adc305060e3964098963b1d4912c618283071cb204c4752848f81f658f2246c2451d863f641828f80848b12cc9d096190589078e0f18f168457008413c413183c604c417782ed05d63b6c7548e6b03d63b243a083fc83d7025c79b8e6501a23ba47144131859607ac77e81eb05e2078c75481eb05e2042416580971e6e091479d81311d2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc13e94190fba171a591c8b72cad1d3e406874e96431bb458fc7ad303d2b163d69848952b44045628a94963b0bf41739130963751842e785db086e1e5c3784b19ab6a51842ed81491d7d2c5e00b85a494f30d4c0e4489b913629e24e8c80f13a12c062528b0096134b045844661ae42156a32ec65d0cc12be627c8af8962b0f5c3be4b11a656203c3ca84c6961f26849154b0d899a552216ac2d50679207640e94890a352c2e23f876b0de12c2615289a495372a6c01f803b20f1226e44d90a905fe435a583d13b0612432a582c307228d2c0641a80c295ff1d8c26c4a17942e450a57ec5a72d16115257dd3a306d2176c75f875295f32b548544af780c65d0c5774af58f322ae2579c79715712bbe28d89ae95db099c1f14a3ba27e28ec8ed49d98dfe256c4ec4aeba276475c179922095d32044acb4ae790221c2c4c74ae5af460b7a571c1af04212b86424815295bb198c32f897e95b75e8cb254ad9a27e1f548674ad786a60d646194ad5848242ec1789188942f285c8694ad187ea1c2c30b40c384be030a567d2c113492b168808fdd09fe4aa255fc80d0f6d26ee1fa89ba869f0d3c30e89a4952f2264ba181f480fb07c415c807c9213010454b434986922ac21c5d1f3211647b48f391f123d200ec2fd842b0c2622b440b89090882142c206838b0d3a18e44278c3d0a7e361251aca6f09f224721a4c1c92eb20d7c1a4853718350d3e51a8cd1069e2fba55ecabb236e319255dc53b1b8d2ae63f087d70e992ade90290c50a0647da093c5db024d2ad6272929c9563295469c834f18652ab685d918f09da464a554d137227a13b48544aa783920d7c5e0923104964502552d199154a483427e922893b320344ec4aa589ee13cc90744b7896e42a2550ccaf195614fc5ee4a9f8ba61a12549ca9324212a764ad82c69537423c01b90c6953342548a1828b24012a5e01d907c952b4a2c28092848c9f16443274a7fa25644e489b913b0c26129c53f4a93a31e090489b4a91a0ee5f4c27a90c6951f004c9d54a8da27e424414591fc922b434c48a9142951724ac96d95ce951318744d2922a94d3570405980892381263e1b3977c8fbb44cc86187dd070a29a2229d5d308a5052633f8148877b0ef44c744af878e12ba498c207126128b61db8c708c6318c451645e98bfa17a24b1c96712c52a1e01d966e92ab008c4aa423d847a3c4a51ec6c914791fe640087f884df08049b140d781ae09ba36fc80f0dbd14564018514886f08a421b4445888a5f924e3c8012b0d17361e389c68b970fc42e644bf8b9612fa18fc3bf063d2a161ea8f1c95072004a114a81a4d6187253fc419234529f61d7950e94f71c54b5745478caa151a53cd0c322660c248fa4a77a5fe08bcb8b4a7586060c1487647dda3ca1f7489949f593ea47f2538c0db03e129be89b9213051e423a48ed0a921aa0a3c83c45318a6234120bcc1791239278627889e0930f29bc4c390fe94df4a04941850121f9299e53390e709c6495a536d0c7226e0bc48ea49e189ee2782535d133218629a617891d094cf137c27c90e894cb485489b8309218d298e0b1952694c30c14177914e94bf0d4c1ac8c3894bb0d4c1ac8c3e94b70ce4b94894a93ff27fc1af83651b09247600e891d0739296608181f0847b396c11e8ea094ab0d7c1a48c1894a329441dc83ad1a95294664d83a31919293e1c78634949b2f8c63495011899292e7f690f322be0bc492249338ffe5234499491d84da24741cd4319863245ea524c93d0a5d291e81d9197047e4502388c71103e9097e084825e945b28b4b8e8cec94875b1c16c4a3f826644ca131d13504c646324ecc96113b21e540fa4a3d87120b6a339ccd319c219cc6664a378e3e08da0f4c17703d128d61af834917d928ce40186db2e4a14524e8c76b03e907a60f4863502ea2742517d33f1ee528b61dd83b918f9225e44b83e68487396c5168243047a37b2516ce5b1bfa08fc7534a2bad2e33ac1af8bfc944f567c26b89d2944b08a411a84379cb610da511c5851a0d28861698368943f579c9ac4a1d89ae0c4a50dc39d02f220d41cc4a1987ea252c01581f102060cf250bc309247128566258c4d0b02314a509c1eb2b1128461ac835306b630f2268c4d102510a0684c91470502472a506d42120f9282e89b921505e64752504c3f303e1281e9a59036940b423c89b8281237d1ed600e80170f69280e2bf8cba93ff449461c49fdaed6484a4fcd1352402093481a49f5a45a0a3489f49f3a26a481418490c48c630edc1e183c519410a16aaa863105160a1489549f1928e44d4846828f240527be01f90a893db080c5b243a780864e441d348fd81365a121d3c8fd074d27aeb3284a2899f544c26795a88eeb1dd43b8899c93d318144ea49e7898e4caa4afc6210e3e257a394c8010e511fe640187f91ba5279608b811b17a5278e189805a93c3261c88b49df82ca35224eec7e90fb61d424edd79b25fd27664b0874c8adf0e3c2b7985093af163cbc749d58c2e1a1213ac66304e9274e3bb96a693a3185c3bc43a780865a3c1d349858cfe19ec4c241418032050213ac38d04e9273eb509827189d2726a5d92f6937f1c7c11949bdabc20b724ddc98503e926e61fb82c30f7a019c4d749b780ce08e24dac0952a5d26ceb5b915a9363203428d49af886e08e218dd3150635) (ReplayFast.packedGroup 6 0x10e402d82590fe50dae02f806310221a6c57383f1151e2c0202fc56f04e6013c021807f01824c9c02784870936126413980c108ba018c34d8211009e010c03f806500c25f9402f8a8f076602841b581f106d21c2c19e87ef074e0a8c1c8964b03062ae42b943a7870e446c37f83e2834706b40d181f084e7018c1d3846304e51ace27f9140874f0ecc027952f07e2204410783a7081d09ce34d8da906d2013c139806300865e1c03f869b00ca0184bf2849b151227d40e483b7236909ce34d8da9009e010c03f806100be0ecca9784b106d2013c021807f00be1a6c1d9827300c601840328a8f00460fd4385833d074e0b7cb2585db0bc2174c25289652eaa2a2234dd3b7009d018e031836f0add198685285548caf0b7cb90856283230644705459b960a42a2031c04f008601fc031806508c61874587456f809e010c03f80631b5103fe07f8a588adb1c2c3a644758a7e34aa1fecabd1b4d0d3e117847486930a9457682aa809f0ecc027431fa18e139486642518f864d0a0c3d6dd0d82015608180ff14120b6a027c77f009e11940c38251063e2a3cb6e8349102211748b88a9b08a2118c1fe8a6d122a1fcc21588ad102e23541a7805487fb4e8c1fe856d0b9e17642ed8b0b0945015656a9139223a015498986bf0a164e4a2b6d3a307fa173c2ed8af30de10d3e53684f109f2137c32b90a921a2433456a84d90ada0ff21a4c36f0dda203cc0f879907fa36a218fc187009e118c2328a8f063d0966550810f219242ec866859b218109460c3845d1536013c1f8845108c611945478023090a125c1a486092dba0d3c408825112c21d5419f856f14da24542fa842b115a4b8c12c865727263afc554814915a9195e2ed86bf274610e65568241155109661a7825110220fc4039805b04b207040c98cb1195e2a84b6a8c8484b3182474984390f5a176c33086bf0d0a4e8c156889d04fa24ac12c91c70ab2470a2b7d7e53086079435f8aff3091096654d891514da17d421388ad116e22e441882590872064c2b7841b20fa573489d456fa0f25734865441b86060e2a12cc65704b241f420d914084b315bc12c4657a196573c85f456f85e2422420dc18f14d1096612c90d0869f0dbc590434988c60c7e1f8831f10222c0218fc36f113509461f886570caa3d5c4bf8b1e830f013c228846308ca505430e89a1219e44fc17e82f10ade47b202ad139227a376c898404f8efe1f74027845108c611742328a8f00aa1d4c0c396dd14d62b641a4839f3086203435f86f10b9e4e8c6d441878ea618740c38adb14d629e456c41878c3a061c128834f2ae50946aba8a3515ad061e8f6886d1349058654391ba818b0d641a98bee80b34b041c289f080ab1f7402783690e16118c228861d07ea0cfc22e8465151e01cc8b8873300b2120c06282a50556593c0c386cd15b61cf448a81c904a2058419e8a0d00aa532456a894f1542063c854425183921ae41d083fb1146219cb27855708a2118c22e846500e608a457b82510eb20e3457a8571042a0f8c20d818515221ae41fd88a907d2245454d8da700aa18cc4048a6d0b52253c21588ad116623e42cc89330d3619ac48888630d661ac48ec418785562ae479180c32f46135ca7d83e2818b0da43858187134a57f441e405988ca117423184510fba013c1b487330e16187419f8a8f00e6128c2be831f054a0aac0628adb2d3601fc0e4894f00aa0584571805880ab369c5db80551b25031615283690e160cfc252874d2242030c3fb832515ca5e8c2f0827b03920b1c4a780c5176e0cd4626431f86d21c2c19f831f030d1cce89f90cf05e215be915832523b50c7e366857d134a07244a389f1146a1ae41fd894f0f5e369c4508db9122e0c7a1c5c2f123a5061e9318f2301862694584964313e1058648a8af91525016639e83f506562bdc58d856f0e650156404884e809f1144231845d08ca01cc1b98a111e2a3c448f3908b23d247cc1c596570076001c027805500b222dc03f8831008a430c43680b3015e07f40c381608fbb1f74231846510564ddc944823d1b52018c577880d10ea2bea43dc35906a60d0c60a48758046118c2288485092e11943ee882b25121d4c6d493cf26ee08f40318aef101a1f64304861d1632612475f822f10f61b045358339122a53241258aa7227d20ae3bf846308a20da430e83f5067e1f7424b866908ba119454d882b24562a4c20a84a7085622b443a868311be1cf40e498491d7e1ae483b855b1b4e1a1c89448df892e19a4228846308ba008c25293e1039211d46d386b912d244a4355868d0d161a24569886290eb0da423184510c3a0fd443a873d15a21824231846500461a143d689d9134a237c142487586d21c2c23184510c3a0cfc24b84850cd211742328ab91e464f8406181c91b4e135c35c977b225215cc453868d120e364c6c895991b2d20ae22e846308a20da430e83f5067e1f7424b84850cd211940318325105609f43408683122a030c366873d16321bc4c2482ad0d561af42ad8573152e1a1c53f8abb2446487c906922910ea476a55dc1c90d7244a46d38abb18be3194b108c6c90570da419283f508c6119406186090e7a2b4434286ff02911f7624b848508c611742328373142247bc8f691eb23ce422c278882b011222dc41887dd279e36a23eed1e71212422c8f790c3031e)) (q (ReplayFast.packedGroup 6 0x36445da8d6f0bc636ba44cc2a102fa06a40cf83f70e3e36c4b328185004609f41b4961b113208bc340867d12d24df424284cf005a2bde8058aa5141661dc2168387a9d229a20bec68300460dcc340867d12c20a84091804d07c62bdc749937328e205f401583690eae0e1a57bc12315e70da4576c0c315c70c9481e438783ca0e1c19e4adb892e2a9256cd69108d125568a09231049a40ea31acdb1024a252c07d833c85ab255416081ed05aa1a821bbc37708d10e561938329072a18d40f8424184820c1483a823f23710906182824d048240b256ac9232b090c667428c9106312a7e11992e50ead2a263fc87fd100e375a52cca9f03e90dde30b97ad03e904863ed812080ff1f641bb406580fe0194be084df09ee2b5203fca5920aa01fc8ba84eb22f901fe182906d047e46ca032c07f00ca0c145444ad5a36208fc8bc41ab835606840f84aad80f6596254fc4370d310c2e26393b484b32a7c12c830a953f2ab454f46c9aa2a1bcc364955a872b07c41ca87dc8d8f1dac36345f78ec218042fb928a957b35dc6de8d970bc62ef253bcabd14ee2b52569c24d15692aee8308abd049a2aea20fd2a315a5107620e841e95ab603c8b94ad3a4f6139c9454abda30260348b64abba5524a14275929e956b409c82e84e720c528fe97c94fa946b5f6c6bb83a31ab5107620e8a3f09fa28d251fc41d156a4a0a12cca3f09e213cc12c9172955b2ab427884f324c92ab693684fd24bd2aa60e483bb00c10dc61b88aa7a5ee268220fd86b083e4a1c26f92a0953f49a493784f724c12a5e31c86a2952705dc2ba4a8f9982161465c49c78c72271a3ffcd711b722edc62687ff00f6421a544d17320c608fc8d74a59a0be46b411f916a861729641854a7f85d60c14928824d208d29de27e84e522f1298634186ec94bb00ecaf543af99820ebc6464a5994c24604175924e8fdb1fb451fca3f05de453251fd24d05d645f23f6d26d248a0bcc8af47118fc21fa43f6871080ab015416e4a3589ce49da50eca1d00c51fd631d85ec8b6308d421b876d0452396c11a8233137e10dc00c801b0fe908ae3318393045616c22bdc76f0af528a65d6858f16bd0ade10582b694334c1433a45118b1a1442362c0990d892836009967a8ac703ec2b14a098036036c07f4a03a40a480c3c191fe93c3435485f828920f1276ebc0979d16bd27665b7842116e9270e0fe8b4e9357082c1008b3a931f387c43d4183817e01320a7c01b030501769bc814f00b9261e21b8a368a5314a408047ef81fe0b72223c21f0e7101c622380708eff4acc3bf87ef24092596c03825a80bb47b402e90ce92a318849aa41838032060c38f4933a68a316a0a7c151029e3ff2495d03f201e0a3c7fa49118f865e12440c6070c8120fe4ce882b8cbe198c12247558766237a382c75726f90ea603d820305290d0e459871b107d0c56ac293331ed507ae0f58315109e47b40f58cfb062b07ac18a950906b20d6c635431583d654241ad835918ce284418a8a0106b62f9c1e18b5328ea163456b431583d654241ac835b18de19bc1118a1304ba45120f5c1eb048747b481c8249227d07ae50981eb062a090c41543158c7a07ac1d48243862a090c0f58342862b0c5440881eb0ea21c244d24315862a07ac062863d075324ac4d2431583d6090c18a83439222269218ac315048618fc31e870b13ba0b140f589a511125a5497f92f714ee4d0cbc282712c2255641f341ebaa1207ac382872d0c7e18bc499950906860d641d48c1f18421d545008ad717aa606c60b47559842088c40883f113aa254461143a9aa120d64111870512660fc448883a914022b5c091985509ae12da1d4c3a90e5a18fc40883f113aa1d54c2a86c112b622046328c6d181a311406a8b5104160adc996820f17c9249638f945c910318bc408888118d230446238807264a249499f8f730452263a440c22312a11d561f8863f075218f439c470592662044a848a2913ba1d44408851b11021c144ce834306b2307c610875514022f541e18b4128ea15f433d97ee8eab0d0c408851b06b230843178c23078a19bc5a0820b28f2507cab58bd50afa30743aa847b2d7d24cea8481eb1266090ca84835306860d6460a89110391254633791449267277451482432a12088c1a9834306b230e460a89c3187626c452e83c50cde2d148a2913504160d3c1f3956b2ab230da495c8df147d244631f83152d2a222497f89db25ee29dcb2586950eea091246fd2c92d665f9239cc7390e5a0b142ad89aa913b16245e14629a5ee4b24295852d0c525aca37bc3c51eda1f2437b48758156393a427c35906b62ff2422c2e9226120ae1ac834317d91fde4a891548fdf0bfc89a47dd81fe0b7a3bfd2b323c91d564088ef48e670b7498a97828d37104c2c58a0284e71c2c139469193c2261a139c95b04e515be2f08a9e8873372c29d8c68881301140d581a10d210ece2a9861c874f35842a28c3086d7154cbf2434f8c0a18f44b24273869e0b1212cc2eb249501fe03f917280cb019493241a589c2426a03fd16b09c245a2032c4f709c24972031c845081101866dc93451b55017e0d781a503e1010e2328042809f1c2c50c404388c609cc027804300fe018c02f88112b2e4c9c22e804f008601fc02f827300c62044acb80650d362b9c03097e5151e0dacb6e95fd122a) (ReplayFast.packedGroup 6 0x52cc0df81730b8d16266888d070b1231e2392cdb10b8d0e1e1c385d327310ea6b708122832f1c941d4884b100616fc0cb8be530da2f6a0cbc80306ca271c5b38197194d1c9665f872516d125c6090972a92230b1c4bd81e7272d1df6087805a8a27126c24b8513024625c41b7844d090a2442289c97106de249c1f88681041e155424b81c124861df407c8513089a3fe2289d3b30ade203c2894971924e25be9c3895d82460bda493c3730efd0eae1e18a2d0756321a1e2c3b707560f146a8468189261a02488c06304a309442aa46818d02019402187fe883f29dc55d8ad3083d196e32d97332925234e5f7842117f108ae11581f490d734143f64855a28e481414590988f031e048ce484b840e26aa081c2dd05b6040c9c74847857a5bd23fbc2ef22611c3e2ed870f2e690bee4ad87bc85ef1fdc17b82fb11a642ba17dc2fb05f242e23fbc7f714ea2572388c7d90e21208e8f791bb211647d48f38a5d03dd206e0218a128fff284c9e8825a85ef0bf417b82ff21f105e616e817905b51fe607f82d88fcb202420183351146074c570479392224d0a3c5c309201d1e0685d8309223913be91290d109de48d23b8d10f254a13bc94c470d892601921c3c4d502ee0e1a2c2c70d0b091d8607e8854871743141c591348bef17dc3b091730be645ba032c04300c90e26194838903e91a7e1f982d88d232bc496b8a488ce3061453445dd89c246aa267c4071025053e0a78236885317741ce877105b905668ab9036813f451c8ce823f2081019624d815908c2019421481590e8e565c091802307e2151c4ce83670e6a1d04302804d092e027c032959702461a7c1e584050f021a4402d8aa10186043c33884ce8f035f1c33887e48d3f048c30f8a1d03262a8230fc12324c5133e99e8ffc813f133c22784852fca07940ee81ed013e103a214c159270a4ed430f836f0c3a2684be3406582b2208c032437780d2036a032c15906e609f4032829b085218141b4874715a2008c3a0862f150226741d0836907ea19a419f8377098a1a1c34f878b03925f1a34fc3fd2f8d0dde06181232cca0614552848506ed10a6032829b004605641b483f506e61d1c39a87410c0a09f419286210186282c0918db12cca24240c2819f03522bdc492888f15f90196214815906e61a0c3a0826300460da43a38ad10c0a2a044ce80650d3d1c163ba839a8d3f1a7c1698a348d3f1fb4554842280cb18141b48a81154a4484091859f09aa0192214c37302b20da419286830e8209f41508adb00c6282cc3b8423121210a445b88310d3e06140598089090a2baa34fc319264e099ca2e417dabc6186c15f8a4282b305f40ac83670e0a008c1eb8405080e0f2c340867d12c240f496484690e86048c0618671aec628f457e95e282b340f40be870507b20dbc34083d707960e8419f832502b214d4234888d2b92179e09180c282b319a433885e71036319c65f8dd11baa367c0ac87fb15aa212a2f3c6690ce21fe41d485e703fa1e0436b884702b2319462186390d1a1a7a3c0cdd318d2368403d82948bcf1fe42f38bb1179618e4346974487532f8c5b28cbd07523292338ca890ce2206c10585bf120621243928159185d1c961058ca930da330a338c725124e240c48089c7109224fc48b867118da056466247259512179c39289c70f265a6459d470589361c12392cbcf16d62f344e387248e0b05f44358811081e07e4acb87e70ffe1a0c334833f092e25c429a87430aa6262c0c9870528da4f8402d8c8518fe43d465847058e0a29341d789988e0b264403d8705100e4f84c3696591b1d1c164b78705198a43443c090029323016c5eb8a7d17d1262e457819316b62d845b28b6b1676162cb7949718fce226623492c9207921ae34187ff0dda0dbc571806284a33fe41288660903725c45a947ff82fa1ffc408959702451ffe24b817d0ffe52cc09147ff892e1a0c0be81231b62565c92195f90fb60b1c2af87fe8b0b16145db47ff8dda09621d7c3af075a357a392c2010b7d1c1665e870517c916165e58585178516464c8898b0b1a16446ea4705955a32da34bc8030e491576905921509ce483a253d7d309d25f6214ec035007e3fea12cc42314fe44c4177914682fb121481e825902fa0a7414d827d092e25542528909094e10ac45b883106e61d0c1b4832508462bac4359876894b44dc908824d206d096612c869688375a4481e4259a07a05f413384690d060a6c10f93470c56125c4b4888d0d7e096451a842287bb0bb420d913082fb126c0be42d59a8a0eb464a417d85aa05f43a18a60870f4e6426a85db10350b5657982a102fa048c1ee81a9033e36c40da8109074214d41b98e9906d21d2439b82d5207a1c7c1958a7086ef282cc3b8909070e10a216ac9550d020da4011866905aa40f457e822f0fc625a42ae841f156a093453b42d580460cfc55e903d0ffe2bf411784210b021dbc6b742c380f6302a0dcc1df037105f61508373058605f457987311d261cf435e837682fb0b0c026868302fa0dcc25286092fda6124398836905aa4bdc38244a5894a1ef40f381df092e06ea161c2c30d2d0dde1b483f506ed1a5e56c903c85870dcc01186810cfa226416182c1094a1a5c0f680d9088a4df244cc023054205f41b981a90d0219f44b0819f11323a4c39e86bd15f92be626e920a8bc7))) (q (q (ReplayFast.packedGroup 6 0x48cc3c292348c5317e42f892388bef0e143fc45e594ce28e204dc09b15ba09e20d2d0a30349178eb7b87528b4f182c39e8add11e91626a4c959b089116169ea87288adf0224c0e431b8c920c6a2b6c3252be25032289d0a525fd12963b596d0883f00744a68abe880f1634326439181360e444d487dc87fb5dcc64d42e181fe0b8218dc5f9123d0b863f7972100b50b4e66b83ad18e50afe03282a4853717cc14d42a1864a4b9214fd59f271609e43b9857285371c6c371425d98ee162203fc6b900fd096635c825904062e9a0fdc1fb1385096635c807f187109165d28ba70b022eb210bc9d72edd064e2f292c082b3187418d40f38cb60a12056c2eb2181023e7fe878b208101fe105899e80b71a7c41a4051808601fc0c9874b067e1c5c31786050e821cd43a380510046259c02d863d0cf617b4355806720161dec334849b092e12143db8aa507421e440fa8687011e1b2c2b985e3015a1b8c49b88b5084e5f5490740ada44248d42ac9226811f402c505805715d661dc2138909011222dc9fa8831228e48d4056822319c245fc67c405b80fe008c0c9874b0e821cd43a3805112ce18f430283f10a8e17b435587470ef61d043a587170936125c3db83db139a048c02d8ff102b24fd4820922f029a435a028c60500ce269c2b789d501e6196456883f31cb63c7c0f08217082a3cfc6fb8ef71e520144b248035011e22b440a80e905c23c341798ea08327010c03f8193048a1d0c37f87950f5a1cc439e8609004611a412896031e323c341758ea084a3185c3fa424580ce15bc75f819283d313f42729226832701fc0c9880d048a15b40f4424580fe064c2318737048a0da440695d7207a0c9412c879d0186048c0cf81a915fa261a122c80d06ce125c36f935d0246575c81e80c30c3605f420281208327019c03f856f090a125c0c98ab9008611a481e888d268e0964b5f93b3018507a602188988327019c24b84850ade01fc2a9846303260da481e8955064a09641f087c309a6161420f805700f628520c9c3672fae15bc81e8239001e006c09282dd018501fe03f837282e31c4c2d3407f80ce01fc0b887ad280d05c60c9872b00ce01fc0c9967d03d20dbc0218407080a0fc4011825d2fae15bc234848502460614963819f2cea01b4224871525ee04fc53d94990c2e03f40f881710d424afc3bc802d0aae0b4a0c9c07f03d2010c20383f1048a1e741858192848b07a4033804304ba064e2348043207a4d1c061407f80ce01fc12286090936125c1f881e90cd2008c021846906de501c9ae87950cf62614407863b081e17b4aa1812303ba064c35f833d0c522682122c3f1162209720f4c49b06e607a4226935d048a125c3d6848506de048c12880c2848b4d7429a86690a261eac091819283d30dcc231846103d20a8403384052fae195434c87e30fb61fa4011836f048a40f40b8d68b045a11540cf804d02e1091603383e506de1f8cbeb86550d321f6c3f48023207a0aecb45822d08aa0afc42c96ad0056048c02641e980ce15bc0f48407053d07a612283f100ce125c242856f2fae118c23082a1080a4db414d836f030a4b1c4bd968b1c3a0cb40fa89d503d24da40dd81f10aae249c95f8ee3005a0b4e2fb84a5085622b445b88b9106261dc5758a692b9e5d9a14dc36f00ce15bc9b6903d064a179a122c245080e0a82122c06707e215bcbeb846308c20a842028245053640f2122c40500ce0fc4beb83e5048a40f2150c0670ade0a7ea968512853708d451b832d03d1091611a8a37065a293a11ec3d70245060e2d485ad0b5e3662033c683008619f415087390c7a125c227845b0e1e1c3412d82430eaa060c386823d00460a8431e89690e1e0a7c14d83a104fa19a403386bd048a07241fe86870d724562033c23d13ba2a944a8889b00ce51743de81ed10fe0b4c1f1818515ae208a033c00f0032019c99381a9033e1a0233ec0230542181439c867d12c2125c22d870f0e1a060c1eb88110ea2612409182431522017402d47398542181438687fe8e1f1184150c0430e1a284a0c1c683030508ee21b823a8307124c4c88ebf0e1e1b04bf686ed3092010c1fb870d0c12008c0c1812301820a8449c89c71c3e08b497b82bb0e724df24e3d7ed0086274400789c693a3010c092801b138f08e412d49398dda09a602189c68307126c021899103063afc35e870f0d8224e438686ed14823d5c011860903860a841348a5b10f6274424b81c093a30c648f249c78e7e284a387c70d13221bb475f8a410d821c3c43d91e522660bac8e849aba3ee431427f91fe832f137c85941938326065a4ccd22509d648d24c8c70d0efd262e021895f88c2284a493c497090a15d243bcc97075a351a316c7fb0c5913460118a9c878b0f1466e417b82f6134242ac3cf220504e609c8b0c908f197c42347b5844221da34dc80729411a0610e895e812f0fcc04b41c5808e0712222c5530889187e2a18a328b2320343da441b9e9a1a6c54741738d121a2c431407f8936124c49383f10a26125c0b986810046106c33f880f00fe04844e8840f03ea07744a68767278a26842698a8d083a33d467b8c750b0648a220dc5130086125c0b9868104ba187c67d88551532255438d859082e71a0402185131316083c9f8935d0fb609742348497248605cc3de841a9317010c1b981ea82e7) (ReplayFast.packedGroup 6 0x228c42483d1018214742be894e8a3b30241648b8303824adc084851d1a56154cbf28d31086a3dac69243b7876e0ee41dd8ccd18fe551c69a4a49944a2772394c80d0c5e119431e89671d9e16cc0f589e70afa5dfc7b0449d893a0142164cd311a6630241ae8d2f17060df4b9c89051246240c49f8d330c720b243e68728948718bc4ee4383870631321dfcd351a4a0efc33785d4845b00ac266817e80e308b403847f393421fca51dc3b9076e150251cc71f135d28b61d68a628ee319bc8c244ef870a186a11dc437047617b44ad866689cf13bc51690cd09ce435a1bcc77106f241ac86b49b3861248ea130c9b328de0bcc130438182c60e0251bd3190702058c6564a358a8207fc0fe8b6e8ee30de43b890d709ce4412362c6c52a5128ce1928a3c945b13bc2748501244d0fc609190c482030fc408045b587e216d20a0c3f102810e561f883948d8b0fc436248f787e223da3f5c3f10fd5151e1f8854692630fc4498492187e2248230dc3f10c350c9e1f8832680ab0fc402a42e187e20b822fbc3f10bed169e1f885a681370fc404d438987e20e22128c3f104a108ae1f8822a86170fc4185414f87e2053a2b3c3f10acd288e1f88a5883570fc40d549e787e2279a2b1c3f10ac5261e1f88986924b0fc4492440987e21022223c3f1088d20ae1f8882a81ff0fc407f405f87e2017a4eac3f113a928761f88adc83470fc40d1465d87e21972504c3f115dd0d3e1f8834e92db0fc44b6468187e21a024abc3f112ad26be1f889ae92ff0fc44bf49bf87e226fa486c3f112191c7e1f8871e80db0fc4036463b87e218ea25dc3f10975024e1f880928c2f0fc430b45df87e2177a2ebc3f10bad156e1f8855a898f0fc426344bd87e212f2167c3f1059d0b161f882c483ef0fc40fb40f987e203e20fac3f103e907c61f881f0907f117422c81ea8ca30fc415d865088370fc410f883e8827106cac184131bbe36ca0cdc58f0402528c99c819a93af13fc4eb417b80425374377817b08fd195e1f88657004228224cdcf691335286e1f886c504f5040e081932889a36024268414987e20522177c3f12bd2036c2da42ed85da0bba50ad143051a48da2d9c3f10b65280e1e882670545051e2c781468c230b2cc2a42138c22084a4f9c12f101614fc63048238f661dac41149e9abba121c15349dd808640f24ebc4fd21ad249e01c85fd0a51200624c89268a1b143440049d18df61a5a4e6c0670549271e1d68b96933301941554801abb656e2290c5212bf90bbe17790d68feb11847cc46918a7a2eea1bcc99906f21404274929c8593200416445d3af064bdc16e41c587e207120f9c1f30ba5100e10284028b0f161c3fa448d87e2123231ac68328cd00962c5802486ff0f3c1bf425980fe09620fdc20103f50bee11c85db043a173c17d823287eb082c34d427387ea09ca1fbd8350d21009e013863487e70fcc50d407d87ee01f2382c01d0e0905f6af2817c87bb0e841ee44478c0e111a4e1c59f01822c524dec80d02e2005cbf74025840e151401249a9870a030a159d33f0565269e2d192428f6b2bc43da499f81ca4e6c05148598416520c42c46858c12019c342499986f21dc22d9c5b3059e07aa44ec2e523c5206602988192b75040635f81008cb3163c44e46559406196432a499193222be4906499189ca13c491142878bf60a1a3ddc1b30f75226634a889887e30fd41f8887b2bae3c4a250c4a100a1263e8a09093051e48ca3afc75f144634423f8c7f10fb61fa44f4415982b2135a4bdd19b230e4204543918e92d70af4152496992d213fc27c922892d3433c27890d0832f065cbc54951832e0bf417290dd09be437a2e9c0990ba51b265db94df1741131604495c2872f05d4364839680ab131402a43ed87da0fa466849398a8a25aa49bc7af0e9d05060a086c492634ddc9448aee924f125c15347eb8c125ed4b95897f280d166e4f987eb0b35248638f9806923f1b7c021881b08c207aa47bc1f5097653740e148f5ac9e128a45ac0892c8a2484a5748998ed251f2444d6990a925c9242cc0e302320962426c067055520d63b696c090473b7c9d987670f65157647b842c83d315740f4899882c347cc845816123cd174ea94884703e914a6ae089211d5d06960d28ff6872b14a40f84055872a0152271c5d30b9e3ce20cbc4e309f2065a271d16909c642c23ffd3152b3e54823fcd131205646223fac165284915062a08bd08fdf04b41a289308a832d5c03d8c7918ea15141038c7b2e72240c4828849107221440e980b502a9100e1af840286c708142a086f906c63a723eec04303d51e461b388888f17201ca178a82804f005401381248f130b6416d80211351151e2a389a68ef3263c508475586b255a239cd7b7109907860f080432f89078602197c70e7248bc89f81e1060a28ec8fe9011064a03ecbb1800f26021c7a39cc6212655186e0fa83290c35114e15c84528e6f116c028472b849a42a2387d1df20620934898470d88b2014237fd0a921a609347fe46e3a0fa3fd41269094834b2b040d290a08dbf124c02846cbae0e155235cc5a30f7519f6401867c8d3f0f5c15546838cc609da33ec8071a25196e250901a8c47173c2e989bc87fb0e443e143ababce0ff21c8c623265d0c9e193839103e10b4e51683ab05a5040629181008cb31e1c3c4923a8cab)) (q (ReplayFast.packedGroup 6 0x3794132844b1c79054e0a984911c75054e0de803f09f239240a982e588c239420a9c5f5092e120c72981531c810b2616493f8837b124471d803f0906390424b84311ca5065e22181bd05ca065c1ed8e531e8212442408e4d30423902221c3db037a0b947a0849108b239342798e4887b712540de42658b5a16a40a6936102cd06f61728f4107b609940de8e3b1f3a140473a8eb1060a395c7bb4343b0523e420dec26507b60b940de8f4084cb0f6c1a18265006a14742218197090e11d47f584311f8111d67a085ff085a22cc47c88ad1172065c2d585a909f6164c7e38787305e3e1c4218f0888870f6c1a18265006a14747a084eb088615742ca8487089a11d22cac1971e823ebc27d8fb289d7065c7a08e8b09f63a421a1c3db05ca065c7a08e3b1f4213ac7ce426587b60b940cb8f4104ca38ec7d08f9d068613aec1084871f210d0e1328e0307b63e747a084f308c63e62132c3db1e82099427e834308c63852132c59507b6065c1328feb1d9a0104218856084cb09942758ec708c637ba275c1971e82010427d8e1b08c63f82132c1971e8213ac70d8ed5008209942328fee89d73d042ff84ea8b2b3d042ff83db05ca065c7298e4d09fa13ae487982a837b13f427581bd1c9a3f3c0238ee28ac3121c7e044fb8bfe13ea2aec167261e4bea28ecf410bfe0b940cb8e531c9a13ee2ae982a895700d401f8de888eb065c7a08fe11d0e3ef401f85030861110e28185ad0b5259240a6962e8863597cc1443db85ca065c7a084990906394c71d8e410c8e60a445c88ad12324bec1ed8e2288133b6471343db85ca389c17281971ca63d0446d96651c6d0efec1988c2876316bc2d6844285cb0b941d884591e410ec6172819707623e8422d845d1fde386c1268ed487630b942d785ad07620efc790845b08ba3ec470c8053087a22f446295c709023f121dfc44b089e3e7a1d8c2e507620ef62258f2087633d041728f310e3616bc2d685a907623e341de854b11d222e4ae384811f490ef67a084f309223eba1d8cf310e3616bc2d685a92ba222fc45e88ed118a152cae384fb09c213cc1d8845d1cea3e7420493ac876318bc23483b1049a38344b98de887633aec2448ecc85cb0b941d8434f85924d4a172c34f1e8217fcc18803b032e0ef47e38fb305ca13f42418fea877b17fcc18803b26a622b4459881711f257447d28483305a3eba1d8c34f0076065c1d8846108c63ec47f78e1926a64c3c0b343b19e8217fcc1883b1076f16bc2d48d92869f3d042ff98310076065c227844d076e577c1a788b31fde3f1447c982b09063fa21dbcf41076313dc1a184831f790d3e7a085ff306200ec0cb95df04ca22cc7f08fbd11f260ac2418fda832f3d04249834f0bfe19a42d785a9090a125c0cb98311f8213f46c9434f893616bc2d68e3b069e11942278e031f1a014c21e88bd118a1214c128f90869f0d3c7cc8f411f3e1c6c2d785a900a21d4c6cf434f88c2118c7cf8e03049e1c347b3434389ee231a132c5ad0b52099218ac5ab0b5238242ca8e1485cb577c164d30f2ba109961a195de837b13f42818e8a832f1f442d781cb03ae1f142d48bb1273a36720b3c5af0b5a09920a9c42b118260a2095c87b10fe2842073c175079a06f205ec71d2e7a3daa054c5e5032e254417287d521c102964e38b5e80eb2e645c98bbd176e163c566400d95ae34bc164800d1a3e2e0c604820300ea14d42a98d2b014a16e4481884900f6516a052c535014a31fc6048d2b025e2e0c9ae96ed1a6902962be8c091a5604bc5c1858f0b0634d4696876b2e9a540c66686350156289c68c83b1286101d669782c9001a347c4088b8301d601d463f8d251a6202942be858f0b0634d4696876b2e9a1ca4a0a8a48814b2e0c0668d2f181201ec4ba40758592003468f881127e202942be800d1a3e083c1648d2f00ea2e0c604820301d60f5c1ed8ccd1a6a1604696955902ee34c43378d250c5a02f418a80a108d610d40dd8579152657a46d880e712e61f8c251834f08d10296697800d1a3e2e0c05283a107ae0f6c6668d3526ae34c2052c2c9001a444c68f4075900e34c2006cd2f076e04ac00686691a4a1754698400d98122e0c10183b707f6229c483880508ea2e0c6048203076e0fec4538907100a253c66688d11076227c00682c90aa615f440585a907d22e0c60482031a4a0334aca937b077a02840a28c7f104e01d421897e51a5a10d42b084aa80eb2e0c4058d25019a0ef463f81dd150a0efc698400d9706302410183b707f6229c4838805129e15f466685a911a220ec42b88a31106227c1f483f914a6295c68c89f3030a3494066959526f6028405280a900ea0514413816702da003469688fb0862166476292b6825730245c18d2f04060edc1fd88a711a2215c4518883059203ac033851d13e629346958709025634d440689632a7a07d2095cc0917062934695806704060edc1fd88a711a2228c42480c1287a2e0c604857d0b0234b4218812b299204240a94a4d981214fc2104431aab20b245c180eb0aa6132cbf28431086a3494251846b095527ce68c83f918120b245c18c7f024627cc0878e0f145a34ac8628d2d0afa0f8c3b597ef0d9a3e4c6928d171a623dac21a83b28a3b34bc60483b70a3a31fc091810f218a0f4c0a38d348a3b30245c18d2f04060edc1fd88a711a2) (q (ReplayFast.packedGroup 6 0x22b445c847308ca38220c1c49b0221001600281830222063c2438fb8831f00140c181531f2a04440c7849b1fa9063e2d785ad0bf660a400188b9087a22b4b5c418382a6060c0c78e0302ce075645e88c50397044424d848706863e820c7c18302a6044424d84871f423e44c1488c3117657442338f9e8307060c2fa818f2ba1060e0c18817115a3ae47688e8d032d063e0888817000622b475c84871d75054e24a8110800b044424a800502a6063c73a415382a6608c46b88bb039600147cc87f508c609920a9c0050222063c0a984e903a9063e0e580051f32063c07a88d71176059c2318e02831f04247a580fb031d072e00281110396137424a81d589323e720e5c1cb11ae22ec0028111092a0746ae882e51f3d072e00285ab0b5a608c26180e9031d06661238e5c831f044477881538222002624a8e74800b16bc2d585ad02a6137c0c784c309820014004418f8b5e16b446b8821117622cc21d843d0b823b820a9c11102a613940c784991fb5063e0a984e5031e03d446b88bb0305063e0c78167102e22b449681110932065c7f48f5b0c0e1cfcaa1418f88c6044424c8e1482a7063c456881702a5063e2d585ad07b6235c45d815382ce57440a9818388c6118413241539c2211947ef400980121714518843c829313e42788e8a8223054c2d785a9194a310c1db81490222398a0a9c5a90b5e16ac6cd814902a6120c2428183031e065c6c9819903963a2c27284f11d023a1c26685211cf2075c2308e8e839716a42d78d930b56366c0c1818f032e13fc27c84ed1f9e3f6c26685211f5e11840eb8fe8833305240c78e9109fe3faa0a9c5ab0b5216bc6cd8177031e10940cb85a10b3e15d4c2484a2829305240cb81990d7e4e6416481530212063c21285af0b52364c56f8da103aa07443e184a30af235543348609158a54b43b981cb194a4adc22241cb83961f1432741d18b5216bc6c982c90f9607440e587c50b3e173465241d58b5216bc6c981970d7e1b343e581d103961f140bb96c5194a0ed46aa4149832e066435f93990592054c084818f084a16bc2d4876b0ec616740f296c5094659343048ac50f4219ec0a4801d0e2217b419e8251302e075469d419982a60b240c78425032e0664b05857309461af475f41998592054ca3b859f07620b242ce857d0212065c36687cb0b5e07440e587c50b520b340cc885712a61e3c6d042cd8592167c2ce85a9075d078e96f80f482a7078c2278153259227720f1c5a90b5e054c69d85ab1b36120c23d847d15be364c0c18109031e10940cb81d503c61afc62182cd0e122674b84804508d10b362d485af1b3e065c36681cb0f8a0d2cafa41d5832e1b342d781cb0f8a16a429a8553188657d46cf41538306054c1a7861c82a712140c182cd29320efc0cb86bf0b5616a42d78d9b08f62b7c0a9818f007618ac2f685ef085622b497181d5072241cc1568f3d2c2a3be20eac5af0b5216ac6cd819703060b341df857125fe364c4bf81d4877f5c8c7fc41e3832e1b342d581cb0f8a16a429598430a5a1f840f285771b5a37340f18c5c876b0ed4b7842cd8906065c95d964d059a1b049cc8edf069e0564227813f278a0b2c11081090d9a16bc3e285a9076e11ec5d881d5282a005c6b28da1077657bc451888318860d5418741d58b5216bc3e781cb03aa1f146cf971b18850d3e3e785af039607543e285a90aa6367c621971b076d0b36acf82c98b5e16ac2d48d9a83af054c0c7803b069d063e164818f03060b3473a81970d9a1f3c2d785ab0396075c3e285a91b3605dc5d8859f038206ec1d08c43041e3594af788a7107603940a6814b1f321f7cc1b42cd9cea16bc2d48ca50b5e16a4166418f8592063c1df857d2992065c22584590306182c37443bf859212440c7818502a63a2c7668037092612047f58fc1051e609418ad2f12b99063e0a98491062a0ec40c78f34876316bc2d48ca4862b0c542408e7d304a230c45d8167089639e218ac31508ba37a218ac4910902117470a831509ea116470842cd8236364a164c153077a065c2d785ab0b520b247c68459090212446cd81830f861874b268d551a760b347a742e582ce119470142c99e42120422d845d04ca22f446298251e550996ae881671c31054e0a98e3b0926394c240844b08b6390471e8e51077e60a20a9c2c91c7a0b9472283b104ca14d40a98e23032e16ac2d685a9089e11447288de5129222b445988d511da39b42a58e310e2e2a9c95d42e5832e054c71183b104ca16ac2d685a91dc6048c01681851c4e180c21688ad116622e447688f905ca152c72687172b1a165a1d8c26502a6388c0cb84f109be39347228edf0b3e048a164c26502a6388c0cb83b1117a231420484f109be39341648e4488130ec440b88ad08110f6e26084c30b8a001421643b182a6388c1d881671c564f3c6f242e582a6388c0cb82c98d7e15ac7209829092e394a07ac6b701ea1322132c26500863792132ce4908c2394449688ad102e059c2268e3c837b17d42164153837a0b940a98e4d04ca38f41ed8e3b09fe0b221edc5af08ba379424984812c0a394c72088bd118a60a2132c44d037b054c72685ad0b52392427a81bd1c7600fc1328e510bea10b416488b31c7a23b42a6814d08a23792132c1531c9a392427a8465089e37941328e3c837b054c72684f508ba) (ReplayFast.packedGroup 6 0x6000885c8243000442d40fd8002076207ac00110c903ce3d2879903e902ce96081b12ea902b64fa81b12ae9026604c89ef226d0266020803d218d021e1c583dd015a42a2027d4c51b62553a01cc0f50072128407a803900a203d407985a324861e743d480fd007207b40ef81e700464d7402583692c76261409e833c8073013c9ae9547018a551c07a80f302560f5404c87a901fa06d4090804f030a47bc8dd913323ea422c0438039016620c445b81ef23ce047c02580fb0ac659d43509720825704844d380f2824303f40d8877e81e703f409980f301ea1c3407a80f326ba0da41b9870b101a185c07e80231e4618142d1812112da26ec48692b70ece1db449a96752b35048609d812081e7013caa3935d018a03cc02780fd030a44cc8fa908b23761804043877f097a03c4b1e91e681e703cc1ea877e81e703d4aa3872501f9013e07a954701fa4d7402780f302920f540d881a9033e1ea43ce896d0ac604ac02181f103d614940a985c729ae0ccc0a04153a8321ef44c38778825705241ea80f301fa03d43d485630362013caa3935d03da02640959418813302642e34149809e1dfa099c047034e16d2079c0f301ea1fa4027954701fa4d741ea81b1008607ac3929419142211843a7404faa8e03f49ae804f0fd21f6c3f1813307aa06c40d481b5033e04ec0f6813d108e07b43f4836906e60cf407d967526861aac38b82810ef658f450281e912124fd209ec455130d04ee07e81a901ea03e4b1e80508267013c079c5a30241013e9ae8373101a03f41b489b10eda158c07a870b12da551c02781dd034e0cf414280f3045e25da027c0f50cfe4d741b9880d01fa0da44d8876d0ac603d438585d712da551c011841f0266244419e80f303da04ec02380b9009d04ce11784a101e503d6aa380fd26ba01a409986b9035206d47b080f525820da41b989b1101a1b14195814881eb1ae41d080432a8e4d7409e8cf719c22dccaa5889f112203d402b807b17e504f607e81330d7206d49ae8373278e203441181e908b6116479141338d7203f4034954726ba1dec0c283d5027a04cc4068a2b226647d48f9908b0072180449391bb271647ac26292e8826704f407e81b5278e551c011935d0f6604cc51589670e9d04ceaa380fd00d20f540da93c71ec2158c0a9819f035206149e3816103da0ce4021881b22662484099416181f258f40b091f523de13f48f34153836a06a49c581f301f258f4251413d81fa06d49e383d500d2551c9ae92c110da4e2c508880d0e9e1d4422f84a281fb226c9ae836902ce054c9ae83732a8e03f42cd813d035e06b439b880d1ec21ecc0a492c0827b054c9ae83730b361cd409e880d2a8e03f4011818312ce1ecc0fa81b70325060e39b8152827b4d741b9880d0b3607940ee813d0f621e740dd865b00a104f60a9935d06e6203401189670279054e0a989dd02cf030c192889a82a74d741b4889a82a343448a08309246905263f0827503e60b1a09ec5a30f65044638f823881fb0444aa380fd19ed04462cd83d502224d0c06141118b46139a07ed35d2a8e3384aa3859b0742552c44f8891018603d61ea8cd907420b2c9a19319259a33d205bc4a7063e5f4a048c4a327164b02034c1b10f75002e29381f0801318e430f400789be47ea002c3251449000e303855b0bd90006000844f000d000600080031f6200141268eb48007000c2268f30800b000c00081531c2211347024003800e113c00180091da1000e003800902a6000c2278e188007000c00284f9029a063a004c153000600240a68df88013000c00284f9007e16b42d4962f0379001e0008f24800b000408883bd0009000e08880030012000c003800b089604440238ee3110a3e547a581e30395002e0038111008e16bc2d481b31dc6112c7ca8f9d09ba364a003c0010222001624a8f8c8007000c002811101fa002c00381a7255d002e088802301fa011c000809100560edc03484f109323eba003c111000e07940e240078222065c35f93990046011c29a80010b5207c41ca813d0a4e24f41fb8e25091a3ad47d780b703623c042788f7b04fe33da002c111076e12640a440038002000c73c84510006000473c8005089e3a3a002c0031bd212ac74084df02ce00140a88e6e800b065c2d585ad129222b446a84c301ea03a473496dd064a0662001c0030222137c00240038006060c00085ad0b523b6445688b31172235447688f90a961c5c003844f1f51001e2d785ab0b5a130c260800b01d2172435584790222065c2d585a91dd24abca0281850ef6165c2b040038306000c08885ab0b5a3f4c26f8006831f16b42d4962f1db1059e2d685a909be059c2a6418380060004768844f1d69059e2d585ad11d223b446a88b31cc21302001c00302a700042288f24800704442d585ad0006383426f8def000f3b6445688d5000d000e2fa8035000610b445688d5049a04442d585ad1d82001e26180e91de1000e08884df09e212647e740018002010c0018264800b13c47748fce8007001c0028111030612642438002800f00040a98f9f03aa5742000c1530002072c46188bb03a1000608884870932060c00280010007205c4568003000e3ef2001c8bd118a16bc2d580030b8611c2003cfc71f8217ec27884268003044424385af0b5616b40b3843d0876001c00085c10856))))) (q (q (q (ReplayFast.packedGroup 6 0x16c44d4019805620442028019079a04cc0a481e700b6026c0614149902200ac202813300320f3c1e6871f04725fb42f34133947a5d8c51c409b902200ac2028019079e06ec04d871f0379026e3988741079e0f3410e804310220e3c0c081f5086e1a5458b841312a900660158405102205f4099814901861d0402187432f8a005c015840500325fb44db40198e861cc400b92c9043a0704007801900d61c7cb84809b0fd6065c4d241c1802e06f6bf682388293204401584050266005c0cf871f04725fb40158405102204cc0cf871f047228e4021892102fa1c3c4df81b10dc64b243528ab905e61abc89c84170292154c4ab4149a28617cc30785cf055a005c02192bf22564c1cbda9028826705f410e83e50b62179c39880f30dca1b9c4ad405ba64e2bc44d7952905f500ae408840f27e2077c015805b13ba035c9938af10472559417d40d78266166a02dc02b148220449f8874100b60704c03405b8086098c04f859b2a2a012618287f68057204420781db003a016c0158775073900ae520805b02921d0440893f1005601240de402b80b60714520874110224fc432f802b2ec20126578859a8057290402d874b1022103c0ee81db0fc60e6c98a954900860524be382630e824fc400e80d7039600ac02489f1134900ae98a80432f8e027c38b8a070bba267435582d7005600b49fa83050f0a45120e5c605093a25c20e2ca410e8220449f881c1a64e166a0dec043102216cca7c86828293290439a8811081e076cc038019003610a4be1822b0e09016e408840f03b6277402d82350466176400c801b04ee10a202dc9dd1022103c0ed93f1003a010c06b81bd0472006c21497c304e2122c02d85ed307e4e5c0a48955162e124424b860c837b277440887070c4a10dc98b876d10224fc402181490b4a25520a4c043178209740a4807b206a403c145828d1fea126c81f41bb846a26fc9b58a24836f00ec01a80411fe506be033891e835b140c9084199802e1bb20cbd2c103465d520cac12f2db1064e3cb87a303e9063e07d960c830f184c2864183a77201bc116417ba1ae478c173826082e3610c35f96d682c325a486384f5241902b60569574806700ccbd9415391aa194a0a4c1950cb22f142c18bca815b09f405694f32031050ebc28978827b082c401807b0a920d94abd956329861f4c0e981cd0285036e08783b92189024e193818680e30ee467040038d8203fc3d787ad29c2024c0388003027a0b743ff80da827b206c083c32513b901c607f813d00e21e943cc80f3008607ac194861b079e0db207fc093027a1ebc3d287ad0f321b04083851b12fe4aecae282dd262a0e141e7801b0006016428d89b9141203fa083c6e704421b043d78071027a024c0a4895b020e174c0218469277227720a4c7410fb9024e3d68092827b1eb404983d30f5e61643d6800311ea0a92083c107268605641fe84d881b70084a4484a280e31eb400180710126005c0918463009901c604980030d821ebc25180db0ba201c416e87ff004211fa07fc0b70ce501c606d86070126000c3d784a30f4a03fc038838901e60cc4231900c80e31ebc00180930946036c07f82d1070a1b9c360911b0f320884231844d2d1a1a8433081292a06289c116852300e103fe3d787a50d820b7cc2c814881b71ebc001809309461b043d287990442036c16e87ff0042522447b40db8126000c3d7844d08c6118425186c10dde1b043d2879904421c2c3a182730cba288c806409388b21e94360809305b61e6430580db0a361bba06dc45b0d82024c16d860b0f4a005c110895b0cae1bbca0a821081270e1430587990442024c07981c30902199a049c6c10126006c01083cf0c16005c110895b01b6084407f409387a60e141ba8003002e1dec960963d2e16435483c90a9217e19249bf88c90bd1000e0498607002e000c1e98a0d0d820b7409e8325103504f630389dc81271b0400b800307a6283406983cf22361e943cc86c104420b74377851b12b604f41978092827b010c81e89e704b5000e00b86c105be121c506829905b604dc00d87a50f3208840b0813d02a60cec3f487130cce000c6d4413d82c2005c36082df141a0a6424a848707b20b6c09b87af30b24d0cb2680a122361e943cc83a1044222640b889bd110205ec198813d077e07e450992d508c602dc0c1957323d9060e14b840d01c220e448288a503060d4c1fd4183a6b235c44cb8d7282f725f419d4161802e1b0416f8a0d090e0f6416d81370036446c3cc80931132260c1b94153886e08da049c21101250526010847f103a17440bd41418a6a2a9a075d2d32e71013e036862680730ab4075895a802f4d7401180392a8e005c021814103d60da41b987310e82203437386e50292013c0a981f5058a1da4be2816114f608bc2684161934a2774baa89f1045e56f2027d35d2a8e010c0a081eb06e6005c406804e82a7052400b972e82934d74aa38043028207ac1b980390e82005c01186e50dce1cc41b483d501e6256cba78a7b00865f144d289dd25825a4430a4141a6ba00e4b51898a809f168c41a401780721eb43ca87a10f56551c011935d0936070495b814106d20dcc4d88ad11306005caf4804f2f9e5934acd41418072010caa381eb04d200e440d87950f420c2a09dd0a921aa0a348624133ab8a021a095c8f52581) (ReplayFast.packedGroup 6 0xeecaab41c199f2154c68681ad073e0cfc00b8d150b1600940ca890319d22124a0a87ef19a906b62a08d0d19f21514091810f035a0d746898553219d06b62a08d0d19f21e6c67481c1034e15046868cf90246043c689867d0c3e1caca6041a786ce00520cac195046633e20cad3e7032a59aa0cec3bb002e34520cad3e7002e28ea0bdca3b19d102e6130817b05fe0992056c9e50019025629981d312e901b60e9853280d3161c3e3819480a341e484c8503211d013e91c81ad21a5009e03481a7033a010c013804f092a02e40d8801d008e58ec234806d06de3b8c4a5888d0b11013e013804300d21854034819d034e011c036963b1de23b8c07b978308922234027959b06d220443a680172fd9009e028802700d21d040d880472c761fb2028c0270e6a01a404a80b903620074023844f2e1203044d24027892a01441b78047017206c400e806906e6113c9f887d92e12049c00b8095033a069ca02963b004e21ac49282690545025613e849b03625d540f488dd1ed2011c24d8069015a3b8c04a828883d306c400e819d034e1d1c1408f69081e2674510870480d30b5c2aa849505ae12843a180690e9206c400e81b3034e04242438387081e19540f48bbd1b7a35dc1028c5285af011c16b81a701720bba16bc0472c76154c1668553036200740d38047081e1f643ed9581127a3b8c36542cd93960db2164c0210ec10b1629e956727aa1a420a2c3d702890b0615181b1054909ee017827a808300d4020900e840b0d7c102404980924ad2117c3ad045d06261e38188832b14ec0ca413d8c7204f215bc0031ea100ce0208032853b20242014297815607f485e428b95da284a144c53506e10a1620b881884f70a242944205840a1f92135c33f0ef1087e10f85a6820307b4080426585d20c04855425d856e528c0e78873120108de008963a83175074aca414581822132099d32700221ed207ec3c90402163c33787710f92517a042c25513a5020e1f0801707bd01f64c892252452137c907406589365e22022c4351ed6311a008c06700ca01145098045008e012c091801100ca21340d481b5033e0a941eb8a11050a096c09b826480230194022800f01062594023884d02460f5c1e8819f00ca0a94041863d035201140098011001e08dc13d807d027e021409b825a810b118453c826a810701145094065808e213409181a9036a067c1eb804b010601941528285010a1d2c1b4826913b90216023884d01a2048a041c067067e011c4268123035206d40cf83d107ae005c007804500960e8413e8013054a0784142808501065fb4376873d0e621d0423484a326fa03f42ef852712d607c207ec13308d10216390825c8107012c5528047008a0614251825908d6020c6278c3318822d24b1180cd2e7a515a041d00b01062e846b98d611a8a282c02b987701ba1a341f580f1028a02140c5408387d20fec453900b1416015cc3b80f1028a021404180fc850b0a941e8984e8503197c33182ce84ff1fe4179809e84eb47cc81991e723d6191cb44426b808a07841214133911a40f208fc11f026621148a342698656099615c81f084c70b1c19581f084bb28fc47a4237854a17841358ae5046e387c46e40959bea025402394f12c7617aa0bfd4fb264e05fa0dbc1b71eba405c017907e84a3048c00b8f56846715145fd422f82c6545a116c3cd258e0b2c95c422b85e23ff2110c1670f01087636080030de107be00b812280df01bc80841e78c165c120f1c50b09ad076627193d083af1d2c2af41d5861a1bb20e8c123002e3aaa090c12110f20ad20e6c6252efd01563ca80548397048c7cd90c2838b168c3d887ab12b90706b858123218506f68a282f323c100ae376802a83770fd4b9c41979692313c619962b188104de310806b04720cbc33c819714d61884021806b047204dca2e867902463bc400b86ed0e7e19444e681ea832f18840358239065e19e408f417d80820a7201ec03f007a5a1a0a4c749099d0416082970082670bfc44e40e7898e18ec234409b8416267a02dc3c10f1901563d081f4805b083c073402b8dc2435a00cc93919f100560218019207a016c39b8019008640f4015805b0e965f1c3a0809f08b6281c27b801503da113cbf288110e6a07cc1fc802d2cfa30cc4d2933d205d00b60218019207a00ac02d874b002a07b422797e510221cd40f98acf2f8d005600c8043207a00ac02d874b0e8210144088015005a015404d82c100865f1c04f8a0709ee10141708043013e40f43fc82f505e644ac85481f701f2246cc3b8185002e2a1c3f8914480ab0064021903d0056016c39a805512da151a02ac02b00320b1c021903d0b6609d402d8405102201543a597c70e82027c0168a0709ee008c3ba896707ca0614099897b0186015cc3b81b5047e291c895881f228904ce021903d0e8259f4061402d8086006422d903c802b004400c8043207a00ac02d8741080a005416095930bee179a00ac02b0032010c81e805b0e82116c39b840510220b8400a804701850056015801900b6010c81e8735002204cc016874b2f8e1d0404f8a0709ee402c21688b7106218f402692c130ee005499789ea802b18f431f802d002a00442d982c50eea223c33883e482675d842e5409b8bee16d4061405b8086096a00cc02b0086204400c93d9265a284c0f581df0e7e)) (q (ReplayFast.packedGroup 6 0xd0e1338a2708260b6e8049115049a42da0e2c74308c6096a0c9c72f002e048c37386e50e861164230880d0ef624dc3cb81c5032600e44ee8a2320e6190c24c88012eaa5c2c54d834321a9073623187b9039a096a0b8c70906d60e5c2a981e52fde15e40b842d985b20b6c00d960882fb36c4bb6812281230b04091403d84fa0242019c17d006600f2164cf9b05aa4312011c023059105fe011817e8307008c0c1423b804608ea1d8c0230af509ce0118272875f008c3ba43ab804626721cfc0230edd0e760118966872f008c4b14395804625821c8c02312990e3e011894a871718c411987b8823b08843bf403f807e047442088b327f210bc91b4389811257340c28647115a22c445c930308ee59142ab9646870f10549f796568707027c047830926750e0601388ce86bf0d7c9fb437586b2430a1b8c3ab26b10d7635886b501e9014e029882c869f19a44f8434b8e2e4e0202fc05f09450d26305821c82430fbc09041b9803a27720bac26707a205d442f839703710d1624c87c285bb151416e431987c60c648624343aca6431a135c87b0fd25cd4312826a86771084199c12321860cc60d68382865f1ee411990c48657005c64f431f8a8a30fa185c14d006223ac2a7406180c210e42a28932860340a491b4169879a0e5a029c6470c26105c2f8886300a6105c45c8815097e05a4c0e42ff9226377217dc8d91cd90bbe1a483e685d3198c6ab8a1d097607aa172d4392a3a4fb207ec0fd066d0b762c586e12dca009215bc0111dc5069e13389d280c729040d382b705ba1d2c1b38063262a0c4c03a42dd90224fca16bc027255d0ade00e8a40834f29040d382d7056e29043a0874b06ce018c98a837900e90b5e52086df093d0ade52082298452090e013812284531b7c155422191364c4408f420d841a2f641a08bd4841b0d541a28c82838700742308465048506b608b975a8283200c39193d50b7904de104820d16e90076230801d035a04dc3a086072a86048c525401d835a00743a084610c0e538437694dd03861afc0a089a106da14bc0ee935a83ef5f3485441ad8e82118430382b7026e1bbc09186bf0d76113c29587f2833300440fb4191923a24ac0a69574826f1d040cc403d807a42c2097c0cd10b103fe2ab88f481fb04dc19c409b989a04b403a8d7110122edc6c980cd066901d603a83f918660b74096809b01fa03fc6558aa1025e0636b9c8903109201ec3aa40ff85ba0fe461980750246043c1fc816f186503f609183f901fa30ca04dc2dd024601d41fc8c33013603f607e8cae813701d41fc8c3305ba07fc408812d013603fc03d8ca326f620cc4658f6b086a5e5c1b540ff813601d416e812307f230cc021812d00f605bc81a818d0321026e16e8075004604b409180ff035a04b41fc8c3300f6088404d8ca28443154c38488110c5e1d34a0a97ed11be290a0d6c8070e120fe4619881107b215044b181f500f62b5c11182e50d0e18bc43486a681ff0fe461980fd821e05ba03ac3f918660b740ff812d176e2d8440380ff177a163c09188af05ae43141108bb301fa0f2c5cc8075035a0d9c29a89c881fb04b416e8bb716c203fc5de80fd16e508862c783f918662b5cb3140ff81fe1db41e782dd16c2204409188af218a0f0c5b9946d001a2b5c0f4836717262894bf940ff85ba2e645b08123115e0eb486283d905d22b9cc2a822901fe0882174c3f918662e4c1a2825d03d10b962a98811073e505412e42e1821e32d216bc3c716c104b60968bb9189e273c091816f80f6010c7fe412d989e36d46ca82d702de04b216ec20f10222ba4208825d27b105be107853502de2ba4208825d0fb904b65dc820300f64dec41c89052d3236ec41b88490eaa145c09682dd06ce34fa16bc2d71ae50b7e105843e85bb202c3fe8d73140236f216bcbb900f60d7c1048db5263a229c41d8bb926f63652144c7bf0f921a9a134cf0717e509963e1945907bd0986854824d21a5097600a836884670b4c3b6863080571dec01541ff83f6212c4f641e9824622bc86141c18452290a0cec1231ff905864b48161241d026e066868d013506562c7825c82f707fc2c1894482bb1a34403951e82af1c9c9ea8958800f47f400391f6816b1a3c8ac4069976e2d842c18bb480332fec0ca8d031a1a081c00c88032e9633e200cc1951a062fec686853f025e344c0ae881102f615040ce8d150032336c1e780b50afa167467c8d0902ca1f049e9890311fe23944778068816b1db42a08bfb032a340c3db86e519f202d4091899309a63724684401982f615040ca8d0317f6343429f8207025e043c00c884906b2055a00ccd1302f615041d680190f7e057444a822f0702184466a401982f615045fd80191a1906b610385bb267228b20cec17b0a8234340ca8d0317f614fc1ac856482f72fec686817b1a2a0d645fd81951a0604bcb308cf882f74d740aec17b02ba0674674417b99d206546818bfb1a1a14fc9de815d002e06b468a415d9a1a15040ae8ce9032a340c5fd853f02f64ef20cac19517f506b62c58cf8832b2ddc0ca8d131a1a081cb4c890510720d9403d95072ac5065602181c1035a34343848553032a069c0f5419583d218fc674835f032a33a41af8b7700f6010c00b90331a2a27543a0942a83d31f5c3ed80430b6507066868cf9038220344088d1519d2) (q (ReplayFast.packedGroup 6 0x253a052c1ff022e0ee45d38ba9014a2e045cf88070b7255bc06a890311fe2e44a9988e1119610d428384ad096611aca3b8ff9016b034c5d2408b810a005c034811700e2048c3d7857d011602d41d680da816b2e6c5ae8b9d100e55bc5c7836706e9022e00087af011641cc05a40db83fe2d942dc890310921fbc3f38b5a816b018c4ee408b8f2e1ebc372810307324e3c168836703b64b12042c0710dca1b9c00080390d0e15f403480170d9a1dec04288af16762cfc5a38b51075a03545a781fb0b72201ca4588ff0e024cfc46594b5050e12b2042c0710dca1b9c00080390afa005c0428be317ca2f4c105869b0b71021603886e50dce000401c80851886301c0dd8c44810b07f41d6806902360ee437286e7000201c400b812300721a1c3d587af0afa1b343bd80cd010a30ec6068c6500c616e448188ff120a238499f88cb10721424a5a8f73095a039414382472231021606681fd00d2046c1dc86e50dce00040388017024600e434387af0afa021405a8c0b100e145c16f96270142022a05ac57d0f5e1b94373800100720ee40fe83ad010a03343cb80692a7630ac05a95cb01ca307c4198367267e4e549af81db29b502d6034857d00021a1c03886e50dce54ec01c83b903fa0eb40428c2b019a046c366877b016a038c41b88331076238499f88cb125e14249af8f73095a0a1c12386a2816b1ebc031801702461b94373803900d202842ce8c5d0286022c88891090aa612d462a408b848e093c861874306ce4d94841408598722d146028807297d01c60388535002e048c37286e700021eac3d78085003a106c15187dc810b1fa42f189dd06d20c94043407180021ebc0318535282a1b94373803926ca2772000c7af0f2e25fc000880d081500063738797101a07d438484bb12fe146c3d78069002e000451d83a3077205ec6458c8106820212000c79712fe12ec00b8069101a146c37387af000205ec0fa87070dca05e4384807110ed02168f6853714a101c609181cb1f360b8c10690e1075a14ec61240018dce1e5c40681f5072a1c244bf851b0f5e01a4372801705a6040c12a866504e260f400083c3041a072a000c54119920fb45b78a3519a2338c67280cb026a0594000812111e24b0a034c6e7002e203403a80db00d202143d780b50116325416a83c302f601c205ac0850afa036c406806900ea25fc28d80171562072ca1d8332810b036c406806900ea146c558807501b601a425d81af101a1ee4001801703ea1c244bf851b23da0e8409181cb066607a455090c31156043c11d88a3114e2284624888b10ae21c4a82975f05e208c41e98bf310ea02ac62580850525022e117817b147501a637386e5035e036c40680fd0afa1ee41d08075007204b40068687002e1dec539809b100e022c0348401016a1ce45b088a7113e17c406595ad10764cfc072827b056901a61d0857d0b065124a1a9429114e227c2f888d1267e05c40348baf297252d4235821904fa09920b8d449113e4cfc453883b286a23cc123894081171b94373812d013603f42be8075007200340d780171742287c6b0808b28723dac235843502e2129207ec0750dca1b9c01c812d001a005c07e81a314e6026c36488072942265a0d1c0fd00ea005c5b08c95287a32ba07ec6e50dce04b401c800d00ea005c07e8b61192a082440494bf195d03f603a86e50dce00e4096800d07722e8407e809a82f7146c0fa83f304da0e5207ec3f5132d036e3b68075002e036c11782d481b7005c3cc83f100ea005c06d8891113e1db43cc83312a9603f206dc79900ea005c119876d0f32005c06d80fd82460b2206dc01702465dd437383910ed61db43cc87590fc22034405822f01fa0cfc1ff949b114e241c0d1817b01b6312a0d1c017072e2a8207ec123218a08c451b81a301fa08eeba48c18846330a40878c8881fb0b2c173833701fa08c402a8930846735c4657812301b63132117c3a3077232220d1c22f2a3232b202fc1a300bd087640182c484230b0c5c341e5822e0b720e6c6df054d07160d7869e8047004c011410183ba04020c9c01704a21bb413c91bd22260f1208cc2f3211103ae0758118829f01d467040d3896a2e8a05fd4092e7102ee008812480ab1cbc39d85350246015405d836b03263d5cbf685a506321a6498b40bb80aa1d0c22684610aa614d405f86e7017502fe0918535092e120c2d2849906d60c64177983c80ab048c39d8743089a118429a82db00aa02ec7ab8685068502ee372827310f60cec0e5405585b6048c39d874308b2118c230853504d60e2c02a80bb01a6071205dc0550a6a118423184590e861cec397812305b609ac1c582110aa6053c3dc876b0eda1b1c1b8865713d209f43bd84a3017e02ec13a80b714b629520a7c4630e861cec16d826b0dca0844397855301e60f4c12d8625265e12940a740d38dca048c397873b0e8614d40e684bb0f7210dc9979073043a225c25181e501a60ce411d41cd8f321dac119832f06e25ef419840558e861cec16d826b0e5e1eb43ca81cd00a90e2e1b590c32012093c88a426b824614d4378963706d6156c13590c285b7048c23184610a6a0dac16d81230dce14d439d860906860dac18c85d10e5e104c3bb8a2303890d0e23184610aa614d41a1836b86623e6c45789cf2f7a0be4414434386320d0c1f3838b2189) (ReplayFast.packedGroup 6 0x4ac1c6809d030502ae01180ab123a00f402c825e8157003c4c7887d0f06008c53789092aea13c421788b312264b040559591053627743578757279a063c38740ab801e263c43e878314de2424aba84f1085e22cc47c92c100ca00d4c3a80f90156037a07cc0ff0b31037e007898f10fa1e0c537957509e22ef2030d131051e4222011c45908ba003c03295750896037c33784910866263c0308023123a064407c40238046049206fc0df2aea12444c7812d09ea13cc48e800710f903e627a809281bf09f441f409398a601f6337812c80cb01f4084806501be01f40328093092a04240878031090e12640619137160e45043c992fb227a054c456409380fa04240328031060e043c00b827d226a226c06192c100b258fc3c4880f080a0ca40f9832680cb01f408480f9010e024c00b827d00ca44cc89a86df003a28549568947136a28348078f5f048e4472032c07d021203e404380930002005c13e830323ca1b7c4f88a0d06e6592c407876d00c903e6111801704fa03e450687af2282000c898807d0212024c535801d122a1e643bd8487092a44ec53686f509fe22b445988d511f259dc89e96a50aae09943be859881f301f4001913101da1ebc8a08109012629ac00e87ad00021b3400b827d258241f489394dd11fa03e4377860b14de266c27f803f079e192c64a82cd06c632aa07cc7af0212449c8a0800322621e943bd855b0d7e44f409484e905f6156489d809d2911024e17382f905fa44d4001913081071134890407d83de088c854404b98da045c096400b80063aaa003c123002e1bb40e8801d000e2ba4a0a8014800f009c07c807d0352001c09680170dda009c08486df00160a94025407d804e03e400b86ed000e04b436f802702120aac025c14f17e608145b94007812601f400386df004e01f4155801d1de63b7c4b986bf020a012c2518571010604441cd4083802e0f144fc404b8d7e4f0a003c6df03a2005c3768731004e0aac97b852b0a5e4aec22581dd00960f14003407d8352067c0da8017004e074400e86df00160a9404193730de2182c03e8edf13a60446b0f89dc8127005cbf6802703a2007436f95ed008603e404981b5033e06a403e800b0c16058c152875f12a9024e15589a52f89012e0138ac70017005c376873d1b62095436f800b036a0aac0c9804b2576024c1c988470a35012e00581b504aa36c436f82ab0326005c0d082512fda00741cd87e30dbe36c4155827700960b1c131811080970ae44ee400b802e1bb4bf6800b0c16012c10f86f10b6a0af4b90400b83a2005c37686df0e621cf4bf6801d008623d40bb81bf2bd236c423488f526fa04e405d81f300160a7a07cc1d1003a1b7c13e816f258227c40918017035236c4af486ed04a254a439e873112fe09dc0f997c32b2603e42b3963d2bf65972087c309006100e601c810f055627c4007859b0efe06b40ac9146835b005c67e8185060a012483e963b009644dc45a84fd2276120c8a0410f8b361dfc007810f0f0a05660bd80fb2bd2136c3529011013d037e36f889a80df595c4589303116e20c445692e30bf2207c58995712b823abc06f94f4806300c402186a48063118444d9147018606b40378031208101be89092150a72467476c88ad102e115c917921b0a1e05649134031835a448491791471136030c805921521ae01cc0a6803111660e0c476862100de138c38c864124360d2c91341ad88b6117435241a3864a0b620c5c4630dbe090c0b8417b8092108c0bcc2eb23c505c6230817105e60c1450989dd13f21c3c192818f06d20dbc152801482e305c423086a482e307444af400f801e010c81f416f80b25932007c00f00e60c0201ac04713e24b0413e805901061e24b3a8367024d003e0bd91f3003a48ec0bc9145212e088c22d921302f647cc0b891451d7222dc00e923b106208fc8cd803502de06f48e480fb202257040078a4482f709248a24047804e011c13e967d0e8a5d520bcc171008e58ec0de417182e205ec91b914502f243520bdc043205105e600e89b282e3451486a82fd23e505be00e923b228a0c14184823f240643540de818f2335058e1cf857709120ec209ac01d08c21f72090c16313bd032606480e4821f451489a8785228d040e36d82ed23c503f6b1d811e81e71e9c60340d580020352073c4870689038e000875281b710d499a40d5835e0154bf7839d15e9034e92c96cf0f9a1612052c18b1ed5022e000880d2d550216000899480e3095c64c406990de2784281944080ab005c00080398246166a000c80d000201540d78039073a1ee201cc055003a1cb402186e50dce2034001879901e6131c01c9735144a096a02ac04300aa1d0c50940558002010c0f7806912aa5f1427a86fe800300043cb87ab0f5e15f403486e50dce005c038846109761d0c02a92010072048c9ca90c50e0607e4457982713ca06b434e94be80e300043d780690dca1b9c00b80710072021422e84650246469486291a709f24572042c7970f561ebc40680850b221244073408580e21eac3d7865f010a022c24c81cc811700043d587af002e048c86297552e15021615181ea80e31e5c40681f50e1200043d780690b3a124489680068003021400b8123000201a408b816e8003021403886e50dce000401c86870afa01a400b86cd011602945af8b6506aa)))) (q (q (ReplayFast.packedGroup 6 0x22636d871700fa1bb486b8123035e150c0448b5116aa024c2aa8b4b254e19bc59e89c3169a1354b5e409380fa02245aa80650db61c5c37690d70246150c401809316822e54bd386fb13a2044c5a1893b038e221c116832081272d44091820f1b6204fc2db8a7d120624044828b4311c2245c49184b10a0e1bdc2598b3d1ff251b41bb40898db6150c032820b12b2240c49f80510112308403e88e10a0e12cc38b86ed21ae048c04981b5077e022410580650e2e01f437686db012e315a044c6db0a8601941058959120624fc028809d14fa5f84044806998262fb40dd80688113019404e97e10db6150c10589591206238428384b310061c0438b807d0dda435c0918061012606cc04480a1884a06bc95381a50076120c9498b231062573204ec6db0a86019410589591206238428384b3127e014447f88cb0e2e01f437690d70246308c04981b5008a316c04bc21d067e25ba022c0451ff1024e9528089877e1552032c6db00fa150c2c58b5500ca31b2041c357105101f603085430db6005c5f28b3b00cb18e4bf540618b1a080428a8901266e4d9c36d8543120624fc02889051072200c08d861900fa01940308b4280fb08045a08c131842305414b8bed297e01a6a368c0080cb1c5c36d81850246046c86b86ed0b1a08042a181c300ca055c88a9111067e16742aa844d0a25019628a89051072240499b88ff267e046c2a1858d0c32200c31c8b51188a30ec14b801928da30343498941048e145a030cc2d184e1a340ad4051868e2742027c10b105d013603b80c8808f010c819403587b20152015cbab1b12155c6c280351b1a011c64f81950b1e0134156802b1a9e4d2454582e51ad100ae0268d75006a36345d58d85008e327c0ca8ceb034e046c099802a809b36246908bab1b0a011c64f953b1ae9011e0bb80351b1a2eac6c48d850b3e35d42c58d6905ca11ac2ba84b303ca30f201ac32b1b0a3624403803502be0604bbc8d75007b046c20340359b1236145d5876308d635a4172858d1ae9008e00c8bfd17f218e410580d2802706bc0218065006a008c009975504fa00f4776972705d100f6021803500265d54011827d007a001c229825a807b003c01e866f009e04b201ec043006a09f409a803d006a001c40d403d801e01940098023014204ec02389f500a2403c0a6804d18da00f4623846918d210d405240518026003c14689f8808f011c027c023092a004c09d800f093226ac14686b3226d011e29a80230142019403e4035804600d4023811c806b166c009c023001e09f401a967d007a004c8b1803101862994390850303ed004e028803d04fa008c01a967d00ca1bb47ab872f0e76018405b804f0202154c0f988fd03e257f4009832280c312640114051807a09f401180352cfa12640b0404f84fa008c01a967d001e07dc14184ff13f900d60118035044200d4011827d2cfa013c050800f00ca0144018878300f90146011849902a1013e021802304fa59f40078065009e07dc817814d0125013e01a804f00a2008c13e967d00b226a47b4405985022372028c02304fa59f450b404f8a6a008c13e967d006a18bc24a89dd00861d5c57692aa806b010c13e8135006a00f413e800f00ca07ac2348435067e1bb409680750cde35dc5de80bd1b2d00f624a8022806b0194755898a8047019402886ed004600f44f89665004721f401a886d0046003c032891d0156024c021814b125500d6960804f03be09f44f881ed0d8a211c0118035001e0194034806100b221f417a8083123901a60a484ee809f010c027405980ca01a2027c05100b201940448023006a003c366804e80b327c402c8097123900f64f88023007a003a04bc023001e020eb32803c80b324ac028800f00ca020c0a5957d00b2018417a80898dda21f202cd2c113e2019413e80592c860f943c4820f064d020e0078065012501f60968d971b722a8c5de40698dda014601a80510e86262a028c06500460144007803500ea013e230804e80a300d4028874b10fa4b044f88717001e09f4b2180610046013c3578a6f018661dcb329371131e0bfc4594051a58227c413e9643023d00f6251866900fa55d401e8669025500f6230806900ca09f4b4f866900a220f42b8812308c602cc0d48171125621f4abf803d2c1e091c08097ed012e4472028c6cd009e11ac03e80650f0604b45de8d9702ba36e2027c66914de013c04e84fd00a201a6334898e80a359941a7404f813a18a4334804f27c2458c034805105222adc39080890a06430410d86af0906432c04186472192184c1c340898cd202748b1806900a20a4455b87212242118c9f0804f0c52431c81b91d504361abc076848300a22a6c90480830832191c04489ad240d02ae48e850314dd0276334887c80fb14d401ac1af006a27c2026cb550cde2d4201ac03504fa1f7201ac02314de55d40328035000e247427c807d18a6010c0c8403590fa003c01a804d051e0462026c035009a44c201ac02300fa21f40218065013a4b0413e80352c861c840c889e2809b21f402682f52cca247204eca6f2aea24acb2488b3122613dcac884690536277412686af268e44c203ec02314de003caba809d10fa13dc03e409d801e19bcaba8007123a13e4096404d8156001c00e8043001e008cac892c1125611a402686e3048e0a3c88e803d0946) (ReplayFast.packedGroup 6 0x13c022802f006e016c0668d6280b75ce4482883910a230da01bc04f008a1bac022801304165ce44828839009a23fc477818500b6073c0e980c7019a504c5578aab18625ce44818849041601ec0aa8e0b006e03bc417405bae72241441c88ff11de232c1058185017e0b7c4288079138230c40ae986d1d9e3dac237805380a65732027c02f008a2ea46c58d7d0416566448288391ace0334a6a8c3a809718dc33686a2805f0114009802f0096016c0278b6f16be167c06080652125013e027807b008a00bc375812f1861016e0278bad00f630fa025c02f008a012c6c58bad01d603346b5404b869a00bc02286eb04de012ca9c805b1ace528468e405b808a00bc02595390b1e004c0c286eb19be016c16f81cf287d012e0258044805f013c02286eb00fa00bc1a68069008a01f403f802f009e1bac03d8c3b00f60114137834d2942301203fc6eb1b162eb469188252e7100be027807d008a1bac017825900d32ea45c0868f008a16fcabd88ff048e28bc5cf402f809e01f40178557008a004c03d8c3b0dd6082c2df94a100d2347203ec07d14e60ab40278557008a1bac00985bf11fe232c03f807b01ba2f6461f8c3b17de30c4a2b858f30da3dac2358a8b0ade3b3c9a488c3184a22ec0d3947703c656ea03fc04f008a2ea45d68b5f145200b45cf868d2c6a093c2b2407d809e155c02286eb0026061403e8259131a26245d48b6f175a568c5cb83eb0eba02c45cf882d0b7e1a34c368817117223fcabd80f50cda19ac2b788cb0c66218c37e84a880fb061401785570dd601ec61d8c3100d3082c346951f30da0c542b7404f808a1bac02785171ace011402786eb0a2e5ce405f890303a621243aa8c30809f013c0228bad16be167c021903b00cb162c5d0404f808a013c025cbad04de2414491801316de2ea41a686eb00ca2e7c346986d01462e845d48633175a19b4156826f1206220c4c6818500962e5c0d389db05961b8408d831104960c3a025d3490d86012c0cd4065920a248c47f933f17522e045cf932500c307047b9404f808a1bac28b8d6b069a011437585bf120a20e407280cb0a2e004c68e86eb0a2e163c2df8905107203940e78923030a359c66f805b0c9a01841449847009e140c6b040618b1e16fc482883901ca145c5558d67155e038405380c7009a240499b8637009e10ac456810d1029016e1d0958b1a85013e28b858f1ac21b8408d870080971b449834045808a360c0158ba71872080c03d8a5f008e0da46b28569086a0ecc0e44045805630e45d3807b14be011c1b48ba70406360c6b2937b0ad220dc21a88490766516c6bc402b809e011402d802b0c720d9409e88890db62e82015c04500b6081cb5496cf120a20e44818849002600ac5648acb175635d40268d7f00f621442bf80e103a6031c04a804b02a9016e02280132d5230f401689c1138a30ccb9c8639120a4964bf589230d121a2c36786d50db24c3454b40518c72589c3e68140808b36245d48a0f008a30ea027cba713fe30e4022c07b0089012e08a804e808b0dcc023402d80962d3c5a48b51168a2024022802d169a2ceca568901266e0c5a025c013167a2d3c0168b4d1692012c5aa875b16a21fec0228b3b02ca212c2e6404b806a0142016c04b169e00b45aa8061008a2cec02d8b4480c300b45aa8045167622bc09183c710a643141e58b42805b2d3c0d7876b01162d240168b5280a32d4c0168b4e808b014400b8b55168a0eec0228b4880a3012c5748b53169e00b45a4404b80262cf2022cb4f0b16537a016c6db0e2e150c022802d0096014425984d700d2018403e8c572e72240c49f806480fb1b6c016804b00a212cc38b804509ae01a41d2406180c22d2a034c2e7002e1bb48f140618df2150c34b894311ce147c00b81c72ada2d52028c04b0e2e00b42aa80450212005c376831309220de2025c02d00c21b6c4258bdf06b659e2016c0610a861b6c025802d16762f94b9c890311fe24fc465805117aa3fe421a8f6b17b500b600b802c809700b400b802d008a01842a186db16762f94b9c808312063e6c49f805117aa012c9a192ff067e019631c8726809706bc1bf88550b3a050a016c04500c2150c36d807d00fe01a448089051216245c49188a901124d0c0168be917ca407c37b8f9b0a8251b40dd8bd2805b01f4044978526860114084804b0b3e00b2025c7170db6150c02286ed00fa01fc0348903127e014403280892f0a4d0c3bb871511c212cc40993170d0e024c282858b012e012a049c1090a86200c4eb859f2dd611aca8f8c45012611349524093884a187423086391529022636d854300fe01a4481893f0e2e1bb4022810923c6040c17389810e4e18e4025407f808a0424030854316aa2cec03f890b1152407c5a28a7d168600b424c86a880ff2d542c585430db901f62a188030db60efc032834713a2250c483806916aa162c2db40698a86082cb9c88e318d901962a18b411842308c041858b14fa3054bf08068808b150c36d807d00ca022403f8959120623fc48588e1127e232c454850700a212cc049804516aa407c5a24045808a407c60a8c3b1ff210d47b58c30808b31b40228c22812f020c61f40938e2e01f404485430aaa1b6c37690d70246019403f89591206238428384b310061c04212841d036a49b40d792a70366429c14880610141)) (q (ReplayFast.packedGroup 6 0x44840208a3309c60c940d19347153e5d8c955846900d6036438f8499090e039c9e8805f080a5fbc04d802b0826253a022c0431136023c087826103ae4cea019c0430066226c53280130dbe0b2c021800f021e00c4047907900de4cec85f838503450106020810f26750106021808e804b043c130808e801b079c00088cc801351b4002c0450082009402780090796001402d800d00a6030435482370bd50036012821100e60f1c006806313f1001601281af101e2b0c18688550eda00140dc400d809601842c78065005a303c36b8050801300940278061009a016c01a801707b20844029800d015a048c86283ad0012346a026c025009e1dec026805315d20844376837d2dde00c401b922e809b01843fd81fb009a0194601808d0019019603d8b8b11260842030cb8900f6303202dcb8d00f63042029cb5900f62f4a026c0250422163c026807b0aca14fc5bf8535170a5e4c3c88b7c809f0cfc1ac835b2dc20c346058c1117a6303c4298a410796300a026c8531805011602680430089013601281450081012e105820700590116056819c8083004c022804100262db403d8bea808b2db41018bea8083004c00c8b6d0082333c14a8cca8083004c5b68025008600545f5836700f60d648194025801a01140158025170e08246058211053a229c41d937b1a4d0096015804106a64c744538907004a2d640258510804b005c5c6802500590106020804500560d4c414894f0a6a15142be858b01aa3042020c041009e0132020c02b170e010c0208c0a809f0114015836101e501360158043181e01045c54045805634dc4058b891a52033419a8c0c80830dcc1af403d808600f444d800108c218fc22d96370de229ac35f80a915ad00f623081eb002203f423081eb0c7a06bc01e882b088e048c06080bb055612f44b5817c807b11840f581af012100de231895f007a00dc00986df000e062c007914722824fec231900f08b244dc02084fd2d1228642e4863927e900f623184612286062c509403b916e20c401d8388806f06bc007801308c6116424c8171036e44dc83e9657116e20c42418389227500be5bd807b17fd00ae022803d009e082c026802b1aee566448288391ac203344288c328057014c022804f005600bc01e804d006e15fc9f688ff11de232c2a28535039230fc5ec97af074e12cc7b584353085014e022804f005e00f402680370afe4fb44828923107223fc47788cb0a8a082c3758013030a30fc4e083a71ed60b94767959526f6014cac2404d808a00bc01b8045009e00f401785350056016c03280611ade55640e4804d099620cc1d383ab119650e47b5846b086a5bac30e836926ed0186022802f007a0194027820b0dd6162c03085bc80b7011401e802f00b6019618f8d7680b70114027805b00c3241441c804c80b74fb4a51858b192901360178045009e0e9c066868d10a230cc2c5879f008a013c105803d0dd616f447f88cb009a00bc0e4850b074e50e4aca8ecf1ed615bc31992e10881013e022804f005d00f60178045007a013e5d0804b8a8a00b201ec02b002e00044068045035e004c025803d04ae35f201ec001101a06bc038880700aa0e84000880d04ae33941e98d6f024200f2025c02b002e00bc02280550aae29cc1d08a1f009632540968165100e3e6c326404b80aa0e842a28c3b27da240499b953f17b100de0968545187500be017802b00aa005c5398045002600dc5d48b6f16be5b3c1e98901172e4cdc1a88ba0806f00bc0158055002e0e840228013006e012c027816500b60064403803d19c1016e017802b00aa005c5398045006e004c025804f0b0616e4480933707420434a9f83d3120a20e447f88ef119605945598d45025a35841f5876528c65c344038f6b0a320182027c55700aa0e8464e854113f65ce405f80eb07a623fc03c8077190e287c64a889111de5c34a3284b90425012e0158045005e005c01b80cd00aa0e846b38c93100e04c408d8d60806f00bc0158045035e00dc042805b1af900de015802f008a06bc0e98001101a095c6be818d186d00be02580450dd600dc539802f042e16ec482883900ca32846bb804f187d019601b802f008a1bac53982170b76241441c804b00ca32646b7804f186d019602580450dd600dc539802f042e16ec4828923107223fc47788cb0026019464e89f700d2324caca85172b0a3b3c7b5805388de01e402940698eb60c740e7885117b1019602286eb006e29cc01782170b76240499b8065031230ca032c0450dd600dc539802f042e16ec47f88ef28aa5ebc02589051072232ca1384b9009e30ec4e08c3100c3565428b8ecf1ed611bc0538284809f01ec03694d480970114375803714e600bc10b85bb1202245c5d68ba516be1d6c2578ba0806f00bc02286eb035e004c0278037175a2e9412285b711fe241499f88cb11de248c0258065173e1a3423680a30c6601840348b6f018223bc4c4898d030a280c5cb83eb2e1a0d7443088310162424c248908e80c301845c04069806e004c5b780c1035e00ac02286eb030a013c5d6802f174a09142db88ff119623bc0328ba1173e11bc4828923009603c40349413016a154c848406982da2e5c1e8826705510196a2981cf28ae2e7a01bc037009e01146b59739120a20e40668851187d00de0178045006e268c2c08d6e806f) (q (ReplayFast.packedGroup 6 0x400f85490f16006a001c013000a010c0008033000e0dbc001804500f6002c0108639004600a4013861d019a036a001c013000200cc021853500060112003c013000200cc01e80470a6a000a000c001002a0d9c4c5803c800b004c00c400380f6008a000c013006a0104000801d0072116c02a862f003200ac024977b1146219c1b980590e96014c27b803e8003016c009803500821b7c00780050086041c0228037000207bc003802f0022000c0da80308003004c0218045006a01041b98005020e1c3c02d80190c721b7c015804f051600340a680ed0002002400b40378026093c01d807b006d00160028050805f00140174023800a008a024c005026d00fe0028268807b00143ee4019800a006200ac005002900ee00288d2806f00144ec4035800a0312019c005109d00c600283e6805300146824027800a2fc2012c00516e900860028bfc803f00145bc401b800a2dc200bc00517fd002e0028bf88013013c02a809909f215440a3803e800b00142328017000a002401e81d50015005e00b800b00120ea200bc009000a002c22d82f701720f2c9a1846100ba278a005c005001200f4508804080130024002801d08b6002c3a5805300aa00e427b80748017002c114800b047a0022008c0490071002e002801d0b360024002801d07b20f5c008804e8013010c0048229000a002400e845b00ce00dc0058027036a0b040db80d10e2e0a04007805500722a941d580030d564fd2005c12300130cfc1b980050e96007422d862f2242014c0278045029a065a002c00500165b84004800500160f5c03380270555002e0918009903600140a28009001627742cd8087002e0c94031400b800a0f2c005401180ca00c2004c0050012002e027800b006a0d9c03a8331139e22bc06b811b022e0e845f4937517ad002e02d804f1f5a18e44e7400580d2002c01b801f0ea6038cbf689dd00361d5c008963b017603dc43f96c902463b8c084806700c20b045588005132206ac02f401f801600dc00d8069000e2ae415b8123004e004403382bf133259940bf88f48017206c033801b00d21c5c8b8804f00161d0c00097ed13ba015402984f900861d5c022937d0a160c2a005c055009e019c007827d0062166c061800b09320a64001831b0065002e02a92fb115a23542818067001e09f415f80290e42002c077816b0aae23d4b27803b003d006e034804d006e00943a9860b2c7a038cbf689dd0036004401086f106f608e2012c04d000e25cc01b80112c7602ec074845d0896002c02d805300ae009401c86ad09c2061a026c45900d200343a9860b01c658dc0308b1d009d0036021836913ba11640b3804d001a0094b8893b880d328441b9806080cb3eb436b97710db60b82030d2d5008d0136022804f00a6016c4ee828b064a00340268061001603b435b81868007000c9fd4063855a188a030c003096d017e001917680b7000c8a140058572001202cc00304a50156001913680a7000c89f404f800642a2026c00322610116001900e8083000c89940398006451a019c003225500a6001907c804b000c89c401f800644ea005d13d000706bc00580030086284c12d8041023d002e0058013007200dc00c800f0066116c0f0862f000e0cfc0018381044a61dc0128029141619e4b2b88b71062011400f802b00a26154196844f0a61007ea1a801f041202c2022c45b0006282c02180572cae22b440b84150bfa004c10a868d0d121a2c0b996532bfe1b4c227921a8067001c00180430e1e0bcc352400b8072001c005800302f5002e01c8df50072001c001804300ae093401980290cf20a9402c800b038a10141e58a1b05720662014c003008609fa005c2a504aa00e4003800330ee08940218057049a00cc22d8a0b044e10ac4589303116e20c411f801107420cfc009802b008a0f441338029000a227c00582b2808b00ac003800330ee00cc22d8a0b001e0cfc0098045030a067c0d481b501e20dcc1b484a301021cd41c7833d2bba0ae4340404587c61dec33a867714e6191400f4039808a0074001804300721c3c126822a808b000c06140398006030c00e89148067000c494402580060c140bc400380060094305801700060d24012c003091e000c22d80430049002e06580cf015d000e0218003001600cc003801d13f20c0c37f403380161b7c009803300060b2c021804d044a166c084804f0702003c0228039211a07640d19035240a47dc03783af059e0aec8de404f81f60b5c4cc404d8006010c4fc83050d4900ce005800300660074150804580860ac4182809e8067002c001804501f6001c2b680332369011600580030b362774581801b1ebd00ce0218240802f550c02a96368017000c022877e8007000c0269515002e00cc00581b102ea014200bc003009a54541c293152576004c01b83a1000a013c19f800b002e06d40b483d1083a33841b6801919fa2dccb1182af0135014612e836e809f000c02686f30bb608d44ee803d024d01360098003006e06bc07d80430066001c192800b002e06d45238a072f8e13c405d8cfd001e1e0c04f4033800600dc021823703d5002e09180038066000c3768033009a007400586c10086041cb6e8a3d0e66006cb2e897e809b00cc022c04304b6284c020c607007a4f42005c0330016262a019c0430066011444d833f0dbe) (ReplayFast.packedGroup 0 0x50026000c012802d0096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34334 : (runProg 6 (evenMask 217) (s34334,get4 s34334 0) p34334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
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
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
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
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h26 h76 h82 h88 h90 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3269 63),Z6736,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z4160 u103 103),(R (R Z7519 u24 24) u88 88),(R u15 Z762 15)⟩,⟨(R Z1630 u24 24),(R Z4953 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),Z5988,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z194,Z3564,(R (R Z6918 u24 24) u88 88),Z194⟩,⟨Z1082,Z4452,Z7759,Z1082⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5115,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2798 102),Z6147,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z7134,(R u65 Z447 65)⟩,⟨(R u26 Z1304 26),(R Z4668 u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2155,(R Z5404 u112 112),Z2155,Z2155⟩,⟨(R u63 Z3036 63),Z6315,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z3998 u72 72),(R Z7289 u82 82),(R u79 Z660 79)⟩,⟨Z1470,(R Z4802 u72 72),Z1470,Z1470⟩,⟨Z2351,Z5746,Z2351,Z2351⟩,⟨Z3193,Z6512,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,(R (R Z6765 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4264,(R (R Z7545 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4988 u76 76) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6028,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3615,Z7000,Z247⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4502 u120 120),Z7839,(R (R Z1123 u82 82) u88 88)⟩,⟨(R u102 Z1969 102),Z5147,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2881 u24 24),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3817,(R Z7177 u82 82),(R (R Z507 u76 76) u106 106)⟩,⟨Z1364,Z4704,Z1364,Z1364⟩,⟨Z2217,Z5462,Z2217,Z2217⟩,⟨Z3092,(R (R Z6363 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z704,(R (R Z4036 u72 72) u112 112),Z7333,Z704⟩,⟨Z1500,(R (R Z4852 u72 72) u106 106),Z1500,Z1500⟩,⟨Z2384,(R (R Z5834 u103 103) u112 112),Z2384,Z2384⟩,⟨Z3214,Z6563,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R (R Z6805 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z974 20),Z4308,Z7576,(R u20 Z974 20)⟩,⟨(R Z1789 u36 36),(R (R (R Z5029 u76 76) u103 103) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6071,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u102 Z293 102),Z3661,(R (R Z7082 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),(R Z4539 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2104,(R Z5189 u112 112),Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R Z6211 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3861,(R (R (R Z7211 u24 24) u82 82) u88 88),(R Z562 u76 76)⟩,⟨(R u26 Z1395 26),(R (R Z4738 u72 72) u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2252,(R Z5643 u112 112),Z2252,Z2252⟩,⟨Z3112,(R (R Z6399 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z722,(R Z4077 u76 76),(R (R Z7403 u24 24) u88 88),Z722⟩,⟨Z1516,(R Z4892 u72 72),Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R Z5853 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),Z6615,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,Z6844,(R u65 Z116 65)⟩,⟨Z1037,(R Z4354 u112 112),Z7693,Z1037⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5049 u76 76),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2743 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3710,Z7102,(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,(R (R Z4636 u103 103) u112 112),Z1287,Z1287⟩,⟨Z2139,(R Z5366 u106 106),Z2139,Z2139⟩,⟨(R u26 Z2984 26),Z6244,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z619 15),Z3886,(R Z7244 u82 82),(R u15 Z619 15)⟩,⟨(R u20 Z1412 20),(R (R Z4761 u72 72) u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2304,(R (R Z5725 u103 103) u106 106),Z2304,Z2304⟩,⟨(R u63 Z3137 63),Z6446,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4114 u76 76),(R (R Z7499 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R Z1548 u90 90),(R Z4916 u76 76),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2534 113),Z5922,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),Z6683,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3273 63),Z6744,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4170,(R (R Z7523 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R Z1653 u88 88),(R (R Z4959 u76 76) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2572 113),Z5999,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3574,(R (R Z6946 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1086,(R Z4460 u120 120),Z7766,Z1086⟩,⟨(R u102 Z1955 102),(R Z5131 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2808 63),Z6152,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z459,Z3763,Z7160,Z459⟩,⟨(R u26 Z1308 26),Z4676,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2162,(R Z5409 u120 120),Z2162,Z2162⟩,⟨(R u127 Z3050 127),Z6343,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z680,(R Z4005 u72 72),(R (R Z7307 u24 24) u88 88),Z680⟩,⟨Z1480,(R (R Z4810 u72 72) u120 120),Z1480,Z1480⟩,⟨Z2358,(R Z5750 u120 120),Z2358,Z2358⟩,⟨Z3197,Z6528,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3345,Z6776,(R u65 Z32 65)⟩,⟨Z917,(R Z4284 u103 103),(R (R Z7557 u24 24) u88 88),Z917⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z4995 u76 76) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),(R Z6036 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z259,Z3619,(R (R (R Z7039 u24 24) u82 82) u88 88),Z259⟩,⟨(R Z1127 u82 82),Z4512,Z7850,(R Z1127 u82 82)⟩,⟨(R Z1998 u40 40),(R Z5170 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6188 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z3828,(R Z7186 u82 82),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1371,(R (R Z4712 u112 112) u120 120),Z1371,Z1371⟩,⟨Z2231,(R (R Z5485 u103 103) u120 120),Z2231,Z2231⟩,⟨Z3096,(R (R Z6370 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z709,(R Z4046 u72 72),Z7349,Z709⟩,⟨Z1504,(R (R Z4856 u72 72) u120 120),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5841 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,Z6579,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,Z6818,(R u65 Z68 65)⟩,⟨(R u20 Z984 20),Z4320,Z7587,(R u20 Z984 20)⟩,⟨(R Z1817 u103 103),(R (R Z5036 u76 76) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2707 49),Z6083,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3668,(R (R Z7086 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1181,Z4545,Z1181,Z1181⟩,⟨Z2109,Z5316,Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R Z6216 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z578,Z3868,(R Z7215 u82 82),Z578⟩,⟨(R u20 Z1399 20),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2261,Z5658,Z2261,Z2261⟩,⟨Z3116,Z6408,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4092 u76 76) u103 103),(R (R Z7409 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1520,(R (R Z4899 u72 72) u112 112),Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R Z5858 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),Z6624,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,Z6870,(R u65 Z127 65)⟩,⟨Z1052,Z4362,Z7723,Z1052⟩,⟨(R u100 Z1868 100),(R (R Z5053 u76 76) u112 112),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2753,Z6119,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3725,Z7112,Z406⟩,⟨(R u26 Z1292 26),(R Z4644 u103 103),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2143,(R Z5370 u120 120),Z2143,Z2143⟩,⟨(R Z3012 u106 106),Z6256,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z631 15),Z3950,(R Z7251 u82 82),(R u15 Z631 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4766 u72 72),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2319,(R Z5730 u103 103),Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6456,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4126,(R (R Z7503 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4920 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z5959,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),Z6691,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3297 127),(R Z6751 u82 82),(R u65 Z20 65)⟩,⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4176 u112 112),(R (R Z7528 u24 24) u88 88),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R Z1657 u88 88),(R Z4965 u76 76),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2595 49),Z6011,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,(R (R Z6954 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1096,Z4470,Z7804,Z1096⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5137,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2820 63),Z6163,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z472,Z3773,Z7164,Z472⟩,⟨(R u26 Z1313 26),(R Z4684 u120 120),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2193,(R Z5414 u112 112),Z2193,Z2193⟩,⟨(R u127 Z3061 127),(R (R Z6353 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,(R (R Z4018 u72 72) u103 103),(R (R Z7312 u24 24) u88 88),Z690⟩,⟨Z1490,(R Z4827 u72 72),Z1490,Z1490⟩,⟨Z2367,(R (R Z5818 u103 103) u106 106),Z2367,Z2367⟩,⟨Z3201,Z6539,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R (R Z6793 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z963,Z4292,(R (R Z7561 u24 24) u88 88),Z963⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5004 u76 76) u103 103),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2652,Z6051,Z2652,Z2652⟩⟩,⟨⟨(R Z271 u38 38),Z3635,(R Z7043 u82 82),(R Z271 u38 38)⟩,⟨Z1142,(R Z4524 u103 103),Z1142,Z1142⟩,⟨Z2003,(R (R Z5175 u106 106) u120 120),Z2003,Z2003⟩,⟨(R u49 Z2926 49),(R Z6195 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z525 15),Z3832,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u15 Z525 15)⟩,⟨Z1382,(R Z4720 u112 112),Z1382,Z1382⟩,⟨Z2240,(R (R Z5491 u106 106) u120 120),Z2240,Z2240⟩,⟨Z3101,(R (R Z6383 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z714,(R Z4058 u76 76),Z7387,Z714⟩,⟨Z1508,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5845 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3223,Z6591,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,Z6828,(R u1 Z91 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4340 u103 103),Z7631,(R (R u20 Z991 20) u24 24)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5040 u76 76) u106 106),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2719 49),Z6091,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3686,(R (R Z7091 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1273,Z4552,Z1273,Z1273⟩,⟨Z2128,Z5341,Z2128,Z2128⟩,⟨Z2971,(R Z6223 u82 82),Z2971,Z2971⟩⟩,⟨⟨Z585,Z3876,(R Z7225 u82 82),Z585⟩,⟨Z1404,(R (R (R Z4748 u72 72) u76 76) u120 120),Z1404,Z1404⟩,⟨(R Z2268 u36 36),Z5662,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3120,Z6416,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z734 15),(R Z4098 u76 76),(R (R Z7489 u24 24) u88 88),(R u15 Z734 15)⟩,⟨Z1534,(R Z4905 u76 76),Z1534,Z1534⟩,⟨(R u113 Z2526 113),(R (R Z5869 u112 112) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),Z6660,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z139,Z3528,Z6880,Z139⟩,⟨Z1064,Z4426,Z7735,Z1064⟩,⟨(R Z1892 u38 38),Z5076,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),Z6124,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z421 1),Z3735,Z7122,(R u1 Z421 1)⟩,⟨(R u26 Z1296 26),(R Z4653 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2147,(R (R Z5393 u103 103) u112 112),Z2147,Z2147⟩,⟨(R (R Z3016 u90 90) u106 106),Z6288,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z645 79),Z3966,(R Z7255 u82 82),(R u79 Z645 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4791 u72 72) u103 103),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2338,(R (R Z5734 u106 106) u112 112),Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6474,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4140,(R (R Z7509 u24 24) u88 88),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4944 u76 76) u103 103),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),(R Z5964 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3261 127),Z6713,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R Z6760 u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4186,(R (R Z7533 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4984 u76 76) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6019,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R (R Z6958 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1110,Z4492,Z7833,Z1110⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5143,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6170 u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u26 Z476 26),Z3810,Z7170,(R u26 Z476 26)⟩,⟨Z1356,(R Z4694 u112 112),Z1356,Z1356⟩,⟨Z2204,(R Z5447 u106 106),Z2204,Z2204⟩,⟨Z3080,(R (R Z6358 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z694,(R Z4028 u72 72),(R (R Z7317 u24 24) u88 88),Z694⟩,⟨Z1495,(R (R Z4842 u72 72) u106 106),Z1495,Z1495⟩,⟨(R Z2373 u38 38),(R (R Z5824 u103 103) u112 112),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3210,Z6551,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,(R (R Z6801 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z4299 u112 112),(R (R Z7565 u24 24) u88 88),(R Z967 u84 84)⟩,⟨Z1783,(R (R Z5008 u76 76) u112 112),Z1783,Z1783⟩,⟨(R u20 Z2665 20),Z6060,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u102 Z282 102),Z3642,(R Z7052 u82 82),(R u102 Z282 102)⟩,⟨Z1167,Z4530,Z1167,Z1167⟩,⟨Z2090,(R Z5183 u112 112),Z2090,Z2090⟩,⟨Z2935,(R Z6202 u82 82),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z551 79),Z3854,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u79 Z551 79)⟩,⟨Z1390,Z4732,Z1390,Z1390⟩,⟨Z2245,(R Z5601 u106 106),Z2245,Z2245⟩,⟨Z3108,(R (R Z6390 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z718,(R Z4070 u76 76),Z7396,Z718⟩,⟨(R u26 Z1512 26),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2476 u40 40),(R (R Z5849 u106 106) u112 112),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3227,Z6607,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z6836,(R u1 Z103 1)⟩,⟨Z1026,(R Z4344 u106 106),Z7647,Z1026⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5045 u76 76),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2732 113),(R Z6104 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3701,Z7095,(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z4628 u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2134 u106 106),(R Z5356 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2979,(R Z6230 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z589,Z3881,(R Z7235 u82 82),Z589⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z4753 u72 72),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2300,(R (R Z5689 u106 106) u112 112),Z2300,Z2300⟩,⟨Z3124,Z6432,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4106 u76 76) u112 112),(R (R Z7495 u24 24) u88 88),(R u15 Z741 15)⟩,⟨Z1541,(R Z4910 u76 76),Z1541,Z1541⟩,⟨(R u113 Z2530 113),(R Z5886 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),Z6672,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3540,(R (R Z6887 u24 24) u88 88),(R u20 Z153 20)⟩,⟨Z1074,(R Z4444 u106 106),Z7755,Z1074⟩,⟨Z1897,(R Z5084 u112 112),Z1897,Z1897⟩,⟨(R Z2779 u38 38),Z6135,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3746,Z7127,(R u65 Z437 65)⟩,⟨(R u26 Z1300 26),(R (R Z4658 u106 106) u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2151,(R (R Z5400 u106 106) u120 120),Z2151,Z2151⟩,⟨(R u63 Z3024 63),(R (R Z6295 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z3980 u72 72),(R Z7282 u82 82),(R u79 Z656 79)⟩,⟨Z1464,(R Z4797 u72 72),Z1464,Z1464⟩,⟨Z2345,(R Z5739 u112 112),Z2345,Z2345⟩,⟨Z3175,Z6496,Z3175,Z3175⟩⟩,⟨⟨Z758,Z4146,(R (R Z7514 u24 24) u88 88),Z758⟩,⟨Z1606,(R (R Z4948 u76 76) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),Z6721,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3270 63),Z6737,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z4162 u106 106),(R (R Z7520 u24 24) u88 88),(R u15 Z763 15)⟩,⟨(R Z1631 u24 24),(R Z4954 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z5991,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3566,Z6927,(R u1 Z195 1)⟩,⟨Z1083,(R Z4454 u112 112),Z7762,Z1083⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5116,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2799 102),Z6148,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3760,Z7136,(R u65 Z449 65)⟩,⟨(R u26 Z1305 26),(R Z4669 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2156,(R Z5405 u120 120),Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z6316,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z669,(R Z4000 u72 72),(R Z7290 u82 82),Z669⟩,⟨Z1471,(R (R Z4806 u72 72) u106 106),Z1471,Z1471⟩,⟨Z2352,(R (R Z5747 u112 112) u120 120),Z2352,Z2352⟩,⟨Z3194,Z6516,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z6767,(R u65 Z29 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4266,(R (R Z7552 u24 24) u88 88),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4990 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6031,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z249,Z3616,Z7022,Z249⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4504 u120 120),Z7841,(R (R Z1124 u82 82) u88 88)⟩,⟨(R u102 Z1975 102),(R (R Z5165 u103 103) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z3823,(R Z7178 u82 82),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1366,Z4706,Z1366,Z1366⟩,⟨Z2219,Z5463,Z2219,Z2219⟩,⟨Z3093,(R (R Z6364 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z705,(R (R Z4038 u72 72) u120 120),Z7340,Z705⟩,⟨(R u26 Z1501 26),(R Z4853 u72 72),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2394 102),(R Z5838 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3215,Z6568,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,Z6806,(R u65 Z62 65)⟩,⟨(R u20 Z978 20),Z4310,Z7577,(R u20 Z978 20)⟩,⟨Z1791,(R (R (R Z5032 u76 76) u103 103) u112 112),Z1791,Z1791⟩,⟨Z2700,Z6072,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u72 72),Z3663,(R (R Z7083 u24 24) u88 88),(R Z294 u72 72)⟩,⟨(R Z1177 u88 88),(R Z4540 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2105,(R Z5190 u120 120),Z2105,Z2105⟩,⟨(R u113 Z2952 113),(R Z6212 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z569,Z3863,(R (R (R Z7212 u24 24) u82 82) u88 88),Z569⟩,⟨(R u26 (R u20 Z1396 20) 26),(R (R Z4739 u72 72) u76 76),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2254,(R Z5655 u103 103),Z2254,Z2254⟩,⟨Z3113,(R (R Z6400 u24 24) u88 88),Z3113,Z3113⟩⟩,⟨⟨Z723,(R Z4078 u76 76),(R (R Z7405 u24 24) u88 88),Z723⟩,⟨(R u26 Z1517 26),(R (R Z4894 u72 72) u112 112),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2510 49),Z5855,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),Z6616,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,Z6847,(R u65 Z117 65)⟩,⟨Z1046,(R Z4356 u112 112),Z7694,Z1046⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5050 u76 76),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2744 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3718,Z7106,(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1289 26),(R (R Z4638 u103 103) u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2140,Z5367,Z2140,Z2140⟩,⟨Z2986,Z6246,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z621 15),Z3902,(R Z7245 u82 82),(R u15 Z621 15)⟩,⟨Z1413,(R Z4763 u72 72),Z1413,Z1413⟩,⟨Z2313,(R Z5727 u103 103),Z2313,Z2313⟩,⟨(R u63 Z3139 63),Z6448,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4116 u76 76),(R (R Z7500 u24 24) u88 88),(R u79 Z746 79)⟩,⟨(R Z1549 u90 90),(R (R Z4917 u76 76) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2535 113),Z5934,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),Z6684,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3274 63),Z6747,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4172,(R (R Z7525 u24 24) u88 88),(R u15 Z767 15)⟩,⟨(R Z1654 u88 88),(R (R Z4962 u76 76) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2575 113),Z6000,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3575,(R (R Z6947 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1093,Z4464,Z7767,Z1093⟩,⟨(R u102 Z1956 102),Z5132,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2811 63),Z6155,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z463,Z3764,Z7161,Z463⟩,⟨(R u26 Z1309 26),(R Z4678 u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2189,Z5411,Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6344,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z686,(R Z4006 u72 72),(R (R Z7308 u24 24) u88 88),Z686⟩,⟨Z1481,(R Z4811 u72 72),Z1481,Z1481⟩,⟨Z2360,(R Z5751 u120 120),Z2360,Z2360⟩,⟨Z3198,Z6532,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,Z6777,(R u65 Z34 65)⟩,⟨(R u20 Z922 20),(R Z4286 u106 106),(R (R Z7558 u24 24) u88 88),(R u20 Z922 20)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z4998 u76 76) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z6039,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z261,Z3620,(R Z7040 u82 82),Z261⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4521 u103 103),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z1999 u40 40),(R Z5172 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2912,(R Z6190 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z512,Z3829,(R (R (R Z7188 u24 24) u82 82) u88 88),Z512⟩,⟨Z1375,(R Z4714 u112 112),Z1375,Z1375⟩,⟨Z2236,(R Z5488 u106 106),Z2236,Z2236⟩,⟨Z3097,(R (R Z6371 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z710,(R Z4048 u72 72),Z7350,Z710⟩,⟨(R u26 Z1505 26),(R Z4857 u72 72),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5842 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,Z6580,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,Z6819,(R u65 Z70 65)⟩,⟨(R u20 Z985 20),Z4322,Z7596,(R u20 Z985 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5037 u76 76) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2712 49),Z6084,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3680,(R (R Z7087 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1235,Z4547,Z1235,Z1235⟩,⟨Z2121,(R Z5319 u103 103),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z6218 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z579,Z3873,(R Z7216 u82 82),Z579⟩,⟨Z1400,(R (R Z4745 u72 72) u76 76),Z1400,Z1400⟩,⟨(R Z2263 u36 36),(R Z5659 u112 112),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3117,Z6411,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4094 u76 76) u106 106),(R (R Z7410 u24 24) u88 88),(R u15 Z730 15)⟩,⟨Z1528,(R (R Z4900 u72 72) u112 112),Z1528,Z1528⟩,⟨(R u49 Z2522 49),(R Z5859 u112 112),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3239 63),Z6628,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,Z6873,(R u65 Z128 65)⟩,⟨Z1053,Z4364,Z7724,Z1053⟩,⟨Z1871,(R (R Z5054 u76 76) u120 120),Z1871,Z1871⟩,⟨Z2755,Z6120,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z411 1),Z3726,Z7113,(R u1 Z411 1)⟩,⟨(R u26 Z1293 26),(R Z4646 u103 103),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2144,Z5371,Z2144,Z2144⟩,⟨(R Z3013 u90 90),Z6260,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z632 15),Z3954,(R Z7252 u82 82),(R u15 Z632 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4767 u72 72),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2326,(R Z5731 u103 103),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6460,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4128,(R (R Z7504 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4937 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z5960,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3258 127),Z6695,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3316 u112 112) u120 120),(R Z6752 u82 82),(R u65 Z21 65)⟩,⟨Z811,(R Z4178 u120 120),(R (R Z7529 u24 24) u88 88),Z811⟩,⟨Z1659,(R Z4979 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6012,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3591,(R (R Z6955 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R Z1097 u24 24),(R Z4482 u103 103),Z7811,(R Z1097 u24 24)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5140 u103 103),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z2826 63),Z6164,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u26 Z473 26),Z3774,Z7166,(R u26 Z473 26)⟩,⟨Z1341,Z4686,Z1341,Z1341⟩,⟨Z2197,(R Z5415 u120 120),Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R (R Z6354 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,(R (R Z4020 u72 72) u103 103),(R (R Z7314 u24 24) u88 88),Z691⟩,⟨Z1491,(R (R Z4831 u72 72) u106 106),Z1491,Z1491⟩,⟨(R Z2369 u38 38),(R (R (R Z5819 u103 103) u106 106) u112 112),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3203,Z6540,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,(R (R Z6794 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z4294,(R (R Z7562 u24 24) u88 88),(R Z964 u84 84)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5005 u76 76) u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u20 Z2654 20),Z6052,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R Z272 u38 38),Z3637,(R Z7047 u82 82),(R Z272 u38 38)⟩,⟨(R Z1150 u24 24),(R Z4525 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2083,(R Z5176 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R Z6196 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z530 15),Z3841,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u15 Z530 15)⟩,⟨Z1387,(R Z4724 u120 120),Z1387,Z1387⟩,⟨Z2241,(R Z5492 u106 106),Z2241,Z2241⟩,⟨Z3105,(R (R Z6384 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z715,(R Z4060 u76 76),Z7391,Z715⟩,⟨Z1509,(R (R Z4883 u72 72) u106 106),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,Z6595,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,Z6829,(R u1 Z92 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4341 u106 106),Z7641,(R (R u20 Z996 20) u24 24)⟩,⟨(R u100 Z1852 100),(R (R Z5041 u76 76) u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2724,Z6095,Z2724,Z2724⟩⟩,⟨⟨(R u15 Z318 15),Z3688,(R (R Z7092 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1274,(R (R Z4621 u103 103) u106 106),Z1274,Z1274⟩,⟨(R Z2130 u106 106),(R Z5345 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u26 Z2972 26),(R Z6226 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z586,Z3878,(R Z7226 u82 82),Z586⟩,⟨(R u26 (R u20 Z1405 20) 26),(R (R Z4749 u72 72) u76 76),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R u100 Z2276 100),(R (R Z5680 u103 103) u106 106),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3121,Z6420,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z735 15),(R Z4100 u76 76),(R (R Z7490 u24 24) u88 88),(R u15 Z735 15)⟩,⟨Z1535,(R Z4906 u76 76),Z1535,Z1535⟩,⟨(R u113 Z2527 113),(R (R Z5870 u112 112) u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3245 63),Z6663,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨Z141,Z3531,Z6881,Z141⟩,⟨Z1070,Z4428,Z7742,Z1070⟩,⟨(R Z1893 u38 38),Z5077,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2776 u38 38),Z6128,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z424 1),Z3739,Z7123,(R u1 Z424 1)⟩,⟨(R u26 Z1297 26),(R Z4654 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2148,(R Z5397 u106 106),Z2148,Z2148⟩,⟨(R (R Z3017 u90 90) u106 106),Z6290,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z3974 u72 72) u76 76),(R Z7256 u82 82),(R u79 Z646 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4792 u72 72) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2342,(R (R Z5735 u106 106) u120 120),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6476,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4142,(R (R Z7510 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4945 u76 76) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z5968,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3262 127),(R Z6714 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R Z6761 u82 82),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4188,(R (R Z7538 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4985 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6023,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3596,Z6995,(R u65 Z237 65)⟩,⟨Z1111,Z4496,Z7834,Z1111⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5144 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2860,(R Z6172 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u26 Z478 26),Z3813,Z7171,(R u26 Z478 26)⟩,⟨Z1361,(R Z4696 u112 112),Z1361,Z1361⟩,⟨Z2209,Z5452,Z2209,Z2209⟩,⟨Z3085,(R (R Z6359 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z695,(R Z4030 u72 72),(R (R Z7318 u24 24) u88 88),Z695⟩,⟨Z1496,(R (R Z4845 u72 72) u112 112),Z1496,Z1496⟩,⟨(R Z2374 u38 38),(R (R Z5828 u103 103) u112 112),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3211,Z6552,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3397,(R (R Z6802 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z969,(R Z4300 u112 112),(R (R Z7566 u24 24) u88 88),Z969⟩,⟨(R Z1786 u36 36),(R (R Z5009 u76 76) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6063,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u102 Z283 102),Z3644,(R (R Z7054 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1168,Z4534,Z1168,Z1168⟩,⟨Z2095,Z5186,Z2095,Z2095⟩,⟨(R u113 Z2940 113),(R Z6203 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3858,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u79 Z555 79)⟩,⟨Z1392,(R (R Z4733 u72 72) u76 76),Z1392,Z1392⟩,⟨Z2246,(R (R Z5628 u103 103) u112 112),Z2246,Z2246⟩,⟨Z3109,(R (R Z6392 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z719,(R Z4072 u76 76),(R (R Z7399 u24 24) u88 88),Z719⟩,⟨(R u26 Z1513 26),(R (R Z4887 u72 72) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2477,(R (R Z5850 u106 106) u120 120),Z2477,Z2477⟩,⟨Z3228,Z6608,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z6838,(R u1 Z104 1)⟩,⟨Z1027,Z4346,Z7673,Z1027⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5046 u76 76),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2733 113),Z6106,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3703,Z7096,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1283 u90 90),(R Z4630 u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2135,(R Z5360 u120 120),Z2135,Z2135⟩,⟨(R u26 Z2981 26),(R Z6232 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z590,Z3883,(R Z7237 u82 82),Z590⟩,⟨(R u26 (R u20 Z1409 20) 26),(R Z4755 u72 72),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2301,(R Z5692 u106 106),Z2301,Z2301⟩,⟨(R u63 Z3127 63),Z6435,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4108 u76 76) u112 112),(R (R Z7496 u24 24) u88 88),(R u79 Z742 79)⟩,⟨Z1542,(R (R Z4913 u76 76) u103 103),Z1542,Z1542⟩,⟨(R u113 Z2531 113),(R (R Z5898 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),Z6675,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3542,Z6895,(R u20 Z158 20)⟩,⟨Z1075,Z4446,Z7756,Z1075⟩,⟨(R u102 Z1905 102),(R Z5085 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),Z6136,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3749,Z7131,(R u65 Z440 65)⟩,⟨(R u26 Z1301 26),(R (R Z4660 u106 106) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2152,(R Z5401 u106 106),Z2152,Z2152⟩,⟨(R u63 Z3025 63),(R (R Z6296 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z3986 u72 72),(R Z7283 u82 82),(R u79 Z657 79)⟩,⟨Z1465,(R Z4798 u72 72),Z1465,Z1465⟩,⟨Z2347,(R Z5743 u112 112),Z2347,Z2347⟩,⟨Z3177,Z6499,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z759 15),Z4147,(R (R Z7516 u24 24) u88 88),(R u15 Z759 15)⟩,⟨(R Z1627 u24 24),(R (R Z4949 u76 76) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z5980,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),(R Z6731 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3271 63),Z6738,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R Z4164 u106 106),(R (R Z7521 u24 24) u88 88),(R u15 Z764 15)⟩,⟨Z1644,(R Z4955 u76 76),Z1644,Z1644⟩,⟨(R u113 Z2568 113),Z5995,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3569,(R (R Z6932 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z1084,(R Z4456 u112 112),Z7763,Z1084⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5120 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2801 u120 120),Z6150,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3761,Z7158,(R u65 Z450 65)⟩,⟨(R u26 Z1306 26),(R Z4670 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2157,Z5406,Z2157,Z2157⟩,⟨(R u127 Z3045 127),Z6320,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z671,(R Z4002 u72 72),(R Z7291 u82 82),Z671⟩,⟨Z1478,(R Z4807 u72 72),Z1478,Z1478⟩,⟨Z2354,(R Z5748 u112 112),Z2354,Z2354⟩,⟨Z3195,Z6520,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,Z6768,(R u65 Z30 65)⟩,⟨(R u26 (R u20 Z878 20) 26),Z4270,(R (R Z7553 u24 24) u88 88),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1712,(R Z4991 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6034 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z250,Z3617,Z7026,Z250⟩,⟨(R (R Z1125 u82 82) u88 88),Z4508,Z7845,(R (R Z1125 u82 82) u88 88)⟩,⟨Z1989,(R (R Z5168 u103 103) u112 112),Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6184 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z3826,(R Z7184 u82 82),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1369,Z4708,Z1369,Z1369⟩,⟨Z2225,(R (R Z5481 u103 103) u106 106),Z2225,Z2225⟩,⟨Z3094,(R (R Z6367 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z707,(R (R Z4040 u72 72) u120 120),Z7343,Z707⟩,⟨Z1502,(R Z4854 u72 72),Z1502,Z1502⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z5839 u106 106) u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3216,Z6571,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,Z6807,(R u65 Z63 65)⟩,⟨(R u20 Z979 20),Z4312,Z7583,(R u20 Z979 20)⟩,⟨(R u100 Z1799 100),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2701 49),Z6079,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z300,Z3665,(R (R Z7084 u24 24) u88 88),Z300⟩,⟨(R Z1179 u88 88),(R Z4542 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2107,(R Z5191 u120 120),Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R Z6214 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z574,Z3864,(R (R (R Z7213 u24 24) u82 82) u88 88),Z574⟩,⟨(R u26 Z1397 26),(R (R Z4740 u72 72) u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2255,(R Z5656 u106 106),Z2255,Z2255⟩,⟨Z3114,Z6402,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z726 15),(R Z4079 u76 76),(R (R Z7406 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R u26 Z1518 26),(R Z4897 u72 72),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2511 49),Z5856,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3235 63),Z6619,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,Z6855,(R u65 Z118 65)⟩,⟨Z1048,(R Z4358 u120 120),Z7696,Z1048⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2745 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3719,Z7107,(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1290 26),(R (R Z4640 u103 103) u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2141,Z5368,Z2141,Z2141⟩,⟨Z2992,Z6248,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z622 15),(R Z3943 u103 103),(R Z7246 u82 82),(R u15 Z622 15)⟩,⟨(R u20 Z1414 20),(R (R Z4764 u72 72) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2317,(R (R Z5728 u103 103) u112 112),Z2317,Z2317⟩,⟨(R u63 Z3140 63),Z6452,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4118 u76 76),(R (R Z7501 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R Z1551 u90 90),(R (R Z4918 u76 76) u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2536 113),Z5955,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3255 127),Z6686,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3291 127),(R Z6748 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R Z4174 u112 112),(R (R Z7526 u24 24) u88 88),(R u15 Z768 15)⟩,⟨Z1655,(R (R Z4963 u76 76) u120 120),Z1655,Z1655⟩,⟨(R Z2593 u82 82),Z6007,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z212 1),Z3577,(R (R Z6948 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1094,Z4466,Z7793,Z1094⟩,⟨(R u102 Z1957 102),(R Z5134 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2814 63),Z6158,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u26 Z465 26),Z3765,Z7162,(R u26 Z465 26)⟩,⟨(R u26 Z1310 26),(R Z4680 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2191,(R (R Z5412 u112 112) u120 120),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R (R Z6350 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R Z4007 u72 72),(R (R Z7309 u24 24) u88 88),Z688⟩,⟨Z1482,(R Z4812 u72 72),Z1482,Z1482⟩,⟨Z2361,Z5752,Z2361,Z2361⟩,⟨Z3199,Z6535,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z6778,Z35⟩,⟨Z960,(R Z4288 u106 106),(R (R Z7559 u24 24) u88 88),Z960⟩,⟨(R Z1736 u36 36),(R (R Z4999 u76 76) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,Z6040,Z2645,Z2645⟩⟩,⟨⟨(R Z269 u38 38),Z3632,(R Z7041 u82 82),(R Z269 u38 38)⟩,⟨Z1129,(R Z4522 u103 103),Z1129,Z1129⟩,⟨(R Z2001 u40 40),(R Z5173 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6192 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3830,(R Z7192 u82 82),(R u15 Z518 15)⟩,⟨Z1376,(R Z4716 u112 112),Z1376,Z1376⟩,⟨Z2237,(R Z5489 u106 106),Z2237,Z2237⟩,⟨Z3099,(R (R Z6372 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z711,(R Z4050 u76 76),Z7357,Z711⟩,⟨(R u26 Z1506 26),(R Z4858 u72 72),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5843 u106 106) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3221,Z6584,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3437,Z6823,(R Z87 u82 82)⟩,⟨(R u20 Z986 20),Z4326,Z7626,(R u20 Z986 20)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2717 49),Z6087,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3682,(R (R Z7089 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),Z4548,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2122,(R Z5320 u106 106),Z2122,Z2122⟩,⟨Z2965,(R Z6219 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z580,Z3874,(R Z7222 u82 82),Z580⟩,⟨Z1401,(R (R Z4746 u72 72) u76 76),Z1401,Z1401⟩,⟨(R Z2264 u36 36),(R Z5660 u120 120),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3118,Z6412,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4095 u76 76) u106 106),Z7451,(R u15 Z731 15)⟩,⟨Z1529,(R (R Z4902 u72 72) u120 120),Z1529,Z1529⟩,⟨(R u49 Z2524 49),(R Z5864 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3241 63),Z6656,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,Z6877,(R u65 Z129 65)⟩,⟨Z1058,Z4366,Z7726,Z1058⟩,⟨Z1885,(R (R Z5055 u76 76) u120 120),Z1885,Z1885⟩,⟨Z2764,Z6122,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z414 1),Z3729,Z7117,(R u1 Z414 1)⟩,⟨(R u26 Z1294 26),(R Z4648 u103 103),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2145,Z5372,Z2145,Z2145⟩,⟨(R (R Z3014 u90 90) u106 106),Z6264,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z634 15),(R Z3958 u112 112),(R Z7253 u82 82),(R u15 Z634 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4784 u72 72),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2327,(R Z5732 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6464,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4130,(R (R Z7507 u24 24) u88 88),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4939 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R Z5962 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3259 127),Z6700,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R Z6753 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4180 u120 120),(R (R Z7530 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4980 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6015,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,(R (R Z6956 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1098 u24 24),(R Z4484 u103 103),Z7814,(R Z1098 u24 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5141 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2847 127),Z6166,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z474,Z3794,Z7167,Z474⟩,⟨Z1344,Z4690,Z1344,Z1344⟩,⟨Z2198,(R Z5416 u120 120),Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R (R Z6355 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z692,(R (R Z4022 u72 72) u106 106),(R (R Z7315 u24 24) u88 88),Z692⟩,⟨Z1492,(R Z4836 u72 72),Z1492,Z1492⟩,⟨(R Z2370 u38 38),(R (R (R Z5820 u103 103) u106 106) u120 120),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3208,Z6547,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3393,(R (R Z6795 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z965 u84 84),Z4296,(R (R Z7563 u24 24) u88 88),(R Z965 u84 84)⟩,⟨Z1765,(R Z5006 u76 76),Z1765,Z1765⟩,⟨Z2658,Z6056,Z2658,Z2658⟩⟩,⟨⟨(R Z273 u38 38),Z3639,(R Z7048 u82 82),(R Z273 u38 38)⟩,⟨(R Z1153 u24 24),(R Z4526 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,(R Z5177 u106 106),Z2084,Z2084⟩,⟨(R u49 Z2929 49),(R Z6199 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3847,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u15 Z531 15)⟩,⟨Z1388,(R Z4726 u120 120),Z1388,Z1388⟩,⟨Z2242,(R Z5493 u106 106),Z2242,Z2242⟩,⟨Z3106,(R (R Z6387 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z716,(R Z4062 u76 76),Z7392,Z716⟩,⟨Z1510,(R (R Z4884 u72 72) u106 106),Z1510,Z1510⟩,⟨Z2467,(R (R (R Z5847 u106 106) u112 112) u120 120),Z2467,Z2467⟩,⟨Z3225,Z6596,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,Z6834,(R u1 Z101 1)⟩,⟨Z1023,(R Z4342 u106 106),Z7642,Z1023⟩,⟨(R u100 Z1853 100),(R (R Z5043 u76 76) u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2727 113),Z6100,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3697,(R (R Z7093 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1277,(R (R Z4622 u103 103) u106 106),Z1277,Z1277⟩,⟨(R Z2131 u106 106),(R Z5349 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2977,(R Z6227 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z587,Z3879,(R Z7227 u82 82),Z587⟩,⟨(R u26 Z1406 26),(R (R Z4750 u72 72) u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5683 u103 103) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3122,Z6428,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z737 15),(R Z4102 u76 76),(R (R Z7491 u24 24) u88 88),(R u15 Z737 15)⟩,⟨Z1536,(R Z4908 u76 76),Z1536,Z1536⟩,⟨(R u113 Z2528 113),(R Z5871 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z6667,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z146,Z3536,Z6882,Z146⟩,⟨Z1071,(R Z4438 u103 103),Z7744,Z1071⟩,⟨(R Z1894 u38 38),(R Z5081 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2777 u38 38),Z6131,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3742,Z7124,(R u1 Z426 1)⟩,⟨(R u26 Z1298 26),(R Z4656 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2149,(R Z5398 u106 106),Z2149,Z2149⟩,⟨Z3018,Z6292,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z3976 u72 72) u76 76),(R Z7278 u82 82),(R u79 Z647 79)⟩,⟨Z1447,(R (R Z4795 u72 72) u112 112),Z1447,Z1447⟩,⟨Z2343,(R Z5736 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6492,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4144,(R (R Z7511 u24 24) u88 88),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4946 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z5972,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R Z6762 u82 82),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4254,(R (R Z7540 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4986 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6024,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,Z6996,(R u65 Z239 65)⟩,⟨Z1112,(R Z4498 u112 112),Z7836,Z1112⟩,⟨(R u102 Z1967 102),(R Z5145 u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2870,(R Z6174 u82 82),Z2870,Z2870⟩⟩,⟨⟨Z481,Z3814,(R (R (R Z7174 u24 24) u82 82) u88 88),Z481⟩,⟨Z1362,(R Z4698 u120 120),Z1362,Z1362⟩,⟨Z2210,(R Z5456 u103 103),Z2210,Z2210⟩,⟨Z3086,(R (R Z6360 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z702,(R Z4032 u72 72),(R (R Z7319 u24 24) u88 88),Z702⟩,⟨Z1497,(R (R Z4846 u72 72) u120 120),Z1497,Z1497⟩,⟨(R u102 Z2382 102),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3212,Z6555,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,(R (R Z6803 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u20 Z972 20),(R Z4302 u120 120),Z7567,(R u20 Z972 20)⟩,⟨(R Z1787 u36 36),(R Z5010 u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2681 100),Z6067,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u102 Z291 102),Z3645,Z7063,(R u102 Z291 102)⟩,⟨Z1171,Z4536,Z1171,Z1171⟩,⟨Z2096,(R (R Z5187 u112 112) u120 120),Z2096,Z2096⟩,⟨(R u113 Z2943 113),(R Z6204 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3859,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u79 Z556 79)⟩,⟨Z1393,(R (R Z4735 u72 72) u76 76),Z1393,Z1393⟩,⟨Z2248,(R (R Z5634 u106 106) u112 112),Z2248,Z2248⟩,⟨Z3110,(R (R Z6395 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z720,(R Z4074 u76 76),(R (R Z7400 u24 24) u88 88),Z720⟩,⟨Z1514,(R (R Z4888 u72 72) u106 106),Z1514,Z1514⟩,⟨(R Z2478 u40 40),(R (R Z5851 u106 106) u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3229,Z6611,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z113,Z3462,Z6842,Z113⟩,⟨Z1031,Z4348,Z7691,Z1031⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5047 u76 76) u112 112),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2738 113),Z6107,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z354,Z3706,Z7097,Z354⟩,⟨(R Z1285 u90 90),(R Z4632 u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2137,Z5362,Z2137,Z2137⟩,⟨Z2982,(R (R Z6240 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z591,Z3884,(R Z7238 u82 82),Z591⟩,⟨(R u26 Z1410 26),(R Z4756 u72 72),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2302,(R Z5698 u112 112),Z2302,Z2302⟩,⟨(R u63 Z3128 63),Z6438,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4110 u76 76) u120 120),(R (R Z7497 u24 24) u88 88),(R u79 Z743 79)⟩,⟨Z1546,(R (R Z4914 u76 76) u106 106),Z1546,Z1546⟩,⟨(R u113 Z2532 113),Z5902,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),Z6676,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3543,(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z163 u36 36)⟩,⟨Z1076,Z4448,Z7757,Z1076⟩,⟨(R u102 Z1906 102),Z5087,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2789 102),Z6139,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,Z7132,(R u65 Z441 65)⟩,⟨(R u26 Z1302 26),(R (R Z4662 u106 106) u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2153,(R Z5402 u106 106),Z2153,Z2153⟩,⟨(R u63 Z3030 63),Z6300,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z3988 u72 72),(R Z7286 u82 82),(R u79 Z658 79)⟩,⟨Z1468,(R Z4800 u72 72),Z1468,Z1468⟩,⟨Z2348,(R Z5744 u120 120),Z2348,Z2348⟩,⟨Z3186,Z6500,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z760 15),Z4148,(R (R Z7517 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R Z1628 u24 24),(R Z4950 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),Z5982,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3272 63),Z6742,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4168,(R (R Z7522 u24 24) u88 88),(R u15 Z765 15)⟩,⟨Z1645,(R (R Z4958 u76 76) u103 103),Z1645,Z1645⟩,⟨(R u113 Z2569 113),Z5996,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,Z6936,(R u1 Z200 1)⟩,⟨Z1085,(R Z4458 u120 120),Z7765,Z1085⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5127,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2806,Z6151,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z452 65),Z3762,Z7159,(R u65 Z452 65)⟩,⟨(R u26 Z1307 26),(R Z4672 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2159,(R Z5408 u112 112),Z2159,Z2159⟩,⟨(R u127 Z3049 127),Z6332,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z676,(R Z4004 u72 72),(R (R Z7293 u24 24) u88 88),Z676⟩,⟨Z1479,(R (R Z4809 u72 72) u112 112),Z1479,Z1479⟩,⟨Z2355,(R Z5749 u112 112),Z2355,Z2355⟩,⟨Z3196,Z6527,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z6775,(R u65 Z31 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4282 u103 103),(R (R Z7556 u24 24) u88 88),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z4994 u76 76) u103 103),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z6035 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z258,Z3618,Z7030,Z258⟩,⟨(R Z1126 u88 88),Z4510,Z7848,(R Z1126 u88 88)⟩,⟨Z1990,(R (R Z5169 u103 103) u120 120),Z1990,Z1990⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6186 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3827,(R Z7185 u82 82),(R (R Z510 u90 90) u106 106)⟩,⟨Z1370,(R (R Z4710 u112 112) u120 120),Z1370,Z1370⟩,⟨Z2230,(R (R Z5484 u103 103) u112 112),Z2230,Z2230⟩,⟨Z3095,(R (R Z6368 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z708,(R Z4044 u72 72),Z7348,Z708⟩,⟨Z1503,(R (R Z4855 u72 72) u112 112),Z1503,Z1503⟩,⟨Z2401,(R (R Z5840 u106 106) u120 120),Z2401,Z2401⟩,⟨Z3217,Z6572,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,Z6817,(R u65 Z66 65)⟩,⟨(R u20 Z980 20),Z4318,Z7584,(R u20 Z980 20)⟩,⟨(R u100 Z1800 100),(R (R Z5035 u76 76) u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),Z6080,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3666,(R (R Z7085 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R Z4544 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2108,Z5192,Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R Z6215 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z576,Z3866,(R (R (R Z7214 u24 24) u82 82) u88 88),Z576⟩,⟨(R u26 Z1398 26),(R (R (R Z4743 u72 72) u76 76) u103 103),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2258,Z5657,Z2258,Z2258⟩,⟨Z3115,Z6404,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z727 15),(R Z4080 u76 76),(R (R Z7407 u24 24) u88 88),(R u15 Z727 15)⟩,⟨(R u26 Z1519 26),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2515 49),(R (R Z5857 u112 112) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3237 63),Z6623,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,Z6862,(R u65 Z126 65)⟩,⟨Z1051,(R Z4360 u120 120),Z7722,Z1051⟩,⟨(R u100 Z1864 100),(R (R Z5052 u76 76) u112 112),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2750,Z6118,Z2750,Z2750⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3722,Z7108,(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1291 26),(R Z4642 u103 103),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2142,(R Z5369 u112 112),Z2142,Z2142⟩,⟨Z3002,Z6252,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z630 15),(R Z3946 u106 106),(R Z7247 u82 82),(R u15 Z630 15)⟩,⟨Z1427,(R (R Z4765 u72 72) u120 120),Z1427,Z1427⟩,⟨Z2318,(R (R Z5729 u103 103) u120 120),Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z6455,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4120 u76 76),(R (R Z7502 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R Z1552 u90 90),(R Z4919 u76 76),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2537 113),Z5956,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),Z6688,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3294 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4175 u112 112),(R (R Z7527 u24 24) u88 88),(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),(R Z4964 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,Z6008,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3579,(R (R Z6949 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1095,Z4468,Z7796,Z1095⟩,⟨(R u102 Z1960 102),(R Z5135 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2815 63),Z6159,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u26 Z471 26),Z3767,Z7163,(R u26 Z471 26)⟩,⟨(R u26 Z1311 26),(R Z4682 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2192,(R Z5413 u112 112),Z2192,Z2192⟩,⟨(R u127 Z3057 127),(R (R Z6352 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,(R Z4008 u72 72),(R (R Z7310 u24 24) u88 88),Z689⟩,⟨Z1483,(R Z4826 u72 72),Z1483,Z1483⟩,⟨Z2364,(R (R Z5817 u103 103) u106 106),Z2364,Z2364⟩,⟨Z3200,Z6536,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R (R Z6779 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z961,Z4290,(R (R Z7560 u24 24) u88 88),Z961⟩,⟨(R Z1737 u38 38),(R Z5000 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,(R (R Z6048 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z270 u38 38),Z3633,(R Z7042 u82 82),(R Z270 u38 38)⟩,⟨Z1141,(R Z4523 u103 103),Z1141,Z1141⟩,⟨(R Z2002 u40 40),(R (R Z5174 u106 106) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6194 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3831,(R Z7196 u82 82),(R u15 Z519 15)⟩,⟨Z1381,(R Z4718 u112 112),Z1381,Z1381⟩,⟨Z2238,(R (R Z5490 u106 106) u112 112),Z2238,Z2238⟩,⟨Z3100,(R (R Z6380 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z713,(R Z4052 u76 76),Z7361,Z713⟩,⟨(R u26 Z1507 26),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5844 u106 106) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,Z6587,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z88,Z3445,Z6826,Z88⟩,⟨(R u20 Z990 20),(R Z4338 u103 103),Z7629,(R u20 Z990 20)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2718 49),Z6088,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3684,(R (R Z7090 u24 24) u88 88),(R u15 Z314 15)⟩,⟨(R u26 Z1241 26),Z4550,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2125,Z5325,Z2125,Z2125⟩,⟨Z2968,(R Z6220 u82 82),Z2968,Z2968⟩⟩,⟨⟨Z581,Z3875,(R Z7223 u82 82),Z581⟩,⟨(R u20 Z1402 20),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2266 u36 36),Z5661,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3119,Z6415,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4096 u76 76) u106 106),Z7485,(R u15 Z732 15)⟩,⟨Z1530,(R Z4903 u72 72),Z1530,Z1530⟩,⟨(R u113 Z2525 113),(R Z5865 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3242 63),Z6659,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z6878,(R u65 Z130 65)⟩,⟨Z1063,Z4424,Z7729,Z1063⟩,⟨Z1886,(R Z5056 u76 76),Z1886,Z1886⟩,⟨Z2768,Z6123,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z415 1),Z3733,Z7120,(R u1 Z415 1)⟩,⟨(R u26 Z1295 26),(R Z4652 u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2146,(R (R Z5390 u103 103) u106 106),Z2146,Z2146⟩,⟨(R (R Z3015 u90 90) u106 106),Z6276,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z643,(R Z3959 u112 112),(R Z7254 u82 82),Z643⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z4788 u72 72),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2331,(R Z5733 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3162 127),Z6472,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4138,(R (R Z7508 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4941 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,(R Z5963 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3260 127),Z6703,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R Z6754 u82 82),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4184,(R (R Z7531 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4983 u76 76) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),Z6016,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,(R (R Z6957 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),(R Z4488 u106 106),Z7817,(R Z1100 u24 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5142,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2850 127),Z6168,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u26 Z475 26),Z3808,Z7169,(R u26 Z475 26)⟩,⟨Z1355,Z4692,Z1355,Z1355⟩,⟨Z2203,(R Z5436 u106 106),Z2203,Z2203⟩,⟨Z3071,(R (R Z6356 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z693,(R (R Z4024 u72 72) u106 106),(R (R Z7316 u24 24) u88 88),Z693⟩,⟨Z1494,(R Z4838 u72 72),Z1494,Z1494⟩,⟨Z2371,(R (R Z5822 u103 103) u106 106),Z2371,Z2371⟩,⟨Z3209,Z6548,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3394,(R (R Z6796 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z4298 u112 112),(R (R Z7564 u24 24) u88 88),(R Z966 u84 84)⟩,⟨Z1782,(R Z5007 u76 76),Z1782,Z1782⟩,⟨(R u20 Z2660 20),Z6059,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨Z281,Z3641,(R Z7049 u82 82),Z281⟩,⟨(R Z1154 u24 24),(R Z4528 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,(R Z5180 u120 120),Z2089,Z2089⟩,⟨(R u49 Z2932 49),(R Z6200 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3848,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u79 Z550 79)⟩,⟨Z1389,(R Z4728 u120 120),Z1389,Z1389⟩,⟨Z2243,(R (R Z5503 u112 112) u120 120),Z2243,Z2243⟩,⟨Z3107,(R (R Z6388 u24 24) u88 88),Z3107,Z3107⟩⟩,⟨⟨Z717,(R Z4064 u76 76),Z7395,Z717⟩,⟨(R u26 Z1511 26),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2475 u40 40),(R (R Z5848 u106 106) u112 112),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3226,Z6600,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,Z6835,(R u1 Z102 1)⟩,⟨Z1025,(R Z4343 u106 106),Z7646,Z1025⟩,⟨(R u100 Z1854 100),(R (R Z5044 u76 76) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2731 113),(R Z6102 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3699,(R (R Z7094 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1280,(R (R Z4624 u103 103) u106 106),Z1280,Z1280⟩,⟨(R Z2133 u106 106),Z5352,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u26 Z2978 26),(R Z6228 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z588,Z3880,(R Z7228 u82 82),Z588⟩,⟨(R u26 Z1407 26),(R Z4752 u72 72),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2295,(R Z5688 u106 106),Z2295,Z2295⟩,⟨Z3123,Z6430,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z739 15),(R Z4104 u76 76),(R (R Z7493 u24 24) u88 88),(R u15 Z739 15)⟩,⟨Z1540,(R Z4909 u76 76),Z1540,Z1540⟩,⟨(R u113 Z2529 113),(R Z5872 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),Z6668,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3538,(R Z6884 u82 82),(R u20 Z147 20)⟩,⟨Z1072,(R Z4440 u103 103),Z7754,Z1072⟩,⟨(R Z1896 u38 38),Z5083,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2778 u38 38),Z6132,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3745,Z7126,(R u65 Z434 65)⟩,⟨(R u26 Z1299 26),(R (R Z4657 u106 106) u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2150,(R (R Z5399 u106 106) u112 112),Z2150,Z2150⟩,⟨(R u63 Z3023 63),(R (R Z6294 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z3978 u72 72),(R Z7279 u82 82),(R u79 Z648 79)⟩,⟨Z1452,(R (R Z4796 u72 72) u120 120),Z1452,Z1452⟩,⟨Z2344,(R Z5737 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6495,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4145,(R (R Z7512 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4947 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,Z6720,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R Z6763 u82 82),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4262,(R (R Z7541 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4987 u76 76) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6025,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z244,Z3614,Z6999,Z244⟩,⟨Z1122,(R Z4500 u112 112),Z7837,Z1122⟩,⟨(R u102 Z1968 102),Z5146,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2880 u40 40),(R Z6176 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3816,(R Z7176 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1363,(R Z4700 u120 120),Z1363,Z1363⟩,⟨Z2212,(R Z5457 u106 106),Z2212,Z2212⟩,⟨Z3088,(R (R Z6362 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨Z703,(R (R Z4034 u72 72) u112 112),Z7332,Z703⟩,⟨Z1499,(R (R Z4851 u72 72) u103 103),Z1499,Z1499⟩,⟨(R u102 Z2383 102),(R (R Z5833 u103 103) u112 112),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3213,Z6559,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,(R (R Z6804 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z973 20),(R Z4304 u120 120),Z7573,(R u20 Z973 20)⟩,⟨(R Z1788 u36 36),(R Z5011 u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2687 100),Z6068,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u102 Z292 102),Z3647,(R (R Z7068 u24 24) u88 88),(R u102 Z292 102)⟩,⟨Z1174,(R Z4538 u112 112),Z1174,Z1174⟩,⟨Z2099,(R Z5188 u112 112),Z2099,Z2099⟩,⟨(R u113 Z2946 113),(R Z6210 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3860,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u79 Z557 79)⟩,⟨Z1394,(R (R Z4736 u72 72) u76 76),Z1394,Z1394⟩,⟨Z2249,(R (R Z5635 u106 106) u120 120),Z2249,Z2249⟩,⟨Z3111,(R (R Z6398 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨Z721,(R Z4076 u76 76),(R (R Z7401 u24 24) u88 88),Z721⟩,⟨Z1515,(R (R Z4890 u72 72) u112 112),Z1515,Z1515⟩,⟨(R Z2479 u40 40),(R Z5852 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3232 63),Z6612,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z6843,(R u65 Z115 65)⟩,⟨Z1032,Z4350,Z7692,Z1032⟩,⟨(R u100 Z1858 100),(R (R Z5048 u76 76) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2739 113),Z6108,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z364,Z3708,Z7101,Z364⟩,⟨(R Z1286 u90 90),(R (R Z4634 u103 103) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2138,(R Z5365 u103 103),Z2138,Z2138⟩,⟨(R u26 Z2983 26),Z6242,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z618,Z3885,(R Z7243 u82 82),Z618⟩,⟨(R u20 Z1411 20),(R Z4757 u72 72),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2303,(R Z5704 u112 112),Z2303,Z2303⟩,⟨(R u63 Z3136 63),Z6444,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4112 u76 76) u120 120),(R (R Z7498 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R Z1547 u90 90),(R Z4915 u76 76),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2533 113),Z5918,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),Z6679,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3563,(R Z6907 u82 82),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1081,Z4450,Z7758,Z1081⟩,⟨(R Z1923 u103 103),(R Z5095 u106 106),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u102 Z2796 102),Z6140,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,Z7133,(R u65 Z446 65)⟩,⟨(R u26 Z1303 26),(R (R Z4664 u106 106) u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2154,Z5403,Z2154,Z2154⟩,⟨(R u63 Z3031 63),Z6308,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z3990 u72 72),(R Z7287 u82 82),(R u79 Z659 79)⟩,⟨Z1469,(R Z4801 u72 72),Z1469,Z1469⟩,⟨Z2349,Z5745,Z2349,Z2349⟩,⟨Z3189,Z6504,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z761 15),(R Z4158 u103 103),(R (R Z7518 u24 24) u88 88),(R u15 Z761 15)⟩,⟨Z1629,(R Z4951 u76 76),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z5984,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z6735,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34334 ok34334)
