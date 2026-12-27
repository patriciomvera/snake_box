import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s17457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150666037728258162766) (lf 57349) (lf 57349)) (node (lf 16443187381) (lf 8560054953404329705510) (lf 16443187381) (lf 16443187381)) (lf 67626206978123) (lf 3326217)) (node (node (lf 11476787339) (lf 1004411579695415334) (lf 11476787339) (lf 11476787339)) (node (lf 565315) (lf 1044936275868319800) (lf 565315) (lf 565315)) (lf 1876165) (lf 3539297)) (node (node (lf 10134659209) (lf 122610311200848) (lf 10134659209) (lf 10134659209)) (lf 1044953874296242312) (lf 62129722695761) (lf 918834384642424872)) (node (node (lf 1368103) (lf 7453232280287582666764) (lf 1368103) (lf 1368103)) (lf 7583965257) (lf 136904835801273) (lf 9150548929844295155764))) (node (node (node (lf 872488965) (lf 122607895044152) (lf 872488965) (lf 872488965)) (node (lf 1515577) (lf 7305739408983605051434) (lf 1515577) (lf 1515577)) (lf 6241820701) (lf 3457325)) (node (node (lf 1171471) (lf 122606955888682) (lf 1171471) (lf 1171471)) (node (lf 1026930679425286276) (lf 8117513256112264724548) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9076870068535266164902) (lf 3506545)) (node (node (lf 3959660571) (lf 127558314983528) (lf 3959660571) (lf 3959660571)) (lf 8634058123378647646346) (lf 66528306159701) (lf 864786790262095916)) (node (node (lf 90068884532267569981440010) (lf 828739304498331660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 48933972369477) (lf 16846119099) (lf 7896107289032050409536))) (node (node (node (lf 4764803079) (lf 122604674187272) (lf 4764803079) (lf 4764803079)) (node (lf 16845856947) (lf 828760195219259442) (lf 16845856947) (lf 16845856947)) (lf 1827023) (lf 3178821)) (node (node (lf 5570453523) (lf 972882535221231672) (lf 5570453523) (lf 5570453523)) (node (lf 44535120453701) (lf 1044943972449714246) (lf 44535120453701) (lf 44535120453701)) (lf 1117024664621465800) (lf 918820090991108124)) (node (node (lf 86322065875085) (lf 747672312182259720) (lf 86322065875085) (lf 86322065875085)) (lf 59929625501773) (lf 9298276040563618513076) (lf 927851479636181036)) (node (node (lf 16040452263) (lf 972854491232206860) (lf 16040452263) (lf 16040452263)) (lf 64327672045589) (lf 2056439) (lf 963880277192114248))) (node (node (node (lf 9740205152082650513412) (lf 1004396185324437524) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 138550948823196) (lf 7969903268128231079992) (lf 138550948823196) (lf 138550948823196)) (lf 1925351) (lf 3342667)) (node (node (lf 83418980840616371454885892) (lf 122608834707526) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 57730333810761) (lf 110016382146554406048989228) (lf 1134992876326191132)) (node (node (lf 1564823) (lf 8560181037701221892104) (lf 1564823) (lf 1564823)) (lf 1695823) (lf 66528440393833) (lf 900815588623450158)) (node (node (lf 31339638579221) (lf 828743702544842772) (lf 31339638579221) (lf 31339638579221)) (lf 66526426882133) (lf 17249050873) (lf 1080976068271833164)))) (node (node (node (node (lf 90119) (lf 1135024762163740756) (lf 90119) (lf 90119)) (node (lf 16443154581) (lf 8560118003799113007142) (lf 16443154581) (lf 16443154581)) (lf 9224371956933029675210) (lf 3326221)) (node (node (lf 7453250302387237781643) (lf 1004421475300212774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1614019) (lf 7969885260326791331908) (lf 1614019) (lf 1614019)) (lf 7047274567) (lf 3178857)) (node (node (lf 14563860617) (lf 1004421478253002834) (lf 14563860617) (lf 14563860617)) (lf 99740291233317385855918146) (lf 17248952553) (lf 918844280247222312)) (node (node (lf 100067236438150) (lf 6789167508031340363788) (lf 100067236438150) (lf 100067236438150)) (lf 63228026200147) (lf 9187586568371679461560) (lf 7379562420672666271798))) (node (node (node (lf 4630618117) (lf 1004393985495842824) (lf 4630618117) (lf 4630618117)) (node (lf 66524816023605) (lf 828755797172748330) (lf 66524816023605) (lf 66524816023605)) (lf 68725718556701) (lf 3162419)) (node (node (lf 1171591) (lf 1004411580500721714) (lf 1171591) (lf 1171591)) (node (lf 47834057990151) (lf 9002983993249698086980) (lf 47834057990151) (lf 47834057990151)) (lf 66528037642313) (lf 3375481)) (node (node (lf 12550643867) (lf 6124949611188743929864) (lf 12550643867) (lf 12550643867)) (lf 51132727140427) (lf 112434676557187077582389332) (lf 981883680853491756)) (node (node (lf 128654538793098) (lf 882782498147827724) (lf 128654538793098) (lf 128654538793098)) (lf 64327672045651) (lf 14020102025499227553884) (lf 963875879145603136))) (node (node (node (lf 10134560903) (lf 1004400582834143244) (lf 10134560903) (lf 10134560903)) (node (lf 12953542837) (lf 7748515317645549535288) (lf 12953542837) (lf 12953542837)) (lf 1585337443753328672) (lf 3293509)) (node (node (lf 14161191059) (lf 122607895412792) (lf 14161191059) (lf 14161191059)) (node (lf 48933703852103) (lf 972888577434910794) (lf 48933703852103) (lf 48933703852103)) (lf 7315742763) (lf 1117004865827602467)) (node (node (lf 10537312397) (lf 765686708812726280) (lf 10537312397) (lf 10537312397)) (lf 51132458639373) (lf 1135043461982748852) (lf 1117002666804314156)) (node (node (lf 1974465) (lf 1098955282677628940) (lf 1974465) (lf 1974465)) (lf 47834326425623) (lf 2023647) (lf 1135017065582329928))) (node (node (node (lf 1122437) (lf 1004411578487455764) (lf 1122437) (lf 1122437)) (node (lf 516151) (lf 990893079265935416) (lf 516151) (lf 516151)) (lf 1876069) (lf 3244369)) (node (node (lf 10537312389) (lf 1044957722384859206) (lf 10537312389) (lf 10537312389)) (lf 119310502125765) (lf 7449960527) (lf 918820091528314908)) (node (node (lf 999903581216882830) (lf 74774039101448) (lf 999903581216882830) (lf 999903581216882830)) (lf 12322920480632667160590) (lf 66528305946681) (lf 7527172400960118521908)) (node (node (lf 12416622771) (lf 8117450179329202356244) (lf 12416622771) (lf 12416622771)) (lf 5973385289) (lf 17249018049) (lf 8855419052257054507084)))) (node (node (node (node (lf 1138821) (lf 1117024657037197396) (lf 1138821) (lf 1138821)) (node (lf 93696104730989123407757334) (lf 891803991053746214) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810525) (lf 3391773)) (node (node (lf 9887797121270128132100) (lf 1099000915765919782) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1613893) (lf 909834882237677636) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 3178861)) (node (node (lf 14564139157) (lf 1099000918718709842) (lf 14564139157) (lf 14564139157)) (lf 120410416455883) (lf 7852679219) (lf 1117002666804314152)) (node (node (lf 31338833174537) (lf 801717704855011340) (lf 31338833174537) (lf 31338833174537)) (lf 102158438002440724053245970) (lf 8389615675) (lf 9150485880549023481910))) (node (node (node (lf 10000375941) (lf 1004410478170505224) (lf 10000375941) (lf 10000375941)) (node (lf 16711622839) (lf 9002893906963499352106) (lf 16711622839) (lf 16711622839)) (lf 139103053652125) (lf 3359035)) (node (node (lf 13892968591) (lf 1044957721042681906) (lf 13892968591) (lf 13892968591)) (node (lf 118211393167559) (lf 9003056050843736145988) (lf 118211393167559) (lf 118211393167559)) (lf 108807751488355205487820872) (lf 3187075)) (node (node (lf 14698111115) (lf 7305541231908302716936) (lf 14698111115) (lf 14698111115)) (lf 59928551710789) (lf 139104933028083) (lf 918839882200645676)) (node (node (lf 164933992292394) (lf 8560181039900245147660) (lf 164933992292394) (lf 164933992292394)) (lf 64327135158293) (lf 1153060609606975708) (lf 918844280784126024))) (node (node (node (lf 13355835527) (lf 122604942393356) (lf 13355835527) (lf 13355835527)) (node (lf 16980074653) (lf 882806689282687032) (lf 16980074653) (lf 16980074653)) (lf 876647) (lf 3227975)) (node (node (lf 14161240211) (lf 122608700489796) (lf 14161240211) (lf 14161240211)) (node (lf 48933166964745) (lf 1044956066809086032) (lf 48933166964745) (lf 48933166964745)) (lf 16846250155) (lf 1117024657037197347)) (node (node (lf 990878240020267148) (lf 828737105475076104) (lf 990878240020267148) (lf 990878240020267148)) (lf 112713566560397) (lf 7986667575) (lf 117653516222508)) (node (node (lf 92487031319405306755432466) (lf 9003056020057410568204) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 119311441649815) (lf 2105473) (lf 9150666034429723279432))) (node (node (node (lf 1138699) (lf 1004421474092253204) (lf 1138699) (lf 1138699)) (node (lf 1564855) (lf 8560235107285029503032) (lf 1564855) (lf 1564855)) (lf 7852630117) (lf 3424599)) (node (node (lf 5838921751) (lf 1004418179181199434) (lf 5838921751) (lf 5838921751)) (lf 128106595147913) (lf 16175194319) (lf 1116978477548601372)) (node (node (lf 319523) (lf 6789068428839538032652) (lf 319523) (lf 319523)) (lf 1071978770998050958) (lf 113643749955258445145505848) (lf 9150485879449511854132)) (node (node (lf 12148170901) (lf 8117513229723985657876) (lf 12148170901) (lf 12148170901)) (lf 136903762043081) (lf 3195139) (lf 981897974504915022)))) (node (node (node (node (lf 1204359) (lf 9150666044325327929434) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925158) (lf 6789203553321033809962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241869853) (lf 3490079)) (node (node (lf 10537246853) (lf 1004418177033715754) (lf 10537246853) (lf 10537246853)) (node (lf 97926681115941660810297348) (lf 1044942872669454404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911015) (lf 3285391)) (node (node (lf 118759605059732) (lf 1099000919121363032) (lf 118759605059732) (lf 118759605059732)) (lf 120410416439435) (lf 16577880275) (lf 131948912214056)) (node (node (lf 1400875) (lf 7453313345080875483148) (lf 1400875) (lf 1400875)) (lf 1089988771729391762) (lf 16980599003) (lf 7527172404258653405242))) (node (node (node (lf 13221666949) (lf 1004418174752014344) (lf 13221666949) (lf 13221666949)) (node (lf 1531963) (lf 1044928579018293290) (lf 1531963) (lf 1531963)) (lf 1135028616763637916) (lf 3440961)) (node (node (lf 9530605704) (lf 1004411580903374904) (lf 9530605704) (lf 9530605704)) (node (lf 8486430125394151096454) (lf 108858899562566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905372803301) (lf 3539325)) (node (node (lf 51129237020685) (lf 630578721870413832) (lf 51129237020685) (lf 51129237020685)) (lf 59928551710733) (lf 139104933028021) (lf 981890277923356716)) (node (node (lf 11142328850567594819598) (lf 7969903243938975268876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 48933972254741) (lf 2105591) (lf 927851480038883400))) (node (node (node (lf 7305658333200028598407) (lf 1044957718492545036) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16980025501) (lf 7969885253729721565240) (lf 16980025501) (lf 16980025501)) (lf 1892581) (lf 3195211)) (node (node (lf 46732801187861) (lf 1044957722250641476) (lf 46732801187861) (lf 46732801187861)) (node (lf 44535120437257) (lf 1099005860212703312) (lf 44535120437257) (lf 44535120437257)) (lf 68727060930605) (lf 864776894657429532)) (node (node (lf 1269911) (lf 8560172030501967134728) (lf 1269911) (lf 1269911)) (lf 112713499443340) (lf 16577880247) (lf 1117012562409111596)) (node (node (lf 133603213631667) (lf 7305739396888977145876) (lf 133603213631667) (lf 133603213631667)) (lf 9076798001593970114710) (lf 1056889) (lf 8043708269816829296716))) (node (node (node (lf 9597722763) (lf 1099000914557960212) (lf 9597722763) (lf 9597722763)) (node (lf 1441222253865320480) (lf 972878681830260792) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 15638241477) (lf 3440993)) (node (node (lf 1761431) (lf 122609103372362) (lf 1761431) (lf 1761431)) (lf 128107668906121) (lf 16040714415) (lf 819754091852234792)) (node (node (lf 1867956) (lf 6272640659568023879692) (lf 1867956) (lf 1867956)) (lf 7583965263) (lf 136905641238745) (lf 8043708256622689763380)) (node (node (lf 1515701) (lf 6789167522324991524902) (lf 1515701) (lf 1515701)) (lf 136354006221000) (lf 3285391) (lf 8043744299713359953998))))) (node (node (node (node (node (lf 90117) (lf 981902372551442516) (lf 90117) (lf 90117)) (node (lf 1482901) (lf 9002776811174164250662) (lf 1482901) (lf 1482901)) (lf 67626072694859) (lf 3178765)) (node (node (lf 11476885643) (lf 1004413778718703654) (lf 11476885643) (lf 11476885643)) (node (lf 581699) (lf 9003056044246666379320) (lf 581699) (lf 581699)) (lf 1892455) (lf 3162467)) (node (node (lf 12416376981) (lf 127558314950736) (lf 12416376981) (lf 12416376981)) (lf 1663051) (lf 13577380161132323242064) (lf 102260219002920)) (node (node (lf 30239724216359) (lf 747674509326467084) (lf 30239724216359) (lf 30239724216359)) (lf 12396716465226540220488) (lf 9445854497302812360920) (lf 9150566944242804670516))) (node (node (node (lf 1409359877) (lf 122608834625599) (lf 1409359877) (lf 1409359877)) (node (lf 35737953558569) (lf 828755795293700138) (lf 35737953558569) (lf 35737953558569)) (lf 8389369933) (lf 3522861)) (node (node (lf 5301723147) (lf 1099000916034355242) (lf 5301723147) (lf 5301723147)) (node (lf 1026932878448541828) (lf 9002956971651933814852) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1908841) (lf 3277173)) (node (node (lf 6107144219) (lf 1099005867393450088) (lf 6107144219) (lf 6107144219)) (lf 8634058124478159274122) (lf 68727597867093) (lf 864790088797028396)) (node (node (lf 129204361715851) (lf 9002839847275296391180) (lf 129204361715851) (lf 129204361715851)) (lf 64327403610195) (lf 2072701) (lf 9150485886046581620800))) (node (node (node (lf 4764917767) (lf 1099000913752653832) (lf 4764917767) (lf 4764917767)) (node (lf 12550758555) (lf 7305793459875714990136) (lf 12550758555) (lf 12550758555)) (lf 6241853521) (lf 3195205)) (node (node (lf 10134659219) (lf 1004421476508172344) (lf 10134659219) (lf 10134659219)) (node (lf 48933166964805) (lf 9003056051943247773766) (lf 48933166964805) (lf 48933166964805)) (lf 1117024664621449416) (lf 1116999922052169780)) (node (node (lf 10537361557) (lf 6789167505832317108232) (lf 10537361557) (lf 10537361557)) (lf 51132727140365) (lf 1135043461982863540) (lf 109956800512044)) (node (node (lf 8781505959233624260750) (lf 990868890010124300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 64327135043605) (lf 2056431) (lf 981894675970031688))) (node (node (node (lf 1188989886728839172) (lf 1004400583371014164) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 138551351476380) (lf 8560199078488010473528) (lf 138551351476380) (lf 138551351476380)) (lf 1990887) (lf 3440975)) (node (node (lf 10182981059645553156100) (lf 1004418178912763974) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 48933703852041) (lf 110016824868412175078228012) (lf 9150395794262824747036)) (node (node (lf 1826967) (lf 891787500258377736) (lf 1826967) (lf 1826967)) (lf 44535523139655) (lf 70926621122665) (lf 9150422829054728552500)) (node (node (lf 64325255864371) (lf 9002839851673342902292) (lf 64325255864371) (lf 64325255864371)) (lf 5973401673) (lf 17249050865) (lf 1117004865827668044)))) (node (node (node (node (lf 155655) (lf 1080983764853276756) (lf 155655) (lf 155655)) (node (lf 1499191) (lf 828753598149492774) (lf 1499191) (lf 1499191)) (lf 9224371956933029675162) (lf 3277077)) (node (node (lf 1155085) (lf 1004423674323501094) (lf 1155085) (lf 1155085)) (node (lf 1630403) (lf 8560181070686570725444) (lf 1630403) (lf 1630403)) (lf 7047274535) (lf 3211625)) (node (node (lf 14564139159) (lf 1004423677276291154) (lf 14564139159) (lf 14564139159)) (lf 99739700883462732043010058) (lf 140753663541480) (lf 927851479636181032)) (node (node (lf 126456052433063) (lf 7231889365801174908940) (lf 126456052433063) (lf 126456052433063)) (lf 63228026216531) (lf 9445854497302006923448) (lf 7527136373262611120182))) (node (node (node (lf 4630683653) (lf 1004396184519131144) (lf 4630683653) (lf 4630683653)) (node (lf 66524816023593) (lf 9002839863767970807850) (lf 66524816023593) (lf 66524816023593)) (lf 139103053766861) (lf 3309875)) (node (node (lf 1433743) (lf 122607492530226) (lf 1433743) (lf 1433743)) (node (lf 56630687883271) (lf 990899677409542212) (lf 56630687883271) (lf 56630687883271)) (lf 66528037642281) (lf 3424633)) (node (node (lf 12550627475) (lf 6272523563778688778248) (lf 12550627475) (lf 12550627475)) (lf 59928820162635) (lf 112434528969722038816768052) (lf 1116991671687872556)) (node (node (lf 128655344099466) (lf 8117450174931155845132) (lf 128655344099466) (lf 128655344099466)) (lf 51132995624981) (lf 16980599029) (lf 1116998268757901376))) (node (node (node (lf 11208302727) (lf 1004403881369075724) (lf 11208302727) (lf 11208302727)) (node (lf 12953542813) (lf 7969876246530466807864) (lf 12953542813) (lf 12953542813)) (lf 1585337443753263136) (lf 3342661)) (node (node (lf 12013723795) (lf 1099000916973879352) (lf 12013723795) (lf 12013723795)) (node (lf 57729796874311) (lf 990907372917112912) (lf 57729796874311) (lf 57729796874311)) (lf 7449960523) (lf 1135019264605519907)) (node (node (lf 121506572181645) (lf 8560054936911655288840) (lf 121506572181645) (lf 121506572181645)) (lf 59928551661581) (lf 2023543) (lf 1135017065582231596)) (node (node (lf 16107700398) (lf 972854492574449676) (lf 16107700398) (lf 16107700398)) (lf 12618104419557713788998) (lf 1958111) (lf 8855401035659521736776))) (node (node (node (lf 13490004101) (lf 1004413777510744084) (lf 13490004101) (lf 13490004101)) (node (lf 516143) (lf 1044936275599687736) (lf 516143) (lf 516143)) (lf 7315726437) (lf 3162451)) (node (node (lf 12147990677) (lf 122608834936902) (lf 12147990677) (lf 12147990677)) (lf 110514274869385) (lf 7449731119) (lf 8043699236229295472668)) (node (node (lf 4362346525) (lf 8560280116893024223240) (lf 4362346525) (lf 4362346525)) (lf 131405532717255) (lf 66527500640313) (lf 900818887158333492)) (node (node (lf 12416622771) (lf 9002893894868871446548) (lf 12416622771) (lf 12416622771)) (lf 8120901717) (lf 1157563659344281792) (lf 9298140910026889052236)))) (node (node (node (node (lf 1204357) (lf 1135043453861691476) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 891803992932794406) (lf 101717107957927) (lf 101717107957927)) (lf 6241869909) (lf 3473693)) (node (node (lf 81000834017453136196747268) (lf 1004403883382341674) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97926681115943860034904130) (lf 909834884116725828) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15638257863) (lf 3244397)) (node (node (lf 14564139145) (lf 1004423677678944344) (lf 14564139145) (lf 14564139145)) (lf 113813212455051) (lf 7718199347) (lf 112155823800360)) (node (node (lf 57728185999399) (lf 8560090967907697573900) (lf 57728185999399) (lf 57728185999399)) (lf 102158438020455122562727954) (lf 8255266907) (lf 9150503894947532996662))) (node (node (node (lf 1155205) (lf 1004411577682149384) (lf 1155205) (lf 1155205)) (node (lf 12953526453) (lf 891806190077001770) (lf 12953526453) (lf 12953526453)) (lf 138553297944780) (lf 3350935)) (node (node (lf 1171597) (lf 122607492759602) (lf 1171597) (lf 1171597)) (node (lf 113812943986823) (lf 1098986069003436100) (lf 113812943986823) (lf 113812943986823)) (lf 108807456308923179341512744) (lf 3219847)) (node (node (lf 14698373275) (lf 7453115184498247565320) (lf 14698373275) (lf 14698373275)) (lf 42336231399437) (lf 136905641320629) (lf 927847081589604396)) (node (node (lf 164933992292364) (lf 891789699281633292) (lf 164933992292364) (lf 164933992292364)) (lf 51133264076869) (lf 1007735) (lf 8855355999663247949896))) (node (node (node (lf 11208417415) (lf 1004418175020449804) (lf 11208417415) (lf 11208417415)) (node (lf 12953493661) (lf 9002893914660080746552) (lf 12953493661) (lf 12953493661)) (lf 942183) (lf 3260743)) (node (node (lf 14161436819) (lf 1004418178778546244) (lf 14161436819) (lf 14161436819)) (node (lf 57729259986953) (lf 120953527566416) (lf 57729259986953) (lf 57729259986953)) (lf 15772246187) (lf 900805692213231644)) (node (node (lf 270359) (lf 7305793433487435923464) (lf 270359) (lf 270359)) (lf 121509793849485) (lf 16712130803) (lf 136347495596076)) (node (node (lf 102816619602099) (lf 6789167512429386874900) (lf 102816619602099) (lf 102816619602099)) (lf 135804116066455) (lf 8658067577) (lf 9298239987019668127816))) (node (node (node (lf 2885787659) (lf 1004423673115541524) (lf 2885787659) (lf 2885787659)) (node (lf 1564847) (lf 9002956965054864048184) (lf 1564847) (lf 1564847)) (lf 7315693637) (lf 3490135)) (node (node (lf 1237139) (lf 1004421477716131914) (lf 1237139) (lf 1237139)) (lf 128107668906181) (lf 16040943791) (lf 1134992876326518812)) (node (node (lf 352291) (lf 7231790286609372577804) (lf 352291) (lf 352291)) (lf 1071978770998018190) (lf 136905775456473) (lf 9150503893848021368884)) (node (node (lf 12148170901) (lf 9002956945263654748180) (lf 12148170901) (lf 12148170901)) (lf 14564384969) (lf 3219847) (lf 1080977167783460942)))) (node (node (node (node (lf 1204363) (lf 9298276025712291807322) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925142) (lf 7231925411090868355114) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 51133398294557) (lf 3162407)) (node (node (lf 13758472325) (lf 1004421475568648234) (lf 13758472325) (lf 13758472325)) (node (lf 97926681115943859833552900) (lf 107759387934788) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781959) (lf 3375473)) (node (node (lf 118759605059720) (lf 1044957723861254236) (lf 118759605059720) (lf 118759605059720)) (lf 8634058124478226456770) (lf 16846315731) (lf 136347495596072)) (node (node (lf 32438747504683) (lf 828739302619283468) (lf 32438747504683) (lf 32438747504683)) (lf 1089990970752647314) (lf 16980598971) (lf 900822185693216826))) (node (node (node (lf 1613957) (lf 1004421473286946824) (lf 1613957) (lf 1613957)) (node (lf 11585104751532957843482) (lf 9003056036550084984874) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 138553297830044) (lf 3506497)) (node (node (lf 1204243) (lf 1004413779926663224) (lf 1204243) (lf 1204243)) (node (lf 8486466154191170060422) (lf 1098987168514834502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132506789388489) (lf 3383707)) (node (node (lf 85837127537679366701088780) (lf 666607518889443336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 51132727140421) (lf 136905641205941) (lf 1116998268757737516)) (node (node (lf 11745452199) (lf 8560199054298754662412) (lf 11745452199) (lf 11745452199)) (lf 64327403610133) (lf 2105583) (lf 7896134315027861192776))) (node (node (node (lf 1122313) (lf 122604942622732) (lf 1122313) (lf 1122313)) (node (lf 105565599989916) (lf 8560181064089500958776) (lf 105565599989916) (lf 105565599989916)) (lf 1925349) (lf 3244363)) (node (node (lf 10182981046450943836164) (lf 122608700719172) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57730333745221) (lf 9002984000946279481426) (lf 57730333745221) (lf 57730333745221)) (lf 62129722466349) (lf 963856087935975452)) (node (node (lf 1269903) (lf 882780301003620360) (lf 1269903) (lf 1269903)) (lf 120960038027404) (lf 16577781943) (lf 1135026961187029036)) (node (node (lf 1089971177462849682) (lf 7748461254658811691028) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1777753) (lf 1056881) (lf 8855365009061525962828))) (node (node (node (lf 10403029131) (lf 1004400584578973734) (lf 10403029131) (lf 10403029131)) (node (lf 11806492703664705568800) (lf 9002983986652628320312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1908965) (lf 3473761)) (node (node (lf 12282159251) (lf 1099000918181838922) (lf 12282159251) (lf 12282159251)) (lf 1044953874296258756) (lf 8855513644349823500462) (lf 981883680853491752)) (node (node (lf 1867908) (lf 6789149493632830849036) (lf 1867908) (lf 1867908)) (lf 5436448841) (lf 136905641238713) (lf 9150512901047276126260)) (node (node (lf 12416622741) (lf 7231889380094826070054) (lf 12416622741) (lf 12416622741)) (lf 1794139) (lf 3318163) (lf 8855401038958056620110))))) (node (node (node (node (node (lf 155653) (lf 1080981565829988436) (lf 155653) (lf 155653)) (node (lf 2007221) (lf 7305739406784581795878) (lf 2007221) (lf 2007221)) (lf 121510733439179) (lf 3244301)) (node (node (lf 13624369291) (lf 122606687223846) (lf 13624369291) (lf 13624369291)) (node (lf 614467) (lf 1098979471933669432) (lf 614467) (lf 614467)) (lf 7449944167) (lf 3228003)) (node (node (lf 14563860629) (lf 14966161488) (lf 14563860629) (lf 14563860629)) (lf 58829979639883) (lf 13577380161132323209296) (lf 900825483422728232)) (node (node (lf 56628540137479) (lf 8560036924712169029644) (lf 56628540137479) (lf 56628540137479)) (lf 1728595) (lf 9445854497302812360888) (lf 9150666023434607001652))) (node (node (node (lf 4630585349) (lf 122609103093823) (lf 4630585349) (lf 4630585349)) (node (lf 66524816023607) (lf 7969822195638356869162) (lf 66524816023607) (lf 66524816023607)) (lf 6241755165) (lf 3359023)) (node (node (lf 5301985295) (lf 1004403883919212594) (lf 5301985295) (lf 5301985295)) (node (lf 1630279) (lf 8560262135479863541828) (lf 1630279) (lf 1630279)) (lf 66528037642343) (lf 3309941)) (node (node (lf 10537361555) (lf 134155384815724) (lf 10537361555) (lf 10537361555)) (lf 1679437) (lf 68727597867061) (lf 98961684070444)) (node (node (lf 102266259726474) (lf 7305793435686459179020) (lf 102266259726474) (lf 102266259726474)) (lf 48933972369429) (lf 68727329366109) (lf 9150503900445091135552))) (node (node (node (lf 4765048839) (lf 1004384090159480844) (lf 4765048839) (lf 4765048839)) (node (lf 16845856939) (lf 7453367412465659838520) (lf 16845856939) (lf 16845856939)) (lf 6241787937) (lf 3227973)) (node (node (lf 10403094675) (lf 1004423675531460664) (lf 10403094675) (lf 10403094675)) (node (lf 57729259987013) (lf 972888576092667978) (lf 57729259987013) (lf 57729259987013)) (lf 1925227) (lf 927853678659469347)) (node (node (lf 10537361549) (lf 7305676339897124077576) (lf 10537361549) (lf 10537361549)) (lf 59928820162573) (lf 1117027414004498612) (lf 963880277192015916)) (node (node (lf 1581231) (lf 1044912086343876620) (lf 1581231) (lf 1581231)) (lf 1761367) (lf 2056415) (lf 1080973869248577608))) (node (node (node (lf 1122439) (lf 1004403881905946644) (lf 1122439) (lf 1122439)) (node (lf 532543) (lf 909828287046959160) (lf 532543) (lf 532543)) (lf 1990891) (lf 3490127)) (node (node (lf 10537312403) (lf 1004421477447696454) (lf 10537312403) (lf 10537312403)) (lf 57729796874249) (lf 7584211023) (lf 7527172387765978988572)) (node (node (lf 1564815) (lf 972852292208951304) (lf 1564815) (lf 1564815)) (lf 12322920481182758551566) (lf 66528306077785) (lf 7379562419573154644020)) (node (node (lf 64324987412501) (lf 7748515297854340235284) (lf 64324987412501) (lf 64324987412501)) (lf 8120901719) (lf 17249050817) (lf 1135019264605585484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012562409111636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772796967) (lf 8560172046994641551398) (lf 31339772796967) (lf 31339772796967)) (lf 9224371956933029609626) (lf 3293461)) (node (node (lf 42334217805837) (lf 1044957720237375526) (lf 42334217805837) (lf 42334217805837)) (node (lf 1663171) (lf 891820485607211076) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 3260777)) (node (node (lf 12416360585) (lf 1044957723190165586) (lf 12416360585) (lf 12416360585)) (lf 99740291179273090748661770) (lf 1990771) (lf 109956800512040)) (node (node (lf 126455515504774) (lf 8560054939110678544396) (lf 126455515504774) (lf 126455515504774)) (lf 50033618214931) (lf 9445854496202495295672) (lf 7527172402059630149686))) (node (node (node (lf 1122437) (lf 1004400582565707784) (lf 1122437) (lf 1122437)) (node (lf 12416639157) (lf 7305793452179133595690) (lf 12416639157) (lf 12416639157)) (lf 121510733389981) (lf 3359031)) (node (node (lf 1695887) (lf 1004418177570586674) (lf 1695887) (lf 1695887)) (node (lf 98531217785703672605851654) (lf 9003002007648207601732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129453998121) (lf 3449251)) (node (node (lf 14698111123) (lf 6789032397843495747592) (lf 14698111123) (lf 14698111123)) (lf 44535388921869) (lf 112434676543674628493180980) (lf 864791188308672556)) (node (node (lf 59926403964941) (lf 8560172032700990390284) (lf 59926403964941) (lf 59926403964941)) (lf 64327135158341) (lf 17249050845) (lf 9150548936441364922432))) (node (node (node (lf 13355786375) (lf 1004410478438940684) (lf 13355786375) (lf 13355786375)) (node (lf 16980123835) (lf 8117450199120411656248) (lf 16980123835) (lf 16980123835)) (lf 1585337443484827680) (lf 3162439)) (node (node (lf 14161207443) (lf 1004411581708681284) (lf 14161207443) (lf 14161207443)) (node (lf 44535120453641) (lf 1044953867785797712) (lf 44535120453641) (lf 44535120453641)) (lf 16040943819) (lf 1080977167783411747)) (node (node (lf 14832345237) (lf 765686710691774472) (lf 14832345237) (lf 14832345237)) (lf 59929625468941) (lf 8121147479) (lf 927853678659469356)) (node (node (lf 1466419) (lf 990868891083964428) (lf 1466419) (lf 1466419)) (lf 12618104419557713788950) (lf 1958079) (lf 9150548940839411433544))) (node (node (node (lf 13490004101) (lf 122605479264276) (lf 13490004101) (lf 13490004101)) (node (lf 1581247) (lf 101162318168120) (lf 1581247) (lf 1581247)) (lf 7852597349) (lf 3277139)) (node (node (lf 12147925125) (lf 1099000917913403462) (lf 12147925125) (lf 12147925125)) (lf 128107668906183) (lf 16175194347) (lf 7896134290838605381660)) (node (node (lf 270365) (lf 1044909887589253128) (lf 270365) (lf 270365)) (lf 113813078204559) (lf 113643749955258445950943320) (lf 7896107282434980642868)) (node (node (lf 134702591025331) (lf 990873288056635412) (lf 134702591025331) (lf 134702591025331)) (lf 66526426865737) (lf 3162371) (lf 9150666036628746534988)))) (node (node (node (node (lf 1597573) (lf 8855419057754612645974) (lf 1597573) (lf 1597573)) (node (lf 135802102669491) (lf 91266713518118) (lf 135802102669491) (lf 135802102669491)) (lf 6241869901) (lf 3490077)) (node (node (lf 10537246859) (lf 1004410480452206634) (lf 10537246859) (lf 10537246859)) (node (lf 97926090784102505085681668) (lf 972885277557784644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638257831) (lf 3309933)) (node (node (lf 101165137297544) (lf 1044957723592818776) (lf 101165137297544) (lf 101165137297544)) (lf 120410282221707) (lf 16443662547) (lf 1117004865827602472)) (node (node (lf 57727112241161) (lf 7231952416195958210572) (lf 57727112241161) (lf 57727112241161)) (lf 1089990970954113218) (lf 16980599027) (lf 1116992771199762486))) (node (node (node (lf 13221601413) (lf 1004413776705437704) (lf 13221601413) (lf 13221601413)) (node (lf 16711622837) (lf 8560181056392919564330) (lf 16711622837) (lf 16711622837)) (lf 121510666272924) (lf 3375425)) (node (node (lf 1171593) (lf 1099000916571226162) (lf 1171593) (lf 1171593)) (node (lf 8486466157489772093634) (lf 972886377069412422) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 108807751456828358694338600) (lf 3391869)) (node (node (lf 8043618171440365453450) (lf 630578719991365640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 59929625469003) (lf 139104664576181) (lf 105558753935404)) (node (node (lf 1433647) (lf 9002902897670079692812) (lf 1433647) (lf 1433647)) (lf 64327672078421) (lf 14093889000144529899582) (lf 9150503904843137646664))) (node (node (node (lf 13355901063) (lf 1004421473555382284) (lf 13355901063) (lf 13355901063)) (node (lf 16980123829) (lf 7453376419664914595896) (lf 16980123829) (lf 16980123829)) (lf 942187) (lf 3293511)) (node (node (lf 1220629) (lf 1004421477313478724) (lf 1220629) (lf 1220629)) (node (lf 48933703852101) (lf 1098999263142838352) (lf 48933703852101) (lf 48933703852101)) (lf 1126030764498567338) (lf 85767544438812)) (node (node (lf 221199) (lf 882780299124572168) (lf 221199) (lf 221199)) (lf 121509793800333) (lf 16712130791) (lf 138546787287084)) (node (node (lf 102816485367955) (lf 8560054943508725055508) (lf 102816485367955) (lf 102816485367955)) (lf 9076798002144061571222) (lf 8658067569) (lf 927853679062138956))) (node (node (node (lf 5033271307) (lf 1044957719029415956) (lf 5033271307) (lf 5033271307)) (node (lf 1441187619047669792) (lf 8117540271112959230008) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 7852564549) (lf 3318163)) (node (node (lf 1237127) (lf 1004423676739420234) (lf 1237127) (lf 1237127)) (lf 119310502109321) (lf 16040911055) (lf 9298140883638609985564)) (node (node (lf 417827) (lf 666609716033650700) (lf 417827) (lf 417827)) (lf 5436465229) (lf 136905775456441) (lf 927840484922605620)) (node (node (lf 16443154611) (lf 9002983966861419020308) (lf 16443154611) (lf 16443154611)) (lf 16711885015) (lf 3227907) (lf 1117005965339295822)))) (node (node (node (node (lf 1597579) (lf 122605479125012) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651826838) (lf 8560090984400371990570) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241820749) (lf 3162411)) (node (node (lf 13758603405) (lf 1004423674591936554) (lf 13758603405) (lf 13758603405)) (node (lf 125907840344261) (lf 1098986069003206724) (lf 125907840344261) (lf 125907840344261)) (lf 16577781927) (lf 3457393)) (node (node (lf 118759605043336) (lf 122610311331932) (lf 118759605043336) (lf 118759605043336)) (lf 8043708269824413548682) (lf 16309182643) (lf 138546787287080)) (node (node (lf 90068884478223274941366282) (lf 7969822179145682452492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8929206034056095482002) (lf 16846315707) (lf 7527172407557188288576))) (node (node (node (lf 1105927) (lf 1004423672310235144) (lf 1105927) (lf 1105927)) (node (lf 12550824107) (lf 7305739413381651562546) (lf 12550824107) (lf 12550824107)) (lf 1827035) (lf 3522881)) (node (node (lf 3422724115) (lf 122607895183416) (lf 3422724115) (lf 3422724115)) (node (lf 8486466157489704943750) (lf 8560262136579375169606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905372803273) (lf 3441023)) (node (node (lf 10478164982626875818004) (lf 6272640657369000624136) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 59928820162629) (lf 139104664461493) (lf 1135012667535654956)) (node (node (lf 11745452175) (lf 909804097791148044) (lf 11745452175) (lf 11745452175)) (lf 64327672045637) (lf 2105567) (lf 8043708267617806041160))) (node (node (node (lf 1188989884648439812) (lf 1099000914021089292) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 138551351525556) (lf 891813888537444408) (lf 138551351525556) (lf 138551351525556)) (lf 1990885) (lf 3260747)) (node (node (lf 10182981059645553156114) (lf 1099000917779185732) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 48933166948361) (lf 9003002015344788996178) (lf 48933166948361) (lf 48933166948361)) (lf 68726792233005) (lf 981870486713892892)) (node (node (lf 1826971) (lf 891787498379329544) (lf 1826971) (lf 1826971)) (lf 990904631520952460) (lf 16577650871) (lf 9150395804158429397038)) (node (node (lf 1089973376486105234) (lf 7969822183543728963604) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 5973401685) (lf 8657969217) (lf 9150512914241415659596))) (node (node (node (lf 11476770955) (lf 1004403883113906214) (lf 11476770955) (lf 11476770955)) (node (lf 1581241) (lf 8560280143281303289912) (lf 1581241) (lf 1581241)) (lf 16443547845) (lf 3490145)) (node (node (lf 12282159239) (lf 122609640030288) (lf 12282159239) (lf 12282159239)) (lf 972888033719779464) (lf 1974385) (lf 1116991671687872552)) (node (node (lf 15302295684) (lf 7231871351402665394188) (lf 15302295684) (lf 15302295684)) (lf 62127843418185) (lf 136905641107641) (lf 963869282075836468)) (node (node (lf 16443187381) (lf 7305676356389798494246) (lf 16443187381) (lf 16443187381)) (lf 51133398278219) (lf 3211529) (lf 9150548944137946316878))))) (node (node (node (node (node (lf 548869) (lf 1117010363385823316) (lf 548869) (lf 548869)) (node (lf 16443154581) (lf 7969822193439333613606) (lf 16443154581) (lf 16443154581)) (lf 121510733439131) (lf 3293453)) (node (node (lf 13624500363) (lf 1004418176765280294) (lf 13624500363) (lf 13624500363)) (node (lf 680003) (lf 891820483728162884) (lf 680003) (lf 680003)) (lf 7986815079) (lf 3309923)) (node (node (lf 12416376969) (lf 134155384815696) (lf 12416376969) (lf 12416376969)) (lf 50033081278475) (lf 16175194345) (lf 918839882200645672)) (node (node (lf 88859811120682653817520134) (lf 747674511205515276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 50033618231379) (lf 9445854497302812229816) (lf 9298276004821570879540))) (node (node (node (lf 1409392645) (lf 1004384089891045384) (lf 1409392645) (lf 1409392645)) (node (lf 66524279136297) (lf 8560118005998136262698) (lf 66524279136297) (lf 66524279136297)) (lf 8389369885) (lf 3506479)) (node (node (lf 1171595) (lf 1004410480989077554) (lf 1171595) (lf 1171595)) (node (lf 47834058006599) (lf 972885278900027460) (lf 47834058006599) (lf 47834058006599)) (lf 66527500754985) (lf 3252619)) (node (node (lf 10537361547) (lf 5460866824533992112136) (lf 10537361547) (lf 10537361547)) (lf 44535388921925) (lf 66528305913909) (lf 963869282075574316)) (node (node (lf 128655344124075) (lf 7453367388276404027404) (lf 128655344124075) (lf 128655344124075)) (lf 51132995625029) (lf 14020102025499227619420) (lf 927847081992372288))) (node (node (node (lf 9597689991) (lf 1004393985764278284) (lf 9597689991) (lf 9597689991)) (node (lf 9224227823600260169882) (lf 882806687403638840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1585337443753328720) (lf 3260741)) (node (node (lf 12013707411) (lf 1044957721445335096) (lf 12013707411) (lf 12013707411)) (node (lf 40136939708425) (lf 111057922818122) (lf 40136939708425) (lf 40136939708425)) (lf 7315742795) (lf 112155823800355)) (node (node (lf 121506572230797) (lf 7453250292487068925960) (lf 121506572230797) (lf 121506572230797)) (lf 59929625468997) (lf 1135041812513980596) (lf 1080973869248479276)) (node (node (lf 1974447) (lf 76973062357004) (lf 1974447) (lf 1974447)) (lf 48934106587207) (lf 2023663) (lf 1117002666804412488))) (node (node (node (lf 13490004103) (lf 1004410478975811604) (lf 13490004103) (lf 13490004103)) (node (lf 516155) (lf 972878680488017976) (lf 516155) (lf 516155)) (lf 1089999768121016514) (lf 3211601)) (node (node (lf 12147925139) (lf 1004423676470984774) (lf 12147925139) (lf 12147925139)) (lf 57730333745161) (lf 7584210991) (lf 9150485866255372320796)) (node (node (lf 1826959) (lf 1044909887320621064) (lf 1826959) (lf 1826959)) (lf 12322920481182758518798) (lf 66528306077753) (lf 9150449850652492824628)) (node (node (lf 64325255864341) (lf 7969876226739257507860) (lf 64325255864341) (lf 64325255864341)) (lf 66526426882121) (lf 17249018097) (lf 8855401037858544992332)))) (node (node (node (node (lf 1106053) (lf 1135026961187029076) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407855654) (lf 882796793678037030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9224371956382669815962) (lf 3326229)) (node (node (lf 9887797112474035109892) (lf 122606687453222) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1728707) (lf 9002902928456405270596) (lf 1728707) (lf 1728707)) (lf 16040927463) (lf 3309929)) (node (node (lf 14563844233) (lf 122609640243282) (lf 14563844233) (lf 14563844233)) (lf 99740291233316286277107722) (lf 7852679251) (lf 1080973869248479272)) (node (node (lf 126456052375686) (lf 6789203536828359393292) (lf 126456052375686) (lf 126456052375686)) (lf 63228026183699) (lf 8389615707) (lf 900819986669961270))) (node (node (node (lf 13221568645) (lf 1004403881100640264) (lf 13221568645) (lf 13221568645)) (node (lf 136901614297269) (lf 8560172049193664806954) (lf 136901614297269) (lf 136901614297269)) (lf 139103053766813) (lf 3424567)) (node (node (lf 11745222795) (lf 1004423675128807474) (lf 11745222795) (lf 11745222795)) (node (lf 98531217821732469624815622) (lf 1044942872938086468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66527500509225) (lf 3539321)) (node (node (lf 12550627467) (lf 7231754255613330292744) (lf 12550627467) (lf 12550627467)) (lf 51132458688581) (lf 112434676557187076642734132) (lf 900825483422728236)) (node (node (lf 164929764409356) (lf 882782500026875916) (lf 164929764409356) (lf 164929764409356)) (lf 46734814781461) (lf 16980549853) (lf 7600977402648716738632))) (node (node (node (lf 11208351879) (lf 1004411577950584844) (lf 11208351879) (lf 11208351879)) (node (lf 16980074677) (lf 8560172056890246201400) (lf 16980074677) (lf 16980074677)) (lf 843877) (lf 3211591)) (node (node (lf 12013756563) (lf 1004413780731969604) (lf 12013756563) (lf 12013756563)) (node (lf 57730333745223) (lf 118754504278096) (lf 57730333745223) (lf 57730333745223)) (lf 16040943787) (lf 136347495596067)) (node (node (lf 14832345229) (lf 7969822176946659196936) (lf 14832345229) (lf 14832345229)) (lf 121509793849541) (lf 8121147447) (lf 112155823800364)) (node (node (lf 92487031301390908245950482) (lf 1044912086612508684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 12618104419557713690646) (lf 9445859000902036996286) (lf 9150566955237920948296))) (node (node (node (lf 1646729) (lf 1004418175557320724) (lf 1646729) (lf 1646729)) (node (lf 1564859) (lf 7969939296925250109496) (lf 1564859) (lf 1564859)) (lf 7047258181) (lf 3293523)) (node (node (lf 810733704834072708) (lf 122609103142986) (lf 810733704834072708) (lf 810733704834072708)) (lf 119310502125705) (lf 16175194343) (lf 981870486714220572)) (node (node (lf 532513) (lf 1098953083654602760) (lf 532513) (lf 532513)) (lf 999912930287337614) (lf 113643749955258445950812216) (lf 8043681235024925491252)) (node (node (lf 1482931) (lf 7969939277134040809492) (lf 1482931) (lf 1482931)) (lf 8120901705) (lf 3187075) (lf 963883575726997582)))) (node (node (node (node (lf 1138823) (lf 9150666042126304673878) (lf 1138823) (lf 1138823)) (node (lf 135802102669463) (lf 8560280133385698639910) (lf 135802102669463) (lf 135802102669463)) (lf 8389369947) (lf 3522845)) (node (node (lf 13758472331) (lf 1004411579963850794) (lf 13758472331) (lf 13758472331)) (node (lf 97926681079912863791333380) (lf 990899676335702084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911047) (lf 3342701)) (node (node (lf 118757323341960) (lf 122610042896472) (lf 118757323341960) (lf 118757323341960)) (lf 129207314800843) (lf 16443662515) (lf 119852807913512)) (node (node (lf 57728185999369) (lf 7305739392490930634764) (lf 57728185999369) (lf 57728185999369)) (lf 981902380672499858) (lf 16980599019) (lf 1135007169977679926))) (node (node (node (lf 1220741) (lf 122604673957896) (lf 1220741) (lf 1220741)) (node (lf 1116998273120780468) (lf 8560199070791429079082) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 138553297944732) (lf 3408193)) (node (node (lf 1155209) (lf 1004410481391730744) (lf 1155209) (lf 1155209)) (node (lf 7896134315035445444742) (lf 1044943972181082182) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136905372803303) (lf 3416479)) (node (node (lf 1286173) (lf 8559919828922833928200) (lf 1286173) (lf 1286173)) (lf 51132458688525) (lf 139104933028069) (lf 963875879145439276)) (node (node (lf 11142328850567594852366) (lf 909804095912099852) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 64327403610181) (lf 2105595) (lf 9298077857433082495048))) (node (node (node (lf 13356032135) (lf 1004423672578670604) (lf 13356032135) (lf 13356032135)) (node (lf 16980123805) (lf 891813886658396216) (lf 16980123805) (lf 16980123805)) (lf 106994141370981130044981282) (lf 3162443)) (node (node (lf 29139004465171) (lf 1004423676336767044) (lf 29139004465171) (lf 29139004465171)) (node (lf 57729796874309) (lf 127550597431376) (lf 57729796874309) (lf 57729796874309)) (lf 68727060930637) (lf 810733698323677212)) (node (node (lf 10551816850932691550222) (lf 7969876220142187741192) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 120960038027460) (lf 16712130743) (lf 1117010363385823276)) (node (node (lf 102816619585683) (lf 7231952420594004721684) (lf 102816619585683) (lf 102816619585683)) (lf 9076798002144061472918) (lf 1056893) (lf 7896134317226884448332))) (node (node (node (lf 5033517067) (lf 122605479493652) (lf 5033517067) (lf 5033517067)) (node (lf 11806492703664705568800) (lf 8560262128882793775160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16443580645) (lf 3408225)) (node (node (lf 1499287) (lf 1044957722653294666) (lf 1499287) (lf 1499287)) (lf 128106595131529) (lf 16040911023) (lf 105557411594280)) (node (node (lf 1474692) (lf 8559955859918876213260) (lf 1474692) (lf 1474692)) (lf 5436465225) (lf 136905775325369) (lf 7896134304032744914996)) (node (node (lf 134702322573461) (lf 9003001981259928535060) (lf 134702322573461) (lf 134702322573461)) (lf 16711885001) (lf 3252619) (lf 1135020364117213262)))) (node (node (node (node (lf 873778601320824964) (lf 122606687084582) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 9076653868811560468630) (lf 7231952432688632627242) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8389369941) (lf 3391789)) (node (node (lf 918820095354028164) (lf 1044957720505810986) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 918844288368394372) (lf 7969939303522319876164) (lf 918844288368394372) (lf 918844288368394372)) (lf 15503777959) (lf 3482023)) (node (node (lf 1269787) (lf 1099000919389798492) (lf 1269787) (lf 1269787)) (lf 8634004080183119200394) (lf 2007157) (lf 1117010363385823272)) (node (node (lf 90068884532266470469812234) (lf 8560117989505461846028) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 51133264076883) (lf 16846250171) (lf 900825484228100160))) (node (node (node (lf 2617319431) (lf 1044957718224109576) (lf 2617319431) (lf 2617319431)) (node (lf 12550824091) (lf 7969822200036403380274) (lf 12550824091) (lf 12550824091)) (lf 1827031) (lf 3547567)) (node (node (lf 5570207763) (lf 1004418177973239864) (lf 5570207763) (lf 5570207763)) (node (lf 1646665) (lf 972886378411655238) (lf 1646665) (lf 1646665)) (lf 1117020816129425608) (lf 3506559)) (node (node (lf 10478164982626875817996) (lf 8117315064743311228936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 44535388872717) (lf 1135043461982863588) (lf 918844280247222316)) (node (node (lf 16040452267) (lf 9002920912068589207564) (lf 16040452267) (lf 16040452267)) (lf 51132995510293) (lf 2105535) (lf 8855365006862502707272))) (node (node (node (lf 9740205152082650513412) (lf 1004393986301149204) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 138551351525532) (lf 9002902921859335503928) (lf 138551351525532) (lf 138551351525532)) (lf 1876163) (lf 3293515)) (node (node (lf 10182981059645083369476) (lf 1004413780866187334) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729259970569) (lf 1099005860212736104) (lf 57729259970569) (lf 57729259970569)) (lf 110016824881924623630630988) (lf 1116978477548273692)) (node (node (lf 1237135) (lf 7969885227341442498568) (lf 1237135) (lf 1237135)) (lf 120960037978252) (lf 2039929) (lf 7527172397661583638574)) (node (node (lf 1482805) (lf 8560117993903508357140) (lf 1482805) (lf 1482805)) (lf 48934106603593) (lf 1056833) (lf 981896874993287244))) (node (node (node (lf 13624254603) (lf 1004410480183771174) (lf 13624254603) (lf 13624254603)) (node (lf 2105537) (lf 990893080339775544) (lf 2105537) (lf 2105537)) (lf 2007269) (lf 3514795)) (node (node (lf 14429905047) (lf 122610042732624) (lf 14429905047) (lf 14429905047)) (lf 1044945627757707400) (lf 70926084186217) (lf 900819985864507432)) (node (node (lf 15302295684) (lf 7305658327697637818380) (lf 15302295684) (lf 15302295684)) (lf 7583965261) (lf 141303956185305) (lf 1116991671688134708)) (node (node (lf 12416622741) (lf 765703201487142950) (lf 12416622741) (lf 12416622741)) (lf 51133398278171) (lf 3293449) (lf 8855419053356566134862))))))
set_option maxRecDepth 524288 in
private def p17457 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a460398b0894f70a2c220843f057918a6358862894eb07fc537c03702f9298605680b894b3034c1ce4a3f804a0a5c02e807780ee190a13dc26504f5281e0128296838307040c649c780fe0c724e1c6350c4b1aec312494f82ca02e209dc44b02761a4e33b86118d6e18422cbc0f9023516562cb859508cd19f603f831e8caf195c54d861d1521195e32b83330662271a32bcac7069626da30ec339066226a2282c4e70a090a7e22080b1053d182e03f83208bfb17f454d8349138d17f61a3834d135117e64e18ad306962a5a2fbc44b0be718ec2f7c67f0cf9163623d8589806605ea13dc16f04f5101605c811700fe00c4061801e87ab09bc2cf84ed0b9d0f1621e826f0b42173a197c457167e138a0d0c48d008a0aba03bc6b30bf9011e0238b1680e301040304047808e253c197807114c20a1423f84a308d212045258a7905be0cc414b86410c8617bc2f986830bfa01dc0d083c5140e0f542c48a590912101459d458988be116402b83010575101622d845902e605d45128a3f0376069c0e9818a87ab29ec22f845d0a1e2c3459441a1808e253c2408a4b05be0cbc0388a61050a11a453c8331052e190c2f985fd0c8217bc30e81a1140e0f160ca803f00bd06860bb800f14f2131c22c8177031a004c01981b503760f544ce8a2500ea2c6c0ce4077808e253c2408a4b05be0cbc0388a61050a11a453c8331052e19042f7866b0c3a131c23f8a7b08ba116446088c3078a10142c4858d03ba076c11c80ff0aba0f5c10e8057163a289403b83d5167a06822c6c1ef0809162605d8b0d01a629bc1d68390880b011c4a7848114960b7c197807114c20a142348a7906620a5c32085ef0d0611fc53d8459118228fc58f81750a222cec244848b14b22b9450343fb8b36173a1b0c58d0b721622197c025165501c60388281165501c65958071008e253c23f8a7b08d2117c22d829105be0cbc32286470bee17e434986a30cae0d8453a83fb06420c945338a7906be1694280803309be1154596852c87f70d8423f8a7b0cae011c4a782df052229d453d84a314f2169453383010a021f243e285e30b3216c21b0c47f14f6195c0388047129e0b7c19786430be6199c32085ef0cd60a44251836107f610143058a6f13ba143c1c980bb018228fc5808a6706021ec419e8a78960310b401b81f301dd0d86038845f08b60c84191832506c229e453385010705195e1e183bd075a277453a8a6f01922c02197c46908be116c14b8299064a0ef41d68b21064101c6023894f08fe29ec234801b00fe2674010848114960a0416f80710cae0a641978b0114e901c653c86450bee1814023894f00fe26740438a25163601c45848a66961716941a684e2961300841a2809080931934320404788fe29ec0248511147e011c00881ef02ed01260248a78865f0d241978b229603117c22e83ad16290126023847f14f611a42408a4b164a2c6432b86450bee01243498a61010e01fc512899d099206b4587465785020a5c014899d00f62c221eac17302ea2cdc5124049898e011c2408a4b164a0a0403884a308b2299c02485ef0cae0f5418682fb161501262408a4b0502011c008847f14f61904583804887ab11fc53d84c7008e12045258b25050201c400d801708be117422c86570cd60c3c18683fb06c20af41cd83c50902292c140845d118629bc1ea83ad0722030405f8a3f160227725a0c457167f1a443588682967b06d40c64b3b850a131c22b4b0d8a1e144453780d3147d07462d283c10a59011e023845f005a007c53c8481149611fc53d8469016e26741a58029161a2cec0e8817696770a04583829b13ba0eb40648a6e83a3077c2408a4b14f20d2c22f802d003e02ec53d846908b6190432285ef0bee18a434981ef147e05d428881d1047206ac5128b2f899206b42704b0d961a29e2596c1df02ed012657989dc808f011c2408a4b00522cb2023c45b1182230c5978a25035601240238b39848605a259bcb1d147d2cd614b84e316671914598c6a70d252cbe2408a4b14f2013452c82c5050611a459780b7133a0d2c03982970c8a17dc3028090965f06b4596c0b713392cae2408a4a96530e645374b2788b606a2588cb110c392c96198834b1647298403f899c964329d42028a6e963f157407f821a963b11740f7823d03b92c6e0d68a78963311ec53382d714ed2c5e23d8a76962b29bc202839a9627195c588c6b10c812c3e2708b0d8a02299a585c01d002e0d841b182b914b12c261408b0713ba23044618297005200944ce894f00f204060808168960f11d401583c305352bb61aa82a281c30ec405f80e087ab157407f83d48c170fec2028a6f050e143c05f83928aff1a64305437188f605e2001c32b000503162b9857f0b9d030e06280c302d10a7e27c8370800f0a2414f4003800e000c5764b0581f605a2581c44106e1195633a8654960307cc0ed4aff8d62195a57ec28905452bee23f817c8c9b17bc3264af98d62187257bc64f0cb12bd607c816895e7080c0bb466d8bf219b2000c00700022bc624482ac8d1717cc3454aef804200944d4464f8be6193a576c4c706192bae0ff817695d311ec0bd465f85120a822fdc5fb0cbd186e358861a81f703f407d801e95cf03d4079801e95cb015c0c7454984ca09e22a1c54908ba150a571c03101dd2b8614083b90529) (q (ReplayFast.packedGroup 6 0x9340e481c501721d8c3c2875d0142066c2ed84e7036e112c2f78626811b08ec371808d027a2a420d9cad3022d04f6037816d08561e0c3bf812303661e140e487670bbe15241508b6d0c760f7430a8781027a03e406a8116836705b42ed83790ef602b4530808b06a604fc1b78611056219dc3c083dd08910236371816d04761dcc146877106f60acc3b3824d0e561d8c0468121027e184c31081b309b61ae2146c7730dc608ec395808d051a0bb60b687870ece0ace2ef85f70a910a36037877306ea0dfc3bd8785088202b42788a6106e60724581850b00fe0bb4159825b013e09bc018828d023a03dc11b4aa988421dfa548cb19147f2c8c1af478782da09340e487630f0a04842ed813f0d26112a35cc1c90f091a862f686408c4700b4311423b8f0e2dd411d45d58d42113211dc5d5047616a63b382a104970fa43bf423b8d721e1c125872b0b521d8a0aac15504751ae63c386e30d72098c37185d50f0e05b42eb81c9038a1e14395875d07021a7435ec44b0d4317bc35046bb84fa098a35cc4290efd19ee24a8b4a8bab1dc435d85d50ece1e1c5b986bd0cf51a6632485f48cf72c8c08e8301006e188e23d817e8bab1aec3c385d504961cac0bb8b190ec600b401b8b4f02a210442d445d58ee21b8c591837102ee00b42eb842702da0c041ed84490cee19ec30f8699147d16a60e485a90baa1e122d4c591038a07243ae8785033613640d885a90c461ae251fc1c503921d743c2872b0d3a13641bc81b30ef6022c5304a0789e20dca35fc47516d51aee3b8878704fa1d9c11b80f70d761af603681768d772c8c5b9811714ea11ec18046b789e2142a35ac02d02ed1ace0158b6a880b0064077428d851a1012358c28116691ab61388b42827705b409d46a7850228fa2b6c3eb0ad91a8e4f38aa88d3f1764584469d8baa2c020e8c47103a117f62388b0a8bf317f42fc4681887a1a0233fc34b165519d60128b3a8ccb0a04594461d8502281a186c1ad15210abe1418af084d70cac30e41b784d606da0cec173033909a614182ae842309a4108418782e2061a0dcc26b037109de142830c841f09a4107426584ca09da13ac26504e90a5e14082968c7f00ac570429385020a4a14dc28105350e461438390855b0a0c156463d8c7e18f2311c63f0c45055e33f81568c2b19fc30a46338cfe1992304c6330c11180631986008c0f19d4303466f8cea19ba34cc69f0d39188634f86208ce31ab433846878d6e1ad230fc6b70c3d18c635d86308c5b1aec31646858d321a8a334c6a70cd1196e353865a8c0b1a9c30246678d66199a30cc6b10c3117b635885ec8cd71ac433545b58d7e16d2341c6bd0b69115e34284568c331a0c22b45f58d0e115a0abc61902ad00362fa800c8be317c400645ed8bda0032190c35f0641099e01c8afc8477099c11d430b850a0c2a187c285061d0c26142830887270a1c1c949ef82de27ba017c289005d2bb61448aec85470a24151427b8bbe09ea4e3c28d138d296628e8a588c170a343054b0785022c1a33ec28d0cf9068614181a095d700dc57541c384e6070a204c43d08110c8e1468322863b0a3418e431b851a0c6a1b7c44106dd0dce2208372843309c410c421d84e2087210fc271043d0e561478394848f09bc123439d851e0e721cbc28f072d0aee14582ba87b310fc1ec43d7887e0f5a10dc27104350af614582bc85730a2c15c42b585160ad215bc28b056d0c7e146831e86430a34190439b851e0e6a207c43d081d102e21e840a881b10f42064b6185162d8254fc231153d2d261478b4895a711fc5694b1f84e22c7a5bac41f0efd2dce1ed877f083e0a825b8c02b05312c5658a829896df02fc5aa460d8cea183406f46738cfe19ca317c6ad0c5d2db61ed8b510efd05f60c4818b001e11640be4b6b8a562da614c86490d492d9e05e8b54837b06f45b2c08103512d8e58d86a496c3015c24f82bc85330a0414c4b5f802a117c0bd4a9f84e2155c07b821a93df177c22449e793ce0e8c1dd83b713c9279e4f783b1075a279a4f7c9ef07862a7a1ccc28f07312d4621082a0961f11640bd4aa187622a82340c131014e05a230bc5d907d61084587816d0d0204f431f8616854305bc5a8402f805e0a825aec43f07f12d6e27784ed08cd15b60b684210bb22c242b68b598cf21aae35686aa961f05b4210844895bb12045874aa993d62aa41d28aa2955b27dc55683af15b92d5e2dc85c10b612d56140802b01be2c5414c43998a3a0e625a9c87912220ebc46e439981a60e625a8c5df089217cc2a44aed806a2bb25a7c15902292d360b18114854700ec1514b4b8096063a5a4c43d087e0e525a3c49d0932173a0e7c175039d2d1614783988bff1a3c33a85fe968703dc10e49b5936a26fc1b189c8967f134c04381aa8b4f174c29285a6967b11bc25a429585020a520cfc17300e6067a588c1ad16212cee16f846f05312cde2e085b70b152cae0148b2988e60a6a588c34b08e61324140817300e600a40cf8b110535192633a8648964b056408d4b2389022c8601d817c8a8311fc2a04b1b8cea1832284c5090a0e173a58cc03302ed2c5e019817e8a8716bc2a14b158c96183e319860e961f00ec0bd4ae5893e2b92586c0d902792c261f5844884f3175c132816f04f12c0627384d90a052b4e1048a6e958f0a0419e8473052d) (ReplayFast.packedGroup 6 0x354036857f15c223645c3892307622e4c5cac34f17112e4e491808b0b8a16f40ae891b02a216c42d286f2970f022c0b38b278d3602e2570c027017e0a1c1d78ae10cfd15fe0368027017e035414387f902c6245408b83c7074a23a406d8b830afe0bac323867f11b101b621e81370272246c0368923118f16bc21b406d8272246c09b80d50ff2058c1d88b93118e245408b83c711d22e0c026806d05d629ec48188d908b20cf45c381df02fd231e09c891b026e10f421a813912360c941a788d912062e1c58381e703ca192c46388b10c12044c41f830d164e227a5c9c43d1723168c21b4b8f86c6240a5c6cb7512192e2e21f8441057e0b7415b804d107d2e2621e8441063a0c6c008845b15f92e1e21f843d005611d4583864b0c8e183c34280df0a5a02ec05f850d073a24325c2c43f087a2dca5c1c43f087a110415a82b708c2005c1914b8195a616c2402c34905351f2e0fe85b0836f02940db42ef85de2d023ddc7bb0f951fe63fc85cb0b7a142a3fcc7f9100a10fc220890306f20dfc3eb4b7f87860ebc49188158a2a243209dc1230275201621f84410ff61f9c1ba89028f97110421f87fb02ce1f2a3fcc167087e110448187f90f761fec3e5c37700d61f2a3ddc167087e11041bc838100d61eea3fcc903064a10fc22087f912360d541a9892111b223dc239881506f20e043dd806f100a0bfa40ac43f08821fec1bb83630f9623a4037880596c220fc446803f0d4d1fe63fc843f0826201421f844106f21fba3fcc43f087a110440a83790ff12df61f7891510760b9447f4b7b87422dd44294b7981920e725bac43f087a2dd25bbc3c3075e217442985158a2a2d225bac0c9072d2dce1478a5896db07e40bc4b63909e2d844234b43840629ba5a0c04d056d1a7e20b86ee85db015c1764523883e148c34f8b590add2cfe2f3858a87f7178c1fd4b3b8baa12ca59ac2db08de15ac0c984b48f0b01d419b87849657124c15c4b2983ba11940d54b27847a2cfa586c66f0c552c2e2f385831613171c28542698722002c1344b0596822bea204c385082210241fe83370fbd2c06231818e95f70d1428084e08d5f01d426386ae95ef122416980410559067e26481ad033d2bd6109818e95e30b9428084b28d5f0ce413b40ff8aba03fa261c2b5057a013418041f783ee130a31ec6af0c7a0992570c64b0c1e036a306c0bd00561832554c649160d2a465838a3f8c96183c06f47878ace14aa2fec4c90bf91e161fe830e8f07122428082cb0965000e02f85ff096500061b1800315ee00023c0c48909651dfe28a8b448ef702fc06f4767804a1d9c14c47738caa17d23b8c197004a1d9e325860100c11d8e1e18b668ebb16142b380668eb701cc04846fd89921862336c46d03ca1bf2329c66d0ca51bf628886fc8e57013415d46fd8aca0eec29546e388fa2bb2370c16102291b7623f817a8d87037c5b1852a8d7b01cc04946b98aca019a34ec51301820e4234dc47d005f0bd4017460d839e183431542f785ee11e40174697805a2bea331c01302fd18d613882730313012c0c4463181f2045a313c03f004a018403b82948c4b04cc2d0840a824f029c054801e824b049c092862180d2019400f413f884e04fa30fc61f150215a456f461f8aca15ac54246158a9a1d6c20c86e08a9b105c21386dc81ff03fc1ec40d18a9a15ba066c0d1019a05a2309c08d01ee07c408c45f784de04a40b445eb89f202c41b945e583e629ba126c16f0499130e28b85448837048c20d8b0c8983130422c84c287af03e41eb42b18562198a2eec12d02d1175634586428ba3126c15d45ad81ee04622d4c47f02f116460bb817900222c9a2a4c4770a89141607c83d88a070494093801e89cf138c3048696836f13ac0db440d8a2218621e7c63b0bde1132188c03702290ace21f8af484ff03a413f42b18ce20f3a146c16f056500d62ea8502800f00d4003423b8aa203c41e7408d81ee086a033c0670476178c046427f81ca007a0d7c15f022d047e025818c814312540c6406784fe1d9c0b7808d0ba2152431a86250c7617bc08f85eb04a2019c050411f814202342dd87850dc605b413f87670bd616b408f877107020ac208fc6e30ece05b415886e30ece06bc31d861506f21dec08f80ad16060c44146427f84fe0232176c49f0575092e0a881b182b602e2050c08d0f0a1dcc1bf80a10bca06c2050c27f0bd5019e3b3816f0f0a177439587630142072c033844d05da092c3b842ed813a01ae03780b880cf09cc04e80b90d860e041bc87710ef6019c035844109f20a7c1b98b3f0626070c00f8ae5024a2c12158caa90565047e371876702d6096c2cd82b1023e048c3c1831108190ac609f808b00de2982146c4190f0505562c8869d09ce066c34d86250c6205540db42578266168420641af82d606ba0d8c76702de0a320d7c5dd0a91023611d808d035e1dcc218809d147d028605080ab0eba139c0cd81b6835f08ec04682570ece1cac1288763035e066c3ae81c7056106be0b785df0a9218dc30f81af03620d341a282b285631d9c0b7878506fe0a36159841d0efd02363718aa9011909362ef8548827b00b40bf408d8dc605b437e808d0ee204f41598767039207143c2875d095a176c35e8504827b1dc41c08785039216a2046c23b0dc605b4037872b011a0acc17687670116))) (q (q (ReplayFast.packedGroup 6 0x23c447d83a70a1e0a6c32083690c3216c41ae88f90b4a1b2a1b4c43f0882122c244888316c2237a1b2c34900520034237828116ea10fc2208075079224441b483bd05be19d4325860106ca01c44718b610c4e221a1e4c34900520e9c3c28b1305350da6006846f16ea244441c83bd05de0a6c471864115fe09dc1b188fc81472dd405188f1098e243a1b2c19715d622fa051c4550cba102406487f1069200a4006846f074e0a6c320866b0f8623ec407883505be028c1c9800b0ece065c57588ba84d3022c0abc1670171028e16f8349005211bc1d3829b0c82193421f844101462bdc46f8b611106065431340a385be209427483ff0b260d24014846f074e0a6c32386850c961824320866b0c9a115420b85290ac2158c2da863301460da40ab83c904d1028e051880a82af18cc0ab844506c9203e08780c884d31154228826890170d240148419011d0bbe21f844105dd200e09b808e8f87102426389250192043c204865d01921fc41d3800d07fa131c21e880310820b7c3e148038812197406487f1074e0ff421e880307ee2032401c4c7001a159c08888c88fe3003446788dd0fe2159c08888b68ff310fc220848b09121fde43f8b6111991fc646e8b7511a60ea41fe85bd0b921c5c12840c98cba102400685bd0b92160c06488cf11ba23542b283b504a20ff41d9cb7511a5094621e880c8193172420485bd0b061974006846f00520ecc40286410c9a094406485670aca230c3f8810d1076065401f8b7d0ecd1fc600687e911e6043441d8af706c623fa3f4c43f088222245b088e484a3003448c83b311f617242de8583019215ac46587e904a2117453a47e9923210fc21e89110fcf0ff41f2880287670ef41d989188fb310fc220889116c223b2064c0c911f624641d98b75087a24443dcc3fd1019094621f843d16f10326014846f087a0ef440286470d0a03244068417083214a429788130de21434288850f03be094445680c703b903261de846f087e10f4064839d0a1a117429581df14dd1d5616f810f1079197647a865d16ea242c00685cb0b7a10fc21e891d0672240428585010fd21f9c1c387e08e2f04442c24665887e110424584890cc3222c5b088e688132b4c204465d81160d6a32dc3fd02ce10f422087f10cb6110c1b182ab11c9196e21e843f1006003422088ff078e23845b082eb110a20dc0ca87168bfb23d422188ee88131454045816702ba10f4439886b02a221bc1fe84090dde0e9c1cf8867164e21c2204c86b10e61454437808b0b8a10841ad8408871b08040bc430986a6271a183c045091a0ab20e8c43f087a0e5c5a480190367118c53d406d96b215c2035c04d14f50036490800d11b211cc2e585bd087e10f4481850b00d607440d9806d121a0a3c52c851516ea0e5c5a488b1124621d405d801908c6079453d8b55058223a2036c921001a2364239806d11ee0cc43fc838d07160c1c41f83090c821994149802b0eaa21d408789148613248400688d908e601b447b8331098e0a1421f844115fe09dc1b188e916c201344468a7b02e2120c30c43079242003446c847300da23dc19884c7050a10fc220802505b218743208aff04ee0d8c4748b61111a05c401f85ec836701ac490800d11b211cc03688f70662110400483070fe60e043dc86a700de20fa035c00d11b22dfc035887515a6248a035c3c3075a2e3443a400d8366003421e835500bb053c21a400d8b9616f42858903001a24343fc805d070e01b447b816700d60d8c47482ab85d602e2035c16708821fcc1c0806b0f7101760d9800d121a0174491892100da23dc0b385bd0b9210f422081d107620e8c43a89150222043c2c28b5d05d223a4481832b06c61f641aa80b883a3110421e87f10b9616f4481850b0bf906ce006890d00ba248c490806d11ee17142de843d123616c41d483fd0b4a203a006cb7510ea01b447b843f087a0e5c5a4801908c6117453d88e9001a2e3c02e8923124201b447b85c50b7a1104357885915da246c2d883c10b4a1fda006c43d087e0e5c00c8b4908c629ec474845d00262bf402e892316ea21d41448a591162079405e851102ea2484238806d11ee131c14287f90cba17ec32d86850bea0744155891b06aa216403a80270019017640a847d03662454017883f15a621d45a680230afa2d7415f82e911d2010418486610c020172184c1b3122a11f40178ad3169a15f45ae890300da23dc17488e906c6248419584c706121abc1fe88590dc6246a0d9c7f902c60f6c1e388e903660bae21f844105d51d565c582c311d117f61bc880a85d7013417582b686a306b42fe406d887e10f4036890d08820d44191801b072d0d46036890d08ca2d22036c43d088201b442c89c700fe2484192835306a20c8c48d88d908b611cc1d3875510ea02fc015829b0c96183c06f81df162d1d56220843d00da21644e3835100fe0c8c1a9891b11b20e9c232845b0b7a17143aa85b1040e2c5a3aac9210eaa1bcc2d28923040e151a379c43d0de61064407475581d62c5a036cb87113e01b443a8921035a2e4c48d8b8115a6248c2d283a90ea92e060368875172617142de8b80972701b443a8921170e227c0d684c9050e10f40a68b930b4616bc4918471086a0c941a784e311b21a541d686490cfd2e4e21e8436970f10f4220857f810e134c191406d9242) (ReplayFast.packedGroup 6 0x234c287833311b905365ba846b170e05340d9c8950ff2234c0b981ad09920a1c58288d0829b11ac5c3802906960a2444d814d0abe10340878111052e20ac449864b0ace065c30088a300e2018423f82090a8a225c01e81b285130d2c014846b0512024e26481ad00e60d2c0148092829b11ac0a683fc8797175459e414d96ea2264140843d075a19fc32386850a52168c0a6843685570c2c006846b170e0f2c155889d112a0a045ba8899074e19fc32386850812143c1e64409970e0ff656988a2879b169429442ab861600345ba83cd055600341858b75079a102423583fd065e14345698911074e144c58888b50472031c0f981dc88130034245848915a61f62197c34b00520a0426481ad02e6115c30c832f0c0a190435e84290cfd0ff6569891e879b13240b9846b079a0a04200866512160eb428786990cfd0f3626481ad02e611ac46987f907fa235a1e5c30b001a11ac5c383cb16ea2b4c1e6889511a61fe446b88dd02e606b426483fd850e0d342d2850f065d0f365c3840d079a228c2b38aeb11250f361a58029035a0f3420483fc881b0afc16282df1706043c4194409899206b41a5802908d61ac414b864b0c12109c35e43fd923e1d5410483fc879b06b41a5802916ea100448587550a1e0f321e5cb87001a0f2c2b2889b11aa244c200c281077a0d44599867e87972e1c00683cb1136235448c81ad00520d2c10483fd057e0b145c188e487fb13242af846b0d620f342d1850d0a810f2e006856b0796247c462847f14e90f2e0068b8715a60f2a1e6c4c902e611ac14082970c82191430c8b31094a13821e5c34d08d62374451802905b60a5c0d684c90c961ac430486bd026e0f2a1a7c00d10ee0d3c236840c869f0034021887716ea243c5c388a1079a0ff421e8441069e0c6c262845b1712236c01484010c820a641d6840c88030a1c0b986190a261794459434f90ee0d3c0148400869f0c94006804310ee0f341a7829708030c2c46d41ff83be07fc200852a869f21dc5ba890f0c8e1a14204834f090224745698b2314ea24940ef88c90a1e0ea43c3440990ee102446d440d95a62492204cb75121e0f3456989250a1e0eb41ff81df03fe2dac200c56711910ffe01b817687fb10fc220848b09120d721e6c2bf170623ac1658904819303241628868879710f42a6430786c60c1a049c43d01250f2616f861c8127192c32286091662024c271838f826e2e421c5c137086d0e26237828886bb23ac5b0888e866f03ac21b4333829a10f4463430f85be1dc2185c203090229ba021c04305eb00dc5794001859600020fdc27d03f6098a155cad311b90a6e106887e85130a5c132c2df058a0b6c16b88e1106e0bbc47f425182de177c13285f313dd010e006886b00860944433846f00520ccc16282970c822bfc43683630d5e21da142c1ef040a218c43c8175081909a621e85af08650946142800d06d2172c2de843f087a1104436832d06c60b2c12888770a1611ac26385010d5e1efc36687ff0ff6196457f85fb053a1a2c34885f50fe612c426f850d071614842af85a3169214fc4f94251887e11043eb87af04a2209c17a887107ba1f52128c08b0147059c02d80b8808721ac00688690146010c4338877088210fc5b0885f05d6209c01f819500420744437817100ea0a141b4846b098e09443448af110d909462f6838f0c31010e43580a3088210fc4348b6110be05c4142800d06d211bc014833301920a5c3248877098e09442fa85a30a1a2d244378389008509463228b31066611bc26384df0a0221b2021c04310d60034199802908de0a6c03a864b0c120a44045843d06b2200c21c40c9887e110415f82df056e013441340a390d2028c43382eb04d1028e00680c910e201d4237802906660b6c05140c990d201d4177882700420a24433833305be11bc051c2970c822bfc155830e8087022c006843f02ba110420480a310e621ac0a8887908da03244338029077a2014325860104a2010c4348b6105de217c413803f05be0654030404390f221cc43383bd08da00a4402864115fe0cdc03a808b02ba05441ed804306160d8c436404386d20ef42368029100a191c34286410c9a0a1440e843f087a0ff4200886f051e296443181750a220d742b085630c32132c18285b50ce60f241e583cd058a010c15643c9887e110420c86ec86d310fc220848b0912217c5b0886886bb144429485a510ed094643c887310ce0ef400685bd0b9210f443885830aca0d7440640c990f200342de85c9019221c42c18565076a09441aec4190de10326064886f07fa0a22155c4c710ed0a26045816710da0a241ae82ab10d10d7621e844105960d8c3de42898116059c1ff40c9851201d4142843f087a29644318b49072e05d4231845d017600640178a7b104e21a4436802106c601042f8864f15ed028e204808b02ce1974051835d01920da41e483ff85ea02e21e4c5bd0b921c5c5ae436996ea16f42e4843d0b060da41e483fd073e20321e4c44311f90da621e891912120ea43dc40c98cba1024051835d16ea032421f843d06d22464488839f0fcd0da6045800d0aca24241d4865a86cb0d942b3856511850d9648c856b11950326045816701910d7604581670bfa23cc064c10f0171028e32e8409011600342e285bd01922dd43f8828108de00a41a480a306ca)) (q (ReplayFast.packedGroup 6 0x10fc220835c86d310fc22087f6817702fc05e80bb06a2147418640df87760e9406f4365840a1a5a1aac50111d502ee21f843d017602fc1ce835086a710fc21e850f0a220d4452c830c80b7016c1a7c45905d700b40bd405b894601ac02d830d170a0bac1a8829300ba0d543ec81e70ace0d3c56e88cc869f143c05f846f00560ebc361405b80d6220402581630b92073402d821b031d016e035888116960d3c19787d903ca073402d432f84021a5a02dc113045a2a7c3f4869700ce15943ec403d8906122c244805b05f601ac01e834e85d701ac1fe403d8916122402d82fb007a077c241813d0d2e11743ec81e703ca0a4c18688810426076c00c8af480b7128c02e848909160bac3ec805b007a077c24181e5061a0cbc0078176865f29ec57a8880861b10fc220835285d700f40ef85a880b7128c02e805b06150aae0ef8b22841f2c8c21f843d072e0064105c22d031d00f6197848909160d3c01e81ed87860ebc06fc3b50fb100f61a784890916113c21f844104ca00f45b08b6710f62e145b78350807b0d3c015844f01be1224245803d0fb2099414c86410c52114c241888104162d9c454851703da076c00c818e8417082c10988a9017a073a01ec48909160aac3f480df007a0b7c08982fa807b0d3c015848909160aac3f480df090e1214227845309062dac14c8563094e192c300820f110229ec177803d00c20bea107c02b0532191c342852d04420bac21f844116c20c34341862f16ce22a410781eb04261be2186c43d0b1e07e437d42eb887e11044118b61103d0aae244848b09460d941b487d905561fe41e6805c8557128c02e848909160da43ec83db0556037c24180d502c6045c11682eb06190ff6440804b15e90f362b2844f08a60b6c35943698912122c1b483b58a2a0d421b4c3b506d211f459043b58402037a1b4c7f905b60d9422784a306d10e7e3228b3109bd0da65b7805c86cb122424583690fb214541b2835107421fe21b4c4a3077601721b2c4890916128c28a8351074a0e7c01786650dc609a206fc4a301be01721a9c8a916c221ea06fc16301be035408c4351887e11044438b6111c50d3e251805c81bf128c02e80df061703545a640df86162e1424482ef11c6043c1b48351069e02fc245829301be2c6c35283530fb20d5623f81f502790d4e22784530f0d0d46244848b075e0ec43fc869b0fb10d3e251805d00560cbe56e87f886170c2c0b185c9043612242458483169a0bbc186cb4b11010c2e251814b81aa052a17dc43f088220cc5b088288557147c244848b0b7a172425185830d721fa2149c43f088222e45b0887c84d310fc2208b6283ff01f40d441b3829207ea09dc43d088201fc191405d8366010c0d9805d018f00cc064405d801a052c43c846d06d206cc06385cb0b7a172422088650b0a159c02e832506a60d54435886710ee142c43682650a020c2c400809d104e0d8c09d82ef10d1017621e805c8297031c0d9814b087a10d400680c7036609a45758b7500660c94155826515a60bec4878925075a143c14986470d0a07fc0bb42fb801a06cc0638aeb055609942e585bd0a160d540a580330b92161409d830d08b2080c58b413b8b7a17242c281b3018e0d540198411005e003421f844106ca04ec17d8b0f098504ee21e87d10dce1f3c27f850102750c360878b5d05fe29ec10184048617065c30e85d515e10aae2e585bd0a160d541a9800d04d22dd42e4844111b61fe445b88d3119e23442808287098e2b4c2c288dd0ace143c36888010c320ddc34484b084d311ac237846d11b624941aa826885130b3c16288d4836700bc4228aeb03650a16174865e8473131c30c41b39096216c00685bd0b922b4c2c281b30a0221420d9cad310ba00342b385cb0b7a142c5ba8853087e10f440c8817070e20420cfc17308d61bf2063c2f5018d05361018b18818f21cc43b80c710f216942e285bd0b6200bc4228033001a17240a68413019221942c285671025053601788450066032443c800d0b7a172421e88650b0a159c40d40c983f205da063c02f108a010e01986dc805f010c006834f018e00bc5c3886108d62e544338029069603240498296805f031c0a6887100862e1c430834f10e6067c43c840106a2219c34a8481005e181c436830d104d067e006834f018e010c5c38861029a21c4439808b02ce067c5938866833f1454437828708fe0d3426481ad06d211ac01480c9065e0e9c0cf414d818e0d3c021800d0b8a16f42e483db029a21e42c18565036621cc2d885a5076a204a0d9c879170e21842358b9510ce00a40648093076e0a620a6c043170e031c430800d069e11ac0a6851510de2e54433802901920e840498298829b031c43980c70299067e33f86b10a1a19042d182850a8d0536221886c818f00341a7846b00862e1c18582ab16ea031c0d9800d00860d3c18582ab018e05345ba8b87033e08e41d0889884732e1c56988a308d600a416d80370aca2cb45b5419f801a0d3c23580290696010c18582ab029a0b6c14b864b0c1201cc0d68090818f05345ba846b170e115428683cd00520d2c16d82970c822be4144850f0a262b4c45a88a3018e07cc0cf823903b90a26235802906960a5c3228b31170e22640d68afb11f905365ba8b87029a0f341fe828911310ff65c3850f15a60a2445143cd96ea) (ReplayFast.packedGroup 6 0x13e433e80b30b76171c0a381050ba614e42c68584828f17342e585d503ba08d408583f902d20a9c0a3843486eb0dd43df44ff8e220fac386410582220414075856e83bb17342e581dd06a213fc0b4458f8b76171c2c745dd8052024228ec02b07861afa069c51d01a5139e0138091899206b403984e7012115362e185bb0a9917562e185bb0f95101e20c87de854f17341598407054d174e08a811d01f20fe22d9c4db05ae0b2c52145a98b9a172c1cbc0cd072d12962e685cb0949169e4f883ad13d116961bc87ae806b176c01a45938b76171c29c85848b1f14e42c3457182be02e22b7c1150ade03b404f44c382b2057c0448ae681a7034c1cd43ed81d60452153c5c30b8e0a9a091c5cd0b96171c10f8169024617342e580cb09850e3624b82bc80b302a402c42c7871a259454a82c715690f9e24b82b487bf0fb41ef83e707c21e7a03bc47300ed1336266831e8a83145c2a0456f8b9a172c03d807902d1132e2e685cb09962d9459c456b85fe0c041f982bc8ac70f8c38f4551810605a21efc7a307be1eaa1f6c7ad0f420fb43d440e795ce039c00f454d840a16c22a3c141013d08fe0b6823e8a53003c00b809e89f713b412781a688931e9c1bb879e827f109c224813e8997133c0d340f1814a0ddc078435386a6132a073c0e702290866231846509f5076621882a281fb086c10c80fd031900762e185c703b2007410f452386ba0d6200ec159048d005600a801d013d148653c8a4b0696267227fc00f002e051c04f44e987de0f8c3ab44e38b76171c29d82350b09111e29285d9088e19e433b86ab0d0e15bc2d985a689c32d1420742b1959a2a541628ab4854f103c0ac83d881e303c415385510561136626c837b06ee1d3226dca6b14ae0b14523435386a62ac41658a8e89b31d041ba873e88931a4c22443678bae107c22442b185620d9a265c3531539131640083750fd9017e020805f0f01130e0678168894f0b04557445f88be09a2169c96915ae0b4c55c42118c5a0842252c0cd073512462c084c0891f07e435a448789b2136c3db4485885616c21e8c133048d0ed602b818c847f153c1da41dd80aa0f4415d4123847e077206cc0d90246185a13dc16f04f5113603d8145013d0f3e12181aa84f7177c1e7827a80bf17fc02f406d87de01b422644578a9e15c203bc02500ed0bc6178804d165501de02f80770c39114e02682b8889f2cec14b444588da1e1a1dac5d3076904fe0b6813e888708b4309420b88de082a1fdc26f07f510a62458b34881b11ac3c1419d835a0672204c2810cfd10161408674880300b457443fd815a281a1e4c46f0791067603984c903390f3606180ee8777123c24885ce876b0fac29142b780aa0ada1c6c38d05b20b34544438d92be0b044ab436982b205421aec4cd06450d4624b82b880a301440b4430d815205a2185c35d06160d44169830c86170d741858955059625621aec36906a20d7418643698616254a1aec35105ca2a1a186c30d15310d4616c835086a70d4c16282c115b10d4e56182d715750d4616f82c7156d0c3617282cd15150c2e1858967058a2572185c2d70582258217dc441015a05a2068c3e501a10ba62e18b02854716ec2e185b0852717842c1428f8d02188421e85dc850b0274530426995ce04520f6c3a507760ee40f688dc81a31764068426189020a8a109c8fb170e228a107c511039d082e1628b7084030f1c34e41ed8a2a234a0e8c4a302fb01c402e40df88fe08140bc40db847a0982049cadd012601c406a843f087a036c0be83c316a6037c448417d887e10f443f88d301bf0e5c5a480130032118c22e820b02fd036e0b1843f0b9210f406d887f11a60a3c52c83971692086c00c8b0081b703540b1843f0b9210f41e18b5311220a3c52c8b49169a086c2318b4a817711fc1c6409395ba0ebc1d888dd00e311fc1b2838d0615018e011807080b7016c235835c80b7128c02e805b00c6024c05d81ed06d102ee02e888101aa2d3459182010fb20ec41a88b4908c6083a049cadd0946017406a805b02c60da408b828100b60bec33a86430d16192c30782df00c62204251805d0176008c06a8b4d16aa036c0ef80df0fb207941868b1904260d74134817d0272239c0dd8093112d037e251805d08fe0a4c0bf803304d204e42a188e680c7128c02e80d500b60bec0e88351050e018c3ec847f01be0ba4007803b14f60da423186750c861a2c14282930a8a08045a642e98946017403187d908fe016c06a8b4d040205fa149c05b05f60b7c01e855f0afa2cf40cb8292850b03540b1811681bf07441a880df075e1fa4142836880c707441a884a300ba0ec4145835303a20d44220843f16c2016c17d8063032e0a4c1748a7b060b11645b642e9850e016c17d803d087a1104007801706ba0ba422d848106460da44418675098e190430c8175061a07ac0bb42e983f205fa031c4a300ba016c17d8023087e0a1c182855f0aca1fa41fc82bf05d20da433a864b0c02018a182c28b06a6147c220843f16c2016c17d803d0b7a172425183050b0a160c1da84b50d1e192433a836909020a1601d8284876b016c17d82df06d208d4591430580b60bec01e8305096a0afc1738b5d0fd10c1622087f5087a2034367805b05f600f4344868f0d1a18643248685060a19d4294888306d2105c5ca888a86bb)))) (q (q (q (ReplayFast.packedGroup 6 0xdae1ed836a806b139401a43b5876a0e0a1e5c49b0aba1caa1e4c183141101b62a7806c87271054212841d0ddd088e034822286a3021419143438b8e16ec2c54339867e00a414b41dd83ba273c0ee89c503ba0cf44d6432d815a029c18f42d9815a13fa0f1c16d0832112a005c51103c6002a002cb1500090abe16f83cb079103fe54280ff13450a9e23d8a74841f021c26981a8830b18a40b88511017a18642f68185041d08460158a3e834b143c05f86c281ff06b45154081834a02042a8401980321412069c0d301fd08261a18341135d081606084a883bb077419f834b15ad077655783451531028e19e80a2839f11cc237847515bd061e0c382a7158a0ce44e04187959e272c1968ac882cb17340b285bf04e609b40e5850b02a716341a840a3852217e419f833b139901b61f785d9095e089c0c1845700da1aa40a98210809314e40ee400b891608340c984b50d12186c31481870016073a01bc037001a0174024883d005a1ad40ef8add02f6235c23f839300560e24104891f0c8e103c3428445091e2312024c20515ba235c051803700ba008c157800d05b224040ca858900b6116c024813b11e9081601b800d15ba235c1c983c90c96180402e8023055e0b64030403788f612b446b83930b1a215c0148ae902f200dc10288728727240419f851910ad0b6615f82d90076235a127c17300e617b2102c20903be0e4c1028a91123d0826289891f0412145443983af121500ee01d824e8a3310f42208325064e271c47a451387860eb42898872855f10fc220803f00821982024c32706c60e2402482ae85b31104480826505820b6400688e705e220f2289cb7512150e4e05f80bd0725103e288850f072722bc5c2890a8263143c1c9412d826204b400f41dd8bc20772174c15902be0ba420744ff89e22c0a27dc0ad06e5139e334865089b7079c22244b98cce196225bc0bd041a083a256c03b15d101e603c807f160512a628981ce894b019408d430f807e0c3a24fc06f0e21114613885570b9d015e02b8450892b12e425b846688a3127c15c444988c2116c25f44438a3614642e743df83f20dc21dcc495031d0ed6334864487231444060820f161a0e421bdc43f087a11043bb8779070e1dd21a9c8c3118205a213ac6110c6e09d2114c4bd167d03462ec82290c7a03421a8c40101710ad627885e30a16100405684f10bc602e404c8ae90a150a4e298829281c7038c386429d856a0f9c24d85ce849f120432f422b81ee0452071c71b09521c6206ec4b9096e1652002c0e3000a03720fac45f03e9088e573828e83eb136c2d98a4f0582296a0e0c1f50a81051e24f83b4802b0ee40fc85cd0b86172c2e3829d0b1e005428484c0802b2b7400a40918ade16941ee87cc802b00542e581f9053a070403485350b1e0ee412a85cd0b8e024405a81bf064a0d7c1ac8351082210ac1eb835d0b52021c0428101044608940a38225056205ec29e835313ce0a8422442238b46093c22841c18b8e110a048c01500ca01a429a81f9053a163c1dc82550b8e070435681bf06a20f5c048822506f60ac40a3c14707be088c11583e90f290dee112837b08bd0246048824f849e13fc26d41bf89f213c40e540918b46299c53b899d0a42292c53c846b0a0200a404882d7144a1ecc0df84fa88bf12b422f84e70f49117e111822b0f250a7600a84010b8e07e400a80b70b9a02d42e5810902d201a41dc85930a9a2b740bd8b5f024a0a3c22e843506b2129414e845e89cf089c3c54225844a139c113822b0f1115ae208825089ff16cc16a8a4e828f051c27f44e78f22088c3d1445194f227744ce8a2514ee009c2358090849f17542d181df04062ba40bd846908b614f4023824f0ad611440df81a688a3177c27385dd0a02179432186450d162cc426f8451099212c42b28a2a8bcb2b1c31f802912e115ae52889e10c3e14bc542426b8cae09ac2b545df949e11cc2ef45dd9336288c2ee8a468bbf267c51385dd149d139e4ca8a1f09ce275a2eac5d50bbe0cf41a289948bbf266c1a58a468bab29b4528833f134116961f5856f8f8e0f943e0456b8ad60cb419f8a928ad726bc19389bc859f15ac54382cf153115ae16d82c3156d158e1c0837b06ee1f6a1a8c04d06a1125e16182db05aa2ada1dcc06f00290dae35189e707720e844f9429d892e0dac229404b80960a72297c47500560f0c5b4852e8a6b02dc00ac01503f215c4296c2030229126624c818a844b1c1438882250dfd12b638a8707044a1c02135c26b068a0cf44d342a7868a0cac4dc428b895e12b440841358b4a1eca00bc47516dd005600a813501662b742e185c70b9a172c28482ff05160a9c2e185c70b9a172c28482ff09de13c42dd82590b62093c00b450593ae278c1d689da89ef02fc1d78b54826b04d42c4429d893206320e0c499038104d609a8015053a098209ac5bb0b8614f42d88255039613e422c80b3049e096400a858d05fe005e00b856a803300641e183af14e5006652983b11491005e2e685cb002e006402a852902d210ac09a4077867a01da082c50f0a59005600a80970136041222fc50507f104162c481f90406117a00ac5c7020a170c2e685cb0a12096400a82a703f216ec2c282030ba50a9e29e853516b5077611a8586828f0fbc2b14105820a07e4101811c820b09540e584f309ee) (ReplayFast.packedGroup 6 0x1954337887f04020fa40d0421183c2235428a88d30882030417888cd078e004c21f857b03ce08443be83e907b908462e482290f7623420f3c13b006e10f429c833683cb05f40f1c0c105f215e45ae41e185ee03020edc2650019074619f86a6839b094439141ab90da05fe00984f711fa14545c2890700c622aa0bac13b006e10f4220830882bb010422b415783da055c46e887907422dd4488415783da0edc1d183b310cd04de009843f0ed608d4048406388ea018a00bc01310da241c47e801711a103060608163069a0452098c3df02f9036e0fc86ba8183031c0ab40bb85020a0c46640138026077c0b38b19091e02e2030c2bf05b60842009c1db00c210f421f80bb114a2dcc45f80c111960aac45b83ad1192036c006803d0a1e0a1c0ef8b1710961024320819f112608f40bf801100262ca206dc0c10b9216f42c28061119602ec45280db1192168c22d800d08da00f421e843f16e622fc287828700ba12041d888b7026e04c41928b070c82067c449823d163a006c0d54131876202fc236803d0a1e0a1c410843d08820c6c45d84c706622c1c32086450cd6186459881310d8a1b0436484df080615840f14137827600dc464843d0882053c218884b06360d2c20488bb0d8e08e432040db801a018421e843f017622945b988bf027600dc02e8481119222dc06d8137029e2b8442540db807a018421e843f017622945b988bf0182232c287828703be04ec01b8439064a2c1c320819f01b6224a060c17d0182058c20340c182760ccc01b40bb83c2079406a81cd00c2077c0b3816302ba172405d821b1196145423f88bf0182003427f8353074a05d443e81d1077105d603081df0c4620bc28a88bf03ce05d445c41e783be11fc17381d1801e05fa0bac2d10511030603081e503a2232a05dc48f03c202ec0f2884300460f7c00681e501aa07340ba81df087e10f42208b231632237442e841705020b7c1a58b6d0192116422d845d001e00440098323073a0af447d8b53122223b403a84c701810786030834d10ca0f7c02e406180c2076e0ef83708303003c0c6406183be003402e81e7030205f4049805b16462374162820b0c96180435a80611085060602e81e103ce052c00681df087e10f40c088b516e62c8c5a988dd0d6a076c421418180ba07840ef818083b70c3c202418188fe00340c98181044204ec01b843d0652157c0ed85af08660c9401e817f164600b445382af1059076e23f85c902c6087428b866303b50ca609d8543006d0a6e5c288a480c707943b1400b8ace002a030c1970046018403184e4840b22dc0b185c90436229c33d829b04090bce05e81fc85cf10fc220849305790a261e381a10ca61a72108c289087e110446a88cd05ce2d0441841a1878e0682103c43f087a22cc5b9890e83fb0844583413b8a060ca4209813b03fa081c5a641fd82760ca4179816306ae046a09dc41308ee15ec09d81fd0a890ca6208832905e602dc1af440789fe046209dc2f30652104409d42f382c60bcc2108407022d0bde17b817c880f104c197842105e6101a210c2f3082611f42798329082216f42e4843d088200e421082f7021a162c10380ef0a8a006c2328323016e0d6a210c2f302c6046c153850285e7104c21082f30a0705f420944218d3611f40b1843f0cbe0fe401c857d02290d5e2098329082211dc2bc8545027711941af813b06ad107e01788528827104c20885c50b7a16c2209c4f30826140c3794413882610f4210841f0de9140e279843d084e1a7a27fc1630af22d7417c811489e70ca4208815d069a02740a844d38a1a143c2888b491159101e0b18118869b080c537847b02950ca6194843d069a101c12c84d289cb00fc02d44d3869a10440ae83711632052c0a84407880e107c20987ea882f22cc0f28924880f1f9420b87de869b0ca421e83498692108420343498dd6104c37443358a1e14444698b85114d0ca61a4832906820cd4477432991f20ca44824349887a11044e38b890692236c1a6884c86930d1c1a4885a899f14ec2998466890b166424243dd8eda0f743b5405180aa0142265c22d0b590a7e04a80990941015e0a3829f00ad13163b982ac80f701ec2a3437d88ea14ac28e86a506fa2aa2261c5c70b7616121bcc0e506f1088e5af8222825b2d7c09644af96be140a06ecb5f01b909a65af8268895b2d7c26140e796be039a147cb5f051d12a65af8620824b2d7c092412796be049a13fcb5f04fd12965af8b5a81f72d7c07d44a196be2b9a00fcb5f003d119e5af8466893710441b4449585020ce401486a088af11cc35343e3802a107209fc16d027d0aa623982a881e30f8c07841d78256075a225c0f509490a4e2a98292888b133c265441b82d6106a216c42d0645109625e8548837309344e181b886cf0fac1b3441d8bc6142a1f7c4f303850de65af80e904fe049c04a80b883af075c123436b8fba0de426241bb8376072a171c55509410b764f386a306d60fba163c2c705c60b7416a82c312b910565af859d0b3e1252171c2dd12a60b244aa42dd85a20b8c16e8a8681e313ac078403586f200d2207c46f0416122434c42e185c22a2a0f1c5db06f213942da85ef03c50aa6160836306722c4c357429585620b0416b8abc8183030414a864115fe19ac2f6827705521a7209fc5d7027d0fbe4fa83af15b5)) (q (ReplayFast.packedGroup 6 0x14c027801681c3024c0a0801681ab035407089f3077a2792070c3a7075227aa06ac5a713ed014602887470e7e135c3a54051890e1ecc26e87d2800b001402840c5800a0312040c0050101033600283968187001422140c1800a0a7205dc00508a1024e00283cc812300140804071800a0c32035c00507750186002850880bb00141fd405b800a17da024c005019900f60028b46806f00141ea402f800a030a013c0050b9d005e0028168802705ac13a841a801b001402882b88013083c12b4005818200140048401005d0026002802701820034038884516f60022006c071000a030400981630b9211044228b7510a6052c153862305e2212c56981f3109e217410d88490cf6211c1068391078e00260878854800b04dc02480270056003423780610712192c32386450c1e1a14598800906062e1c0ba8037032600141e1805d002e00f2002c02708de0014060806b0122016c492832f11910246060884b065e2172035c0c104260cbc4494037801205d41818005004e00ac006806107121914598846f02fa00dc492885d0426016e2808b2e806f0034049805b001205d45c38027005601841c48645166211bc024806b00ba00dc01ec03d0956159448b889b165e2152035c0270056003403083890c8e1a142b384db0a1e00f202ec02700ba0304035811300c60a6c45f403d800a009c015800d00c20e24321868b08de00f402e801309620df42808511040d01ae013800d08de017400984f680130014013802b001a01841c486430d1611bc01e805d0182002447c8501096205f447d85650ace23cc08988ba80130014013802b001a01841c4864115fe193401e804900ba004c0488501095601ac183836302fa024c156892500120df422a827680d7172c2de80050a160034013829101821724220805b11d6064c177806b1192116419785890b060d641b540918b9616f4285806100ba009c14880c100e20d6403787b280e302dc0604061804e001419e832711f2009c002833f067a05d442d404980ba009c015800500c22b1c09b800d08de0e2419c8299064e01245bb4061826e0184321868b00ba009c006803d08de12cc00680c1005a0014280817b08fe2492030c0c108020174321868b00e201840138005001a00f459e840d0ace159448b80c102262322038c02708ea001406082ef00d601341738483001a12cc25a85010aca245a030c02708ea190c345805d000a04dc006803d06aa12ca02ec0270056035400280c1002610fc21e8441057e0b0416b82d500ba2d04472800d022613fc47683c3160e0bcc32588a90c1e2dcc3bd88e280bb110421f80c1057e2d04002802705820cf4475404982ea23e2002c049000a076c0134049804e017443680490182044c27f8907078611d401588bd000a0afc00981630b922d742af81a511fa2e14455821b09a6183433d820d11090176024810f0181012603088fe800b018400288fe806f009c1d6846f0416192c323860f0d0a005a002c027000a030417c800d08de043c0d5400580c210fc00283f911fd005e01383c30056004c09d8037087a03841c78104800b01840608005022623fa002c027052203042de85c90092161c0878005070a21b41d78016800b03042e485bd0092161c087855f087e10f400283950a1a21b401380130a3a241a002c027002604ec01b843d122221bc23a852f00560f0c2d1838b00090126030802700920034237817f00b9012628a8013087e10f42bc890900921db43b783870ed501860388061078e23f40388027058614545ba8b85120e22ac031886c80e3238403880c100d611642c4885080e30244006805b004e11bc16d80c1011600a401780710532191c32186850d1610a405d806b08b222f409e832f03d6241c33688aa8177003402d802705b611bc014808b00e20a64321868b085222e43238685005e0f6c06080130b7a1724197858311da1594336806703d622a2048c0c108820bc447040618122009c161806110da05fc239890480c30184060810d117a15a4569890680c3018421f88068123009c16183db0182004c21f804900de1db2038c0270522055c1d081ed0a2a107a030c0270522055c1d0851511f9012609d803702c6172421e8049046a10dc0758118804f2b74060806111aa0bbc46688d1004e233c1b188db00e2237419a80bb08e20244098813782ce054a098c5cb0b7a1104006850b05960682048c32b098e0d8c06085cb0b7a110415f82f9001a142c01e85010d9a17d426285fb001209da013c8d102ea213446d834502ea21345c3889511b606b404881310c061d6c013820310cd04c65c3889511b6132403888dd08e205cc0ba884d0182018446a82ef119a02ec19a8af90c320674241848d036a047c43f40918182018446a811300e2237445b8623002616f42e4875d0019018603883db018216f421f85c9026200342c18061012104c6468844101820bc446682c9026201c41ed80c10b7a10fc2e48587012301bc048413180e223340ab82c9018201bc09b40718182004c0b1843f088214540f088d300e221340ba88cf026205f417888cd03c60f6c1e3811911a20d8c1bd87ef03ce0fac3fe41e382fa07840f188d4834314043df4071811614540f088d30182004c0b185c90882079446a807110ce00bc1788477119a08440fb810d040a086c453862b0cf6) (ReplayFast.packedGroup 6 0x17a040c065020e005c0408083027505f60328125027a097a000c273038e07241fe85b90b7e178c2f381f509fa000408f857105fe04ac0be818314b904ae17f85710256060e57580db06b209ac3da879d0f6e05bc13c863b0bde0d9c3d8412b85fe04ac112895113422a045288a6d008211bc0e841678472029208fc1f505d61164234811f0302083c0f28167017b1ad42478283134229445368a0b145200a419c804503de080c320824f148202f44f0418184d606a403a8167891e297203ac48f14da29940ce8a0a800309cc0e381c907fa16e42db85bf0bc6179c0fa84fd000215c40d882ff00ea083c0b8817d0302059c4cb4181835a059c510417d8442089410e821b014a07cc08a4171836201d410782ff0ae205f40b8816701ff0a0c10b899f131217544ca846b091206d40ca861d01be25ec32080ff014a067c0f78511131d05f610782ff0ae205c40be816795d6036e0fc80c916da036c12e801108b6059c216831e82fb06b44a185d502ba09920b8c221044a04ae10e821b03de02960bc817708b2060203ac2ff06b209ac3da875f0f3a1edc38487af014a13ac0db8199035a066c0dc87990306091c3c681d303821da429289b4800313f413981c703920ff42df85e70b7207d400082eb08b2047c005c00b041e0a6c03a81e5091e265a03ac1ad145a27f4519833d0052122c247817d03262882005c2eb08b2047c35a81a9001607e44cb400b85d6116408f84690d6a0d9400581df091e07bc1018a4314be281452a8a3d13b20a040148339098e01d40c2400b85d6116408f8365054e284455d812b091e295a000c27309fa071c0e483fd0b7e178c2f385b903ea05c4000820f00160d9435a82eb08b207740f281ab8506123c0f782031312268c4ca898f12e205cc26481aa83cb047c0d4c2210d5a06a20eec1df03ba26b44e881ef040625dc1e181e4801709cc0e3820f09fa07242dc85bf0bc6179c0b881ad06ca1ad4175845908d2047c0f58063146227ec24781ef04ca002c50d406389121ad41b281ad067200fc321868b0962091424781ef040628ac50c806313a509162b38193140507ae0ef8a2f140228ec19c848f03de080c3208a27143a275431484b681fb1164231853e800316e41ac826b03d60d9435a82eb08b2047c07e8001137e260409581f9133104ae2b38193093d0006000819d053903f635a85b90256084424781ef148a03f422f412b835a00a4095806f036f1d7c3ce87b7036e270c13c41eb85d6116408f81eb048326140ce89ba83d7047c0f582a9033a28320f5c6b5091e07bc07e845f14c505c61538171041e1ad4175848f03de116407e8243035301bc1124171850602d41ac826b06ca1ad4175845908b6047c15581a9135226dc4e48983098e05c40c9899b15d607ac4ba81ab132106a61ac826b055606b40d489ff091e064c12141a98352020c00b806f04820914048849a855701bc38442a7938a07740d686b505d628e422c820f091e07bc1ac80fd08be29aa14ec97d13020d8c09541f595ba0406080828d016a0bac016845908b6047c0fa8065053209d40b5812d810a04b4191429995722a6c1628ad682030404148cadd0615040656e80b505d6116422d811f03ea0404148829905360b5c51681ad13490a6e4d881ad14690a6616582c1145e06b44d6429181d205ac084828f06a107d635a835904d607e435681f485130a240d4428d85a60a3456082e512c50a3616582cd12d90a26041816a82570cf41da8ac680b30164095409b81360a220cec30706c60672144c0970941053e224867d00fe0c8c04e81e9090a16ac23b814e83d3098c12f81e903a909ce2c68272850f2cc42d184de84ef10dc190402f8942007c017811884eb09d454682c9154d09d616a82c1157d09ce1b88ae9001e0044200857107be08ba132ca51132a06b450f42439446266c0d68a6c842f250c4a881ad125906160c2864084230d8c35784b90705069e1508764804f009c13882110486085a013c271034e02042688026848b1edc372842704830a343ce423d818e07bc07e423983de07e410d4123803a048a117c0e7022908a604183ce840f11ec2008b43023907f61e181fc8143028400f820703ad088e04d809704d103b6293856c81cf03b4073407b806201ea0f0c5c103c10846268821083c313540f041d58b420f42095c097013a007c12f812b03a9085e00b8027842e009a109c0050579084612281a68187030c5a2420d82220542105c24704bd04de09b836d002d081e2e08241043d081611784cf0b09080612f801504b507de17f830107e20e32046c22d011900f601e818e83db0efc06a41e781aa0f0c55641d583aa091a0f2c9ad05e6264a0f1c049168907862ad855908cd076e0ff845b0b11041613984a1020904de02a8136836b0094237805e83570f0c288840e834b17042db8584834301741e28432833b139c1c1417f96560034094852882fb11bc2274175820e005a01fc46f16760ce2001c03f0916000a0b5c109002d05a6059801682cf04a40a84163825a102a0abc3d70281053e03584be829709bc20a8026811304b418a8088828313a43a483e50e8904f6097813b8256007a09bc3d30ba103a616782b081cb03a40728127017104c608b814f0ae1043613880f7002d04160558016820302d404382230afd014e11683ec809f))) (q (q (ReplayFast.packedGroup 6 0x8840e3800101ae104430a800903d1001613782d907fa298417d8005057604cc230860a803f002c0fd81c904be09bc02d81170ae2026c00581fb0392000412f826f00b6045c2b8807304c608d431881c7045a050412f82210876035c00f800f09b207a412b831703fd016e05a806902fa05d2005c073044200040e481c70016016c07283db02260444142808d082203c403b82510e761c8c39e873306ee111a03bc221011a10440788285045a03243998377003d016e04e8221046208d412e812900b601dc14283db07ea083420880f100db0944074401f84f61cb4397873b0dee01b4390400b80160394088810b02260f6c03981c9000207e412e823704de04a400f816902a2104404c8add01b609aa01bc14502d1002e07281110216044c03981c90002179c2c08577046a09741378129006e05a417d815103422b74277800a81cb059407f810103660392080c11702620a7c1b440ff816a04940ba40e98e6e03a4396405b816a016a078c2510e5d007e13881c7015a0b641fe8a61028e00140a28137003d03a639080f10e65002e0d880b900160cb418580e881f7179c2838575029503a6135873e81af0944396873b0e7a1cd411f86d880e72b740394077813a253c04e81b10ae201c403b4075836201d41ad40c98ad6023205ec1b1030e01d6107824680e707240fc826304ba09bc0948075046e01bc07b816900e201dc1f9807307be0bfa039c07308b205e203ac4bd00e901ee3a7873500f60a8204cc2a10e61025609e816a803f025404c801e801b003418540a58ae2045a049c5a109c1007e13880fb003e005c067821e811f088c2b88114811b0274125407b849a108c31c8797101219c411d40778236045c1bc81fa80eb01bc1fb830080e706c44a78a610425018e131825f03a60232007c3930691001600780630009013e0c6800f009e018e22681b080bf01ec0d8405986260b6202ac0e900aa0a5454482cb1549015624b82c905c101360be810c808b0fd41fb83e6801700140fb800c8003002c05b8001163201062c484590066031c101811504d200a403f82d8807f00c4049402d816605a415982b6805716fc2e6850a8053015407c82bc8017002c0d8894f0ae2000453080b9000a029c0118029060a0af2014c00b0ae200040d8894f000a02e4053802315d6045c53083f3060a0ae2011c115045e0ffa010c5b91611000e0d8894f000602e2005c27305d611640008add005a116c037804d016a114c39586b705b203e42df85e3002e0a3c257808504ed000e00281bd08c20af2000c273038e0724000850b000602dc58c80150b9a170c2e38058800709cc000850b09de13b42e383fd0392071c27e800b0ae2008c1468add00522b044d98963151a0084237800300be284a014c28d15ba0bfc03185c7005212640528015040a04aa014cadd005600a44c389af027624e2014cadd005200fc237846d01be2aca01fc02100822b740018a1503a2283a014c48915ba25344b4894112b605cc039803f008a11bc014833f03260a5c24a80df12a2192c321896f15d607e4304868b1276023c25880d7027215940d3402b95ba2b5c4b689cf155e010406f81cf03a1008e00582730002142c27784ed07fa07240e384fd15ba0a442b885c705fe018c011829b0056017e0b38498805711ac01589a512fe0564498402b88d606b44a280bd13f9008e14882ff0056170c2e3802309320294102801502e100ae192826b065a02e2012c015024d008e031805f00ea11ac0648aeb01fe0094022819d02021324083802b032a000c03b802312e500ae493892f01b600ac14b85a3073d041e1ac811f126504064958159131500964be892912f2009414b84c9053a191414380da81ff26a449a813b130503262b885c7043a040407f4075926e27144c689ad130a062c02084c908e6009403b82970322191407f8b3115d6137c2d180da80bf15c40d6805f042201d423580c903f205dc0088aeb020e05741ae84cd06be10ac06d415d86b2251c08fc1950e11041e49e815d13f503262e3821d0192040611284c315a60452064c21713f202f6010800280eb252c5178a01146e010403b80df0322289c57580c901b60044151835d0856133202fc94915de28e44ff819500bd018e0cc820f0b220d6413580150309002e56e800b04e6071c000850b009617342e383fd039213f40318ac113662ae45098a8d067e00a424582d708de0a5c321868b0962157c08f4063801609cc0e380010a16012c05a84ef09da171c0e484fd06ca0bac234806300ea02f4110858503c901d614c82cb094d018e1b2804b0b9a171c107806304d6060403a82210985018e14c828904e9002e56e806304e6071c000850b009613bc2e685c707fa072427e836503060404005405b820e016a0c5c2411389018e13980010a16018c1b28183891e130a031cadd04e6071c0e483fd0002142c0c184ef09fa123c17584690b9a171c0fa804b0316079435a836504ca090c03181ad0356267a031c98900c6289a0c5c199041e0d64135806f030b06dc3d7418384e6000428580150d69056601280028003071c0e485b90b6e16fc2f18001016e01660ed815902d2162422c8033163208f4226818b00b105660198b1902b2128404a8126827706540da412783de082a000cadd0001000e0ca8002810700e4093405f88d6) (ReplayFast.packedGroup 6 0x2c00b800f0fc21ec41c08ad0803b0a2c0264009851e0022009c0d3163d001e17a8023000e01f4030803304d1001e011858d004602cc1ed800707ee0fcc0308033003a09b40e28b190086162456e845908ba0bfc0f1814705ea09540458001022a088c1348029087601fc174800b001e092400f80470026005c53e401d8046018400383f3029a08ac08a822301ea098400e82fe803f007c38181210da9001e022816500c2008c059800701ee08ac54f81f10061001e17a804507ea0594030802301660f6c00080070042009401585e900662c640218223013e092426181a5087601e40608039004e0c2c02f4025800e0004025803d0616088c0288027006a29b44b4819715ad008601082551631001e11180068043178408a80f5169e059458c8043004a00540d28020808b0114030c0c7004500d6369870f0e1605b401a4023817202a405380590ae2008a01cc1150dc2002c0798060802b095400a803880c3078c10c80c280bf017c3a14047808e25ac0c88a1680bf1d843cd87c502aa1f2202cc27d00b100962e1802480a7014c043804a80bb293c5418a7113be016e05f81fc807b0bb40e1803d07cd016605c80ab00550076572801c804f158c013403f815e00fa018c03101c1014e581836f09ea0aea027c15b06e604b2026c7c509561f1a013c02706fe0dd2025c5eb15ca00f2024c27f0229011e0c98197127d011617a85d280332d1400c404185ea047200ec01d007100fe0d181c2807b13e405881c2807300ac05581c2806f17e4051820915560d144d5402d88c22d2c1f7402b8002072a00ec1bf0719004606580108017002c06a83c10039009e2b18134804302ec01e40178fc61c4c25587e08027005c009401f8e3a04fc36a401d875607b45514017802e0cec1a08a50802f29b4523834714d1004e53f8a4d067a29a2008c0cf002d002e55681e715420352004c0490735000e57580a4800300040018009163205dc2b883108013000435a4005821a021425440018002000c002840100010016296815f02a50006000800500020f8c0e480b500d20132002c3e30392008407b805300c5000656e800300220004101808e80030074008800b07b6001400181c90002004c1fe830b00110076008800305fe004e1018115008215c2008c00b005604240348065016a072400b809502fa0494100841c80172b7400280030022002c03780b507c600040e4844b00d205f400e814102ca00bc02c8b4100aa0894009401d80560aca009c04705d500461f180050006000400984f1003a0c042258597071a0504008401d89e213bc2e3800100de114c0ab801080270014001800100260c04225811b164a04742cb81610ae2039c0a0801100f200b2009c0050002072405a8013005601bc034817d0566050400880fd0e55004e05a8005000600040e4802b00de112c034817d005e0acc048801b028200445a082a50e560b6418c8463073a0b7403d4011839200041fe805500131364112801e800b002400280dd0a0e000c1038165018900260e480050bce141c00485730296097c00180eb0802003608a829f0ae1002e225811b023a15c404b80e68013000c10380058006179c28584ed09de133c261400387be000c00883f3000a044c1ed800b0012178c11080010392016c28586b709de003406f82a2801b096c20885af039a03c4013826f086a04cc56e800c80230f7c0018009000200140e481f9046e002c12d810b02260f6c2f18221038e142c35b84ed09de111400882a30a3e00dc0258013003a05bc06886db16a21d4201bc62507320752008c25b0b3611140eb83db082216bc0e68011004f12140098251003b1cd436c80d90e710046222826f086a013c0998681003a0c7c04940058006044c1ed800b001208840e48001046a16042bb857d07ee096c02e84f1008a0a8c208829101e1000e00580090bc6088400081c9038e00dc0fc825b046e09bc2cd80f700060014251850700c2152c2ae82150022045c01c803f16ae01d4059802700be11dc0a781e080bf128c2a5855d007e2d5c2ac842480971ca436b8419039900fe208842b007e073400982510e6a03b436c403f807e004c1f583e50ea1004e39d86df0ea6004c3ac403f8e4e019c1f08724807302b401f8a60802303dc13780b500ca01a40408017025e0282002c0f70392096c2cd85e3038e142c35b844503ae012c08b800515c602e4041835e800b10ac57180ef002200e4291400383920004004800b006e07e411b80f704b6166c13785e30442071c036806100d6157410a8003089212fc0a0847908ee16c420880f10132017c00282c702fe02f202fc0f7016e02d41e5828f030e0ff418d400384de01842ae80f700de12ec08b805f048e0bec0b4800304ce0bf2036c1c90012002c01b81f9046e03dc12d85e3038e142c222804b15d6045a025c0b50096048a02dc3e3001100de2f1823504b603ec149850b161614dc252400b8012072412c805b046e09c407b80ff0016044401b83db056a0724000824b01721044218842f014e026418e8add04d5016e00583f507ee08c42be858100120ad40e481c70002016c0ec841c80b7044408983db0442136400f805b018e092a02dc41100d9007e13d872e8017002c0b280fe801704040a4814306f2040c4a780708013007c1ed81c90016098c116823504be)) (q (ReplayFast.packedGroup 4 0x6c029836506c200ec004400b8d6a0012003c00501fe000a002c003000e03ac00240079632008a002c061001a000e0b280030802001400180ab0b1a02e2002c00308020014020800300160dc2001c00300de00ec17a8011000e07140018065015601a4002800f005e006c03780010232132c07c8053168202dc0048343166e0d8429c877f002a06ec01684ad0026058c1af831a802b0b8c01f84ce80132d0402a81df044a0d940bd85d508ba00640f1800900b9004617a800300de00ec0018005001e046407c806f00ca004402a834f057500460018007000a132c007811901f2057c0378069000206241b2817b06c211740f182dd0e1a1f1c3c782270021004e21b808908750046386876100120f243c7400f891e000a005c2330055001e35a8003800a01040fc8b190006001600380b5000a0fd4003810f021201bc0348065000202dc0b2816b08021ad4175836515ba0a3c0ef845908b6138c066872b009e13ec1ac826b001610d400789ed15962a5c02d8ad4801704b41ac8026801300740714005800e01bc089810907f2002c05a863500ca0a3c002818f15ca118c24e800907b1001631a806f163e004c008800500ad002e003806f000213040878109016e02d40b2816b051e1ad4175836515ba116c22e82290012005421b835f006e) (ReplayFast.packedGroup 2 0xb280010b1a0012000c005080200040028009000615c405c81b100e2029c0038491009100260378571036201c4001806f0172029c2b880590091001e00180a7015209fc0d74005800a02dc0028003000e050c05a8090800f001c002806f00d2019400180010016094c05a802b024a04140b5810d0566)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17457 : (runProg 6 (evenMask 217) (s17457,get4 s17457 0) p17457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h48 h72 h76 h82 h84 h86 h88 h94 h104 h106 h118
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s17457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1329 82),Z7304,(R u82 Z1329 82),(R u82 Z1329 82)⟩,Z2303,Z3359⟩,⟨⟨(R u65 Z232 65),Z6260,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7685 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 (R u82 Z2577 82) 113),Z3764⟩,⟨⟨(R u76 Z593 76),(R Z6640 u104 104),(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1870 u104 104),Z2871,(R Z5238 u84 84)⟩,⟨⟨Z917,Z6924,Z917,Z917⟩,(R u48 Z2047 48),Z3117,Z5575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5906,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,Z7425,Z1394,Z1394⟩,(R u48 Z2361 48),Z3531⟩,⟨⟨Z300,(R Z6344 u118 118),Z300,Z300⟩,⟨(R Z1762 u106 106),Z7755,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2645,Z3831⟩,⟨⟨(R u15 Z621 15),(R Z6704 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1922,Z2968,(R Z5316 u86 86)⟩,⟨⟨Z1049,(R Z6980 u118 118),Z1049,Z1049⟩,Z2138,(R u127 Z3166 127),Z5711⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6024 u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1480 94),(R Z7576 u118 118),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u127 (R u79 Z2447 79) 127),Z3632⟩,⟨⟨(R u1 Z426 1),Z6474,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1819,(R Z7794 u118 118),Z1819,Z1819⟩,(R Z2698 u84 84),Z4153⟩,⟨⟨Z702,(R Z6777 u118 118),Z702,Z702⟩,Z1938,Z3013,(R Z5374 u86 86)⟩,⟨⟨(R u88 Z1162 88),(R Z7017 u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2155,(R u127 Z3253 127),(R Z5768 u106 106)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6112,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z7662,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,(R u113 Z2530 113),Z3670⟩,⟨⟨Z484,(R Z6576 u104 104),Z484,Z484⟩,Z1835,Z2776,(R Z5087 u86 86)⟩,⟨⟨(R u79 Z752 79),Z6853,(R u79 Z752 79),(R u79 Z752 79)⟩,Z1977,Z3073,(R Z5466 u106 106)⟩,⟨⟨Z1291,(R Z7116 u118 118),Z1291,Z1291⟩,Z2245,(R u127 Z3291 127),(R Z5799 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5842 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1334 82),Z7340,(R u82 Z1334 82),(R u82 Z1334 82)⟩,Z2342,Z3380⟩,⟨⟨Z244,Z6276,Z244,Z244⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7736,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2597 49),Z3793⟩,⟨⟨(R u76 Z600 76),Z6656,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1892,(R u88 Z2903 88),(R Z5268 u84 84)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6934,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,Z2089,Z3121,Z5598⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5968,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1407,(R Z7432 u118 118),Z1407,Z1407⟩,Z2367,Z3553⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z6416,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1783,Z7762,Z1783,Z1783⟩,Z2664,Z3858⟩,⟨⟨(R u79 Z647 79),Z6715,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1926,Z2986,(R Z5335 u86 86)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6994 u104 104),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2142,(R Z3201 u30 30),(R Z5732 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6052,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z1527 94),Z7646,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u48 (R Z2477 u47 47) 48),Z3639⟩,⟨⟨(R u65 Z441 65),(R Z6488 u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1823,(R Z7810 u118 118),Z1823,Z1823⟩,(R u49 Z2707 49),Z4613⟩,⟨⟨(R u94 Z714 94),(R Z6786 u104 104),(R u94 Z714 94),(R u94 Z714 94)⟩,Z1942,(R Z3017 u106 106),(R Z5380 u86 86)⟩,⟨⟨(R u88 (R u72 Z1228 72) 88),(R Z7021 u104 104),(R u88 (R u72 Z1228 72) 88),(R u88 (R u72 Z1228 72) 88)⟩,Z2204,(R u127 Z3258 127),(R Z5773 u106 106)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z6136,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7669 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2541,Z3691⟩,⟨⟨(R u76 Z496 76),Z6592,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1846,(R u63 Z2820 63),(R Z5158 u106 106)⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R Z6867 u104 104) u118 118),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,(R Z2003 u47 47),Z3087,Z5542⟩,⟨⟨(R u94 Z1315 94),Z7133,(R u94 Z1315 94),(R u94 Z1315 94)⟩,(R u48 Z2253 48),(R u127 Z3297 127),Z5808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5850 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1366,(R Z7363 u104 104),Z1366,Z1366⟩,Z2348,Z3452⟩,⟨⟨(R Z270 u8 8),Z6292,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1712,(R Z7741 u104 104),Z1712,Z1712⟩,(R u113 Z2622 113),Z3810⟩,⟨⟨(R u76 Z607 76),Z6672,(R u76 Z607 76),(R u76 Z607 76)⟩,Z1899,(R u49 Z2921 49),(R Z5275 u84 84)⟩,⟨⟨Z978,(R Z6964 u104 104),Z978,Z978⟩,Z2107,(R u63 Z3128 63),Z5615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z1430 76),Z7452,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2394,Z3589⟩,⟨⟨(R u79 Z346 79),Z6440,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1796,Z7767,Z1796,Z1796⟩,Z2668,Z3866⟩,⟨⟨(R u79 Z659 79),Z6722,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1930,Z2992,(R Z5364 u86 86)⟩,⟨⟨(R (R (R Z1098 u18 18) u24 24) u30 30),Z7006,(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,Z2146,(R Z3224 u118 118),(R Z5754 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6076 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1536 94),(R Z7650 u118 118),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u49 Z2514 49),Z3645⟩,⟨⟨(R u65 Z450 65),(R Z6544 u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1827,(R Z7827 u104 104),Z1827,Z1827⟩,(R u113 Z2744 113),Z4721⟩,⟨⟨(R Z719 u80 80),(R Z6827 u118 118),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1957,(R u63 Z3037 63),(R (R Z5397 u86 86) u106 106)⟩,⟨⟨Z1260,Z7035,Z1260,Z1260⟩,Z2224,Z3264,Z5786⟩⟩,⟨⟨⟨Z194,Z6152,Z194,Z194⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7675,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2546 49),Z3719⟩,⟨⟨(R u15 Z531 15),Z6608,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1854,(R u127 Z2840 127),(R Z5176 u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6889,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2027 u104 104),Z3096,Z5549⟩,⟨⟨(R u94 Z1320 94),Z7159,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2276,Z3319,(R Z5818 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1389,Z7411,Z1389,Z1389⟩,(R u48 Z2352 48),Z3465⟩,⟨⟨(R u72 Z284 72),Z6328,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1736,(R Z7751 u104 104),Z1736,Z1736⟩,(R u113 Z2633 113),Z3823⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z6688,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,Z1912,(R u113 Z2952 113),(R (R Z5295 u84 84) u106 106)⟩,⟨⟨Z1023,Z6974,Z1023,Z1023⟩,(R Z2133 u106 106),(R u127 Z3153 127),Z5663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1447,(R Z7471 u104 104),Z1447,Z1447⟩,(R Z2398 u112 112),Z3616⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z6460,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1814,(R (R Z7780 u104 104) u118 118),Z1814,Z1814⟩,Z2684,Z3879⟩,⟨⟨Z689,(R Z6729 u118 118),Z689,Z689⟩,Z1934,Z3004,(R Z5368 u86 86)⟩,⟨⟨(R Z1154 u24 24),Z7011,(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2151,(R u127 Z3249 127),(R Z5761 u106 106)⟩⟩,⟨⟨⟨Z139,Z6092,Z139,Z139⟩,⟨(R u94 Z1545 94),Z7655,(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u113 Z2525 113),Z3663⟩,⟨⟨Z478,Z6560,Z478,Z478⟩,⟨Z1831,(R Z7831 u104 104),Z1831,Z1831⟩,Z2768,(R Z5077 u86 86)⟩,⟨⟨(R u79 Z747 79),Z6845,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z1973 u104 104) u118 118),(R u127 Z3057 127),(R Z5410 u86 86)⟩,⟨⟨Z1274,Z7109,Z1274,Z1274⟩,Z2241,(R u63 (R u48 Z3270 48) 63),Z5791⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6168,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z7680 u118 118),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u113 Z2570 113),Z3760⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z6624 u118 118),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1864,(R u127 Z2852 127),(R Z5222 u84 84)⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z6917,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,(R u48 Z2038 48),Z3111,Z5561⟩,⟨⟨(R u94 (R u82 Z1325 82) 94),Z7295,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩,(R (R Z2289 u106 106) u112 112),Z3324,Z5823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5838 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z7306,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,Z2312,Z3372⟩,⟨⟨(R u65 Z237 65),Z6264,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7686,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2594,Z3765⟩,⟨⟨(R u76 Z594 76),(R Z6644 u104 104),(R u76 Z594 76),(R u76 Z594 76)⟩,Z1871,(R Z2883 u24 24),(R (R Z5251 u84 84) u106 106)⟩,⟨⟨Z922,(R Z6925 u104 104),Z922,Z922⟩,(R Z2053 u8 8),Z3118,Z5579⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5918,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1399,(R Z7427 u104 104),Z1399,Z1399⟩,(R u48 Z2362 48),Z3534⟩,⟨⟨(R u15 Z315 15),Z6348,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1763 u106 106),Z7758,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2647,Z3847⟩,⟨⟨(R u15 Z622 15),Z6708,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1923,Z2977,(R Z5329 u86 86)⟩,⟨⟨Z1065,Z6981,Z1065,Z1065⟩,Z2139,Z3177,Z5715⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6028,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 Z1481 94),Z7643,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u48 Z2465 48),Z3633⟩,⟨⟨(R u65 Z434 65),Z6476,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1820,Z7795,Z1820,Z1820⟩,(R Z2699 u84 84),Z4416⟩,⟨⟨(R u94 Z703 94),Z6781,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1939,(R Z3014 u106 106),(R (R Z5375 u86 86) u106 106)⟩,⟨⟨Z1181,(R Z7018 u104 104),Z1181,Z1181⟩,Z2156,(R u127 Z3254 127),(R Z5769 u106 106)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z6120,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z7664,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,(R u113 Z2531 113),Z3683⟩,⟨⟨(R Z485 u12 12),Z6580,(R Z485 u12 12),(R Z485 u12 12)⟩,Z1836,Z2778,Z5113⟩,⟨⟨(R u79 Z753 79),(R Z6854 u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1978,Z3082,Z5530⟩,⟨⟨Z1292,Z7117,Z1292,Z1292⟩,(R u48 Z2247 48),(R u127 Z3292 127),(R Z5800 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5844 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1341,(R Z7341 u118 118),Z1341,Z1341⟩,Z2344,Z3417⟩,⟨⟨Z247,Z6280,Z247,Z247⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2598 49),Z3794⟩,⟨⟨(R u76 Z601 76),Z6660,(R u76 Z601 76),(R u76 Z601 76)⟩,Z1893,(R (R Z2906 u104 104) u118 118),(R Z5269 u84 84)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6936,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,Z2095,Z3122,Z5599⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5972,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1412,Z7433,Z1412,Z1412⟩,Z2382,Z3560⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z6424 u104 104),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1785,(R Z7764 u118 118),Z1785,Z1785⟩,Z2665,Z3860⟩,⟨⟨(R u79 Z656 79),Z6716,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1927,Z2989,(R Z5338 u86 86)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6997,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2143,(R u94 Z3210 94),(R Z5736 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6056,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1529 94),Z7647,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u48 (R Z2478 u47 47) 48),Z3641⟩,⟨⟨(R u65 Z446 65),Z6492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1824,(R Z7819 u104 104),Z1824,Z1824⟩,(R u49 Z2712 49),Z4617⟩,⟨⟨Z715,Z6790,Z715,Z715⟩,Z1943,Z3018,(R Z5381 u86 86)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z7029 u118 118),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R Z2210 u47 47),(R u127 Z3260 127),Z5776⟩⟩,⟨⟨⟨(R u72 Z180 72),Z6140,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7670 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2542 49),Z3697⟩,⟨⟨(R u76 Z497 76),(R Z6596 u118 118),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1848,(R u63 Z2826 63),Z5160⟩,⟨⟨(R u15 Z761 15),Z6878,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2015,Z3091,(R Z5544 u106 106)⟩,⟨⟨(R u82 Z1316 82),Z7136,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u48 Z2254 48),(R Z3316 u112 112),Z5810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5852 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,(R Z7368 u118 118),Z1369,Z1369⟩,(R u48 Z2349 48),Z3455⟩,⟨⟨Z272,Z6304,Z272,Z272⟩,⟨Z1733,(R Z7746 u118 118),Z1733,Z1733⟩,(R u113 Z2623 113),Z3813⟩,⟨⟨(R u76 Z611 76),Z6676,(R u76 Z611 76),(R u76 Z611 76)⟩,Z1901,(R u49 Z2932 49),(R (R Z5278 u84 84) u106 106)⟩,⟨⟨Z979,Z6968,Z979,Z979⟩,Z2108,(R u63 Z3138 63),Z5623⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5996,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u76 Z1432 76),(R Z7454 u104 104),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R (R Z2395 u106 106) u112 112),Z3613⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z6444 u118 118),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1798,(R Z7768 u118 118),Z1798,Z1798⟩,Z2670,Z3868⟩,⟨⟨(R u79 Z660 79),Z6723,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1931,Z2995,(R Z5365 u86 86)⟩,⟨⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z7007 u118 118),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,Z2147,(R u63 Z3237 63),Z5758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6080,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1538 94),Z7651,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u49 Z2515 49),Z3647⟩,⟨⟨(R u65 Z452 65),Z6548,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1828,(R (R Z7828 u104 104) u118 118),Z1828,Z1828⟩,(R u113 Z2745 113),(R Z5063 u84 84)⟩,⟨⟨(R u15 Z727 15),Z6839,(R u15 Z727 15),(R u15 Z727 15)⟩,Z1959,(R u127 Z3045 127),(R (R Z5401 u86 86) u106 106)⟩,⟨⟨Z1262,Z7070,Z1262,Z1262⟩,Z2235,(R u63 Z3265 63),Z5787⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6156,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7677,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2547 49),Z3722⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6612,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1858,(R u127 Z2847 127),(R Z5177 u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6891,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2028 u104 104),Z3105,Z5557⟩,⟨⟨(R u82 Z1322 82),Z7162,(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R u76 Z2277 76),Z3320,(R Z5820 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1390,Z7413,Z1390,Z1390⟩,Z2355,Z3498⟩,⟨⟨(R u72 Z286 72),Z6332,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1737,(R (R Z7752 u104 104) u118 118),Z1737,Z1737⟩,(R u113 Z2634 113),Z3826⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z6692,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,Z1918,(R u113 Z2955 113),(R (R Z5296 u84 84) u106 106)⟩,⟨⟨Z1025,(R Z6975 u104 104),Z1025,Z1025⟩,(R Z2134 u106 106),(R u127 Z3154 127),(R Z5665 u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z6012,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1471 u30 30),Z7487,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2400 u106 106) u112 112),Z3618⟩,⟨⟨Z406,Z6464,Z406,Z406⟩,⟨Z1815,(R Z7781 u104 104),Z1815,Z1815⟩,Z2685,Z3881⟩,⟨⟨Z693,(R Z6746 u118 118),Z693,Z693⟩,Z1935,Z3006,(R Z5371 u86 86)⟩,⟨⟨(R u88 Z1156 88),Z7013,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2152,(R u127 Z3250 127),Z5762⟩⟩,⟨⟨⟨Z141,(R Z6096 u118 118),Z141,Z141⟩,⟨(R u94 (R Z1547 u86 86) 94),Z7657,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,(R u113 Z2526 113),Z3665⟩,⟨⟨(R Z481 u12 12),(R Z6564 u118 118),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1832,Z7836,Z1832,Z1832⟩,Z2769,(R Z5082 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z6846 u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R Z1974 u104 104) u118 118),(R u127 Z3062 127),(R Z5411 u86 86)⟩,⟨⟨(R Z1285 u81 81),Z7112,(R Z1285 u81 81),(R Z1285 u81 81)⟩,Z2242,(R u63 (R u48 Z3272 48) 63),Z5793⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6244,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1631 u24 24),Z7681,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 (R u82 Z2571 82) 113),Z3761⟩,⟨⟨(R u79 Z550 79),Z6628,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1865 u104 104),Z2855,(R Z5230 u84 84)⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z6920,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,(R u48 Z2041 48),Z3112,Z5564⟩,⟨⟨(R u94 Z1326 94),Z7297,(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2295,Z3326,Z5825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5840 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 (R u82 Z1332 82) 94),Z7334,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩,Z2326,Z3375⟩,⟨⟨(R u65 Z238 65),(R Z6268 u104 104),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7687 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2595 49),Z3769⟩,⟨⟨(R u76 Z595 76),(R (R Z6648 u104 104) u118 118),(R u76 Z595 76),(R u76 Z595 76)⟩,Z1885,(R Z2884 u24 24),(R Z5258 u84 84)⟩,⟨⟨Z937,Z6929,Z937,Z937⟩,Z2083,Z3119,Z5584⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5922,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1401,Z7429,Z1401,Z1401⟩,(R u48 Z2363 48),Z3536⟩,⟨⟨(R u15 Z320 15),Z6404,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1765,Z7760,Z1765,Z1765⟩,Z2652,Z3848⟩,⟨⟨(R u79 Z645 79),(R Z6712 u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1924,Z2978,(R (R Z5333 u86 86) u106 106)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6992,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2140,Z3194,Z5723⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6032,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1482 94),Z7644,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u48 Z2469 48),Z3635⟩,⟨⟨(R u65 Z437 65),Z6480,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1821,(R Z7798 u104 104),Z1821,Z1821⟩,Z2700,Z4589⟩,⟨⟨(R u94 Z705 94),Z6784,(R u94 Z705 94),(R u94 Z705 94)⟩,Z1940,(R Z3015 u106 106),(R Z5376 u86 86)⟩,⟨⟨(R u88 (R u72 Z1216 72) 88),(R Z7019 u104 104),(R u88 (R u72 Z1216 72) 88),(R u88 (R u72 Z1216 72) 88)⟩,Z2189,(R u127 Z3255 127),(R Z5771 u106 106)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z6124,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7665 u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2534 113),Z3686⟩,⟨⟨(R u76 Z486 76),Z6584,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1837,(R u63 Z2814 63),Z5148⟩,⟨⟨(R u79 Z754 79),(R Z6864 u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z2001 u47 47),Z3085,Z5532⟩,⟨⟨Z1298,Z7131,Z1298,Z1298⟩,(R u48 Z2248 48),(R u127 Z3294 127),(R Z5801 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5845 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1343,Z7359,Z1343,Z1343⟩,Z2345,Z3418⟩,⟨⟨Z267,Z6284,Z267,Z267⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7739 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2610 49),Z3797⟩,⟨⟨(R u76 Z605 76),Z6664,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1894,Z2912,(R (R Z5270 u84 84) u106 106)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6943,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,Z2096,Z3123,Z5608⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5980,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u76 Z1423 76),Z7444,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2383,Z3572⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z6428,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1788,Z7765,Z1788,Z1788⟩,Z2666,Z3861⟩,⟨⟨(R u79 Z657 79),Z6719,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1928,Z2990,(R Z5341 u86 86)⟩,⟨⟨Z1086,Z6998,Z1086,Z1086⟩,Z2144,(R u94 Z3219 94),Z5741⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6064,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1530 94),Z7648,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u48 (R Z2479 u47 47) 48),Z3642⟩,⟨⟨(R u65 Z447 65),Z6536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1825,(R Z7824 u104 104),Z1825,Z1825⟩,(R u113 Z2738 113),Z4637⟩,⟨⟨(R u94 Z716 94),(R Z6791 u118 118),(R u94 Z716 94),(R u94 Z716 94)⟩,Z1944,(R u63 Z3024 63),(R Z5382 u86 86)⟩,⟨⟨Z1235,(R Z7032 u118 118),Z1235,Z1235⟩,(R Z2212 u47 47),(R u127 Z3261 127),Z5777⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6144 u104 104),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7671 u104 104) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2543 49),Z3703⟩,⟨⟨(R u76 Z499 76),Z6600,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1852,(R u127 Z2834 127),Z5166⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z6881 u118 118),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,Z2016,Z3092,Z5545⟩,⟨⟨Z1318,(R Z7154 u104 104),Z1318,Z1318⟩,Z2256,Z3317,Z5814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1371,(R (R Z7381 u104 104) u118 118),Z1371,Z1371⟩,(R u48 Z2350 48),Z3456⟩,⟨⟨(R u72 Z275 72),Z6312,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1734,(R Z7749 u104 104),Z1734,Z1734⟩,(R u113 Z2624 113),Z3816⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6680,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z1906,(R u113 Z2946 113),(R Z5283 u84 84)⟩,⟨⟨Z980,Z6972,Z980,Z980⟩,(R Z2130 u106 106),(R u127 Z3151 127),(R Z5636 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6000,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z1436 76),Z7458,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R Z2396 u106 106) u112 112),Z3614⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z6448,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1812,(R Z7777 u104 104),Z1812,Z1812⟩,Z2671,Z3874⟩,⟨⟨Z669,(R Z6724 u104 104),Z669,Z669⟩,Z1932,Z2998,(R (R Z5366 u86 86) u106 106)⟩,⟨⟨Z1129,Z7008,Z1129,Z1129⟩,Z2148,(R u63 (R Z3247 u47 47) 63),Z5759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6084,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1539 94),Z7652,(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u49 Z2518 49),Z3649⟩,⟨⟨Z459,Z6552,Z459,Z459⟩,⟨Z1829,(R Z7829 u104 104),Z1829,Z1829⟩,(R Z2750 u118 118),(R (R Z5066 u84 84) u106 106)⟩,⟨⟨(R u15 Z732 15),(R Z6841 u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,Z1968,(R u127 Z3049 127),(R (R Z5402 u86 86) u106 106)⟩,⟨⟨Z1267,Z7079,Z1267,Z1267⟩,Z2238,(R u63 Z3266 63),(R Z5789 u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6160,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1627 u24 24) u30 30),Z7678,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u49 Z2549 49),Z3756⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6616,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1859,(R u127 Z2849 127),Z5186⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6894 u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u48 Z2032 48),Z3106,(R Z5559 u106 106)⟩,⟨⟨(R u82 Z1323 82),Z7166,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u76 Z2278 76),Z3321,(R Z5821 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1392,Z7420,Z1392,Z1392⟩,(R u48 Z2359 48),Z3517⟩,⟨⟨(R u72 Z288 72),Z6336,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1750,(R Z7753 u104 104),Z1750,Z1750⟩,(R u113 Z2635 113),Z3829⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z6696 u118 118),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,Z1919,(R u113 Z2958 113),(R (R Z5297 u84 84) u106 106)⟩,⟨⟨Z1046,Z6977,Z1046,Z1046⟩,Z2135,(R u127 Z3163 127),Z5708⟩⟩,⟨⟨⟨Z88,Z6016,Z88,Z88⟩,⟨(R u94 Z1478 94),Z7569,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u127 (R u79 Z2443 79) 127),Z3619⟩,⟨⟨(R u1 Z414 1),(R Z6468 u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1817,Z7788,Z1817,Z1817⟩,Z2690,Z3883⟩,⟨⟨(R Z694 u30 30),Z6764,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1936,Z3009,(R Z5372 u86 86)⟩,⟨⟨(R u88 Z1158 88),(R Z7014 u118 118),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2153,(R u127 Z3251 127),Z5763⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6100,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z7658 u118 118),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,(R u113 Z2527 113),Z3666⟩,⟨⟨(R Z482 u12 12),Z6568,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1833,Z7839,Z1833,Z1833⟩,Z2773,(R Z5083 u86 86)⟩,⟨⟨(R u79 Z750 79),(R Z6849 u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z1975 u118 118),(R u127 Z3063 127),Z5429⟩,⟨⟨(R Z1286 u81 81),Z7113,(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u48 Z2243 48),(R u63 Z3273 63),Z5794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6248,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z7682,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R u113 Z2575 113),Z3762⟩,⟨⟨(R u79 Z555 79),(R Z6632 u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1866 u104 104),Z2859,(R Z5233 u84 84)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z6922,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,Z2042,Z3113,(R Z5566 u106 106)⟩,⟨⟨(R u94 Z1327 94),Z7298,(R u94 Z1327 94),(R u94 Z1327 94)⟩,Z2300,Z3352,Z5826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5841 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 Z1333 94),Z7338,(R u94 Z1333 94),(R u94 Z1333 94)⟩,Z2328,Z3378⟩,⟨⟨(R u65 Z239 65),Z6272,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7734 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2596 49),Z3773⟩,⟨⟨(R u76 Z599 76),(R Z6652 u104 104),(R u76 Z599 76),(R u76 Z599 76)⟩,Z1886,(R u88 Z2892 88),(R Z5259 u84 84)⟩,⟨⟨Z941,(R Z6930 u118 118),Z941,Z941⟩,Z2084,Z3120,Z5586⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5960,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1403,Z7431,Z1403,Z1403⟩,(R u48 Z2364 48),Z3542⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z6412,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1770,(R Z7761 u118 118),Z1770,Z1770⟩,Z2656,Z3854⟩,⟨⟨(R u79 Z646 79),Z6713,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1925,Z2981,(R Z5334 u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6993,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2141,(R Z3200 u30 30),(R Z5725 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6040,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1499,(R Z7645 u104 104),Z1499,Z1499⟩,(R u48 (R Z2475 u47 47) 48),Z3637⟩,⟨⟨(R u65 Z440 65),Z6484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1822,(R (R Z7801 u104 104) u118 118),Z1822,Z1822⟩,(R u49 Z2706 49),(R Z4593 u106 106)⟩,⟨⟨Z706,Z6785,Z706,Z706⟩,Z1941,(R Z3016 u106 106),(R Z5379 u86 86)⟩,⟨⟨(R u88 (R u72 Z1218 72) 88),(R (R Z7020 u104 104) u118 118),(R u88 (R u72 Z1218 72) 88),(R u88 (R u72 Z1218 72) 88)⟩,Z2191,(R u127 Z3257 127),(R Z5772 u106 106)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z6132,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7668 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 (R Z2540 u81 81) 113),Z3690⟩,⟨⟨(R u76 Z488 76),Z6588,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1838,(R u63 Z2815 63),Z5155⟩,⟨⟨(R u79 Z755 79),(R Z6866 u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z2002 u47 47),Z3086,Z5540⟩,⟨⟨Z1304,Z7132,Z1304,Z1304⟩,Z2250,(R u127 Z3295 127),Z5804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5846 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1363,(R Z7360 u118 118),Z1363,Z1363⟩,Z2347,Z3420⟩,⟨⟨(R Z269 u8 8),(R Z6288 u118 118),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7740,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2621 113),Z3799⟩,⟨⟨(R u76 Z606 76),(R Z6668 u118 118),(R u76 Z606 76),(R u76 Z606 76)⟩,Z1896,(R u49 Z2920 49),(R Z5274 u84 84)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6959,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,Z2102,(R u63 Z3127 63),(R Z5610 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5984,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1424,Z7450,Z1424,Z1424⟩,Z2384,Z3575⟩,⟨⟨(R u79 Z340 79),Z6436,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1789,(R Z7766 u118 118),Z1789,Z1789⟩,Z2667,Z3864⟩,⟨⟨(R u79 Z658 79),Z6721,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1929,Z2991,(R Z5363 u86 86)⟩,⟨⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R Z6999 u118 118),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,Z2145,(R u94 Z3222 94),Z5753⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6068,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1533 94),Z7649,(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u49 Z2509 49),Z3644⟩,⟨⟨(R u65 Z449 65),Z6540,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1826,(R (R Z7825 u104 104) u118 118),Z1826,Z1826⟩,(R u113 Z2739 113),(R Z4665 u106 106)⟩,⟨⟨(R u94 Z717 94),Z6824,(R u94 Z717 94),(R u94 Z717 94)⟩,Z1955,(R u63 Z3025 63),(R (R Z5383 u86 86) u106 106)⟩,⟨⟨Z1259,(R Z7034 u118 118),Z1259,Z1259⟩,(R Z2214 u47 47),(R u127 Z3263 127),Z5781⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),Z6148,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7673,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2544 49),Z3704⟩,⟨⟨(R Z510 u106 106),(R Z6604 u104 104),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1853,(R u127 Z2837 127),(R Z5173 u106 106)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z6883 u118 118),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R Z2025 u104 104),Z3094,Z5546⟩,⟨⟨(R u94 (R u82 Z1319 82) 94),Z7158,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,(R u48 Z2259 48),Z3318,(R Z5817 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1377,Z7392,Z1377,Z1377⟩,(R u48 Z2351 48),Z3458⟩,⟨⟨(R u72 Z277 72),Z6316,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1735,(R Z7750 u104 104),Z1735,Z1735⟩,(R u113 Z2632 113),Z3817⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z6684 u118 118),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z1911,(R u113 Z2947 113),(R (R Z5293 u84 84) u106 106)⟩,⟨⟨Z990,Z6973,Z990,Z990⟩,(R Z2131 u106 106),(R u127 Z3152 127),(R Z5637 u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z6004 u104 104),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1442 u84 84),Z7465,(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R (R Z2397 u106 106) u112 112),Z3615⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z6456,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1813,(R Z7779 u104 104),Z1813,Z1813⟩,Z2678,Z3875⟩,⟨⟨Z671,Z6728,Z671,Z671⟩,Z1933,Z3002,(R Z5367 u86 86)⟩,⟨⟨(R Z1153 u24 24),(R Z7009 u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2150,(R u127 Z3248 127),Z5760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6088,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1542 94),(R Z7653 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u49 Z2524 49),Z3661⟩,⟨⟨Z465,Z6556,Z465,Z465⟩,⟨Z1830,(R (R Z7830 u104 104) u118 118),Z1830,Z1830⟩,Z2767,(R Z5074 u86 86)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z6843,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R (R Z1971 u104 104) u118 118),(R u127 Z3051 127),(R Z5406 u86 86)⟩,⟨⟨Z1273,Z7108,Z1273,Z1273⟩,Z2240,(R u63 (R u48 Z3267 48) 63),Z5790⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6164 u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1629 u30 30),Z7679,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u113 Z2569 113),Z3759⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6620,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1860,(R u127 Z2850 127),(R (R Z5197 u84 84) u86 86)⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z6898,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,(R u48 Z2035 48),Z3107,Z5560⟩,⟨⟨Z1324,Z7169,Z1324,Z1324⟩,(R u76 Z2288 76),Z3322,(R Z5822 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5890,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1393,Z7424,Z1393,Z1393⟩,(R u48 Z2360 48),Z3528⟩,⟨⟨(R Z298 u86 86),Z6340,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1760 u106 106),Z7754,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2636 113),Z3830⟩,⟨⟨Z618,Z6700,Z618,Z618⟩,Z1920,Z2965,(R Z5301 u84 84)⟩,⟨⟨Z1048,Z6979,Z1048,Z1048⟩,Z2137,(R u127 Z3165 127),(R Z5710 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6020,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1479 94),Z7573,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u127 (R u79 Z2446 79) 127),Z3620⟩,⟨⟨(R u1 Z415 1),Z6472,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1818,(R Z7789 u118 118),Z1818,Z1818⟩,(R Z2697 u84 84),Z3885⟩,⟨⟨(R Z695 u30 30),Z6775,(R Z695 u30 30),(R Z695 u30 30)⟩,Z1937,(R Z3012 u106 106),(R Z5373 u86 86)⟩,⟨⟨(R u88 Z1159 88),Z7015,(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2154,(R u127 Z3252 127),Z5765⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6108,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z7659,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u113 Z2528 113),Z3668⟩,⟨⟨(R Z483 u12 12),Z6572,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1834,(R Z7852 u118 118),Z1834,Z1834⟩,Z2774,(R Z5086 u86 86)⟩,⟨⟨(R u79 Z751 79),Z6851,(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z1976 u104 104) u118 118),Z3071,Z5464⟩,⟨⟨Z1288,Z7115,Z1288,Z1288⟩,Z2244,(R u63 (R u48 Z3274 48) 63),(R Z5797 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6256,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z7683 u118 118),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u113 (R u82 Z2576 82) 113),Z3763⟩,⟨⟨(R u79 Z557 79),(R Z6636 u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1867 u104 104),Z2870,(R Z5237 u84 84)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z6923,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,(R u48 Z2044 48),Z3114,(R Z5570 u106 106)⟩,⟨⟨(R u82 Z1328 82),(R Z7300 u104 104),(R u82 Z1328 82),(R u82 Z1328 82)⟩,Z2302,Z3357,Z5829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17457 ok17457)
