import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s21163 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264843985735028801552) (lf 155653) (lf 155653)) (node (lf 135802102669491) (lf 9298167932724164952142) (lf 135802102669491) (lf 135802102669491)) (lf 1843297) (lf 3260715)) (node (node (lf 1171471) (lf 8043645193033766928412) (lf 1171471) (lf 1171471)) (node (lf 12953526433) (lf 1507384) (lf 12953526433) (lf 12953526433)) (lf 1117024664621449416) (lf 3260771)) (node (node (lf 6107144219) (lf 8265006135112823734324) (lf 6107144219) (lf 6107144219)) (lf 120410416455883) (lf 2023543) (lf 963877533110681628)) (node (node (lf 7046897673) (lf 8043708263219759530048) (lf 7046897673) (lf 7046897673)) (lf 135254360342726) (lf 1720445434587955310) (lf 981891934036115520))) (node (node (node (lf 1597587) (lf 7379562399781945344016) (lf 1597587) (lf 1597587)) (node (lf 8120639543) (lf 91268592222216) (lf 8120639543) (lf 8120639543)) (lf 1892515) (lf 3359035)) (node (node (lf 1224996691971784712) (lf 9150503880653881835548) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11953832472922519257092) (lf 1720402) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16175194319) (lf 3252619)) (node (node (lf 14832345243) (lf 9150503893848021368884) (lf 14832345243) (lf 14832345243)) (lf 6241755205) (lf 16577781943) (lf 918829992434565166)) (node (node (lf 1433745) (lf 9150666030031676768320) (lf 1433745) (lf 1433745)) (lf 12765696388745191374874) (lf 8657969249) (lf 1080973874818842696))) (node (node (node (lf 9597689991) (lf 8855355968876922372112) (lf 9597689991) (lf 9597689991)) (node (lf 136352328261812) (lf 91269397528596) (lf 136352328261812) (lf 136352328261812)) (lf 7047274567) (lf 3162439)) (node (node (lf 1220629) (lf 9150395804158429397038) (lf 1220629) (lf 1220629)) (node (lf 118210990497927) (lf 7453376416366379712562) (lf 118210990497927) (lf 118210990497927)) (lf 7852679251) (lf 112161125400643)) (node (node (lf 270365) (lf 9298167918430513791028) (lf 270365) (lf 270365)) (lf 113813011087502) (lf 1153058410315284664) (lf 1008913530995081268)) (node (node (lf 133602945179827) (lf 9150548940839411433544) (lf 133602945179827) (lf 133602945179827)) (lf 1126020317460381850) (lf 3285391) (lf 1135019267223158860))) (node (node (node (lf 110510650499207) (lf 7600869292068403839004) (lf 110510650499207) (lf 110510650499207)) (node (lf 16980074653) (lf 107763280150566) (lf 16980074653) (lf 16980074653)) (lf 7584161893) (lf 3359067)) (node (node (lf 12282159251) (lf 9150593962542034059310) (lf 12282159251) (lf 12282159251)) (node (lf 57729259970569) (lf 8117477227315245695044) (lf 57729259970569) (lf 57729259970569)) (lf 13724936103172250681444) (lf 1008895936393117712)) (node (node (lf 1466531) (lf 8855337977568157040698) (lf 1466531) (lf 1466531)) (lf 14161584277) (lf 16846250171) (lf 1135007172595253302)) (node (node (lf 12148170901) (lf 9150548943038434689100) (lf 12148170901) (lf 12148170901)) (lf 14832853197) (lf 3391773) (lf 1135026965952036954)))) (node (node (node (node (lf 1138821) (lf 7084360451406527102992) (lf 1138821) (lf 1138821)) (node (lf 135801968418983) (lf 9150593984532266614870) (lf 135801968418983) (lf 135801968418983)) (lf 140752589652128) (lf 3457327)) (node (node (lf 5301723143) (lf 9298023790048298139676) (lf 5301723143) (lf 5301723143)) (node (lf 17248559289) (lf 108864805060676) (lf 17248559289) (lf 17248559289)) (lf 8389533797) (lf 3244397)) (node (node (lf 14698127515) (lf 7527172400960118521908) (lf 14698127515) (lf 14698127515)) (lf 120410282221707) (lf 8121147447) (lf 1008913529384468508)) (node (node (lf 1333122668064718856) (lf 8043744292016778559552) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 1108003719927611542) (lf 2056439) (lf 1080969474624847936))) (node (node (node (lf 4630585349) (lf 8043645186436697161744) (lf 4630585349) (lf 4630585349)) (node (lf 8120639541) (lf 108860778528776) (lf 8120639541) (lf 8120639541)) (lf 1990819) (lf 3375425)) (node (node (lf 3422724115) (lf 8265123215508996046876) (lf 3422724115) (lf 3422724115)) (node (lf 13758963909) (lf 134154512400466) (lf 13758963909) (lf 13758963909)) (lf 16040911055) (lf 3187075)) (node (node (lf 990879889489084564) (lf 9150512901047276126260) (lf 990879889489084564) (lf 990879889489084564)) (lf 121509793849541) (lf 8121131113) (lf 981880387217866798)) (node (node (lf 1581201) (lf 8043699260418551283784) (lf 1581201) (lf 1581201)) (lf 121510733439131) (lf 17249050865) (lf 927853684363739212))) (node (node (node (lf 11208351879) (lf 8855419019271705673744) (lf 11208351879) (lf 11208351879)) (node (lf 16845856947) (lf 108861583835156) (lf 16845856947) (lf 16845856947)) (lf 15638257863) (lf 3424585)) (node (node (lf 3557007381) (lf 8265006131814288850990) (lf 3557007381) (lf 3557007381)) (node (lf 7896134315035445444742) (lf 107764488110136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16577896691) (lf 878301992559493136)) (node (node (lf 270353) (lf 7379562420672666271798) (lf 270353) (lf 270353)) (lf 1728595) (lf 2056315) (lf 1135014320561684532)) (node (node (lf 8929061900174174208146) (lf 9298140907827865796680) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 53332555816989) (lf 3293453) (lf 1080977171206242382))) (node (node (node (lf 109960357789828) (lf 8855247889082935050268) (lf 109960357789828) (lf 109960357789828)) (node (lf 2072769) (lf 120957419880486) (lf 2072769) (lf 2072769)) (lf 108807751488355205487820872) (lf 3490139)) (node (node (lf 14429905047) (lf 7527091336166825705524) (lf 14429905047) (lf 14429905047)) (node (lf 128106595147913) (lf 120959567364166) (lf 128106595147913) (lf 128106595147913)) (lf 16712114419) (lf 1134996725959720976)) (node (node (lf 3691307015) (lf 8265042170506912530496) (lf 3691307015) (lf 3691307015)) (lf 16443482261) (lf 8389615733) (lf 1008913531397734458)) (node (node (lf 16443187381) (lf 9150566957436944203852) (lf 16443187381) (lf 16443187381)) (lf 121510733389981) (lf 3359007) (lf 1117015865977405536)))) (node (node (node (node (lf 1138823) (lf 8043591143241168617488) (lf 1138823) (lf 1138823)) (node (lf 1107986675685179542) (lf 9298167939321234718810) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1892581) (lf 3309875)) (node (node (lf 13892722831) (lf 8265042150715703230492) (lf 13892722831) (lf 13892722831)) (node (lf 614467) (lf 120959433146436) (lf 614467) (lf 614467)) (lf 1957999) (lf 3375473)) (node (node (lf 14698111115) (lf 8855337974269622157364) (lf 14698111115) (lf 14698111115)) (lf 8634058124478226456770) (lf 113038991888536552793096246) (lf 1134996726765027356)) (node (node (lf 1433647) (lf 9298122889031309770816) (lf 1433647) (lf 1433647)) (lf 712777) (lf 2105473) (lf 1135012670153392192))) (node (node (node (lf 10000343173) (lf 9298023783451228373008) (lf 10000343173) (lf 10000343173)) (node (lf 991289) (lf 134149546344456) (lf 991289) (lf 991289)) (lf 7852597349) (lf 3506497)) (node (node (lf 10403094675) (lf 9150666010240467468316) (lf 10403094675) (lf 10403094675)) (node (lf 13758931077) (lf 101166210285606) (lf 13758931077) (lf 13758931077)) (lf 1974385) (lf 3539325)) (node (node (lf 1288047087359016974) (lf 9150548929844295155764) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 14765629642) (lf 136905775554745) (lf 1116988376039227438)) (node (node (lf 1466419) (lf 9298077857433082495048) (lf 1466419) (lf 1466419)) (lf 138003407855819) (lf 17249018049) (lf 981896879892283468))) (node (node (node (lf 13356032135) (lf 6641611578635998052380) (lf 13356032135) (lf 13356032135)) (node (lf 12953542837) (lf 6789203541226405904404) (lf 12953542837) (lf 12953542837)) (lf 16577781959) (lf 3408207)) (node (node (lf 10537312389) (lf 9298059828740921819182) (lf 10537312389) (lf 10537312389)) (node (lf 1646665) (lf 115461069619256) (lf 1646665) (lf 1646665)) (lf 16577880275) (lf 900809545336029200)) (node (node (lf 6509830161) (lf 9150449851752004452406) (lf 6509830161) (lf 6509830161)) (lf 14430134419) (lf 8255135803) (lf 900819991971561526)) (node (node (lf 64325255864371) (lf 9150666034429723279432) (lf 64325255864371) (lf 64325255864371)) (lf 68725987057741) (lf 3457297) (lf 1008923977362178134))) (node (node (node (lf 13624369291) (lf 7527091322972686172188) (lf 13624369291) (lf 13624369291)) (node (lf 2072733) (lf 107764085456946) (lf 2072733) (lf 2072733)) (lf 136905372803301) (lf 3408225)) (node (node (lf 3825377289) (lf 7084387492795500675124) (lf 3825377289) (lf 3825377289)) (lf 1044945627757707400) (lf 16980582645) (lf 864780749122306076)) (node (node (lf 127005875364007) (lf 7600977398250670227520) (lf 127005875364007) (lf 127005875364007)) (lf 134155184259220) (lf 16980599005) (lf 900825489529700416)) (node (node (lf 1499191) (lf 9298167931624653324364) (lf 1499191) (lf 1499191)) (lf 15101304989) (lf 3522847) (lf 1117024662070427760)))) (node (node (node (node (lf 1204363) (lf 9297969740255699828752) (lf 1204363) (lf 1204363)) (node (lf 4362543159) (lf 9298276037806919712880) (lf 4362543159) (lf 4362543159)) (lf 1876131) (lf 3359031)) (node (node (lf 13892706439) (lf 7896125283639350624284) (lf 13892706439) (lf 13892706439)) (node (lf 1663171) (lf 115462009143366) (lf 1663171) (lf 1663171)) (lf 7449927727) (lf 3539313)) (node (node (lf 1946378261) (lf 7896125296833490157620) (lf 1946378261) (lf 1946378261)) (lf 8634058124478159274122) (lf 16712130743) (lf 819750800632234030)) (node (node (lf 16040452263) (lf 9298140903429819285568) (lf 16040452263) (lf 16040452263)) (lf 991329) (lf 8658067521) (lf 1008916278633300040))) (node (node (node (lf 1105927) (lf 9298059812248247402512) (lf 1105927) (lf 1105927)) (node (lf 136902151184565) (lf 8117396129536604045320) (lf 136902151184565) (lf 136902151184565)) (lf 16443580645) (lf 3227973)) (node (node (lf 12013756563) (lf 7527082325669036064814) (lf 12013756563) (lf 12013756563)) (node (lf 118211393167559) (lf 7453313365971596410930) (lf 118211393167559) (lf 118211393167559)) (lf 17248952553) (lf 3506559)) (node (node (lf 1269911) (lf 9150566944242804670516) (lf 1269911) (lf 1269911)) (lf 1504262753983479878) (lf 136905641238713) (lf 918833290969448500)) (node (node (lf 63225878470707) (lf 8855365006862502707272) (lf 63225878470707) (lf 63225878470707)) (lf 1126020867820241098) (lf 3162371) (lf 1080976071694614604))) (node (node (node (lf 139273) (lf 6715425576528734748700) (lf 139273) (lf 139273)) (node (lf 12550840477) (lf 120956211920916) (lf 12550840477) (lf 12550840477)) (lf 1908841) (lf 3162451)) (node (node (lf 1237015) (lf 8265105211006091182126) (lf 1237015) (lf 1237015)) (node (lf 4899528713) (lf 7453376426261984362564) (lf 4899528713) (lf 4899528713)) (lf 16309182643) (lf 927831143100301328)) (node (node (lf 15100813457) (lf 8855446061760190873654) (lf 15100813457) (lf 15100813457)) (lf 14832787653) (lf 16980598971) (lf 1008906383028650038)) (node (node (lf 11363716797751741530132) (lf 8265069198701746569292) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 15101305051) (lf 3375385) (lf 1135024764781297750))) (node (node (node (lf 1207006483456327684) (lf 7379562406379015110684) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 175930450911288) (lf 127555295051826) (lf 175930450911288) (lf 175930450911288)) (lf 1117024664621465828) (lf 3514795)) (node (node (lf 10330428900450144256008) (lf 7527136372163099492404) (lf 10330428900450144256008) (lf 10330428900450144256008)) (lf 1663051) (lf 16980549861) (lf 918820090991370268)) (node (node (lf 1035927981061849222) (lf 8855355995265201438784) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1761367) (lf 1153060609606975708) (lf 918841539252813888)) (node (node (lf 11437512781245968695318) (lf 8265105228598277226574) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 16980353229) (lf 3457321) (lf 7084252365015470014480))))) (node (node (node (node (node (lf 155655) (lf 8855139796094808195088) (lf 155655) (lf 155655)) (node (lf 101717107859607) (lf 9150666037728258162766) (lf 101717107859607) (lf 101717107859607)) (lf 1585337444088905760) (lf 3309867)) (node (node (lf 1140973575) (lf 8265006121918684200988) (lf 1140973575) (lf 1140973575)) (node (lf 1581217) (lf 115461069619256) (lf 1581217) (lf 1581217)) (lf 16040943819) (lf 3342691)) (node (node (lf 6107389979) (lf 8855301945472603127860) (lf 6107389979) (lf 6107389979)) (lf 129206509478091) (lf 8121147507) (lf 981874339434151964)) (node (node (lf 162731479318536) (lf 8265069192104676802624) (lf 162731479318536) (lf 162731479318536)) (lf 118211594469526) (lf 2105595) (lf 1008911880586788928))) (node (node (node (lf 7158066364012550996100) (lf 7527136352371890192400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362543157) (lf 97865662087176) (lf 4362543157) (lf 4362543157)) (lf 1990891) (lf 3506491)) (node (node (lf 9731956873) (lf 9298077833243826683932) (lf 9731956873) (lf 9731956873)) (node (lf 97926681079912863791333380) (lf 1802332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175194287) (lf 3277175)) (node (node (lf 10805813397) (lf 9298077846437966217268) (lf 10805813397) (lf 10805813397)) (lf 6241755205) (lf 16577650871) (lf 918841538044854318)) (node (node (lf 1974447) (lf 9298239982621621616704) (lf 1974447) (lf 1974447)) (lf 12765696388745191309338) (lf 8657969217) (lf 1117002669690388552))) (node (node (node (lf 10134560903) (lf 9150503874056812068880) (lf 10134560903) (lf 10134560903)) (node (lf 1531963) (lf 97866467393556) (lf 1531963) (lf 1531963)) (lf 6912794663) (lf 3211591)) (node (node (lf 1946329107) (lf 9297969756748374245422) (lf 1946329107) (lf 1946329107)) (node (lf 127008023109831) (lf 120958225186866) (lf 127008023109831) (lf 127008023109831)) (lf 7852679219) (lf 734172510832263184)) (node (node (lf 2214830097) (lf 9150666023434607001652) (lf 2214830097) (lf 2214830097)) (lf 130855776895118) (lf 1121531563521933496) (lf 1080962874132160564)) (node (node (lf 102816619585683) (lf 9298122893429356281928) (lf 102816619585683) (lf 102816619585683)) (lf 1810525) (lf 3293443) (lf 1135019269370642508))) (node (node (node (lf 110510650499205) (lf 7896017197248293535772) (lf 110510650499205) (lf 110510650499205)) (node (lf 1581237) (lf 108862791794726) (lf 1581237) (lf 1581237)) (lf 8121098345) (lf 3391835)) (node (node (lf 14429642899) (lf 9298167915131978907694) (lf 14429642899) (lf 14429642899)) (node (lf 12101532526851584983048) (lf 120959433146436) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 13724918087124272316468) (lf 1008913528579162128)) (node (node (lf 1368103) (lf 7527172407557188288576) (lf 1368103) (lf 1368103)) (lf 16443400341) (lf 16846119099) (lf 918836589504331834)) (node (node (lf 16443154611) (lf 9298122895628379537484) (lf 16443154611) (lf 16443154611)) (lf 16980353243) (lf 3440925) (lf 1080987066810892384)))) (node (node (node (node (lf 1204357) (lf 7379508356586416799760) (lf 1204357) (lf 1204357)) (node (lf 828762948696850582) (lf 9298167937122211463254) (lf 828762948696850582) (lf 828762948696850582)) (lf 140752589652128) (lf 3506479)) (node (node (lf 5301985295) (lf 7527172387765978988572) (lf 5301985295) (lf 5301985295)) (node (lf 1597507) (lf 111063828348996) (lf 1597507) (lf 1597507)) (lf 8389533773) (lf 3260781)) (node (node (lf 12550627475) (lf 7896107282434980642868) (lf 12550627475) (lf 12550627475)) (lf 129206375243915) (lf 7986896951) (lf 1080953531236483100)) (node (node (lf 162734700691464) (lf 8265105220901695832128) (lf 162734700691464) (lf 162734700691464)) (lf 6510272585) (lf 2056431) (lf 1080971125838446656))) (node (node (node (lf 172037) (lf 8265006115321614434320) (lf 172037) (lf 172037)) (node (lf 532537) (lf 1114120) (lf 532537) (lf 532537)) (lf 8929278100447367282850) (lf 3408193)) (node (node (lf 5570207763) (lf 9298140883638609985564) (lf 5570207763) (lf 5570207763)) (node (lf 15369576645) (lf 127558113624156) (lf 15369576645) (lf 15369576645)) (lf 16040911023) (lf 3375485)) (node (node (lf 221207) (lf 9298086853637220974644) (lf 221207) (lf 221207)) (lf 120960038027460) (lf 8121131065) (lf 1008901984982138926)) (node (node (lf 1974465) (lf 8265060189303468556360) (lf 1974465) (lf 1974465)) (lf 138003542139083) (lf 17249050849) (lf 927853686511222860))) (node (node (node (lf 13355835527) (lf 9298140877041540218896) (lf 13355835527) (lf 13355835527)) (node (lf 16845856923) (lf 1212436) (lf 16845856923) (lf 16845856923)) (lf 15638257831) (lf 3490121)) (node (node (lf 10182836931262867980292) (lf 9150449847353957941294) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486430125394151096454) (lf 108863999754296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846332147) (lf 837759150552727568)) (node (node (lf 532513) (lf 7527136373262611120182) (lf 532513) (lf 532513)) (lf 12470512451469747699730) (lf 8389615707) (lf 837769597188259894)) (node (node (lf 8929061901273685835922) (lf 8855446071655795523656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 68725718605901) (lf 3326221) (lf 1117005970372755534))) (node (node (node (lf 109960827576454) (lf 9150395794262824747036) (lf 109960827576454) (lf 109960827576454)) (node (lf 16980123805) (lf 127554489745446) (lf 16980123805) (lf 16980123805)) (lf 136905372803303) (lf 3539291)) (node (node (lf 963870385950048390) (lf 8264961099116549947444) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 128106595131529) (lf 127556637229126) (lf 128106595131529) (lf 128106595131529)) (lf 136905641320629) (lf 783715955829489692)) (node (node (lf 56628540137479) (lf 8855337980866691924032) (lf 56628540137479) (lf 56628540137479)) (lf 16443285653) (lf 8389566557) (lf 1116994973108994106)) (node (node (lf 134702591025301) (lf 9298140910026889052236) (lf 134702591025301) (lf 134702591025301)) (lf 139103053766813) (lf 3440927) (lf 1135030262339436640)))) (node (node (node (node (lf 1204359) (lf 8264952072126085890064) (lf 1204359) (lf 1204359)) (node (lf 1107986125593821334) (lf 9150666044325327929434) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1925349) (lf 3326259)) (node (node (lf 11745222795) (lf 8855337961075482624028) (lf 11745222795) (lf 11745222795)) (node (lf 680003) (lf 127556503011396) (lf 680003) (lf 680003)) (lf 7584211047) (lf 3457393)) (node (node (lf 14698373275) (lf 9150485879449511854132) (lf 14698373275) (lf 14698373275)) (lf 8043708269824413548682) (lf 16712130803) (lf 1135014318951071772)) (node (node (lf 3154436111) (lf 8265123235300205346880) (lf 3154436111) (lf 3154436111)) (lf 991319) (lf 8658067577) (lf 1135014321366990912))) (node (node (node (lf 13221568645) (lf 7527172381168909221904) (lf 13221568645) (lf 13221568645)) (node (lf 106115288719541) (lf 6789149491433807593480) (lf 106115288719541) (lf 106115288719541)) (lf 958565) (lf 3522881)) (node (node (lf 12013707411) (lf 6862999539014284247086) (lf 12013707411) (lf 12013707411)) (node (lf 8412634141899923931268) (lf 120957419880486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584211049) (lf 3359103)) (node (node (lf 1319067) (lf 9298122882434240004148) (lf 1319067) (lf 1319067)) (lf 120960038027460) (lf 136905775456441) (lf 1116999921649516590)) (node (node (lf 32439284441139) (lf 7896134315027861192776) (lf 32439284441139) (lf 32439284441139)) (lf 120410684874907) (lf 17248952545) (lf 981896882039767116))) (node (node (node (lf 1122313) (lf 7084333436405832597532) (lf 1122313) (lf 1122313)) (node (lf 1581243) (lf 7305712375291212873748) (lf 1581243) (lf 1581243)) (lf 16577781927) (lf 3457359)) (node (node (lf 12147990677) (lf 7896125293534955274286) (lf 12147990677) (lf 12147990677)) (node (lf 4899528773) (lf 120958627840056) (lf 4899528773) (lf 4899528773)) (lf 16577880243) (lf 900827137522073616)) (node (node (lf 6510092321) (lf 7527172402059630149686) (lf 6510092321) (lf 6510092321)) (lf 14698569875) (lf 16980599027) (lf 918834390481076278)) (node (node (lf 64324987412501) (lf 9298239987019668127816) (lf 64324987412501) (lf 64324987412501)) (lf 53332555702301) (lf 3490065) (lf 1080981569252753494))) (node (node (node (lf 111061010333835) (lf 8264961085922410414108) (lf 111061010333835) (lf 111061010333835)) (node (lf 1135012671697354908) (lf 108863597101106) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 132506789388489) (lf 3440993)) (node (node (lf 172041) (lf 8264979113515059462196) (lf 172041) (lf 172041)) (lf 1044945627757707400) (lf 16712114405) (lf 878307490923020316)) (node (node (lf 819750800901554310) (lf 7896125303430559924288) (lf 819750800901554310) (lf 819750800901554310)) (lf 134154513055892) (lf 17249050869) (lf 900827140743299136)) (node (node (lf 31339772796967) (lf 9150666036628746534988) (lf 31339772796967) (lf 31339772796967)) (lf 139103322218701) (lf 3162407) (lf 1135043456478969976)))) (node (node (node (node (lf 1335435) (lf 7379517363785671557136) (lf 1335435) (lf 1335435)) (node (lf 4362543159) (lf 81372987424776) (lf 4362543159) (lf 4362543159)) (lf 1925351) (lf 3408183)) (node (node (lf 13892968591) (lf 8043699236229295472668) (lf 13892968591) (lf 13892968591)) (node (lf 1728707) (lf 120959567364166) (lf 1728707) (lf 1728707)) (lf 7449731119) (lf 3178869)) (node (node (lf 6241361941) (lf 8043699249423435006004) (lf 6241361941) (lf 6241361941)) (lf 1679437) (lf 16577880279) (lf 837765199141748782)) (node (node (lf 16040452239) (lf 8855446067257749012544) (lf 16040452239) (lf 16040452239)) (lf 991305) (lf 8658034801) (lf 1008916280780783688))) (node (node (node (lf 4764803079) (lf 7896125277042280857616) (lf 4764803079) (lf 4764803079)) (node (lf 105565532897460) (lf 7453367386077380771848) (lf 105565532897460) (lf 105565532897460)) (lf 15638241477) (lf 3260741)) (node (node (lf 14161240211) (lf 7600869301964008489006) (lf 14161240211) (lf 14161240211)) (node (lf 127007486189767) (lf 7305793456577180106802) (lf 127007486189767) (lf 127007486189767)) (lf 140753663541480) (lf 3539327)) (node (node (lf 1269903) (lf 9298140896832749518900) (lf 1269903) (lf 1269903)) (lf 1504262753983479822) (lf 141303956185273) (lf 918833285130903604)) (node (node (lf 11289920813158069854226) (lf 9298086864632337252424) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 990912328639266970) (lf 3187075) (lf 1080976073842098252))) (node (node (node (lf 4899086345) (lf 7084360458003596869660) (lf 4899086345) (lf 4899086345)) (node (lf 16980074677) (lf 134150351650836) (lf 16980074677) (lf 16980074677)) (lf 66528037642343) (lf 3195219)) (node (node (lf 450583) (lf 8855401021365870575662) (lf 450583) (lf 450583)) (node (lf 57729259986953) (lf 108864805060676) (lf 57729259986953) (lf 57729259986953)) (lf 9224480056519836713138) (lf 963859940119330832)) (node (node (lf 15101075617) (lf 7379562422871689527354) (lf 15101075617) (lf 15101075617)) (lf 16443482323) (lf 16846315739) (lf 1008913531129298998)) (node (node (lf 1387172460663054356) (lf 9150512914241415659596) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 123709890977997) (lf 3408153) (lf 1135024766928781398))) (node (node (node (lf 147339658526724) (lf 7527136358968959959068) (lf 147339658526724) (lf 147339658526724)) (node (lf 1441222253865271328) (lf 134152364916786) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 1080992019110461640) (lf 3539297)) (node (node (lf 1269787) (lf 7600923348458071916596) (lf 1269787) (lf 1269787)) (lf 50033081294923) (lf 16980549813) (lf 918841536836894748)) (node (node (lf 3825524745) (lf 9150503900445091135552) (lf 3825524745) (lf 3825524745)) (lf 5839151175) (lf 1007735) (lf 927847087293972544)) (node (node (lf 11437512781245968597014) (lf 8855401038958056620110) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 14832738461) (lf 3506473) (lf 7379400270195359711248))))) (node (node (node (node (node (lf 1161964988953313284) (lf 9297861653864642740240) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 135802102669479) (lf 9298276019115222040654) (lf 135802102669479) (lf 135802102669479)) (lf 17181712604) (lf 3326251)) (node (node (lf 3154255887) (lf 8855301932278463594524) (lf 3154255887) (lf 3154255887)) (node (lf 2105537) (lf 120958627840056) (lf 2105537) (lf 2105537)) (lf 16846250187) (lf 3211625)) (node (node (lf 10537361555) (lf 9150449850652492824628) (lf 10537361555) (lf 10537361555)) (lf 113813212455051) (lf 8121147495) (lf 981891931620196380)) (node (node (lf 162734700691494) (lf 9150512907644345892928) (lf 162734700691494) (lf 162734700691494)) (lf 135254360342678) (lf 2105591) (lf 1008911876090257472))) (node (node (node (lf 1089541) (lf 7600923328666862616592) (lf 1089541) (lf 1089541)) (node (lf 4362543157) (lf 101164197019656) (lf 4362543157) (lf 4362543157)) (lf 1925283) (lf 3522875)) (node (node (lf 10805715081) (lf 8265069172313467502620) (lf 10805715081) (lf 10805715081)) (node (lf 11953940559313576148996) (lf 1900648) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040943823) (lf 3449251)) (node (node (lf 14832378013) (lf 7896134304032744914996) (lf 14832378013) (lf 14832378013)) (lf 630853) (lf 2039929) (lf 927837191689322542)) (node (node (lf 16174817455) (lf 9298276011418640646208) (lf 16174817455) (lf 16174817455)) (lf 121510733439179) (lf 8657838145) (lf 1117002671837872200))) (node (node (node (lf 11208302727) (lf 9298077826646756917264) (lf 11208302727) (lf 11208302727)) (node (lf 1414197357163462682) (lf 101165002326036) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 16040927463) (lf 3227975)) (node (node (lf 29139004465171) (lf 7379562416274619760686) (lf 29139004465171) (lf 29139004465171)) (node (lf 118211393151111) (lf 134152364916786) (lf 118211393151111) (lf 118211393151111)) (lf 8255332403) (lf 783715955024183312)) (node (node (lf 4362346525) (lf 9298239976024551850036) (lf 4362346525) (lf 4362346525)) (lf 130855776862350) (lf 1153058410315186360) (lf 1116991674574110772)) (node (node (lf 8929061901273753084066) (lf 8265123239698251857992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 53332555817037) (lf 3326211) (lf 1008919577168183374))) (node (node (node (lf 79174032212100) (lf 8043591149838238384156) (lf 79174032212100) (lf 79174032212100)) (node (lf 16980123829) (lf 1359910) (lf 16980123829) (lf 16980123829)) (lf 7584161865) (lf 3440987)) (node (node (lf 12282159239) (lf 9298276001523035996206) (lf 12282159239) (lf 12282159239)) (node (lf 128106595147973) (lf 127556503011396) (lf 128106595147973) (lf 128106595147973)) (lf 13724936101522781798452) (lf 1080953530431176720)) (node (node (lf 3691372583) (lf 7896107289032050409536) (lf 3691372583) (lf 3691372583)) (lf 16443482309) (lf 9298289549712696230074) (lf 963872585778118714)) (node (node (lf 134702322573461) (lf 8265123241897275113548) (lf 134702322573461) (lf 134702322573461)) (lf 14832853149) (lf 3490077) (lf 1080987068958376032)))) (node (node (node (node (lf 1335429) (lf 7527082309176361648144) (lf 1335429) (lf 1335429)) (node (lf 1107986675685277862) (lf 9150666042126304673878) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 17181712544) (lf 3522863)) (node (node (lf 9731956875) (lf 7600959364060951412764) (lf 9731956875) (lf 9731956875)) (node (lf 565315) (lf 1605700) (lf 565315) (lf 565315)) (lf 200118633267276) (lf 3342701)) (node (node (lf 14698111123) (lf 8043681235024925491252) (lf 14698111123) (lf 14698111123)) (lf 120410416439435) (lf 7986798647) (lf 1116982328255512604)) (node (node (lf 2441262) (lf 8855401031261475225664) (lf 2441262) (lf 2441262)) (lf 8120967255) (lf 2023663) (lf 1116998271643877440))) (node (node (node (lf 565253) (lf 8855301925681393827856) (lf 565253) (lf 565253)) (node (lf 8120705081) (lf 120955406614536) (lf 8120705081) (lf 8120705081)) (lf 1876069) (lf 3440961)) (node (node (lf 5570453523) (lf 8855446047466539712540) (lf 5570453523) (lf 5570453523)) (node (lf 13490495621) (lf 134155183489116) (lf 13490495621) (lf 13490495621)) (lf 16040714415) (lf 3391869)) (node (node (lf 221199) (lf 8043744285419708792884) (lf 221199) (lf 221199)) (lf 120960038027460) (lf 113643749955258445950943288) (lf 1008913530592428078)) (node (node (lf 1974417) (lf 8855355999663247949896) (lf 1974417) (lf 1974417)) (lf 121510733373595) (lf 17249018097) (lf 963882481382768716))) (node (node (node (lf 11208417415) (lf 9298167898639304491024) (lf 11208417415) (lf 11208417415)) (node (lf 138001260109979) (lf 115458653700116) (lf 138001260109979) (lf 138001260109979)) (lf 16040911047) (lf 3244363)) (node (node (lf 10537312403) (lf 7527172397661583638574) (lf 10537312403) (lf 10537312403)) (node (lf 8486466154191170060422) (lf 111063023042616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443662547) (lf 864780748316999696)) (node (node (lf 794657) (lf 8265006136212335362102) (lf 794657) (lf 794657)) (lf 14698602707) (lf 8389615675) (lf 864791194952532022)) (node (node (lf 1482805) (lf 9150593976835685220424) (lf 1482805) (lf 1482805)) (lf 51133398229021) (lf 3375377) (lf 981902379597906006))) (node (node (node (lf 109960827576452) (lf 9297969746852769595420) (lf 109960827576452) (lf 109960827576452)) (node (lf 1482909) (lf 134151559610406) (lf 1482909) (lf 1482909)) (lf 132506789404873) (lf 3318163)) (node (node (lf 1543675913) (lf 8855256909476329340980) (lf 1543675913) (lf 1543675913)) (node (lf 127556839325892) (lf 120960372670546) (lf 127556839325892) (lf 127556839325892)) (lf 16980549875) (lf 819744752848519196)) (node (node (lf 10847144912193109417990) (lf 9150485886046581620800) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 134155184259268) (lf 14020102025499227619420) (lf 1116999922454822970)) (node (node (lf 16443154581) (lf 8855446073854818779212) (lf 16443154581) (lf 16443154581)) (lf 15101305037) (lf 3473695) (lf 1135030264486920288)))) (node (node (node (node (lf 1335431) (lf 8855247882485865283600) (lf 1335431) (lf 1335431)) (node (lf 1515577) (lf 9150666047623862812768) (lf 1515577) (lf 1515577)) (lf 1990885) (lf 3391797)) (node (node (lf 13892706443) (lf 9298059818845317169180) (lf 13892706443) (lf 13892706443)) (node (lf 1614019) (lf 134153572876356) (lf 1614019) (lf 1614019)) (lf 7584211023) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 9298059832039456702516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8634004080183119200394) (lf 16712130791) (lf 810743601377476654)) (node (node (lf 1360147563759845390) (lf 8855419045659984740416) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 8120967241) (lf 8658067569) (lf 918844288233209928))) (node (node (node (lf 13221666949) (lf 8043681215233716191248) (lf 13221666949) (lf 13221666949)) (node (lf 136901614297269) (lf 7231952413996934955016) (lf 136901614297269) (lf 136901614297269)) (lf 827461) (lf 3547567)) (node (node (lf 12013723795) (lf 7084360467899201519662) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 127554489745446) (lf 1630279) (lf 1630279)) (lf 1657395039200723048) (lf 3383707)) (node (node (lf 1319063) (lf 8265123228703135580212) (lf 1319063) (lf 1319063)) (lf 14765629636) (lf 141303956283625) (lf 1135002774548742190)) (node (node (lf 63225878454323) (lf 8043708267617806041160) (lf 63225878454323) (lf 63225878454323)) (lf 138003407855771) (lf 17248821441) (lf 1008918477656555596))) (node (node (node (lf 1140924423) (lf 7527055294175667142684) (lf 1140924423) (lf 1140924423)) (node (lf 12953542813) (lf 7748434233061047418900) (lf 12953542813) (lf 12953542813)) (lf 15503777959) (lf 3490127)) (node (node (lf 12147925125) (lf 8265060175009817395246) (lf 12147925125) (lf 12147925125)) (node (lf 57729259987013) (lf 127555697705016) (lf 57729259987013) (lf 57729259987013)) (lf 16846315731) (lf 918823943845543952)) (node (node (lf 10805813393) (lf 9298059833138968330294) (lf 10805813393) (lf 10805813393)) (lf 133605361344659) (lf 16980599019) (lf 918841538581725238)) (node (node (lf 64325255864341) (lf 9298276015816687157320) (lf 64325255864341) (lf 64325255864341)) (lf 68725987057693) (lf 3522833) (lf 1080981571400237142))) (node (node (node (lf 1946296325) (lf 7084387479601361141788) (lf 1946296325) (lf 1946296325)) (node (lf 1581121) (lf 1458226) (lf 1581121) (lf 1581121)) (lf 136904835899593) (lf 3473761)) (node (node (lf 466965) (lf 8855274923874838855732) (lf 466965) (lf 466965)) (lf 127556839325832) (lf 136905641205941) (lf 900827138327379996)) (node (node (lf 1035927981531652258) (lf 8043699256020504772672) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1098999269451923604) (lf 17249050845) (lf 918839888039215168)) (node (node (lf 65424633258023) (lf 9298239989218691383372) (lf 65424633258023) (lf 65424633258023)) (lf 123709890863261) (lf 3375401) (lf 1135043458626453624)))) (node (node (node (node (lf 1597579) (lf 7379535378184181071888) (lf 1597579) (lf 1597579)) (node (lf 66524816023607) (lf 7453151213295266594824) (lf 66524816023607) (lf 66524816023607)) (lf 1990887) (lf 3424567)) (node (node (lf 7600842263877932630150) (lf 8265060165114212745244) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1613893) (lf 134153707094086) (lf 1613893) (lf 1613893)) (lf 16175194347) (lf 3277173)) (node (node (lf 10478164982626875818004) (lf 8265060178308352278580) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 5167996997) (lf 16577880247) (lf 864786796906020910)) (node (node (lf 130853629116558) (lf 9150593972437638709312) (lf 130853629116558) (lf 130853629116558)) (lf 1794139) (lf 8658034785) (lf 1080973872671359048))) (node (node (node (lf 2617368583) (lf 8043699229632225706000) (lf 2617368583) (lf 2617368583)) (node (lf 1116998273120780468) (lf 120955406614536) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16443547845) (lf 3293509)) (node (node (lf 14161436819) (lf 7896017207143898185774) (lf 14161436819) (lf 14161436819)) (node (lf 113812943986823) (lf 7453367409167124955186) (lf 113812943986823) (lf 113812943986823)) (lf 1990771) (lf 95668450910254)) (node (node (lf 1237135) (lf 8855446060660679245876) (lf 1237135) (lf 1237135)) (lf 1504262753983447054) (lf 1153058410315284712) (lf 963877534721294388)) (node (node (lf 11289920815357093109778) (lf 8265105225299742343240) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 1126020867820241050) (lf 3219847) (lf 1117004868713644108))) (node (node (node (lf 4899086345) (lf 7379508363183486566428) (lf 4899086345) (lf 4899086345)) (node (lf 1532061) (lf 97867675353126) (lf 1532061) (lf 1532061)) (lf 7584161895) (lf 3277139)) (node (node (lf 712727) (lf 9150548926545760272430) (lf 712727) (lf 712727)) (node (lf 7047028805) (lf 111063828348996) (lf 7047028805) (lf 7047028805)) (lf 2007157) (lf 963877532305375248)) (node (node (lf 1008911880453062800) (lf 7527136375461634375738) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 14832787605) (lf 16846315707) (lf 1080963977066709046)) (node (node (lf 12416622771) (lf 8265105227498765598796) (lf 12416622771) (lf 12416622771)) (lf 139103322218715) (lf 3424537) (lf 1008926176385433690))) (node (node (node (lf 147339658625040) (lf 7600923335263932383260) (lf 147339658625040) (lf 147339658625040)) (node (lf 175930450911264) (lf 107764488110136) (lf 175930450911264) (lf 175930450911264)) (lf 1117020816129425608) (lf 3162467)) (node (node (lf 1946378259) (lf 7896071253637961613364) (lf 1946378259) (lf 1946378259)) (lf 1486230763086635074) (lf 16443547829) (lf 927831143905607708)) (node (node (lf 7046897703) (lf 9298077853035035983936) (lf 7046897703) (lf 7046897703)) (lf 7986667603) (lf 1007727) (lf 927848738507571264)) (node (node (lf 101717107957927) (lf 9150548944137946316878) (lf 101717107957927) (lf 101717107957927)) (lf 16980353181) (lf 3162411) (lf 7526974222785304559632))))) (node (node (node (node (node (lf 1106053) (lf 6641611572038928285712) (lf 1106053) (lf 1106053)) (node (lf 100617327796375) (lf 8855446079352376918102) (lf 100617327796375) (lf 100617327796375)) (lf 15101296800) (lf 3359023)) (node (node (lf 5301739535) (lf 9150449837458353291292) (lf 5301739535) (lf 5301739535)) (node (lf 12953526433) (lf 134152767569976) (lf 12953526433) (lf 12953526433)) (lf 137454927306954) (lf 3178861)) (node (node (lf 10537361547) (lf 9298023803242437673012) (lf 10537361547) (lf 10537361547)) (lf 129207314784459) (lf 8121147479) (lf 1008895937198424092)) (node (node (lf 162734700544008) (lf 9298086860234290741312) (lf 162734700544008) (lf 162734700544008)) (lf 135254360244374) (lf 2105583) (lf 1008913531800387648))) (node (node (node (lf 73733) (lf 7896071233846752313360) (lf 73733) (lf 73733)) (node (lf 466997) (lf 107761266884616) (lf 466997) (lf 466997)) (lf 1990851) (lf 3350935)) (node (node (lf 87970662170760) (lf 8265105201110486532124) (lf 87970662170760) (lf 87970662170760)) (node (lf 11953940561512599404548) (lf 1998964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040943791) (lf 3539321)) (node (node (lf 14832345237) (lf 8043708256622689763380) (lf 14832345237) (lf 14832345237)) (lf 761933) (lf 8121147509) (lf 963865988708352046)) (node (node (lf 16174669969) (lf 7896125307828606435400) (lf 16174669969) (lf 16174669969)) (lf 138003542139091) (lf 17249050873) (lf 1135017070347386952))) (node (node (node (lf 13355786375) (lf 8265123208911926280208) (lf 13355786375) (lf 13355786375)) (node (lf 12550824091) (lf 107762072190996) (lf 12550824091) (lf 12550824091)) (lf 16577798375) (lf 3260743)) (node (node (lf 1946329093) (lf 7527136368864564609070) (lf 1946329093) (lf 1946329093)) (node (lf 8486466157489772093634) (lf 7453367412465659838520) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7718199347) (lf 819744752043212816)) (node (node (lf 6509830173) (lf 9298276004821570879540) (lf 6509830173) (lf 6509830173)) (lf 1071970524325265550) (lf 1153058410180968632) (lf 1116999922052169780)) (node (node (lf 8929043885775664726162) (lf 8855419050058031251528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 68725987057755) (lf 3178765) (lf 1008919579315667022))) (node (node (node (lf 900799099506311300) (lf 8264952078723155656732) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581213) (lf 115459861659686) (lf 1581213) (lf 1581213)) (lf 8121032777) (lf 3473755)) (node (node (lf 14429642887) (lf 7084369478396991160372) (lf 14429642887) (lf 14429642887)) (node (lf 110514274869385) (lf 134153572876356) (lf 110514274869385) (lf 110514274869385)) (lf 139104933028083) (lf 1116982327450206224)) (node (node (lf 6912598055) (lf 8043681241621995257920) (lf 6912598055) (lf 6912598055)) (lf 14832672917) (lf 2072701) (lf 963877535123947578)) (node (node (lf 12416622741) (lf 8855419052257054507084) (lf 12416622741) (lf 12416622741)) (lf 139103053766861) (lf 3522845) (lf 1117015863829921888)))) (node (node (node (node (lf 1597573) (lf 7896017190651223769104) (lf 1597573) (lf 1597573)) (node (lf 1107986675685277846) (lf 8855446081551400173658) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1594336947097862210) (lf 3162419)) (node (node (lf 9731956871) (lf 8043681221830785957916) (lf 9731956871) (lf 9731956871)) (node (lf 581699) (lf 115461874925636) (lf 581699) (lf 581699)) (lf 200119438573644) (lf 3285391)) (node (node (lf 12550627467) (lf 8265042163909842763828) (lf 12550627467) (lf 12550627467)) (lf 129206509461643) (lf 7986667575) (lf 1116999920441557020)) (node (node (lf 2441274) (lf 9150548936441364922432) (lf 2441274) (lf 2441274)) (lf 794711) (lf 140754267586798) (lf 1116999922857476160))) (node (node (node (lf 4630683653) (lf 9150449830861283524624) (lf 4630683653) (lf 4630683653)) (node (lf 8120705081) (lf 127552476479496) (lf 8120705081) (lf 8120705081)) (lf 860261) (lf 3473729)) (node (node (lf 10134659219) (lf 9298167905236374257692) (lf 10134659219) (lf 10134659219)) (node (lf 15369609413) (lf 134155988795496) (lf 15369609413) (lf 15369609413)) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 188431) (lf 8855401024664405458996) (lf 188431) (lf 188431)) (lf 13758972100) (lf 136905775554793) (lf 1080959579020197934)) (node (node (lf 131954281660560) (lf 9150503904843137646664) (lf 131954281660560) (lf 131954281660560)) (lf 138003542139035) (lf 17249018081) (lf 963882483530252364))) (node (node (node (lf 13355901063) (lf 9298239956233342550032) (lf 13355901063) (lf 13355901063)) (node (lf 137451504287898) (lf 127553281785876) (lf 137451504287898) (lf 137451504287898)) (lf 16040911015) (lf 3359055)) (node (node (lf 12147925139) (lf 8855337970971087274030) (lf 12147925139) (lf 12147925139)) (node (lf 8486466157489704943750) (lf 8117477220718175928376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16443662515) (lf 878307490117713936)) (node (node (lf 4362346513) (lf 8855301946572114755638) (lf 4362346513) (lf 4362346513)) (lf 16309215443) (lf 8255332443) (lf 878307492667850806)) (node (node (lf 31339638579221) (lf 9298167929425630068808) (lf 31339638579221) (lf 31339638579221)) (lf 68725718605853) (lf 3440913) (lf 1008923975214694486))) (node (node (node (lf 13624270987) (lf 7084369465202851627036) (lf 13624270987) (lf 13624270987)) (node (lf 2072757) (lf 101167015591986) (lf 2072757) (lf 2072757)) (lf 136904835915977) (lf 3375457)) (node (node (lf 188437) (lf 9150404814656219037748) (lf 188437) (lf 188437)) (lf 110514207752328) (lf 139104933028069) (lf 878301993364799516)) (node (node (lf 100617059360903) (lf 9298059838636526469184) (lf 100617059360903) (lf 100617059360903)) (lf 120960373522580) (lf 16980599029) (lf 1135009371618508858)) (node (node (lf 1098979476296319124) (lf 9150593979034708475980) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16980386013) (lf 3490079) (lf 1117024659922944112)))) (node (node (node (node (lf 1597575) (lf 9150395787665754980368) (lf 1597575) (lf 1597575)) (node (lf 3825655861) (lf 9298240000213807661152) (lf 3825655861) (lf 3825655861)) (lf 1876163) (lf 3424565)) (node (node (lf 11745222791) (lf 7600977378459460927516) (lf 11745222791) (lf 11745222791)) (node (lf 1630403) (lf 1622086) (lf 1630403) (lf 1630403)) (lf 7584210991) (lf 3506545)) (node (node (lf 1286173) (lf 7600977391653600460852) (lf 1286173) (lf 1286173)) (lf 8634058123378647646346) (lf 16712130775) (lf 810743594935025710)) (node (node (lf 11745419407) (lf 9150566950839874437184) (lf 11745419407) (lf 11745419407)) (lf 794697) (lf 8658067553) (lf 963880282359513160))) (node (node (node (lf 107762072748165) (lf 8855337954478412857360) (lf 107762072748165) (lf 107762072748165)) (node (lf 136902151184567) (lf 101164197019656) (lf 136902151184567) (lf 136902151184567)) (lf 7852564549) (lf 3178821)) (node (node (lf 14161207443) (lf 7379508373079091216430) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821732469624815622) (lf 7231952437086679138354) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194345) (lf 3408255)) (node (node (lf 1319055) (lf 8855419039062914973748) (lf 1319055) (lf 1319055)) (lf 1695823) (lf 141303956283577) (lf 819754099167117364)) (node (node (lf 32439284424723) (lf 8265069196502723313736) (lf 32439284424723) (lf 32439284424723)) (lf 138003407790235) (lf 9482761497348356702400) (lf 1008918479804039244))) (node (node (node (lf 1140924423) (lf 8264925057125391384604) (lf 1140924423) (lf 1140924423)) (node (lf 1532085) (lf 101165002326036) (lf 1532085) (lf 1532085)) (lf 9076870068535266164902) (lf 3539279)) (node (node (lf 810733704834072708) (lf 9150503890549486485550) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7047028807) (lf 134152767569976) (lf 7047028807) (lf 7047028807)) (lf 16846315699) (lf 918841536031588368)) (node (node (lf 15100813469) (lf 9150503894947532996662) (lf 15100813469) (lf 15100813469)) (lf 8929206034056095482002) (lf 16980599003) (lf 981891933365026870)) (node (node (lf 1387139475112869908) (lf 7896134317226884448332) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 68725718491165) (lf 3326229) (lf 1117010368419266646))) (node (node (node (lf 5167620113) (lf 7527109337371195686940) (lf 5167620113) (lf 5167620113)) (node (lf 175926222979104) (lf 115460666966066) (lf 175926222979104) (lf 175926222979104)) (lf 136905372803273) (lf 3490145)) (node (node (lf 466953) (lf 7379562419573154644020) (lf 466953) (lf 466953)) (lf 127556839309448) (lf 16712114357) (lf 918823944650850332)) (node (node (lf 1035923583015338118) (lf 8265060184905422045248) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 134155184144532) (lf 16980549853) (lf 918839882200670272)) (node (node (lf 11437233557518980268054) (lf 9298276018015710412876) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 139103322218653) (lf 3424553) (lf 6641530507245635469328)))) (node (node (node (node (lf 1335443) (lf 7527109330774125920272) (lf 1335443) (lf 1335443)) (node (lf 466999) (lf 81372987424776) (lf 466999) (lf 466999)) (lf 1892547) (lf 3473719)) (node (node (lf 1187857) (lf 8855355975473992138780) (lf 1187857) (lf 1187857)) (node (lf 11953940561512800755778) (lf 1654858) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 16175194343) (lf 3309941)) (node (node (lf 10537361557) (lf 8855355988668131672116) (lf 10537361557) (lf 10537361557)) (lf 630859) (lf 16577781975) (lf 900815593925050414)) (node (node (lf 1581231) (lf 9298167925027583557696) (lf 1581231) (lf 1581231)) (lf 12765561280206010400794) (lf 8658034753) (lf 1080973869248479299))) (node (node (node (lf 4765048839) (lf 8265060158517142978576) (lf 4765048839) (lf 4765048839)) (node (lf 136352328261814) (lf 134149546344456) (lf 136352328261814) (lf 136352328261814)) (lf 134155989721284) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 8264952088618760306734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127008023060679) (lf 7748515314347014651954) (lf 127008023060679) (lf 127008023060679)) (lf 7986913395) (lf 100066497421366)) (node (node (lf 87971266216078) (lf 9150593965840568942644) (lf 87971266216078) (lf 87971266216078)) (lf 130855776895174) (lf 9445854497302812360888) (lf 981891933230809140)) (node (node (lf 100617462112403) (lf 8855401035659521736776) (lf 100617462112403) (lf 100617462112403)) (lf 1126020867820175514) (lf 3227907) (lf 1117004870861127756))) (node (node (node (lf 598025) (lf 7527082315773431414812) (lf 598025) (lf 598025)) (node (lf 2072763) (lf 101166210285606) (lf 2072763) (lf 2072763)) (lf 66528037642341) (lf 3342675)) (node (node (lf 5838921751) (lf 8855446057362144362542) (lf 5838921751) (lf 5838921751)) (node (lf 4899512329) (lf 7748542345840383574084) (lf 4899512329) (lf 4899512329)) (lf 68727597867061) (lf 981874338628845584)) (node (node (lf 1368227) (lf 9150449853951027707962) (lf 1368227) (lf 1368227)) (lf 16443400389) (lf 16846250203) (lf 1116999922186387510)) (node (node (lf 134702591025331) (lf 8855401037858544992332) (lf 134702591025331) (lf 134702591025331)) (lf 123709890977949) (lf 3490073) (lf 1117012567442522202))) (node (node (node (lf 147339658625028) (lf 7896071240443822080028) (lf 147339658625028) (lf 147339658625028)) (node (lf 1581241) (lf 108863999754296) (lf 1581241) (lf 1581241)) (lf 1117024664621465800) (lf 3195235)) (node (node (lf 3959660571) (lf 8043645206227906461748) (lf 3959660571) (lf 3959660571)) (lf 1486237360156401730) (lf 9298276040563618513076) (lf 963859940924637212)) (node (node (lf 7046750217) (lf 7896134310629814681664) (lf 7046750217) (lf 7046750217)) (lf 118211661586583) (lf 974959) (lf 963875884313002048)) (node (node (lf 101717107957911) (lf 9150593980134220103758) (lf 101717107957911) (lf 101717107957911)) (lf 9298167940976811278492) (lf 3244331) (lf 8043483056850111528976))))))
set_option maxRecDepth 524288 in
private def p21163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ec65a185da975f05642044bad82ae102a5d5c5df0c612e861158aee973f0fc40944b9b892a12d25bec6770d2d2dde32785cc96bf06a40354b4d8696068c4604b4989360652599c0a10d5e12d2596c65917352c9e2a583a096032e9c58080a0964319745a68b21120917d62fa89050cba2c861158a80963b2ccc13e45f584ce17d257cc041008604fa196c109065a029c094808d011e03440668022865b0424154806100c604a419680cd0612008a477c1310d011abe2ea86988beb1974141840d127e17d410f86af11dd2b8e00880648d5f1d141298ba1071e24c22fac86b0bea1abc4778165033e230234fc4370d3d1aee25084ba8d730ae41c346b78a962cea35ac08701411ace0748523162a0d3c10980bd03911abe0a08947081a24fc2cb83d5071e24c458a8b9f069a152c49c46ad817a13640e446a9886615b2352c28d16391a8e0af8b768d4310cc5904695864e2b8a33cc32516bd15562aa8b2c8cdb08c45be42a7851a0a9a334c28d16910c8e0178322819700bc06546358a2a2c9a1a5c14f15f10ade14782b685fb0a4417e42a3851a0a8a149c293069517ae31a85ea8c6718d431946258c6a1892306c6350c19175631a85d4826319e409845e58cf2179232ac6790ca9192e33c86688ba719e42e946278cf2192a2efc6790bbd001631380048b97189c2e546138c4e184a2e1c66d0b85172633685c88d271a5434946538d2a194a304c6950c1117e634a85f88c2f1a9430b46498d4a1922347c6af0d59198e35786628c2b1abc30a467f8d6a19fa2e2c6b50b89198635a86608c9f1ad432746218d6a188230cc6b50c31144634785108d3b1a3c34e464d8d4219322f8c6a90be116e635485b88cb31aa432c45818d761602341c6b70b011a0635c85808cff1acc2c045118d461442207c681081d19f633f840e8be319f420745ef8d06103a098c5ef026117b62f681308bd717c409845e98bd604c22e2c5e9026100162e280048b87170c00245bf8b7e00122dcc5b9000917860a384030ce21abc2f080ff023a1ab42a6856d0cde1ad431081d304892ea619a831685ff0a4417f4b4588aa2d125d3c15116a92e962d28aee9747055c5954547851e151a159c29505650c6614c831886270a64189431185320c420bcc15f02f105d60af8174838f05840e3435785360d5a0b9c15f02e50b3614b82cc839705840e541c582c207120e4c16103910b3e14b82ce85970a5c16542c7852e0b1a164c29705910c5614c8314862f0a6418b4097852e025a592c16116492c460af8b10973f2c541a68349127204041d086610d6a2e7a5d0cb1516320d441a781c8973f19bc20145dd8d4a17720bbc45502ed2e7621c8479083a13fa5cdc69b09c52e6631681830bef1a942fb461d8d4a187234fc4e3054a18f434f45f5835606a40cf8943102e230402c8085092e060c0ca86070be9025e0288455059d024e04b809300450a9614682a488130fbc2044b97970e12ea5cac22b043e25225c9c145172303fc08e4b8f8222023409f4b8d828e19ec5c5c11d0bcf18d42f34b89889611f25c3c49f093a10aa5c2c44b08f12e0e0188064970316142c4857896ff0a6c14a83728c0b103c0c686830c4e18125bec22b043e25425bdc00f002e01925bbcb7516ed2de6009806496ef01140bc4b7588a6113c2c74b2d8b522cb25b9c21101ca01a25b8c15f089605d25b7c08503292db62c984df0ad92dae5b2818e96d312ac253842a96cf16cc20649bd873626f24e6c393071e0e444e64b658d0a171a57acaf516ca239c11788ee96cb086c110890496c716242c1854496c316542b64b5f805a0a9e21a82a68c7b19b431e4b17897212dc2c74323851a0c8c08d8b17019618fc2ebc6270bad2d7620d841d0ac92bde22a8af696b7162c2c4817104262d6609e819c96af166413d4b558b42100a5a9c5530b4e163a5a8c5b516992d3e299853b0b1d183e354860e969b056c2064b4b94fa05ec5304ae7886610d45734b4980520a8a5a3c2970096026c167417782be01440cc8176968b07f457b46078d6a181a5a1c6af0bc1190625a86410c9d154e2aa855308552d0624184ae967f057c0bb4af782be2bda56ec325063e2b7259ec43909e211e259dc10107452ce624b84b4966f125c0b281949613026c5844ae3864a2b8a59ac15315de2cce20186310cef19e433b4b318aa2040c1224b2f8ac22cb624e858e96570fc42044b298ac6163a593c46f0a792c9626c80bd038d032e0e980a901952c8e115821f1295151e221803f056d150e2a385850a852c862b58327091d0a7e146829e963f0a341534b1d8546123c58dc6390d131a843444b198a4603a41074b17886e00bc1534b158a4603a41c24b138a5e14d42c7406d8aae0ef2035c06d000e01aa588c44b040601340bc4b0f815e035a586c42b095e132c2c74b0b80022c12057c0b1015e04fa584c4ad06852c1e2568346960b130c0dd45fd960a17f2320c6b50d2116ee2dd86408d0b1aa42fe465d84fe09022e0c5c10cb916f62de86848c8716f43214b058d521a1a581ca4703ce29f22f9c6a90be517fe35085fe960319d42e8c6950ba12bfe07180e700452bf607280e100452bee08483bc95f302140504af780a205e257ac229044a085c4a84af393de0e3c4f04ac7863e0c9456342a1851a0a82578c0270056286a577c15304f5) (ReplayFast.packedGroup 6 0x6ec1e783a101b61994335861d0bd600f45044c9d88460d5a64dc4cf03912df60a38b7d080532662d18495029e325e5df827a992b16845d38b7d96fa12d2649c5a304f12efe5df862e9923054c2d2854b078e323e5ab8929925215b2646c1fd0475322e0d482409913011c1644c75886a31d20dec4c50a9a06f25f8c05117e1321e2d6854497db04cc5f64c858486063a641c449059532062d6853d18ff163425d446989c2122c23442fd863e0bf2620c523188131f65d985c50c511a9e31986a68d171a743454c7b837a184c2f74c798b3e09ea01ec03d000931de20e841508f931d658f8b1b091930fe2dd863705492bce5798c3f13b931ae0e6823a95e70de41c98af28c8f10c40e98c6a8b8317043234c73811604c2635c4c318d531c623b853c98df300c08e4c6d808e0b32635c52909c531a6175860d80660aca2c0c60d0b01319e26781c498cb0b44152403b85b6110401d82b6898f131c056829298c7130c2714c61808a05ca62fc54d0cfd3176319858089a7135c2694c5b8b0a0e1a62cc40d026e0d0a5dec08b1779315e15a82f188b20bc262ac1130ac60ef2629c5a709e21502628c5af0a81313e046808f004531361f88c4b8b5e2eb2590cb2104f5312607f854d04892f7e0ad8bde988f14841094c458b2e0f1c2014c438b5e103206fc50f01be07ea504c22101b6273628481fa937b27344de8a0893830e5c4e04b9b88c62e6a620c0e9071127061c7839913812b8618f832515c130fe1cc8af2816f02ec05b813e91570f441e983c5115530f61a6838095df052c2cc822504f51aae1fd82b1066918962a585a502060e8c33586610c6618943558aef166207442b64c3b895a026c1a24c2b81be30aa5fec55117f91206180832a88ff11fc208848098730d341c24c378192050408e4947828e251a311c623023930d63298674820b04140668128986703740984c3183662cc2617c0e9070d30a6614834d0b120ef2616c29b05320eea615c50f03f130a61a683bb070a0c2457f4c27861204441df4c258026035a611c5eb0cad30865bb80a08c47179431145e187aa178260fc6210b8a091406c81b1041d30761a68b1498370a8c60cc07b01fb172c31f40c5818a03f2288c1570a21305e0188af9004530560188c1395f20192608c15916cd303e2d58404981b16cc2024c0b8602101c20281330b060efa5edc15b0b6a2f6a5d7c5ab175d302633186709657055c2d98b2a980f2c845d24c05829201640504c038bca18c2600c3f906690fce2d583f287ef16ac1fb4bff85f22c225fac105020e008a328c6630ca12f7e2da840a9793119402e8b328d1b172c3464bc78a36163a5e1c2fb177b126c19d44d389a6163a5a6c34d077a16241c244098b5610224a3c3d50b2e100a49fc6750d2617443378607010a125c59c8b6f02fe0282288c5b30815103e288840e92730aa419549298d1e18aa490c4910679244e0688128920b0be419d48c18c0e1732435c55105f60e8a40bcafd04211d1e0a28bfe8e8b158c1e040fd81fa047224cc54d01fe0f542cb81470cde19c43108b430d1e091408e856d0d52130c0548077091a1a1c342860f0be206340dd850d093219fa324c495177917d6043833d05b612d2276c5e70d610cb61968271065a17d432485a9125224fc3a3874510d6051c46083c3079224e42ab84ed17862f1c48981ad102e01745fa8905179218c42e98b4c918324a449f886b028e2c745fa89048c930cb41388649124113b61e184ed0af10cb62fa8929127e2fd44828153128e2c741e88921179218c42e9832d102e0f0c0d1833511820aa41a5805d12250cb66008929127e251c5fa890502a62c741e3893907a224841e187470e8a05541968bde980324a449f8bf5120a054c4a3886b17ff0f5458e4bfd82060e8a5fdc2a9065d2fe60228b3e97a3112c59f4bb38b3209f21f9c3f308090fde0ab83f7081524a649489210bea250e2d98bd4925317d42d98ba30c9317d443581ad17a117d65fa86490bea24a413885b6926304241df49298c9224fc5d985f50b0616444a1886b028e2fd448285b717a615d431786931782244c23284b5163a12541e4838b125224e44988301069a0ee25fbc49506752fd614285f497e701740504bf188aa0b32324cbb30c920fd61fa8bef82ae101a5f6c13b014d19264a185f50b6a24145d985870b2221ac0a28bd30c5a18c431786490ba61a4c1f68beb102e2f04489846500ba12d4050849501020cd4494829d068a0ad41714beb87da2fa60ac840697cf04041e78bcd8a960e8a5d9c5f512422f3449f8bb3050a16da5e6c9430bea24842d58bcc97cb055c1f8840697c70f0c5e04be187f22f025efc39712252f761808b0897b70fb42054bd986022f5e0898563077d2f561f6840497a705145e74bb397a6051c1e98bb297a709c44354bd180ee205a5e7c5a304f92f362458946979705642064b218ba618c22fac5f504e22c825e4c5a504f92f1e5c382a9065612ec183846d08552f1617c8332978713e42bc4bb397662c762d28b1c977b021c19d4b21964224fc1cb8bbc977f1a4c25a4ba18b4a2e825decb21127e21ac4898bbd177e0f4c4908bc185520cd25dfcbbd0bea09a4482824104562a125decb21127e17d41e18269120a2eee2d2822b16692ee62dc8636976f0f0c2024bb582b2102a5d9c2691209)) (q (ReplayFast.packedGroup 6 0x168c2fa827c832b126c5de8dc30329160624d85810329374e0338041008e0d126e8c04700cd373e2cc892915dd37362c185890a81372e23684730aa535b66b68b1899ef03a46178b1519e233da6e4c5891b8f13c465f4dc588e211ac2a94dc38caa182a6e0c44905d211ea5bec5a116f936de14b8db69b7f16842cb89a29b7b220c50bc99f079e264a507ca0f142e0f3c4564d73829235ca687c2211a1d0d3e28d834e9b7716bc5e543eb8aae0faa684c5231a1133c622a8cf0985330b46144ccd889e33326dcc9cb138e0f244494db7889a10aa6dac231045625ea6d9c325159136c658d829e9b5f002c00980689a8f0624575c5f70c592b966a38b1495b72bac56d82d715c936b6006801500d12bae16982dd15d536ae15c8c2e93ff0e4c4ff4bab975609da6d4c04515a9369e09c83bc94d301c41d98114805f00bc525416d807e05b2516ca69145936961c7898c9b470e3c4b9494d843e25326c6cd8d133936861b382f694d32aac0bf8a6894431f4c1c787e28c031a74300417b82f628bc510817d14492b562278b3e956b113c0cc8b3e95633674540417b956206040bd8ab495632b540bf8ab09b3f08ac4b14d9d945605ec5324d9b847e077468d4d999b2a28aa6cbc46708ca27ca6cacaa51b2705fc5324d91805e1a7a6a9c14b1aa52efe2d18bbf17a52d062228b409acf052c1178d629aa705346a9474f8e9e359a6c7c101079232da331c75b0f8e1c243db87690fba14241e686629b1b0e4c4c5474f845e1d3a6c5c399073625a26c4c135027a029a6c3c0bd06e536162a58101079e0e821a9c10d06a5360e03b83f912ed36061e884029aff0f8c2bc4d7d87ae20fa570c32715c135ee67f886a93fb27f43184d7987b22f7a6bbc135081524c61ef89309aeb2f0c4de4d419a8225f26b9c14b02821fe26b4c0c91ad135c61e38880845335c41128229105d35c6196822f1011344e12b8d129a0f341c2064d6f8b2e0cf26b6c6ad1629329e1f08ca69a5716346958cc491bb0e3c46e48d987320e4c46c4d6b8d5a07941b74d698366188a6b3c78f04361d7a677c58d042604fc6778d65816a342a6b1c5a304f5358635683728fcf0e641cd87988f471e8c1cb87e6942b28541cc8393140d357e22682ce86a70d4c1e04d5d899e071a6adc35107093566245897a9aaf245448783c71219355661789bc895f104425749c191120f244cc49bd938226f25e1cd271785354e0a088829a93133c6a444af882612ba4f2c3d7079e27926a8c24f04e5353e24183149a9b06cc6154a0d9a9a28341c589d09a9b0e541c689be9a970a6c14a836c9a9313641b94d4781d213641094d4587c20ee2276c54b079e04042764d4387a20f1c48d4d41879e25d23a7c2210e9d34fe2c680e91a7e310414b8b6902be05841094d3f894e12ac2c6829b09b22da40af821281bf059406f4d3d8b0e16346384d3b888a11ea69cc41d084612ba331c86b0aa2198a276c11d09da2db2639c0ff18e534de62f86289a6b083c10680e5167d34c669882129a670aa41bb4d318272093a697c2b907011a0e0af81610419198e33186829a5b111423c4623989203fc3114d2b85720d3a662c4a9198934a6316861703b1349e14d8297070113660b0829b09b210aa692c29d065d348e2a881030741348626c837297872bfc1c3434f869e0e02328c86b0ca22f0a68fc54b020215b4276811c9a3b0fec19a42d595aa2b2c16a8ac887d70fac4984bb1976203e268dc0e9042534662c3858d0a792e365c684029a2f2a9c52581d314e934561288d13839607ba688c1330779343e06d8cd885c328ac54682e1154934361cb839912d913f615584fd087d342e05c813e8ad315a433f4d0981d20842683c135070d341609a840c9a0702e46774d01828a2d5a67fc6630c5533f606480f88bc3165c2f04ccd99e201442568ccc942b28541c78a0c99f70f0c19a4cf9809a05e267bc6ad042533d61f3857899e7044c1274cf180a22cfa677c2470391178e30b85e299db0f84675c34d06d933a6004801100d1339e28480db11dd28a602280430425153e2a78a2705a628a22a7c2d905be2a2219dc31f06750bfe2a782fe99cb02dc1ab4c8385d2011c6414ce3864a2a32352c4350d49138621984e09787022c5e1486b820621aa489c3fb12252c760a88b1c99c30fb42034bb3828a2eca33cc28d0cf1337e1d2831699bb0c1404a8340985f148c6174cdb888a111c2c74c69887631a266bc3e519ad336628481f8867b100c61a833c99af0d3457d4cd583aa28c2669c58d0b16136c5c342c9809e0b22668c139026a04a2667c4830631333622682ca8097012c09f4ccb82aa023c09f4cc989a60722663c1b303b117d624a80870c6218bc2e986550d2617d40504cc5894a10aa605c3db18152cd62d28b349987021c24a833c9983161c2c58578997f169c29e4cbd878a2e9a65dc4f70a8532e624a8c94996f051c08e4cb582a23112659c659052532c61bd84c6995f077c0e34cad899a0d5a655c4cf09fd32a60f4865c994f0d5c1b944e18ad61382652c4c109c5328e00c80d6994309fc0d74c9f8166035a611cc23067527f632a833a8baf00c4272c04500d10bf605981c883cb133c05981e5039106f603f80fd054d06ee1cc89fc819716fc32682fc807b130c2eb8437051a074c06580a909ca138c0a08101037a) (q (ReplayFast.packedGroup 6 0x10dc3e18227158d10de21381cd0042072418e8aef044a34a218ec2530de50996010800f1665095600081cd0786109c0108299053609940e381c90a3239443a282490fb61f342a58dcf0de616c471c82550e0203240a08d1f0b2a2c5c3ea4265852a29c400082650e020fec19287ae84cb0734010800f022e032406b822714a1000639f8a49024e1e2c0f08a7b1492049c647878b03ce09940608701156e078414a8a7100022af41cb87d107da0c743d74001886e2afc26084e30d3e1a6c0008cb2956f05041e1829505320e643e883ed07b20fbc3d787cd0fb6164c68f852b158d0996524873f024e0f0c3c581e703c2030414a829705320a6c620801d04ca1c3c377839904421c2455b8ab907da1d3e18e86fa84cb007414b829b188229bc3a7825104ca2b042958a7a95831fd43b681410c452af614a829705322af41698ac0991f003c64781e1193d32d628c8c50991f0a6c6a54abf853629da539c2d314e52aee14a829705362afc1bd8aba94931cfc5bf474984fe1bca39fc3c3084e008420b8299053613742bb83691cb613fc3a48cb5038e07243a2873f0a96292410a82370de629362cc814b191d292600e873d052e29341bd8a7f01ea2922526c29b150603d45264cb59c6232d272dc1e903c632d2718c427082e0a6c0f484ff003a1cf46a5cd4b06f629da6a5c29714e532d652180f514dd2cce09380d68fe3146410646878d0a1a1a3c9c7ed07961f723c7c3730aee0dba3c5c021001e035a3c3c36906651c8e24b84950e4639743d54781878a19423bec12706e51de623b82ec8de70a5414c832f0de51dce1f684988de71de4367c29505322b7200bc1a1002d195e2cd8087092a118c59945d5840a05e22cec59d0fd216843f8459d8b3616743f242f1884e105c14a829b06de0bc41b64017833e005a24cc021052a003c14d836f06da13dc06b43eb928e178424c40178346005a178c0d309fd007628b8d26802f39743be878b092a1b3c0438295052e2dec00b87930b2a396c65a8787003a0fac0508bc90ba61dcc34b82f109690fae0a183f50de500763c5879309161de200bc6cf002e0fac3c040178d9e396c3c58e5d0efa1254043878f0f0e16ac00b8bf70cae1754050814317461bca00bc5ab0042005c00e800f05f62f54718478f82a2168405085d10ba619d434b8ba7096a0f0c231878f09e2352a1f5c29905360fac2ab86f307720f9c03b8778883f0a5414b841f05d939762568e5c996b021c0a880a10ba219d45d38cb5128e0f0c3c08c2d0de5397614b829901360d1a72dc0590d9d30b60848c2c960f026c583406d99361ab405c806c9cb308dc28c820f041a039455a858e9c1711dc7054e5787360e644874e55821e01ca729c14707922e32545c02d15150ec6038831886eb0ec41ba4dff9bfe2a52614c3e118512b9615f852315c9394628c8c529b4b36944cd4e4f856e02f458a4e4d87ce01b2476c8ed0436085c4814d5b8a2e356a725c58d0b0e1512187c095061d392621a842f1525253e2d88e3891db23b4112894e9833152c46046798cf200b460c4e478a32084a722c3a507fd390e1ff83a506e50d4e1a983fe861f0c3c1a14ded8236293a68dcdbb00c930262508d5e8cb7145c1c245bd82023022234c1470792100a1d0c661025a0e82220ce1f1bd90ade2918d1a85270ae470841318ac2093a001c37b08820a3c260813100060adc321867c82631304220843306f614a4149865b0cb216f434d84688233021c31686310bba04c408c80f89813051c1e48b5518120e82582c60f098602a42f885b902d62c12482c6310caa125404389050661390626981ca9c7f09d457a8b5699bf0ddc66f83729c7b065c59f4c21810e30846614e3b8a3a084410981c1048123062018c090745187e0b28085092e2dbc46080a08bf317e430f4e39846e38de28c85449c6b31b47084e338836108c0e48d349c631de43ba80229c5f118c0c440fd8b1a36a4108407981fa01e2716c22b134138ae20d841308f1107e20f841708f138a6210841908f1389e6178cf11a11342e0708d0b18cb146410741bf837e082a31ec43b08920b9423e461181522c14308806b0c7a3192334cc190cd13896678809b0595388e09a8b669c43145c1c04e1f89e613a42154e1987ce309a088c1111c313876358863304f9386e2248c6c8d0f1a1c24646b98b0e161435c4e19821a008a6a2c3071a89385e2508d3a9bdf16ac6f7474582261d1270ac55b0abe10aa709c4a10685384604883448a37111c28d842a9c1f06846784e0d8b5a12ea705c5ad1bd9382602382e700d1381e2d986ba832b022c0ca4e058a32163a165c0510595380e238846b0855202e02c880a859711541654e018a3e0e1a6ffca4703a629c26fec41b082611f26fdc4d30389134626a84d10b1d37e622581789067016441944c9899613242c74df788ee12ea6fac14f17e537ce06680d101252d260458b488937126c0b28b6e9be31454289842a9643053c5904def87de10126f6c5170a7937ae28b86b985721ae409e8344990f11dc6434de9829e0164590cb210141379e23784750aa537962d385789bc712540438b329bc3139c65f4ddf8a2e0e1a1aac355078106f619281bc9bbb16bc2024ddb892e02145e44dd988a2163a6ebc5af081537560af819c995b0ddc656836e9b87053c13e45f5829e) (ReplayFast.packedGroup 6 0x167c5904417813606721f1c157173d0f060d385430a3208ea1c4c0011b8a2c5a1b6c14107aa03d4311432b8386093a178c4ad1a9d0a6e00084f10b12379c65f4299892a076214bc0010b5a11dc5cb4295939e22441e789c48517145422b426b87fe32b2132c3d516690986000855d0ac2380a12dc147028a050c415425982c2158c1274255828a050c3664221829609da0ecc5a3192d069e2d68c708113040463e40218a32084200ec58d0711005e11382310659003e4948bb2800b08bc680400180420a54007829b00020db41b780c1002e0a6c0008295000a0dbc00e80d305e2001400e829705363104000829506da098426e808904d62bd2044c297053600141c18d2701b2140400e8c4101121d7c196876d0366069c0fc408987320a5c14d8005070604d40008d270b0a102c06c801d1882008414a800f0fd21d6c110836d06de137406080890fda13ec06b874104c21da40d98cd9034f186c30a8cc68113000414d8295000a00741b6836f084e105c2b381ed09fd00160008089000a1f440d383f718960bc20d3c00100420a54007829b06da0dbc00bc1ed01ad001600081a7093200141c983910f4a005c20f41a78002069c00283f705e1069e21b8001185a0a5414c829b06da31343aa84dd09e21f743a087ed0a96373c3c9832b0f6d02261c7800105360a541b684dd07321f5c24c84f109ee30b43ed873d0f9a0f1c34f8436800b0e4c3f440018002022400240ad8b4612d2002c74f000a00041c787b6800b00140004089864a0c7c14a829705320a6c3a440058722001400b83ed0112304413280770da5001600283ef07da02241c887a709161e82044c3910f2900161c987130009005e14a8297002d00161f68004802f304438240058d9e1efa000c255003a000400b86ef000a02241cc83fb0e1102261fd870e802f0a5c693829905360e0c09c85890782045c00b83e303b20fb40a082971a4e163414c829b070604f41a381390b120f0409a8585003a1efc3d987ab0f8604042c9854b16ce2f2c3dd86d70e46021c673401787de00741fc80058f6e0e643df4001852e0954693858d05320a6c1c1813d068e04e42c483c101b20074620800107860a2c14a831b002e02242ce8259022e05041ff80ad0fd21f7c3e5846905f619bc5458661000902b60a0811706360a6414d83c105160a541cc87dd0f8e1f9408082fb092a2a2c00286630cd6096c2f38c370e8102263648254802f0a5c12a8d2705360e0c09a8585081a000412a85e3052e349c2c6829905360e0c09e8347027216241e080d9003a0f0c1458295028202243f487df0f960bec54580050cce1984329866f177a100c39985a5002d022606c829505320e643ee87c705f62a2c080814105160014333866b0ca617ac5de80870e5a069c371400582022cec1cf857d015a131c611865f011200122f1c5e304b30a6c00e8427082e0a5412c83990e120ff413684ff0ef9096614b8d270b1a0a6414d8383027a0d1c09c85890782007462083c30fd21c3c3ef87cb029a0ff437d82fb0fea19bc33d864f0cc218cc5de886b0e661db400b82591c7d178e14b829b1c460e0a132c3f10de9095612a87d704ca0e643e843e38e9e0ffa132c3ed0d9e1eba12ac3e30fb609543e883f10ee61c043d7848b0faa304436e425580020f8c1e182950536099437985e309ee1d541b98701018209545a1862b1741178e37981530fb60f0c14a829b0e7a178c3e6869f09ba07440e9837316ae049c31887010bca363a132c3e30fb6098c132873d16fe13743b382670e011d9e0a6859707860a6414d80c91a3e1f343a285e10ecd0f8e1e18295053615dc1fe83ef07c60dcc38087d10f9a03040a38101171a169413486f28eaf30dc6018aee8c3f052402c861e8eab034c27b8b7e8e2736ec389474f852a0a6419746dd80ee1b723a4cadf06f62b6239fcc6f1b851c4e14a82970e0b2dec17746fb829a0ff462287f48ddf0fb41f886fa8d93349c2c28297053634141c146b785f61ada0ecc2970536349c2c2801d18821d7c1cc875b17962e8c1f686c90dde01dc3aa4001852a0a6c00081cd03b2007413287050aee0dca382c427082e0a5414d84ff06e50e7628c854083b300040e68021001e2ccc0ec425585320a6c5c9811d0ece1d143e6411d828a040408e41d984aa085400081cd084e105c5bf84dd0aee13fc38981d904fe1bcc2f187cd0fc21d5c61586190c522e9468087dd07e21c1218ec54b0b3215b20ecc00104aa2dfc26e8577042a1d241ce83c3063a1a7c0ec838f07e21fb2389c215039a0f0c11b86f30bc61a7c0ec83f10e260c741c787ec8e270e3c3ee45e385320a6c3a283e504e50c761e1831c83b31cfc38987e1019204040ec85e3186d1cfe6e7854b0e0a03246948d008d3f1f343ed831d8a96373a12ac001039a0f0c213841704ca2dfc26e857709fe09541c7831d189a0f943ee87ed0a96373c21bc2670de50c761c8838f039a099418e8abb0d3e032421b83ed0e111a7e14b829b14aa0dec5294437853203d4064874f15710c760e6826516fe109c2bb84dd0786008414c829b03921d1421b80c90e0a1c4c2a58dcf063910de14d8299084e073401081c90e8a09945bf84170aee13fc0e3851909ba0f0c21b87090fba1fb43cd81411a3e321c2ca87e4886f07341328b7f0aee137414a829907da)))) (q (q (ReplayFast.packedGroup 6 0x57c210800d071a1f145dd83c3066a0aa4033847b1b310e362d18dc30c62174c0a7815f092a1ad46c98bbe818f00140ac801b084a0e3418c80c6871b0fa419a82a903e909660d0800484ab040c5dd870683eb005420c815f0842003423d80691b3106d60a78d62820706d40af80050b0e067409b8ce1020506e6116846303b106de6ca86b4836b2f54081c0050206068c0cf81a102b22f940da86e500ee1c2a0dac42500360c540db81b503ea01dc2458710836f06e412f81b703eb122c37441b9836e1b6436f86c30d9a1b2c1e682551af62f3a0dbc0770dfa1c0c3788495010e0bec0a789fd179d06d62d583dd0aae2b841dc835f0af1040e00281a10daa00140af8103036a1ee4251819d026e2d9a0dac6f7036e1f0400281590f5212540a186c102c2057c0cf825f0eea1d8c5e98631177e174c217845d0d6a05fc302826f14ba06d439c41b7800a05643d48087033e1dd45d986310ba63012081c15907e2040a0b5c22b1bd1040e08185110f71056604d84ad1ba9040e36a801b084a0c543d48495010e05640818dd50b0e2eb2081c16102be0adc3d6813b027a084c28085890a3224c412787bd0f621d8c2cd80dd0292154408188ee82b31ea424a81570daa05840af875302b2067409d840b07ee312c5ef85910b061f043de8775049e14240a7821d04f634dc3b141598b0e2e8a063c3fb0661003e1fd80d31a65001624c871d001e1bac0a2800502b21c84063873504be16a4137871b0e2a03fc26f82770c5a18c431486170bca18840b5872b07f206dc0dc85790a92155c122872903a60f2455641b989321c5426f816102be13c4398838d0e4e0adc38c823d036629ba0dbc4df02c2057c6c787290aae10dc2bc416b818e1cd40ac83f30e41031e0028159001e1bac25884990e3a159c06382570e3606dc39583d50a9a16645d9862b0d1e05aa0dbc00f0ace031c12b871b0a9a1bac24c871d0b3200140ac84b10b662ecc315868f176e05ae35486870319056600281ad001e056437540c78e6a1bac24c80c682b301dc362400f800a0564395800f078614420acc00f078609c439a83d10e420e5c5e0871e801f097438d827104da1cd438a84df0a9a126438e85930c561a3c5b68731189a0562002c00f000a09c43754159966a1caa002c00f04de1c5406484990e3a1c540a2872f0b46137c13d862d0c2e003c12f871b03ae126438e8715028a1cbc2d184df04f618c42f2800f02c2057c5c981b307861c640ac872b0b5600142c48d77042505660b0815f0c35001624c871d0e2a051439785a309be09ec31885e517260f0c00780050b5615e2007c4990e6a0564375800f018f1c54063872904b209ca063c4990e3a04041e78756801f1cd40ac86eb001e001439782570e3607d40f3816102be031c38c82b7046a178c39340c789321c740a28b570c521884624854d0c561a3c316861d0b461af40db81b901b6115c063811b0d52063430286030a1a170c0b581fa88af126438e814516ae18c42f28b9307860f5c1e787210e520dc41bb834d05521c9c1c8871e83eb126438e814516ae18a43108c490c62179431985a302c2057c0f7845701821cac5c983d7079e1c843948c0b0e4a125462f8501041a1c640fa8a5e801f126438e816102be0854117821b001e1cc20acc15909be09b438a44df8932088c38e41598e6a126438e80050e5e056436284df0e562c741e183c707a21ca43908397071e1c7c39382a919d5137e0ab848b19c21c820acc1590c561a3c31686170e5e1cd4136825d0e36001426f848b0e41137e0aa871509321c741fa872b09f6137c39883fb0c4614543944623878e189430ac2f90661145624c816102be0e3c39382b719ae08ec6e644fb8a9a126438e816102be2d8464883c30e52042409480c10a29056624c871d19261cba002c72f02b213ec002826d0dd5003e3f88718800b056439a84dd09321c7400287290c461852002c4990e3a1cbc0ac84fb0e6a13742d182590e361534002800e8c471ac43198bb2800b096438d854d09321c740a285a307aa0f5c3958721181613dc3928731092a001438c8509043a19fc3148b56800b126438e816102be0adc39385070cfe18a400244fb8e6a137424c871d0852058420c815f0e2a13fc27d872b0b5e313437585930c5218ac310868f0c2a1ca412c83d90e36102c62481b3026a391c38c4615879e0c7227dc7350e2a13740b0815f09f61bac12e871b0a9a164c316862b0c2e18743478b6107860f1c39486150e32186e15b838f0e4d185624c871d044a036c0d98cc71a9a07e406087270a02334461c459389322bbc38e44fb89321c743a3873482b3056413886eb04be09bc2bb85730e361c5420584fb0e5515f61e98bba82b30564395839909e21cc227dc4dd09321c740b0815f044a13ec5d2862d0c2e14561c78cc70e4e0adc38c4159893205640d744fb819213ec38a44998afa164c28a81410c2a1c64129871b093235a230ac27f02c2057c15b87270fe2178e1c987308b3b052402c80f88b27099c375457d84d21cd228ac2630e2912661e183d517be1caa234c14117622e4222bc3d50b2e1ac40b08bb30c62179422b80c103de137418e856d0e52153438d82598226096222bc3d5028e2e446c78cb70e361ca407d8258886f13742788cc70e621c641c682b70e4d109e253819c883f) (ReplayFast.packedGroup 6 0x1c4e2948d908e232e1410944c785b2131a387c00718491c3647f8901078e241a36fc6df07aa0f1c43245c188920b3a263c37b0dfe1704263470b89ee1502384c03101ad1c1e225847a8e0b1bd44e747038a7232a2380c2a905dd1bfe1bd85468dfb0d241b846fb900a1ffc1e388008deb0e3c1cb89c28de71bc445183c711351bc61e483d513d51bbe37089228ddb0fe42788b8086eb0eac1ba46eb8b1a161c25484a509ea1502374c3d1166913d627a84eb07191b9e6788c2e8dcb1b94373847703770e3c0dd46e7871e26ca372c9f9136e11dc4ff46e383a22cb426346e19a8624741e589348dbf219c1e789348dbb0f445dd46db8aae33d236cc5170a81115e08084568daf168425a46c9879e1b2236ac5af18b1013e09b840c8097013c02546d388ea11bc1c646d18d6204a2367c15502510f0623b83c08d9b026401146cb82022c9c364866b01ea2e2a364c101164e33fc68046c799e22c2416541478202051c46046c582a22c02125c24b04e514fe2c685870a7d11361ec840b026a30e2220c44d1bb1000600084408d87000470f46c18002385228dc0010a35044600081108d7f00046f946b180022fd234fc0011bcd1a2e0008dc48d0f00046f8457b8002205a2a9c0011b95149e0008e028a0f000469544fb80023312270c00119a5137e0008c4e89ab00045b444bf8002305a24cc001170d10de0008b52885f00042a9442b80022c32207c00115f90e9e0008afe80470004011438d800210aa0fac51919ed064e26a83a706ad059e1af838082b31a8434584e080cf019c0af8a6480cf056412b8167035a00140b2815900ce064c002816102be09bc13682630ec21dbc38886e91ae61e4415b80ff010a09dc3ec8c330c61064e0b3822b0356137a033c1670356059c0338159032611dc2d684bb09ee34f20c9c00502ca05840af81930e9a1e3415b840e832700140b381ad0b3207d40c986e683eb05640b381ad04da05840af81f5056e0e341c986fe871b0e641c987cf0b660e4c36d807717aa1eb20fac0050b3205943638193810a05aa0b3c159000a0644137826d04c6095c0d781f5000a059c0b2838d042a05840af823f056e064c3ec83930fe5064e0af8161056e10bc2cc82790c5a18a42ee84370a0215ec10980d91b12014c0c985070dfe052c29380f9023629320c9c0050ed61c340a580ff032510de2cc84370fa60e4c3f74437800a125c62f876b07261d92217c78d081f0e4c3bf438d842a00142928dbb09f61d6435f874d0ec21bb43a5875d174216941ea854d092e0e3c3148a4d18be122425f840e83eb00140c8815904c606bc136826f02ca1064210842f08f20e3427d87590e9a1d843a386ec80cf07d40ac84190842019c24c847d09f606b421b44fb82c2057c11a87f0886f056400281650ea21b1c137826300b602143b0874d07e316641158b2080cf005400681ad00cd0566002819102b209fc34383f1086e06bc2d982411a0a188a21bc3f102b209fc6dd824087e3056413f843702be058434382b707e1040e2508102886f056413f84fb0d0e057c0b082b7042a10dc13b86310ba6001434f805906951a7e370838f0db513ee0af81610d0e0adc0d68a2102b2085413f843704ee18bc3498005015a1164232869f09f61e6234fc2d102b2085413f8687048214640d6809f02be058415b86b10d3e1af67248a8d0d6f00b460d46b1864e2cd43f18dc709161faa34fc69f05521ed234fc2a9071e1eb2343c66302b300140b286870e6e0564363869f02fa088c3a68267035609a4376875d0ec2125c03b875317b61d641ea8c948d3f1a1c002816502b21b1c00a800d00ca016451241598d0e00140b281a90e9a1cdc111842f03521d340d6875d0b4609e43178693000a125c0ac468782c2057c3f88687035a38a4217468782be003400a8065156119ee05484c318f5198e13f823a885310a400f81e703d2144232fc3fb1781189601682a08c4705840af8e468a1b1054286461b87961ada056c4970159178e2d88e588b87155c6bf43558b5e2f52195c10b065506fe07081be821b04341aa45938a26378228ac5a51b7d0c3e252830e812700040c880050125144665383768a1b10746a444fb871e1e5a048c0910685137e10a816102be087c118874d0fe21e32251c5171b8d12660af8d9888af0f3c61b41938326171221bc14b029a1e0a1c6c1ad083210846dd847884b3118c25a415988b212d2063c3c91775001600281a3018d040e2d68df6818f040c0028159018e10dc3e287e304b21b840cf8783071a1c1c24582710fd510de0d0819f08ae10dc3c44457886e1b34245879104e201dc3784437864e2eea063c0c7020600140ac815f0f6a1ea43dc84950b42068436a8151033e1dd46e186310c5e174c34986b51b2612d2217caa502be2a040be8a6487e31e0c1c7877e87bb021c59040c7800a067c063425585520bb20dbca751502073c52540c784b2040c0028159018e1b943e487e30f1216940438bbb1b860f0c31883350ba60aa46fa879c818f031c12c8103000a05640db86e10db21b343618bbb092a0f0c5df833508ca0aa436841b784b2031c081800502b2057c12a877b0de21e0c043849504b616845e4877117c62e9c5be867508b217440db4255818e00140ac85a31b860f7437e8255078624121eec259020600140ac80150832)) (q (ReplayFast.packedGroup 6 0x2282421c843072620ea4fbc00b16f127a61bb837307b20d5a4f3c9e708c627dc4bd86c913d1279e4fa89790d92279a4f0c58d042521ae48c838f123909864f0811f1829051e2d68260828b0f240a34089828a022239cc2e910d51bc61e986f0837b00b40de450d8846143239ac55f0e6900e639c80388c27133c657455b85d2386a071c0e31ab504362ad810c8c23074c308403d8c2600f208cc14902311cfe0a1873e8cd300a433447a38f4635d24fec59b173527e65728c2e93d7148c67b49e18e1202c460a49b7846220ba4d9c00915c525964a984230a211ece03387b2876f0edc5404953865e0c64498c3e1066924a60f7827289db05042764925945202e2482c22b044e2402107c20f0d06103a478c7a104e5238e18883130836004459f48b5845608c44ce457b8d0615ea3c0c8b511e223fc480878111f51e3e12f86ad0f1d0c86564832115a51f9e26883848f471f9c3d1408b90ae022c45248e18722262a466c39113b90ebe1d783fe91570e9c1c247b389321eca447c8c502ca25220c9c19306ed1f361cb87cc90d70b5c6848e1a81e328f40788a588edf1dbc2c748658d162d3a42fc0710625205e239838c8f13390c1bb422d849207746644223844608b4196467b82aa028c03080630cf5127e1ec8310893b127424f87888f6310d46d8848c8a7f2d2c51a434f8f620d3c011830b071913d624e849f09ea14fa3ffcb7502e91fd664084ef052d15962d684b70a6609821bac58f09a20dd42b246e78dce0ada3cec07100451d3625d849f0f390a5614a874d112a0f244e44625827201cc2074079805a01e431240b9881e008c09f80b904251d0608887408b03022c2c047f39b4625da3f7c37706e604841d483fe8ea32be43a847ed879a0f244d547cf8f9e23323f5c0331c111ec607187b08fd305f453047e58a7a07a472547e389e237923f0c58518fd1f7e01180af815e02dc1b947dd840608fa3edc1e319551f666cd82408faf08fc3d2878c8fab0aa457947d3846208ac4b647d181e6292a3e7c16512a5159624285648f9b0e3c4d347cb937a1eac23e47c9807218f439c47c7871a1d9c2698d348f8b2c1431b47c389862a9a3e0c31f153d1efe16582c70592311a3dec2b7059630ba3ddc9ab1776258a0c9c19306e51ee628b80ea8f6f28045de88e28f6b362c4ce47b3890e0e323d8c351070515762b0855d0da51d5646c88e0809b112c02687548ed3093c2ae87688f5f132426883728f5b16342c385408f57112470047718b1e2cbc3b847a9819e008a16fca3705be2b223d2c5890f491e9e1ea8d708f4b121c3b343b3816a0eca3d0c56319e51e7624e86c31a791d66008875889db0324276479b860a0d0a3ccc6f3141d1e5e379885711aa0f5c471457580960b322b8c5710ae91e563b3858e8f271624124820e8f232a1c53781d314891e3610882130f17077412047899a32392c27a823a8f070d4c011477f8b4e38123becb7502f11dee102858e8eeb057411f8203027d1dce3a283fe817f02fc011476b8ed6267a3b8c55d07191dbe5e3851f07191db61ea885e842f245410b89548ed70e3c4c847698ac20e322bac5750b1d1d9e290851d07191d960c880050956129c3b1c6c31a311d86242858e8eb714c429b858e8dc7130c3714759803203aa38ac71512d1175622985d48eab05e4358840f027d0ede1db8a4a8ea303ac09f47218d0e10da33dc6b1027d17fe5b5807a8b8f04ec09e80be885f169c21785788b7f1b043a445b99cae0cb2219c11107790ede0ea8aa6815702a405541cb94ae0dac56b418f8d861c82055c07b0b72171a01cc751008a004c008803918d2072c1b2835906ce0f841fd8329076e04546418247031e10cc0558a988867090c14780ab1496299c5548a77088610cc33d40ab949602ac54f418f848e345a055c291048602ac01585bf0bfe063a1dbc75105d62be4052806a8767134c0e341cb8ea21d640528af90ea210ec17583b5002a004463481cb07662c4c27483b70662121429343b788f6106c3aa8330876711f46fe847f088e0cc43aa8b16839710ec175875b08f6111c20e841b08fe0ecc3a88361076a0114009801118d200cc198831918aa0edc5a78b73039611fc292875f94ea2a8c55384c302b11d761db87488eb706b43ac47338722282a1d9c43b05d60ed43a88043002600546418c690766111c3998ddf0a261a1c1988371060e0d5a1dac4b71a750ece3a880430026320c1758c6908760ed425c847f08f6377c20e837106ae0ecc19843b58eb202941da4749890a0c621dac751008601046418749076a0dc23acc2eb00d50ed639183b50b1d1d561db83188e7b351c13d42198432059439e47538d820efa130c2610b1d1d4601982eb00d11d3e08d8aa28e9b0f541e3888e8e9702dc011473988760bac70b80330e711d267008ddf0e651d060388316880f101c202813518b5137e26f80a68e7b06245758ba48e7338446e947378a362f0a39ac34d1a891cce21d82eb08f91cc6049819c809b0134024813e8e5f00c4587472d874e0344668472b828a089467e4729810e12545e44727862a0c4c24283bc8e4b145c2a2472389a23392390c6870a811bce45586f288630a7417642d7808a2f42001c2d70a5210c41bd800313c11c7e20e841508f51c761c789248e3704047294719882a11e238ac38f12c9) (q (ReplayFast.packedGroup 6 0x284c501861b116104e64fd8b4911b5043613680a300c60cf409c8073021a0d4e03383a6821b0cf409c823503ce028c0528751016e2fec1b88dbb04de007c1ff8353021a160c2af80af055618d41c6433d814601840318dbb014a04fc5fd81e7067a019c0888023016e0dc413783fe867b02945c787c11b762fec0f3826f14960ffc3a78aa30de62272146c7c314e908b64ed839313ad05de3f58177022e06f45464177867a05dc146822d03d208ec29b82e9057e2c54266839f0baa37242778d3f0eb517560f4806704e614dc3b280010ac21d6a1cfc06705d20e7a116c28d03d208ec023833d13ee019c0bb853705d2188c0d785d50eb63724125822d04e62d6c09886c28c47302425d439f8e9a06ba19ec177051a14c402380a3014a018c19e823b073e03a458a8623016e008c707810e873f068414680a3073e0cf411d8a6b022e05dc031809f0a621fac1688cf104261e5434a87ae8f2b09c412e85370a620da403386250ec213a436784f30d862d746db8794873f068419e823b02ee36ec03180a50146027c146853105d2011c1688cf1073e05840ff810f16190e7e678872f047614c43f5821301c20e7c27888f119590e7e2bb82730f420ffc18d86bc867b0a3427b8176851b0ba40bb8c8113ce06bc19e825d008e2e0c68c828d047614643f5839f0406065c0908376873f06bc3f58b591ac2084a19ec04713ce0ba40bb8c81035e2e0c68c89ff051a08ec70285910efe146454587eb042a014c139833d03fa093c3d0880305722c541a48d17073e21241e183350de521265728aaf166a021c47d4803812e2c2417c80fb04e61e841b9837706920f0c68b8d53101e0e7c58e88ff1832241a1cfc867126a24043648940867b06bc4fb82e90fd6014c0ce8d31010204f404d833d06362b747218694867b10fc15a8a7b162a27e41a4848705f20ddc61c83c315ca0cf41cf8b21110a26544d1899b0eaf152c0a2439f9006213c42486c910590cf66a9833d1642028436289930b9a220c330839e867b354c3ab8b35104a125419e47579056211c426875710012b965578b2112021b144814aaf90122cd44094a7b86ee29441e18a7b10761b145908976907720fc1c7883a93cf0294051817705d227fc68c828d04761dfc28c87eb034233c43ec827319c6279a535c16103fe19ea4f3c09f022e0b443d747d99a621f160ff8247027d1ebe03c8a8c8b570e3c48c428d82ee0ba46408047051a2e0c0ee81af03220ba43f582d119c639242d58a47152a29c454986478c8e18040c645ab853e14a631b868503190a360bb8dbb014a028c11a82e90fd609bc12b81e704da02bc5968373051a29a4197442980321d44038832f1659043e00c810f027d0a3609f80af06e62bbc3a8417782ee10a45f5817708522f2c2d581a119e22fa45f282e90a520b4412081cd0fd6085465481e703ba0dcc1ec834919c639244f38aaf152629ac5278a79051a00b43e282a2885305dc29482e9008e01945c187eb048208fc0f88215195209b40ee826f085218461f683348853338c724802506ee0f641b9834913ce293c5578a790c222a4a0bbc24104de14a40bb80a3014a018c0d085b7048208fc3f580471952079c0ee86e70f060cbc05784290a221ebc1828d388f5f02bc3d74783847e09040ee86e704da079c65480af06ee064c1358e4300ce1e0a0bbc52905d205dc120823f008e06bc0ee82b70baa067409e8c47168d1dd65ae84408bab12b46af417784821fac023815f0baa33c422a81770342065c4d989f7195209b41378257087e1dd42db8ae5022914a65978047035a2e0c4fb82e90fd60b440d18cf10fc209040e68ca90fb2144425e8aa5154e14a45564b2f847e0ba45978b67026a068c6788b338fc21e32597c241195209b4597439f82020e7a597c047035a2e0c3f583770346090411f826f03ba390c3738add15e504860928121027d27ce1bb89f306e52cb61bb8373161f1fbc1ff834d0ea12c3628c80b8960b150c1af8e20885310a43a58372960313dc1bb400f89ee003a57fc58d0f492bf60e48d3919912bd62ea8bf91b522d742c74aef86fe0bb2572c6c10b1d2b8e2d78e3695c3090411d85af15bf146429e46cf82121b3a56cc247024209ca3d7c7af0a210b4e29c81930a220b4c5a746cf87ca1b3a407c813071e203a564c93d071e24ba55fc227157d043e109810f19352b063b08310957f08ac47c475782021d5a1d2c37306ee337c1d28c9c9403365c50049f387520d5a4efc9df072627ca55ec5a307b928d62418485169e38aa3b1c5430f5a28d23b0c4830ec112a624184a90ec52aee3a48ccf1c092ae63f5803881fb135407e49ab844e08ac47b48d5991231b425480908efb38143be48d391a60e3c46a497f871e25fa3e6c7cd13552ade0598d86955b292c5538d9115192a7e514823a84c3048c1304a998bba1672384c9f717ca1c22545cd190b5e150c4ff8e05047529ee4f6838f13bd29ce11f8d1288cf119c23289a08f0704441df80730f0529666a783150626157c3ad4a55846238b2529c41b082611ea528cd210a2123363e688cc949308ac4d24a3585d23842169c4151a750a9e153863b0d3a0b4c6318a7285a70b4c54e49ff8b12160c29e49e793ce27fa38cc41d0e3128860c98b4e941f00845914a0b89f60d12500c9af08c626b24ffc89f08c6) (ReplayFast.packedGroup 6 0x37c35e8459007e0a8431f863b0d3a02ac6b1888f12ce022c520803d14d902ae31685f7031500fe5388a8916062984147803f0155037e4b589d311261b244e340b99122271436489ce8117252444781890bf207da03cc2dd1549000e03c800302ee32a40d680670a7214c429b82ed006610f403284bb052e12742678a2880f3000c654800302ee14e4298807900c6018405280a303d208ec03380df0172043c312808b09523842045c0030a6e14c403c808b03d208ec03380630146029406f80610172043c312876102ee14e4176843d08560a2c2c587d909e20d941b58cd104e5037e0f4853700c202940518ab50efa080c2b7867b049604fa045c1a100f3000c0bb81af195214e429882ed006610f4032807909d6133c54f407980ca01144fb809300ce037a001c07904820f040bb8079048208ec617800313ee022c6218c4d0e122a2c09982eb13d237bc0c9850d1aa1022e0bb8003035e01e4120810b0072022a085c177000606bc61d8079048208ec61789f713660bb423a846f0a76042c5c182610e1d042e0c9837312ca38141d284a715ba136409c408b93ee043203cc17700f2022c617823e811701e400189f71366019c0bb82350a2e38847058bc31bbe06bc0188033026a04f45778b111876310c137826d084e254c59640798116044425c82eb00f2000c08582d7049e103409a81e7047e38ec4fb89e8849f000c033808b022209bc23982eb00f208fc4fb81e706ee12dc0c98b170a3a09b43d285111c8504460458079000605dc11f89b300ce0bb40198065081e0114599410b8346022e03c800302ee0854045845905d638ac0d78c3b1366042c18a8add108608b44ef8c990679042e4d989528117000c0d78079047e27dc4d98067011600cc032840f0126011471d84fd01bf13540ce408b82ee0bb203cc0df00f2000c11a8525039a0b440d7808b05d607740f3824e8117310c09b85af1a3227fc351819c80f301e423b85ad00ce1d3203cc26f000606bc4fb817700f200e4019876500ca024c0854079800606bc03c89f702ee0bb40f38235032609b45a7815d03362cb203cc355011605dc00180790221093e1468aac822327dc0d7833500720436019806501263464085c0450339022e04580df88ee3202045c1770006079c4fb89b3035e095c1368c3b02ba022c0198964811727dc4d980650126304c0228115033a0ea406f407985521de2001c177000608ec617810d0146029403080630216000c120823b1b76019c28c80790b4e32fc138876105d61cbc3a0813f03fe044203cc003047608541208dbb00ce028c052806100c6042c0d6808b04e629ac08681a10a4a05dc03c80391a320d143af8273024e0f0c1f281391a2e2b243c08b350916250209ccd1710d501e6001823b00c609046dd806701460294030810b035a022c1398a6b022e0434292809f02ee0b441768a350da612f409c8695049e01e40ac8a94849f01e45484139824e044668b8ce310d5043605180a500c2018c0858003048208ec03385190116043465f82eb1801022e3e2808a821b197c139408b821a093c195879c800705dc045823f185e0444045810b014606b40bb813917962fa42c3834506a60d640458177035a028c085811102722fa45e58587068a0d4c3e48aa1154a2a9c0018a9686a70bb4715849e827306b405180a500c6042c045823f034209bc136811100ce01843c181390faa0c9c55141399aa60be410a83c307fe0eb409f840f061a157c50a41118116079c08580a5014606b40bb8d3303ce0ca41768719015e1442086c55d13fd037e2c3858d0fca0bac1b940b7816e29a43a8408b9b7609b4137823503ce018c05280a302ee037c28b8e211bbe02dc0458e110d721f941758b2d19ba0d4a045c17701be377c06c8e210a2e09b413781a1046a36ec08581ad042a04347228aa3187a2b042c88d5300a61e64379808b04f225dc245899e81171bcc31686290bba181c07c87970f32046c0458b3710e504360d6810b034204e40bb80df1c4209bc12b81e71a66145c19482550a760dd206fc26d04de08d46dd81e703ba018c03080a5014605dc03380df1c2212942c685870b161f9436982eb09b610a43a540df9b76019c1368d53046a0684137810b05f2018c03080a5014606b410a8139021a044409f87510eb202dc39383c30abe369413b8b350c5a256446f8a070c3a037a2afc55f0ed6122c3f9455f84ee2cd431886550f6e122c4698bbd13b10446088885e827316342c38b410fc90436033810b014a028c0bb810d0eb2095423a846f0b7e2d3a086c13f00e21d745a782548217028c0bb8341021a090411d80670a32018c05280a3035a0684312810b197e0b5c34f8b4f1a7233ba085c06300c2029405186250cf604fc139810b1caa008a086c26d02ee028c0ee810d047e09bc61782570342079c1a0823f00c6018405280a3035a08540338625027e04442af816315ea16442db8be907862fac09c833d0baa186c1c9898c8c370e4c24589908bab261446589970ca2257a19ec39f12e504e613c85d504f218a430386310c96186c09c83930679186e13c86290c0e18b42fb80531c5e186c5a4848b1409186e24588e48bab18bc34986290c0e08b44ef89fd1692235a2afc23f035a157c10984af0b0a1c8c15583728abf08fc4f087d6873f0e4c4bd433d9432))))) (q (q (q (ReplayFast.packedGroup 6 0xfe103828d034633c416a82c9021a0eac4de89431b6600fa164c5ad1c962d8c70287fe851b05ec103c20706fe11dc238846b051a0b7c003841b05ba0a3620682c906fe11dc10385b3034606ac678854f051910361bf82070b66103409a802106fe0b2410381ab06aa338c59142c986fe11ac2388477040e0b2416f8007082e106e0d18b3e882f0b2416ec20705ba0dfa16fc35505650b760d5847708d611c42d9840d026a00840998ba3080a019c1aa8def031e0d9c1b282b30846002c68981c705b90b261bf846b040e16cc03381a3096e103409a82c9167e2dc400985191c0a3194628814709ae078c0e442c986fe081c2d9840d026a00840d18477035a0d5416f8db305910f063d5838d0a361f9a1bfc2070b6610141ec83ed081a04dc25b81a315620434678834511c60dfc1b382ef0a9e2b7401f437f840e16cc20283d9081a068c55883ed096e04dc678834511c606ac1bf8db501ea03dc18f8a1c87670eb41bf43af845626da1d6c0f501ee287a1d4ca3103a2288a16ec13104e50b2641982dc840f068c10382c9075a11c41d482b3000e2f4455843a9834606ac10383ad09720ea4146854f19e23672146cb95051a26aa1d4c0670346081c16483ad08e211ac25c818f05be2ac45b8810d0a321f343b08ac685bb1f3c51942c985ba12dc25c81a3059211ac1e0836b1b9a105a164c2dd040e0b2421d83610c7a11f4223838113790b2610381ab03460ea42a787d3137a0de408682c88753068c1d442dd878212e425b843b075e11ac033818f0346106c1d783c109720b742a0836506610b761d7846b078210ec16e43af878210ec103847d088e18f425b84b9075e1f2c4de8d550b720ecc1c0835f1a2d0ebe1e08207056206ac1d740b981720a5459a43af887611f4223863d18ee0ebc4de8d5500320e041af8a728783019c1e0847108d612e40c784b703460cbc20dc485082f38140ba8ab08783081c0d183ad875a26f21d7c47d088e11243d14207834611dc0d58a810cda389c1d584770faa081c07b83271479081e23b81ab0faa005c0d184b9096e11b403384730cda1f1c1b38365040e1d84558820903dd081e23b81ab002e019c137831b034612e425b846d08e619b43e384230356068c0d68ab103de2cfc136820700921ecc0ae83af027d0eb60868ab08757068c17783a999e22ac21d2c31f15990dfe51b837581e6295a1a9c36517bd0a5e165829686570dac3c3432395d20dec57642dd8b12144c3d942d38f5a10e469d42cd868a02645e842c98a7e10d45128a5f14fe00a461f8546858f10ec5c242a78ece084214bcd09058e0b242288210851f12b420b428d8a321c2a145c059107d09863b3820c849f34d45b8424799e20bba0fbc0590292195a0fac0d50f5107ae1e38c450d8a19bc0968661164d077e113822b043e239a0bbc4fb012105ce070802082732f440098e32822b2bdc67c8dde82230f3c423410f962a2bdc1c0838308a633e2086ce2702e633c40ba80e71c01042e6b281c881bf34343da40b7816e1f3206cc4fb067d02de16888cc80f314441d24039866a0cbc1d58748800700e46548002807f26bc1c989a6807b25b4231896a800700e412081e70072090411f800300d602940518daf19d236b412b803d04da00fc019802309ca249457c8585022a01e41ec8bb480f308fc15b89bc807f00e401e823f000601ac0d6847f007e0adc4de861100f21a545008aab154e29e45278323152501e60018039048200f411f826f007e0adc4de861104da36bc6748079074a2b7203cc06b1b5e33a44de83d9078618440d6847f06e60e941a488d515b60cf44d489b11116052c365403f800601ac01c824104de09b411f8257034202940518daf19d233c43ee8da917f204fc708841b083a04544a987ef183a27a201ec78b0073000c03580a5014636bc6748dad007214c401e803f006207ac2eb8925047500fe0018daf00d6028c0528039007a36ec29b85310a7213740d08ce91b5a085427b84e909e213cc11d8a290dce01a4019807904e61b3c355803f15b6282c52c8add0f9901e65148069006601ac0d086e71b76028c6d78ce91b5a09743d08cad04d60f0c197876115760e3450584410a9202dc03c8a8c816f1c545268704807f1dd4166403d83be184c3e28c9a8073000c03580a5014636bc6748dad007a00e4397811f097d00e601e823b0a32000c03580a51b5e33a46d6803f0fd600e40198cbf00462be451482470d5a2b641b8403f807a08ec001806b034202940518daf19d20dcc05b834d03ea1b9c12e803e816f000c0358dbb007a08ec05280a31b5e33a46d680b7074a036456e813881b307fc28689f3027d02de0d6832f0a22259416984a9083a38d2055c9a3078e2652045c96f12d20f1c4b3403f83fe04fc1238114807b079c137800319d236bc03580a5046a09b46dd80a31b5a00f401f87eb007200cc1598d190046104c7088043062a377c04587c11199022e3e087cc807f0dcc5878b00807b000c6748daf00d6029411a826d014636b401e87eb0066008c0218af91bbe095c08a83e106e202dc198403d8636000c0358dbb19d236bc05281a1046a09b46a98c61039a1494051809f042a0dcc498832f0692077412b8115016e2be409f806901b20dfc012803d15ce0a9c01f403d80d624c418d81a104da31840d6809f00a6) (ReplayFast.packedGroup 6 0x41c18682f9177a103216ac26d110d0aee12a826f002d09560338215003632ec10a801b0a862d8c052806300c20aec271835f08660dac368806300c2346c10a801b1c96138c3f58b6303be1dfc0d08e2704aa0f2c4828bbb0dda1dac154848b157d0aee10a801b03be018c03080a50146342c01181a11c4e150c68d84e906ca0bb415a8cf10fe2008408582d504ba0be46a9833905760c3c3614339878624145dd86ed12fe125419c8c3516a9138e34a8335157d0b5e2c685890b0a001c00582d689bf16242c28b750e210e762d88237073908762d1821d0a1231740da44a580be052c2d184650e79123e059816109be048c64f442d80320024398442985aa2bfc108442588920b9423d43b180360ba46e8404d832e01321a7c59f0a590cee0d6806b007d0bee21d870680ff01fc346848e83a712540e9424d95be08ea075c24d0851013e075804e85af38143dc42d385f6192214fc2f917f507ce11b8e26809f0ae435c804f0689074e0438d670c62195419d40eb857202462c3858d1a0d01c62e082f68037006c174845100e2006c1748c830ab60b140348031035a11fc6e0843914a633a455c87ad19be0242038c07100360ba4641855b058a01a40188025035a11fc2928dc1087210b438f8daf15720294051831b0db216c468981df085229f458f863b0d3a2a1c5378a4503a6318a038c01b03421ce200dc1a900062a0400d80eb05a603ac00d80710a3207ca038c1a105ae085414f87ad1b9a0294621801b01d6019c55c85410b4e16c45918abf041a070413681e1069e1b4c6cf822b00e10d3e3c48486863313dc6da429f803603ac14f82d3835236d214fc01b01d606a427b8abe83e706a459141938d060834267838c81d72ae46714071872e25da00dcab9065e0b4c271829f00c2006c0f98ab9014a028c0d6834f00e238ac1d88319027e00640c980ea861709fc0014193835a38ac38c8be10a2210e43818b9d03c62e141304071869e0b4c271801b053e12940f98ab9014a028c23a846f084a006418580710d861d4433d851d03261da42f180031251109605282d309c60a7c030801b00c62ae40518ccf0e92008c58980ae869f0b4c271829f00c2006c031834f0a7d006e212801b06310a7e0d6829e869f11d4237834e8a7f30bc0d480030cda2a02271c3e115720cd2252cab91a3911163d68d2c83e706a40d082d7000611140e682d306362ae40d6809f03da078419a832f12620d740f982d1053f33a4529831883e72b9c252829f0c6e18fc31d85bb0c1e19642e5869d0a7e07cc5338a63196229720f9c4e314ee2a0c0f98b0b00f5138e26086ff09c614ac53f453f94da2a7437f8aa8894b29f454a852b14e22a3c29f8a88888b2ae405280a30e5e049c19a42d3814606b41a28cdd088a1294169806300c21b8c38a84391a5a1c8c392c06700451c8e00f86c28e2b028c03180a500c22ae40d687631c521f7a371c1a900050b4e22880a3068a06b4169847e8a7f0dec371400188ea0002226c3d9069a113420585891a2108062c782011bf50b0e1618386879b0f3429f4711840a05d2384c2ad006d1bce01a86f188760aca377c35907091bb60d68da48af31b6c3a485788dcf2454488848b12111a1e19286868dc3073413944218842106423d44af895e34ea1ebc1990ef50f4e37083d707a51b86491876d12391b363768c528d971eec44587ed13511b263768dc68cd310d433446bd8a7228821e9c86d07a625022b4c903166a24f2233cb4f08fd00f6233803c896712cc2b446ab82960524415424785ae091a351c7a713811a7e16884b119c61ec45464687863e28ea1a8c01906a222aa06bc11f01ad19ee1fc837689cb24cc1c78940891b1394246465787aa0f4c422465190021ff41e888048c6b099c1368240817f1ac405f44e58dde1b841e2893a87971394379889d115e0f2c45443d787a20f5c43345c18b820bba312c17d1549188e115894c83032a0451581811549063e343854508de063a2e3c19d0b8e1cc2037c06f1415139637884e48c3711dc17b45918a3e1642309c5af0e4901360af804c8bf309bc3c745f18faa26f22eac4930be113f615e84fc8b7f01fc5b2818c81a3002465140cd81a20334011442b8b0a10aa023c2ed05ee011c5c145b9806a0bda272c9e509c9164615f8380812f2d1c04b819c8a7f350443d43cd879a14fc444455f8b4609ec0b5862d025e2a622a4c1970425041e08380728a8f1dcc1394099961233c404c43cd879a0f5c4cc440787060d64203438387020e0c2c28d048a7f0f2c440451d956e294228dc123023e2be2289c32d07262462286c2010492163a27ec095068913ae01180950f35092e09f824b0b1d13964f883cd142113663aa88d911b9135e1f68376867f04dc621409986820cfc04c8ad4849b07fc100824d0b1d025604a86cc849b04fc126810a881f103c10944bf80b2206a25ec7670e210a4e1498896893f118c59c448d8dc2250205dc0bb14d111465af8002888308e4001442b8b1216343b744299aca071a20dcc3b15ee0a3a119c2330005105e1478af7160d1036115823113090b7616e848c8757133c3f8437f826a283a04ec013013a359216fc5ad00ce051c66442dd96360a8a16ac13d0c490b2638a828d872e2382103c97b073225da01fc03f040e0a340d182c919e206ac1d58adb0fa5)) (q (ReplayFast.packedGroup 6 0x5a406b8a4501522ee4150417b8346389a0a6c87b020608bc2cf814d00762d9c09a814b04f618b42fb852502f6116431e818902c600fc11f85230f1905ee01d8b67026a303417b87e10ddd053603e80590ff900ee43d807d0296040c2cf822f04f618c432a87fd009e225c04383790df2227c0e4849517ee3264661845b08be0ad401d8c2f0c8a190c438864d0cfa0bfc10e407d820601f41cc889c80fb06b444f81030a4a2f2c5d785b5114601f443d410383ca040c44f85a1029a05ec34c863306a2086a0bdc20911420794200810302f60e3c44c8397111605340f986f70a2e085444f85a1096a11646e38201166a086e0d4887a841305340f2839711160e3c44c8103113e124424a829283e711d427982ab087d05360f28103113e1ff4450838f1132145c1cb888b080205340bd82150b421bdc02c81f3112e072424a86b5010e21ec2e986c50b621a5c00084b5040211646e341f380b20794081889f11420e3c44c8517072e222c200814d0dee36ac697887106920d3430f889b10aa07ac25685c1114500062088413000105ee0bd887b0206227c0f281f310e2086c64986310cee0e5c4458401029a168445086f7071e226428b826118a6100c100c3c30796156c1a685910d8105ee0f988710206227c0d487fd033e05ea0f9c1e508020534081889f11420e3c1cb8899111630bc58a8c1d1b56394415a83491136225c45183cb0a9612546228d6f074219ba081c1ab03e6225c45082010206222a100c39703c907ce0d687fd010e079443d85a502d50796450889d03ca06b43fe82011116016c10488a305ea225c04381f307e221ea0f9c2f5112e06b43fe82011116016c0a486b5072222642e68607034a21540f9849b10e10bd6100888b0b5e2d9c2508135026e384c35d86f708e20e4444c85170ec20f02104c3ef181908065b3815b10f6303423b81ad0ffa05242d786f70456040c44b81a310aa16ec451859904f618a4303849b10e22b8c56f800306ca186a0f2c8a1113a227c5a8887b0b4608ac1a886310ba6192c6dd87fd00b207246ee83c307de0f64451889b0a9601640b5834b025a21545ff83a283931ff444f85a307ba225a03ec8a100fa07161cd888a80fb052c450822f1ac618a42ca86f90726122444c804f112e12540fb87fd17d20f6444d854b0cfe140c28285ef0b9601f20bdc61f10a905b622c82f482c3110c0b641118b0e163438540fd8ad628fa05ac6fb0222212c1e4884c813b194432b8d7d109901b60f184f100da322c100406d83ca027427884f9099e078c2b9856f02c201b40d680fd04be06840e48013016a114c1538e2b02f5027604e8061040102762bb856f0fc6078c04e81c50aee15cc0f2806d176a26f2100c06d03cb097c0f285f8838b078c58a825f0d5903f60f1809d84be319a036c4cf03c6097c0e2806d0c7608242b9856f04021a8c2c0406d8aee10f426781e304be0724005852102c213ec0368019199e1aac26a8573013a07143568b150026357c35180b504e2101417a80fd05030a040ae46ab86620aca351c5210d3b15bc2b98cdb1679148626781e304be07240e286ad087a340c2bb85730ade058424c863b0402148400582b30412006434e82eb85d62ac234ec1610d761c9c57f4521838a14840b084991c0a0aa423e87e08d2314641c4468d8872336c23d445396ea2cfa0bcc20908a605e40098e408cf7064400284d48cb3363431fc38f0732263a31dc5730ade163a312c43909920e321efc44d0b0a160c2ad415787be04240ab81288c1f16bc36c42a5805a10d41524601842a36d45918519190d178e13381ae8baf08ac4b745c18b4e0a6c2c745bb88ee164c3fa458988fa15bc66d424581fe09122c0c5811501035e06b8a928b031894532455b98720d346d3409d95fa006404e453f82922fca296c28704810b7e25b82de829b05340a0889c8a3f1804631420f8a2e30e20e1c00b0386083a288c8f9123e245c55e880c859b128461d82cc884b10ec2124291806a327a065c2910195093e225824e881701142eb8061170509562058254885710ac455450980b21fda27ec05f1065138e030806489a7130c389448f80b21fea12cc59b04b110365c08cbe86a3052c13e431180160d4200ac01506210db603087008093012471e42c38a3e0b0a19cc14d0d550c5e00d806a827304e45b842dd886a0b72188c00709f90c3e17c8be680df0c5c0378310861b0a5c61742d582962eac39542bb81421abc36b426189e611d42a1425587860cc41e542318462168c2cc89f4846325e42ca897c80ff15ac03f420b839a09020dfcded155504461ea811081cb03941054107970a38ac13040d78fd229f2058c0b101ad03ae0308d88814b078424740618dc60182051c4d301d501860308a8080c71a8c6de406183520954336801700c6058c052822b0462018420681a1119633c45a4860b185e263c06e82d5028231ca030c0a300c2018c55a8e0f068902960528257002d018e12a801704ae018c052c22b0462257a031c2310576095452481a1035a095452a822b1196125c10a866d0a9a165400b8063037e018403380a50146041c348848b1b6a0c3410685010b1a13ac206858102fa12d2186c01703620b541b68ce11169041e0d68a55092e08543368595002e06fc01186210c9e317c280820d036231245988887132e) (q (ReplayFast.packedGroup 6 0x1e204cc087092a19045fb40798b3612d2008c0bb01fa2f44009801116e209a4137825f0876105413882410e1e11c423a89eb038212bc03c8098838302ec1378269048203f45e882710e1e004c21d8b7104be27ac35e40fd84de02ec1348415082603f40af86d3048103f605d80fd0346066423380510aae02ec23f85a7040a15c4134843b04e2101434a83350d9503f613780bb04d208ea05dca8104de1054209815f01760144134826f135502ee369801680a30b4403e82fb05a20c5c168807d08fe169c138854f17e22bdc6788e2500a2333436385170efa156413485711bba0684074847f02ba04fc05d865a80fb0b4407e844b034633c45fc81c100fa2e220e0c0fd03462dc4033869081fb019c16884b701fa07040e3823308e211ac345829f0a4e10bc1c4826f035600fc24383290de20b5c0f2805f146d08ce0e082d104f62ae455841c78b5210e42c480670d162c4a0e0c4b700ce219413f826f048106de0f3824081fb107421184150e4231da07ac1e90c7609ca072c7050dea1cca051c7d11455010e10f88ea808316cc23b82b3097608d424e403181fa28f2010c01b136601040108045006201a2010c043062e0ba40108b51003606bc61d82f1062a067419f8e2a808701040108c6915ba2a045a88db516a20dfc621404180422d44001402198d2338c07a80e5087201a40218045008206dc05185390041028e0338e2b1a5a0b04153823300060a2414380a2836f03d400d89b301ca10e41d88067036e38ac39b8af2836f03d403480410086006c4fb80e5076214e427b84e906a2071c17f81b681cb09440e0833b01ea01a420581e101ca098c5918a8084a307040f3833a83830c2c07a833b003607040d7801b06a601a44fb89b3008a06742c684450af6105468941c1803603d41a9833b076231a40f78285050635941288c2f038227cc609425184a207bc68a8e41082a11121a9c13b026e304a19dc30b01ea0ec41a8833b076d0d461a8891c828f021c24a814686a301a41cc8043065a377c2d540f5861600c60188a8101ea292a176c2a905d904a625387ad09561b0a047c1550276023404780cd0251001e003801102de15ea1a3c19f11a10d061cc89ce859b33c4166433b806201a428d870e864703fc2a688ee863b0604188c70715610bfe0e2870e8473145c27b85b1047215020e8caa3154e06342fe86a0839f1e440e881ce85130a2400142f5976633fc5f342ed87c21202173c3f905361f8a16fc51909ee08d462842d584e6090c2ff41e583ca005a160ce2b0979054e0a98151105d0aee182832e8567019c27a8e0c84c308ac13042ab8ac2121a000c41900010a862cd849e805f08ac252402b805e00aa14fc477062d05a62788168852701b43ed41c38032070a00fc01f062100560098014820f38a4083427b867611fa130c14b0abd07ae0a881ea83ab089416a418f84c2063a0e8c1d103aa290a0e7ca5b158a073c3c842498b2e360211ec29f17cd087602f880a84370f646ee417989ba165422c8179096507ce10a821a82f3140429e416597ca0092088c5171c1616b414d859309de12642c7406182c60a3a006c05907b9002600481f300c213dc0bc82ad022209bc237847705ca00341b88e2101a608745698acb15a2059456b421d818238840338dcd04de098c1188b230a320784012820d1a6a05bc21983cb04920872006c1f306c200320bcc1f306ce0032088c00900c207cc23b8ddd1b7616bc5a88c4306ce04dc1b2811118a2095c0d781ef02f206720f9ccbb00c307cc63483b300c207cc634819f0b620dac6e6839d0ffe2ac20f9c061039716c45b1894f033e1ffc2c0406183960d7c55f823d1c9638345b181cb06d6002452b8ad1076603cc03082e706ca019c5828acb1bba1f8c41d837b0fe608c459083dd010207cc4eb423d83960dac00641cb801208f406083610a860b941b38dcd1c422afc6f281cb15962b44569816586f60592124cbbb0646277211ec543001b31a41d94009801231a437983b28013150c21e836b06be13dc30682b306ca0024006823d04f616c4124427b8a8613c45b182490b0a2afc52b80b70cb6156c39683cb01e628e2124c5450a2e02da11ec543087a0acc005836509e213dc5b18c4d15c60d4c6eb8d5d02663542117c35b0a8d08764bb871b12e9086e6da8cb51645082623688168403110465d41fb805a009c513402b8056291a011c14f0045025627484fb1625008e2cc8e1d063900761d38023012a0b1400e834683e70d042548344834b0c0c06c417582ea069411e406989c601a20f2c02103bd0726266835b06ae0e342418752838b047c091813e82f70f641ef417396ba336a0b4c5a70b8505962b589e2829b163c1248cc8828f054415d4131810a02845bb8bbc82070cbc56e802481af05945b7857f03f502a629787610c4902465128cd5143501f621d854e80cb12dc0338147097237ec0b982de80770f646064025804a22641c98102804b00940e28102804b009444e8399020500965a881030dee21ec0a5859f045e09ec31686310c3a192c01d85b316ce30340998135078600946178091070621c41a48d0f03621134203889b05da348c23983c1026221da012c14d05ce013c64182c100fa21ec081822f0b3e00ec0a5827b0c5a187416886f900060194023802502f621c457b8a091a1e) (ReplayFast.packedGroup 6 0x1c0c0f3836100662a9c033827f009214cc009803100d200ec0f3804900ca14cc01a8ca10e620064207866280d308ec6c4821280cb14cc13f8565071209ca018c03f009a2ae40198049002614cc0f383610e0610ec01a8127023e048c5f78663056e084c0828d8900761cc413885e308ee11ac0728575006215ac5508ab31536131c561403b8e06162c25b84db0cf63282009c5330a76079c55c80350166029401d814d1942066c00981c503fe198a024c1e70cb900ce01f81e706c20134381843b02be112c01982c7171205d40fe820509c22c44225815f03ce012429684b904fe2c5c0e28553049500ce026803f1622112c0af81e70e0610ec024827f0066071401a80b106ce1da42178272809b0134185803e809b00fc0f38663007e3664101803f1b32013426f803303ce09fc033824100ca049c0e28049089e38340478ca080cb00d40f380b104fe0dac65f89ff1aa101360c8836b06ce074201fc03f0302102c2c0403f86c22ae401f8a81154214ac260815906ce2a8a022c0bd0d5a2c9404987c4804f2a340518ab9004e0c2c2c0403f83020014553403b896e12e40a6403384fe077464640278066011403440218c9230d45d3401b864a19e2009c1e10521001e29985710661001600280070d39001600380050872004c18b8ab900420cd423c8b9d00160f8400d82570b6e05ca009c00508720a4c00d80130e0628dc003800501e6295c0f68b9c8037001c00280fc8027001c00287030872041c336400b85521842004c5571c31001e25c81ad00ce12dc2648007041210e40048703007e002c0028bd5065e0be417481a500a6068c0d58339150219b41d788b5185e06ec09884d88017001c3818009007e0ba40d6805300ce12e425b84c90412001421c84590016036456e81a30356091c30080131656303400d8d730206210c116833d04ee0da408c80ef14ad004e0d6805309ba2bcc19c80130a0215541c08387187a13fc1ad813504da0954542401b981a0d6c1c1400b800e00240d5800b19c61802005c009000e1c0c0d18247035612e40d68067096e132410487610a0200fc17489b300a6001426e84591b66002c6b9801316ce04dc1a2803b0625004e57982071a1202ec4f789570432235a005c4b9096e1324002843904e209b427f4009800e1c0c175836509721014003870303460434166816305a2001426c86e50be20c7c0ca400789720014381843908fa09ec223844906ca10140b389bc800b1c0c0028477034614bc003824f062e2ac2003c703000a068c03384390a6a14bc25b846b0ee2189427b813900c9001600982630e06019c003852f0a6a001400580210036063c3b0800906d60eb2004c00901ee1a1a00dc0210e0610e418e400b8e0610e40e3870300ce14bc29a801a8013089c10f88e8800b004c002826304a61c0c13381a900ce001c5b8800b03ca0b440138021001228dc5a580590cd1009e29a852f0e06006e0c7876117f5002e63380670a5e14d438184390636008451b801b08f60874224800b091e12fc53a80770366207200dc18f0ec20e92009c007000a1c0c0d7801b002609b40ef8a3702aa36245f680a71996023403380f3019a295a009c52f0e06314c00281af0036004c01382e503f6027c003870309ee077c6d982d4804f13dc297870318a6001c0ef8013000a06bc1398703003628dc6dd809f0a5e14d4274836d00ce1b4c3b0822f04862f5c1e58acf004e0c7c2ff403980ce1572009c005035e001c5b8843908f6294c38f8421009a11242978439076a18ec27b81df0026097401c401380361c0c51b852f0c7614d41398b29002603cc52b836306d20e045da8321016d013621c847b089214bc1da863b0a6a1a3400281af0036001c5b887031c2213dc0ef8a37007209745948375065603443a440398e06006c51b84f70a6a05cc13981170d9e0dac0de8b4a80271c0c21c800900de0e92005c70305b22b2a003c7030a6a14bc002800708de34d434184cf0da613dc3b08439001606bc0bb80390036004a01ccafd0272038410840139a6a133c681806d0d0606bc6dd8e2703860aac12e81c90e8a004c6788b3f06da1c3c1ff83cb04d6002407883a4802703ac108400b8a5e1c0c69a84cf0016084409a813d04a6042a005c52f0e06094c09c400789ee14bc38184390e0e084407087f10a6a0ed40a640058a5e1c0c21c8013000e00143838b590421001e33d819907550016009846f00721c0c2978007012e00840548005041a2c640248199068601c2002c19f0a6a10e42978191000a11bc0e080390e06133c0f186d30cf6053468182ab001600646b582730852049402640a98e06004c04b802106d60eca04bc2a908de0cbc01cc191000a14bc29a8703087202a43b081990325004e0c880050e060794009855d012d004e38181a10322001421c801313662ae46e08021187600e404bc1291625004e21c852f032200140f2846f038214d40cf8097033237e408a8b13099202a400986c106ae37e42378cf900921c0c27b81df05fe09cc090836f12720e94004409783ca1c0c0cf84390a5e0644002846f038213dc361812918ce0a3c213813d0466025c12882830d7e09ca141c7090b8d09461af82ee846714bc381838506c60eca0f2c7030872071e18b83108383139c33d843681fb098c5ce40bb869e1a9c63c4079892a)))) (q (q (ReplayFast.packedGroup 6 0xd2417c80871caa00744b841158bb62d0c072817b12ea115c0b24111856a05b2072c0e50356032c4bb8151022a25c435a85d10cea368c08889791842051c00982b508b210c2088c0cb073225ec28b8151034e321c08884f712fa08ec6228c1d12e904564bb81150572368a08ac97700a2231c065802912f20e644bd81ab1b46377c28b8dab1c42039c1a48c3d12ea07ac147897d1bf2371a072c977072e258a028c19103750036065897903ee0164006897b028e08c400384f112ee258c1f78050801b003406581ab1bc625e2006c299001a039202dcabf063207ca028c1591bc9009e256812080230454008885b00a2009c1e181150022216c0a1805b0052240c04383ed1202168420186750ba23012013c1e31202009c0e381e1120d071e0e381e3004e0aa4480801110b6016c08a802912060f545e28020804f240408a801110b6050c014890300b6125404388f7004e241c1ea8d6f19720b6c36241e3838e078c1f9890683c7071c005805b0052240c08a801110b6050c2ca872911ed071e08a801110b6014603b88f8802300a448181e3120e004424588f880230144626890103c6071c38680670021072617c8938838f0144626890103ca045402d802912061854010405180b60cdc014832d0392071c1fa8050838f07940e48ba30b06071c57d41e580b60cdc01483fb07ca01420f1c3f707fa240401381e180fa070e1cc832c80fb05643f1405b91f600a40e1805b00fa0d5402dc1bb1202016c2568deb0021016e47b839712020d5447c802912060454003805a83870cb40e181c9873224020e1c8fb065a072402781c283930cb41cd88f6838f0d340e1c39311f901f66f788f900b6240a028c8f91206014402dc48b120d014608a88ff120623e447d82d30c9e19bc65e890107ee01dc42d402791ee04544808007072a0cb2008c38f11f9001e138800704de016c03e83970022303c138839700fa016c003826f07de004603b897713da009c130400780fa0b4427885a70d9a014436483f9002233040908007085a15e2028c6c900a204d6147812080b709c4137807d072e016c09a84f10b4e37bc456888310ce168c2fa8bcf044a22943168b210bba04bc042839101f2215c45380c118760a3c36c8b451a2d01f6137807d09e2169c126854283830164077411188ee04420ddc029024106ce6c180d8835f050467e41ad875228920d5c0590195025621c80948353124439e8081034b058c0ce40a781aa029a0b8c1710241068e26585610215066604285ea80e3016407e40698332048200dc01b00d1019600d806480cf019c03840bf80ce02fa01dc01b0075068600d821c8083019c020419b80360a020a9c01b02a5065603382e68223019c088401d80ce007204ac067012902d600d80b48327006c145418f803614420c0c01b0a1105de00d848e82eb006c19c409d80360272023c01b008d05ce03384ea82d7019c0fa4167803613f20afc01b101d0576033872c82b7019c375415980ce0a6a0aac01b04b504f603386c28273019c358413780ce149a09ac01b1ae504c600d82288253019c283412580ce10da090c01b035d047600d815c8233006c40c411580362022086c01b1025042e033838c820f006c403410580362092081c01b104103f600d883881ef006c41640f180362052077c01b101903b600d87f681d7006c3fc40e580362102070c01b104d036600d882a81a3006c41740cd8036207a065c01b104502f600d88308177006c40840b7803620a2059c01b1079029e1588036811b0ae461e40118e0e0014008404d809a183a044c02908fd01be1a089d4809b0014309400980de224c004804d139609a4129826313a625842f0891080df099c004c04d139600244e3808913a60f1c0374089809a272c4b5800904e236e45dd406f977625aa026c0b300de25ac5f28009009a271a037c06f0012271c62688931bba0fb41f789ad13a601545a8896a80ab0c7c17a404d811201544dc4009801205ec4df808d189a0132046c08d135a029c03b8892811b002404680b39bde274a046c0a7011a25ac2cc8009181626e4054c08702d5023600483d902b6375c037404d87262742004c0a7139600244b5804d13a602341338892811b1e7c1f5825312c10136004826912d500264e5800913a61b7404689ac801309c44e5806717760f0c449857d135a0024498816906620abc15883070099029e00d88368113224c0a083cf020216645d9801b0c6220dc2e980870e7e1ad4076808880ab006c41b814b0b3209f431885d31126192c33b8947139601dc4d680a70142015403a85e5066e302c4e38be7079e047406180ca814f021c04289b9119e302c584830f138d02961548952813f036c285867f098a07e204bc151180e1ad2035c3db184d00b600d806a805300b4009829d19c628ac01484b118e900b60d6802d05a201aa016c02d011f0c94009402d8962023c0168012811f0b74009408d809224c2038c109041e30a409a891280df35e40ad806f0812274a037c9c70b6a01bc5d1889280df27442768263122101b6249860480d3206440983c7102101963fd882110720bd441a404d941a0d34215401b8026027c00d4049853a004a01fc1691101009e013891c806735644d2403192fe260a013c0c9004900665718519000a3142009ca8d004e00fc0268ab90876) (q (ReplayFast.packedGroup 6 0x99c0b683eb030d03960d380fd065a09d402180e502d2307409081a504ca061c03386e901a5039607e832d008609d406580e901a60f1407240fd8732010a074c0cb04ea010c07481870e8e0f2409081ad042a1b32074c0cb04ea010c1388121078e039611581ac81b7010c272839900aa0cb206bcb0900260be41828303053a23041e18ba88133010c2d081510cee174c32a84030d6a330c32483c3091a0b6417c89391aad01c607681870c922182035c39700dd010e038890504a601c400b82691282010c28c810d04ce219c06b821511e6153407f8099010a01aa04cc0991809035e086814304ce219a04ccc1f0b9901c6540809903760644009807105a202b629482a4813304ec086819f0131029624b834b015a05fc5b74099917e021430f8c0511d6174c11b869705420cb2038c90f027611940868071012a00440dd85a3029e2c840d481d8812b09fc5404071921e0174086406b833e22fa019cdef16a237746268355023200441ec80ed006603ba02acdeb0d72000600081288067015405d402180e22694068814100d626740198887128e16840a98021127e232a010c071134a0504035899d0066221c4a386710d1e19bc31083d50b42064404a83e10042257c2f0854d048a0634244851f0ad9008603889a500d62674019888707aa03440a08bd917ae261417c8020812b03440358033110e01dc072403380e2050401983e9021201ac4ce809507760d344c7838b013102561f4810900d60c2432c815d169901c604a806b133a01c41c7898e80e303ec03883e70aae01ac4ce815301a205041a683b905f20c044c28087092a308c06d8b1512a1026649c896c812b01c4035899d1c9a0d3431f407180d60394138888700ee0342035cbe5110e0344035807712f501ae035895f07b6025403880fb01fe0ef4443815706c20cd2038c0d1029205046058985092a021c04c8c2301ba01c204cc09507b60be41df813319c102562c18bd480e305ec4c7406b84be01c4089856307b601ac1df407181a225ec12e8077110d01ae17c8141134a16540688c0b060e261404c8c0b0ac601ac052803c805300a407485d6805303f400480e912de06d431885d30c5a17dc0a480710d6a26ec04a89d51c5e058c014409580e2025406b8235122a01bc4e785af01fa0024074896f036a18c42f28ba31bba22541e181d5025630da06bc0fd001203a44b781b50c62174c0a480710d6a26ec31486070c5a18744aa80db01ae106c46840e980de2d444e74095805a01c451b406f80e201bc0f185b10dea145c11c81e5042a085c36c8545061a03a46b68793012907960168a37001203f40f1806f046e255430f834683c7175c4b7806f005a01c40f18a3680df100403741e383c6038c00485a101fa052410a8b35174a2c8404b83c30c5a04bc04289bb0bba234407c80c1023622546688ddf041e0b0c16289c9078a26c40f2837706660c0c09e41e5895a0ac40b941e3871e270a09ac19d037500a6014813480d300a40344171805205c2004c0290011078601486e6838f00a4212418f8052063a01ec029007906b60148568815700a405541ab80521c7a0d3c0291591069601488ec833300a428a4187805221a20b6c02911e903de01480f681e300a40784165805222120a6c029125d050601489a0827700a449e41378052266a090c029128904560148742820300a44c640d38052247a067c0291345032e0148936818724541548922816b12442b8409f8882150a049c4f10819020e09d8d5080b7020c050404d852a017405a404180b20462013c02d146d00760e682fd035900360728def003a25cc006839f189a0392006c0e500b60094065802712e201640a486b5012625f4065802712e2021c00e897301ba01640a480e50eee173c2e685dd0c3a16741c981af018625ec008804105be25e4118800d1296125422e84610a1e027c615832318f5009e014802701ca032c00e897301260e4c4bd8c4d004a377406e805902921b5417c805b009a0f644be897502022f9c332866b0bba06640d788c700220b7c20d4093803a25cc1c88962809b0fbc03e401d822a25e400e809312f5007606580cf004a05040698963022a01744bc80e5003a30bc15a8c2112e2001c1188ddb118e026c2568465033a058c090853f025e01340c485fb0bbe06bc16f8010809b0854026412188ca173c2fb8186822b034c0658963003a148c07285b3022a30bc15a812112e20a5c16587bd010e08d4727853f0b9a193c490814c824303a432d85b30942381c70284d1026e121436a411581a6258c1cd897a81a700740728b15069230bc15a804f12e2033c01280cb02f637bc4ba897d1b0a199c3298cc312f230341ac869e8127039404980ca819f2f94072409383ee0e6c4b1804f12e100764a580e5019605ec4ba81ab1646052406d8093003a034c46381150b9e173430e812112fa25d40678024824331345d183e312f6161c09d81a51399045659180cb1296036c072817b035605244ba80d3118e032c20d86b512e1034e0428be5004a04042f685e90c12187406b40cf8202032c33085c517ce021c17c841712e1007606d80cb0292030407c85d90c0e186406b801d118d024e6f780e4803b032c0a480c101f2176433080e502f625d44be81150022034c06a80cf004a0f34049810108d236145f385c512ba) (ReplayFast.packedGroup 6 0x2f7458484351326285c17c8be70cce19ac03a85d10bce2c7c02b80c51771007e005803d02aa036400a8969026e0084003899f0b2a1ca44c18ddb1192122c006802d051a029c28b801f095a30ec1628172802b002c01e80d9004200544cf801b80ee009200ac01b0002002c09b8595004200f400a80d91306021c24a815500b2301461085d3056a122c34b800d096a116427b82a9013e0bca00dc01b039a002c4828a80803708540e6800b01b200544c18087007a055409b80590192301411d8c210b9e0ad42ee8c2f01f203744c54015807a002c09b80d9002a00044828059150208ec00d899f091600346d5898b01ba06bc2ed8b4308ae0bb44c9401b801600f401081b300f90056005801b1502188c6d580148037002c01e8117023a0364001804f004213dc15480a705760bbc15e81bb0e4a026c0574015804213dc005826f133e04dc10a815b091600341548015057605ac28e801a807b002c01e888304e2267c09b865f00a500f60058137110609c44cf859501b2052402c8969059211943948ddb1306232401e821504da08ec61782b5051e058c0c485fb0c4e06f4171403d80160364441802d00b228dc13689048043002c0208021007a0e6406c81f7130500f6010803d0016017445a83931502262c6d5823e80bb0e64010c00b02ea010401e899d01a2016402e800d00c2261401081ba80c3034404386b50d8a17341e1864f03921922010c00b007a01040ba80d100b201740068021132e26742d08be11612197c4d282f90eae221a02ec021132e26742d080d1197a0f14337893f0d8a1984465812d010e261458482f9179a2ff44d2825f12bd012e58481ba8083002c0a08399026d00f606f800b807a002c02f8059020500f601e8355001a010403b8def017a0034245804a808300f40258c4d001a37bc02040538916003201ec053001600f40448a2e80b706ec034817107ae068c07a4053801600b2025c04b06aa31340b280f7009f01dc006404b801600241cd8140806702dc4c080591841002e019800b001900ce5f28def0096010c2458032809703dc03b816480870594020c48b111100ce03b80bc805f0aa4498402784da0002012c1950019008e02582ce803707bc0e78000803309bc000401184c6000600080430021000600c80010046002c00d4023805e168c020401b805e006c0198023065a013c01281d3004d013e318802304460cb431786930caa00cc017801904ea01dc0278917031e330c03c80530221013e0008019004600cc03b804f0a25009e196801b003200041c98026804700cc00d80011bde008c43680771245008e017801b0046122c0124023800216bc292862b0d1e18c43258629005e168c01980770e76016c48d854b079e008c6c286a902f213046528bbf0baa1a6a02dc21b000100be00d8033030e016c017807701a5016e0008def02421664020cdc3006500be00c80010036061c6f78121005e032c1ed8ddd065a05ec1c9814c805f18c4325823c804f218c02788608033009c00c80d3006600045f28077030d00660138033000237bc0a7827500320cb41118c79037218b424881e10bee0174717841f02c6020409a4019806600046f7801900ee00bc245886c805f31340004019834200cc00c81b50c62174c31486070c5e1a4c052802704ea22e40c7890900c200ba00cc215000209d400c81de804f08ac000835504ea09040d0802680670004019804100872d44000404182620904540401b97ca00060008041003603b2020c00101ca010c0208011033e041c24b826902320f542458b7d0912119435b80128083010c0e1800100861d1c08c8169018e02ea00dc0ff0036099c008401b800209c408c804317761b7400d80ef00ce057a000c0410376099c02d80010086054407285a104d221b403b8923127e376c5d380c319f5016e020800104d2230a000c0410086039402d871700020cb4231826710a20f544a38c950cde19c42bf868f00da01aa000c04300b601041338851128e19d42e885b102a2016435a8001117501ae12988b280030e5c1c788b7117a00046f5405b84ce01ac04280e5092e010c0a885a11bb6016c305869716de2cdc12c84b502fa21641968237150101ae021815101ca168449f894680b7039402186770caa2e9c4a383c300d6016c36f4041833e0102035c26907a5016e02d893910b9016e17c830100e1010600880f10786010c07f80410792016c0788043079203943a3893b022e0f4c2d08bdd015224aa02dc169000e01f4486404181fe03c41e18041000e016a020c01101ca03c40218041012e0f1c11581b50c62026449580db00d5025e078801101fe0394021822b036a18c404c8927095a0e5c1c78d571bd624b2020c01101e201041e98043030208ac04b8bdd10c1010600880ff01ca03c402181510b42042408681b50c5a17740208b21025e0f0c021838f01f20304668820f12320f44272404180820f440e0410d84560042084c01101fe019c08680e5008605445e783970c6226ac32a8108821b039402181b50c620e5c32a8109071e242a084c0f1078603940218bdd12720be4324871c81ff070c02140fd96c600146e640f18086067c58e801080db18842d0854d1892317c2448b61098601b2074c3f90df9016e138807d10b9015e02b805a81cb010c072801104d2048408a80f104a6))) (q (ReplayFast.packedGroup 6 0x9fc0018007000a012422c8215006e004c0a58ce304ee18b42fb818b00be059c1bb83fb03360052009c01f001a062c26b80128003002c0068089003209fc00380050092116410a8027005e088431685f70316017c00083730692004c26b83e10171004e6718166801b006c024800d05a2014401080ad14f9003613f8003014600bc00980490e062b9c060821508b20b44028800703f600ac08b811f024e097409180290c6a312c34a81f108de05d40068277054618b431b86390bee185c2f98689030a076c0b08163006200cc01186a1153500ae051802b002614cc0608215005e001c110862d0c2e075c0d88475006a00ec028870306ba074201ac47508de14cc0928b4f00721b82015c1b70145004e00d8012802b00ac00a4025839a009400a4033839a1aca018c28f0029005e0e6801680032c040004029839a198a009c00b001f0084540400b801e002c228400f84fe003c08b81bd0025003e00781cd006600f401482e106d60a441b3803513fe024c0588d50805300f4019800b006200a425180930d920d9c67187cc805300f40188028806700cc6cc821502c6001c02f8b99044100ce01e8033005213c400781cd047636640fe8d168053002c0078009005216540e682730336085400381bb047609e46cc862d0c62058c0cb81fd040617dc2f28183027e1e840bb80fb009a30da019c03d0063003c0e68def04e616bc0dd823b15c21d94702850d09e600c2005c27f0006002a015c1cd00560dcc0228040801709fc005400d801a2a52005c2f71b3200fc00781cd0376090411d851903fa080c0058d170a6e00ca020c1cd1bfe010415285670c6e09cc3428c84808337fc19286a4807f028c6d0827f0376001c01f800f039a0854110862d0c2e010406081db03ae13740d8824100fa34644ff8083033901060dd8191007e2bc451683270b7e06fc08d8a1b02fe290201fc03f00820d9c023404184fe01a401f800f039a00f464680410a621d6c1b280f505e6158422a813c8083345c007403f801e073410a827f000e08843168617007e01f402080c103ae076c0d884dd13fe35442dc80b08083003c0e6827f007e198c0fe85191a2e14dc279805a807f09fc01ec20b001f0c2c00081dd03ce07a4007819115e200f418d803f031a180c2e4805900f500fe5188a2f1446191c50d403d842a00041368263000e0884318864b04ae09bc0f481e703ba01240208043007e00f2021c32501e6291a020c2e1146228bc5118a1b09a6289a01fc05906e60ddc1ec80cd06920f0c69180b2807b064c02c809d177500ce1af843d04fe065c034817102de080c264810b055a1d8409c8073017d00c65ad81a2805f079c000402580120cd40938025016a12d2012c2730f4200a4004832f18760be40328649111a2f9c4da40218456001a00fcaeb0441006e0cf8015837602540dd82270021003e13181ba801b01fc548400b8a920712003c02f001a001c005876b0036005402c838f131204041e38ba70d8a19bc09680870cc22f340128030801b003c047800c801f003c1e18021002a006c0a880070332100c33a85d10cde198401780590d6a02844c08987025a007c5e64021801e006c02c80210036015400a81510786001c0cc84030cea17440508085025a00bc1cb806f12ce23142a580d6801f008401780150036001c005800f00aa00b402c803f1479003e017801b000e002c007802d00b2004c51e829d1a3a018a007c00b005e006c003801500420104031803d001e016400380150156006c0a88a81047630bc15a8c2100660f1c4c3404182a20664201866f0cea19842e880590d6a02844c08987025a07245e6403d80c6003c01e403f872e022a017c021007e0f8401780410a2e30742ad823b01f9010600a803f00160b24176897f055200bc000801b02a201641c7822702022a0461081470006315a017c03f0042002c27b8041005e0b22020c3e10a2e30f4676855b038e27fa01fc0150036054400380210016003401f8041019e1dac28b8c3d00b20e5c15a806f18420ae44c3404182a2092433a85d100b20e5c1c780770d6a09b443e887910fe145c046403f802a003400d81510082092433a85d10ce617740108007007e0f940008059071e089c050812f0b3a0304668820f09160402020c001000e002c3b58227183a08ec540403f801a01dc021401b802a006c1c780e08037008400a801b016e0e5c0818007017a145c07b8c3d057e122c00682a919da1cd409e401b802a006c1cb81028037006c075865f000e02f4006848b01ed006e00a83970206005400380bd0016055462286711686152c0cc814505f203dc2de83490cee0f1c010804b020a12545be845903761d9400d80e101c6196c08780e7085a115c392800101aa0804384401b86fa1a02003c015004209c400380eb04de00040b480b701ee1684064871a800f0084138801b007e001c02784f10b4e1b6c0ca89668037008413880150016001c6a9826f04be0004020816500360022020c00709e21684020887912b61c6c03b85510182003407485bc8083168403e819502b20f0c0068ba70cde24fc310864f05a601dc43a885310fa30c4256877f10dd00f61138000804b0be4025401f85f2349400940158016036400a8969026e00f40aa8021000e267c2ca8ddb11921ca44c1848b001a1e1400f80010026) (q (ReplayFast.packedGroup 2 0x1c01681cb04a6012400281ab19c62b9c004805f044e016435b8a7c8013007404840078022000e00780018016003413f800118d6022429980070092116410a80030182052c67182770c5a18c431785f70c2e192c32a8693031606140eb805f02ce058c0d8800900620adc2d187bf0049000e000800b001a) (ReplayFast.packedGroup 0 0x2001c00180171501000e0018001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21163 : (runProg 6 (evenMask 217) (s21163,get4 s21163 0) p21163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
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
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  intro h12 h18 h20 h40 h76 h84 h86 h88 h94 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have u6 := (R (R (R (R (R Z6910 u18 18) u40 40) u70 70) u82 82) u104 104)
  have u21 := (R (R (R (R (R Z7195 u18 18) u40 40) u82 82) u85 85) u104 104)
  have u44 := (R (R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104) u108 108)
  have u54 := (R (R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104) u118 118)
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u17 := (R u49 (R u21 (R u1 Z830 1) 21) 49)
  have u53 := (R u54 (R u49 (R u21 Z2707 21) 49) 54)
  have good : Claims4 f s21163 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1371,Z5834,Z1371,Z1371⟩,Z2454,Z3522⟩,⟨⟨Z300,Z5143,Z300,Z300⟩,⟨(R u94 Z1644 94),(R (R (R (R Z7231 u18 18) u40 40) u82 82) u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R Z2699 u84 84),Z3771⟩,⟨⟨(R u15 Z622 15),Z5538,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1899,Z3018,Z4168⟩,⟨⟨(R u20 Z990 20),Z5727,(R u20 Z990 20),(R u20 Z990 20)⟩,(R (R Z2236 u108 108) u111 111),(R u63 (R (R Z3247 u31 31) u47 47) 63),Z4536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u12 Z1404 12),(R (R Z6748 u18 18) u82 82),(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u113 Z2533 113),Z3589⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5163,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1734 u42 42),(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u127 Z2840 127),Z3854⟩,⟨⟨(R u94 Z707 94),Z5557,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u54 Z1941 54),(R u127 Z3062 127),Z4334⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5750,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R Z2318 u47 47),(R u63 Z3272 63),Z4580⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z7037 u18 18) u82 82),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u49 Z2597 49),Z3642⟩,⟨⟨Z459,Z5429,Z459,Z459⟩,⟨Z1800,Z7597,Z1800,Z1800⟩,(R u49 Z2920 49),Z3939⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5583,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,(R (R Z2025 u104 104) u111 111),(R Z3120 u108 108),Z4408⟩,⟨⟨Z1265,Z5777,Z1265,Z1265⟩,(R Z2347 u111 111),Z3324,Z4618⟩⟩,⟨⟨⟨Z174,Z5107,Z174,Z174⟩,⟨(R u94 Z1536 94),(R (R Z7178 u18 18) u82 82),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u20 Z2660 20),Z3733⟩,⟨⟨(R u79 Z550 79),Z5504,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1834,Z7744,Z1834,Z1834⟩,(R Z2986 u42 42),Z4034⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5669,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u106 Z2171 106),(R u127 Z3165 127),Z4466⟩,⟨⟨(R u94 Z1320 94),Z5805,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u106 Z2379 106),Z3452,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4815,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1382,Z5858,Z1382,Z1382⟩,(R (R Z2503 u108 108) u111 111),Z3540⟩,⟨⟨(R u15 Z318 15),Z5147,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 Z1650 88),(R (R Z7248 u18 18) u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u54 Z2764 54),Z3813⟩,⟨⟨(R u79 Z648 79),Z5542,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1906,(R u63 Z3025 63),Z4176⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5738,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,(R Z2241 u111 111),(R u127 Z3253 127),Z4542⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u12 Z1410 12),(R (R Z6755 u18 18) u82 82),(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u113 Z2538 113),Z3614⟩,⟨⟨(R u1 Z414 1),Z5183,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u106 Z1749 106),(R (R Z7282 u18 18) u82 82),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u127 Z2849 127),Z3866⟩,⟨⟨(R Z719 u70 70),Z5564,(R Z719 u70 70),(R Z719 u70 70)⟩,Z1955,(R u44 Z3085 44),Z4350⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5756,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,Z2328,(R u127 Z3292 127),Z4590⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4895,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1480 94),(R (R Z7044 u18 18) u82 82),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u113 Z2623 113),Z3654⟩,⟨⟨(R u12 Z471 12),Z5460,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1813,(R (R Z7645 u40 40) u104 104),Z1813,Z1813⟩,(R u113 Z2940 113),Z4000⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5598,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,Z2083,Z3124,Z4420⟩,⟨⟨Z1286,Z5782,Z1286,Z1286⟩,Z2352,Z3378,Z4638⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5112,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z7184 u18 18) u82 82),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,Z2668,Z3739⟩,⟨⟨(R u79 Z557 79),Z5512,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1854,(R (R Z7778 u40 40) u104 104),Z1854,Z1854⟩,(R u106 Z2994 106),Z4046⟩,⟨⟨(R u20 Z925 20),Z5713,(R u20 Z925 20),(R u20 Z925 20)⟩,(R u106 Z2181 106),(R u54 Z3182 54),Z4500⟩,⟨⟨(R u94 Z1327 94),Z5809,(R u94 Z1327 94),(R u94 Z1327 94)⟩,Z2383,Z3460,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4821,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1392 u95 95),Z5865,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2525 113),Z3560⟩,⟨⟨(R u79 Z335 79),Z5153,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7253 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2806,Z3826⟩,⟨⟨(R u79 Z659 79),Z5548,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1918,Z3042,Z4186⟩,⟨⟨Z1129,Z5742,Z1129,Z1129⟩,(R u44 (R u12 Z2251 12) 44),Z3264,Z4550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R Z6763 u18 18) u82 82),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,(R u49 Z2543 49),Z3618⟩,⟨⟨(R u65 Z437 65),Z5190,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u106 Z1756 106),(R (R Z7336 u40 40) u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2859,Z3879⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5575,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,(R (R (R Z1974 u70 70) u104 104) u118 118),Z3101,Z4362⟩,⟨⟨Z1235,Z5760,Z1235,Z1235⟩,Z2338,(R u127 Z3297 127),Z4602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5088,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1527 94),Z7095,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u113 Z2634 113),Z3682⟩,⟨⟨(R u106 Z503 106),Z5472,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1818,(R (R Z7667 u40 40) u104 104),Z1818,Z1818⟩,(R u113 Z2952 113),Z4010⟩,⟨⟨(R u15 Z767 15),Z5606,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u106 Z2113 106),(R u63 Z3140 63),Z4430⟩,⟨⟨Z1292,Z5786,Z1292,Z1292⟩,Z2362,Z3395,Z4680⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5118,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z7217 u18 18) u82 82),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2684,Z3759⟩,⟨⟨(R u12 Z579 12),Z5521,(R u12 Z579 12),(R u12 Z579 12)⟩,(R Z1867 u104 104),(R u106 Z3003 106),Z4146⟩,⟨⟨Z961,Z5717,Z961,Z961⟩,(R (R u106 Z2185 106) u108 108),(R u94 Z3213 94),Z4514⟩,⟨⟨Z1341,Z5813,Z1341,Z1341⟩,(R u106 Z2387 106),Z3467,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1399 20),Z5872,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u113 Z2529 113),Z3572⟩,⟨⟨(R u79 Z344 79),Z5159,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7259 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2824 63),Z3832⟩,⟨⟨(R u6 Z676 6),Z5553,(R u6 Z676 6),(R u6 Z676 6)⟩,Z1923,(R u127 Z3051 127),Z4318⟩,⟨⟨(R u88 Z1162 88),Z5746,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u44 (R u12 Z2261 12) 44),(R u63 Z3268 63),Z4574⟩⟩,⟨⟨⟨Z88,Z4867,Z88,Z88⟩,⟨Z1433,Z6825,Z1433,Z1433⟩,(R u113 Z2569 113),Z3635⟩,⟨⟨(R u65 Z449 65),Z5422,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1796,Z7570,Z1796,Z1796⟩,(R u88 Z2903 88),Z3885⟩,⟨⟨(R u79 Z747 79),Z5579,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z1998 u40 40) u47 47),Z3112,Z4386⟩,⟨⟨Z1248,Z5765,Z1248,Z1248⟩,(R Z2342 u111 111),Z3317,Z4610⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z5102,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u94 Z1532 94),(R (R Z7154 u40 40) u104 104),(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2647,Z3697⟩,⟨⟨Z512,Z5495,Z512,Z512⟩,⟨(R u44 Z1827 44),Z7733,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2958 113),Z4018⟩,⟨⟨(R u79 Z793 79),Z5647,(R u79 Z793 79),(R u79 Z793 79)⟩,(R u106 Z2167 106),(R u127 Z3154 127),Z4454⟩,⟨⟨(R Z1311 u30 30),Z5792,(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u106 Z2375 106),Z3432,Z4690⟩⟩,⟨⟨⟨(R u6 (R Z269 u5 5) 6),Z5138,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R Z7224 u18 18) u82 82),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,(R Z2695 u84 84),Z3763⟩,⟨⟨(R u12 Z586 12),Z5533,(R u12 Z586 12),(R u12 Z586 12)⟩,Z1871,(R u106 Z3008 106),Z4155⟩,⟨⟨(R Z967 u84 84),Z5722,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2189,(R Z3224 u118 118),Z4520⟩,⟨⟨(R Z1364 u31 31),Z5824,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u106 Z2391 106),Z3512,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4765,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1375,Z5835,Z1375,Z1375⟩,(R (R Z2478 u40 40) u47 47),Z3524⟩,⟨⟨(R u15 Z305 15),Z5144,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z7232 u18 18) u82 82),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,(R u113 Z2738 113),Z3774⟩,⟨⟨(R u15 Z634 15),Z5539,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1900,(R u63 Z3019 63),Z4170⟩,⟨⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z5728,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,(R (R Z2237 u108 108) u111 111),(R u127 Z3248 127),Z4538⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4850,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1405 20),(R (R Z6751 u18 18) u82 82),(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u113 Z2534 113),Z3595⟩,⟨⟨(R u88 Z385 88),Z5164,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1735,(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),Z1735,Z1735⟩,(R u127 Z2841 127),Z3855⟩,⟨⟨(R u94 Z709 94),Z5558,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u6 Z1942 6),(R u127 Z3063 127),Z4336⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5751,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,(R Z2319 u47 47),(R u63 Z3273 63),Z4582⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1447,(R (R Z7040 u18 18) u82 82),Z1447,Z1447⟩,(R u49 Z2610 49),Z3644⟩,⟨⟨(R u12 Z460 12),Z5430,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1808,(R (R Z7614 u40 40) u104 104),Z1808,Z1808⟩,(R u49 Z2921 49),Z3978⟩,⟨⟨(R u15 Z760 15),Z5584,(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R Z2027 u104 104) u111 111),(R Z3121 u108 108),Z4411⟩,⟨⟨Z1273,Z5778,Z1273,Z1273⟩,Z2348,Z3325,Z4620⟩⟩,⟨⟨⟨Z180,Z5109,Z180,Z180⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z7179 u18 18) u82 82),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,(R u20 Z2665 20),Z3735⟩,⟨⟨(R u79 Z551 79),Z5505,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1841 u40 40),(R (R Z7750 u40 40) u104 104),(R Z1841 u40 40),(R Z1841 u40 40)⟩,(R Z2989 u42 42),Z4036⟩,⟨⟨Z917,Z5708,Z917,Z917⟩,(R u106 Z2172 106),(R u127 Z3166 127),Z4478⟩,⟨⟨(R u94 Z1321 94),Z5806,(R u94 Z1321 94),(R u94 Z1321 94)⟩,(R u106 Z2380 106),Z3454,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1388 u95 95),Z5859,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R (R Z2504 u104 104) u111 111),Z3542⟩,⟨⟨(R u15 Z320 15),Z5148,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1659,(R (R Z7249 u18 18) u82 82),Z1659,Z1659⟩,(R u54 Z2767 54),Z3814⟩,⟨⟨(R u79 Z656 79),Z5545,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1907,(R u63 Z3031 63),Z4178⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5739,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,(R u44 Z2247 44),(R u127 Z3254 127),Z4544⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4855,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,(R u113 Z2540 113),Z3615⟩,⟨⟨(R u1 Z415 1),Z5186,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u106 Z1752 106),(R (R Z7287 u18 18) u82 82),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u127 Z2850 127),Z3873⟩,⟨⟨(R u15 Z731 15),Z5565,(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z1971 u104 104) u118 118),(R u44 Z3087 44),Z4354⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5757,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,Z2329,(R u127 Z3293 127),Z4592⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4897,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1483 94),(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u113 Z2624 113),Z3658⟩,⟨⟨(R Z484 u42 42),Z5462,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1814,(R (R Z7653 u40 40) u104 104),Z1814,Z1814⟩,(R u113 Z2943 113),Z4002⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5599,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,(R Z2107 u42 42),(R u63 Z3127 63),Z4422⟩,⟨⟨Z1287,Z5783,Z1287,Z1287⟩,Z2356,Z3380,Z4644⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5113,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 Z1542 94),(R (R Z7185 u18 18) u82 82),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2678,Z3741⟩,⟨⟨(R Z562 u76 76),Z5517,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1860,(R (R Z7779 u40 40) u104 104),Z1860,Z1860⟩,Z2995,Z4130⟩,⟨⟨Z937,Z5714,Z937,Z937⟩,(R u106 Z2182 106),(R u54 Z3194 54),Z4506⟩,⟨⟨Z1330,Z5810,Z1330,Z1330⟩,Z2384,Z3463,Z4718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4822,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1393 u95 95),Z5866,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2526 113),Z3561⟩,⟨⟨(R u79 Z340 79),Z5154,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7254 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2811 63),Z3829⟩,⟨⟨(R u79 Z660 79),Z5549,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1919,(R u127 Z3045 127),Z4188⟩,⟨⟨(R u21 Z1141 21),Z5743,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u44 (R u12 Z2252 12) 44),(R u63 Z3265 63),Z4552⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1421,Z6767,Z1421,Z1421⟩,(R u54 (R u49 Z2546 49) 54),Z3619⟩,⟨⟨(R u65 Z440 65),Z5419,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1761,(R (R Z7379 u40 40) u104 104),Z1761,Z1761⟩,(R u54 Z2860 54),Z3880⟩,⟨⟨(R u79 Z742 79),Z5576,(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z1975 u70 70) u118 118),Z3106,Z4364⟩,⟨⟨Z1236,Z5762,Z1236,Z1236⟩,Z2339,(R u127 Z3298 127),Z4604⟩⟩,⟨⟨⟨Z141,Z5091,Z141,Z141⟩,⟨(R u94 (R u86 Z1528 86) 94),Z7098,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R u113 Z2635 113),Z3684⟩,⟨⟨(R u106 Z504 106),Z5475,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u44 Z1820 44),(R (R Z7669 u40 40) u104 104),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2953 113),Z4012⟩,⟨⟨(R u15 Z768 15),Z5608,(R u15 Z768 15),(R u15 Z768 15)⟩,(R u106 Z2116 106),(R u127 Z3151 127),Z4434⟩,⟨⟨Z1298,Z5787,Z1298,Z1298⟩,Z2363,Z3397,Z4682⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5123,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 Z1549 94),(R (R Z7218 u18 18) u82 82),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2685,Z3760⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5528,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R Z1868 u108 108),(R u106 Z3005 106),Z4148⟩,⟨⟨(R Z964 u84 84),Z5719,(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R u106 Z2186 106) u108 108),(R u94 Z3216 94),Z4516⟩,⟨⟨Z1343,Z5814,Z1343,Z1343⟩,Z2388,Z3498,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u12 Z1400 12),(R (R Z6731 u18 18) u82 82),(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u113 Z2530 113),Z3574⟩,⟨⟨(R u79 Z346 79),Z5160,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7261 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z2826 63),Z3842⟩,⟨⟨(R u6 Z689 6),Z5554,(R u6 Z689 6),(R u6 Z689 6)⟩,Z1924,(R u127 Z3056 127),Z4322⟩,⟨⟨(R u88 Z1165 88),Z5747,(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u44 (R u12 Z2262 12) 44),(R u63 Z3269 63),Z4576⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4870,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6840,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u113 Z2570 113),Z3637⟩,⟨⟨(R u65 Z450 65),Z5423,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1797,Z7588,Z1797,Z1797⟩,(R (R Z2906 u104 104) u118 118),Z3886⟩,⟨⟨(R u79 Z748 79),Z5580,(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R Z2001 u40 40) u47 47),Z3115,Z4387⟩,⟨⟨(R Z1259 u17 17),Z5767,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R Z2343 u111 111),Z3318,Z4612⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5104,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u94 Z1533 94),(R (R Z7157 u40 40) u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2652,Z3699⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5496,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1828,(R (R Z7734 u40 40) u104 104),Z1828,Z1828⟩,Z2961,Z4026⟩,⟨⟨(R u79 Z794 79),Z5653,(R u79 Z794 79),(R u79 Z794 79)⟩,(R u106 Z2168 106),(R u127 Z3162 127),Z4456⟩,⟨⟨(R (R Z1314 u18 18) u30 30),Z5794,(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,Z2376,Z3433,Z4692⟩⟩,⟨⟨⟨(R (R u6 (R Z270 u5 5) 6) u22 22),Z5139,(R (R u6 (R Z270 u5 5) 6) u22 22),(R (R u6 (R Z270 u5 5) 6) u22 22)⟩,⟨(R (R Z1629 u30 30) u31 31),(R (R Z7226 u18 18) u82 82),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,(R Z2696 u84 84),Z3764⟩,⟨⟨Z618,Z5534,Z618,Z618⟩,Z1873,(R u106 Z3010 106),Z4156⟩,⟨⟨(R u20 Z978 20),Z5723,(R u20 Z978 20),(R u20 Z978 20)⟩,(R u44 Z2191 44),(R u63 Z3237 63),Z4522⟩,⟨⟨(R Z1366 u31 31),Z5825,(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u106 Z2392 106),Z3514,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4767,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1376,Z5837,Z1376,Z1376⟩,(R (R (R Z2501 u104 104) u108 108) u111 111),Z3525⟩,⟨⟨(R u15 Z308 15),Z5145,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z7234 u18 18) u82 82),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u113 Z2743 113),Z3794⟩,⟨⟨(R u79 Z645 79),Z5540,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1901,(R u63 Z3023 63),Z4172⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z5730,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,(R (R Z2238 u108 108) u111 111),(R u127 Z3249 127),Z4539⟩⟩,⟨⟨⟨Z35,Z4851,Z35,Z35⟩,⟨(R u12 Z1406 12),(R (R Z6752 u18 18) u82 82),(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R u113 Z2536 113),Z3596⟩,⟨⟨(R u88 Z396 88),Z5168,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1736 u42 42),(R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u127 Z2846 127),Z3861⟩,⟨⟨(R u94 Z713 94),Z5560,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u54 (R u6 Z1943 6) 54),Z3071,Z4338⟩,⟨⟨(R u88 Z1217 88),Z5752,(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2326,(R u63 Z3274 63),Z4584⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z7041 u18 18) u82 82),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,(R u113 Z2621 113),Z3645⟩,⟨⟨Z465,Z5454,Z465,Z465⟩,⟨Z1809,(R (R Z7617 u40 40) u104 104),Z1809,Z1809⟩,(R u49 Z2930 49),Z3990⟩,⟨⟨(R u15 Z761 15),Z5585,(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2028 u104 104) u111 111),(R Z3122 u108 108),Z4414⟩,⟨⟨Z1283,Z5779,Z1283,Z1283⟩,Z2350,Z3327,Z4634⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5110,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 Z1539 94),(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u20 Z2666 20),Z3737⟩,⟨⟨(R u79 Z555 79),Z5508,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1847,(R (R Z7751 u40 40) u104 104),Z1847,Z1847⟩,(R Z2990 u42 42),Z4038⟩,⟨⟨(R u20 Z922 20),Z5711,(R u20 Z922 20),(R u20 Z922 20)⟩,(R u106 Z2179 106),Z3175,Z4490⟩,⟨⟨Z1324,Z5807,Z1324,Z1324⟩,(R u106 Z2381 106),Z3456,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1389 u95 95),Z5860,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R (R (R Z2505 u104 104) u108 108) u111 111),Z3543⟩,⟨⟨(R u79 Z328 79),Z5149,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u54 (R (R Z2776 u22 22) u53 53) 54),Z3817⟩,⟨⟨(R u79 Z657 79),Z5546,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1912,(R u63 Z3036 63),Z4182⟩,⟨⟨(R (R (R u21 (R (R Z1046 u5 5) u17 17) 21) u22 22) u53 53),Z5740,(R (R (R u21 (R (R Z1046 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1046 u5 5) u17 17) 21) u22 22) u53 53)⟩,(R u44 Z2248 44),(R u127 Z3257 127),Z4546⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4856,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u20 Z1412 20),(R (R Z6760 u18 18) u82 82),(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2541,Z3616⟩,⟨⟨(R u1 Z426 1),Z5187,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u106 Z1753 106),(R (R Z7289 u18 18) u82 82),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u127 Z2852 127),Z3874⟩,⟨⟨(R u15 Z732 15),Z5572,(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z1972 u70 70) u104 104),Z3093,Z4356⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5758,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,Z2330,(R u127 Z3295 127),Z4598⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4900,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1492,(R (R Z7047 u18 18) u82 82),Z1492,Z1492⟩,(R u113 Z2632 113),Z3665⟩,⟨⟨(R u106 Z492 106),Z5464,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1815,(R (R Z7660 u40 40) u104 104),Z1815,Z1815⟩,(R u113 Z2946 113),Z4006⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5604,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,(R u106 Z2110 106),(R u63 Z3128 63),Z4426⟩,⟨⟨Z1288,Z5784,Z1288,Z1288⟩,Z2357,Z3392,Z4676⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5114,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z7187 u18 18) u82 82),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,Z2679,Z3756⟩,⟨⟨(R u12 Z567 12),Z5518,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7819 u40 40) u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u106 Z2997 106),Z4138⟩,⟨⟨(R Z943 u17 17),Z5715,(R Z943 u17 17),(R Z943 u17 17)⟩,(R (R u106 Z2183 106) u108 108),(R Z3200 u30 30),Z4508⟩,⟨⟨(R u94 Z1333 94),Z5811,(R u94 Z1333 94),(R u94 Z1333 94)⟩,(R u106 Z2385 106),Z3464,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1394,Z5869,Z1394,Z1394⟩,(R u113 Z2527 113),Z3564⟩,⟨⟨(R u79 Z341 79),Z5156,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7256 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z2814 63),Z3830⟩,⟨⟨Z669,Z5550,Z669,Z669⟩,Z1920,(R u127 Z3049 127),Z4314⟩,⟨⟨(R (R Z1154 u24 24) u31 31),Z5744,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R u44 Z2259 44),(R u63 Z3266 63),Z4556⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1424,Z6819,Z1424,Z1424⟩,(R u54 (R u49 Z2547 49) 54),Z3620⟩,⟨⟨(R u65 Z446 65),Z5420,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,(R (R Z7380 u40 40) u104 104),Z1765,Z1765⟩,(R (R Z2884 u24 24) u40 40),Z3881⟩,⟨⟨(R u79 Z743 79),Z5577,(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R (R Z1976 u70 70) u104 104) u118 118),Z3108,Z4366⟩,⟨⟨Z1242,Z5763,Z1242,Z1242⟩,Z2340,(R u127 Z3300 127),Z4606⟩⟩,⟨⟨⟨(R u12 Z146 12),Z5093,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u94 Z1529 94),Z7101,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u113 Z2636 113),Z3686⟩,⟨⟨(R u106 Z505 106),Z5477,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1821,(R (R Z7670 u40 40) u104 104),Z1821,Z1821⟩,(R u113 Z2955 113),Z4014⟩,⟨⟨(R u79 Z786 79),Z5616,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2128,(R u127 Z3152 127),Z4436⟩,⟨⟨Z1304,Z5788,Z1304,Z1304⟩,Z2364,Z3399,Z4684⟩⟩,⟨⟨⟨(R u6 Z258 6),Z5127,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1606,(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),Z1606,Z1606⟩,Z2687,Z3761⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z5529,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,(R (R Z1869 u104 104) u108 108),Z3006,Z4152⟩,⟨⟨(R Z965 u84 84),Z5720,(R Z965 u84 84),(R Z965 u84 84)⟩,(R u106 Z2187 106),(R u94 Z3219 94),Z4518⟩,⟨⟨Z1356,Z5815,Z1356,Z1356⟩,Z2389,Z3508,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1401,Z6740,Z1401,Z1401⟩,(R u113 Z2531 113),Z3575⟩,⟨⟨Z349,Z5161,Z349,Z349⟩,⟨Z1712,(R (R Z7264 u18 18) u82 82),Z1712,Z1712⟩,(R u127 Z2834 127),Z3847⟩,⟨⟨(R Z694 u30 30),Z5555,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u6 Z1931 6),(R u127 Z3057 127),Z4326⟩,⟨⟨(R (R Z1181 u85 85) u95 95),Z5748,(R (R Z1181 u85 85) u95 95),(R (R Z1181 u85 85) u95 95)⟩,Z2295,(R u63 Z3270 63),Z4578⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4871,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1442 u84 84),(R (R Z6865 u40 40) u104 104),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u113 Z2575 113),Z3639⟩,⟨⟨(R u65 Z452 65),Z5425,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1798,Z7589,Z1798,Z1798⟩,Z2912,Z3915⟩,⟨⟨(R u79 Z751 79),Z5581,(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z2002 u40 40) u47 47),(R Z3118 u108 108),Z4400⟩,⟨⟨(R Z1260 u17 17),Z5775,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R Z2344 u111 111),Z3320,Z4614⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5105,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z7175 u18 18) u82 82),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R u20 Z2654 20),Z3703⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5497,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u44 Z1832 44),(R (R Z7741 u40 40) u104 104),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2965,Z4028⟩,⟨⟨(R Z810 u76 76),Z5654,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u106 Z2169 106),(R u127 Z3163 127),Z4458⟩,⟨⟨(R u94 Z1315 94),Z5803,(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2377,Z3434,Z4696⟩⟩,⟨⟨⟨(R (R u6 (R Z271 u5 5) 6) u22 22),Z5140,(R (R u6 (R Z271 u5 5) 6) u22 22),(R (R u6 (R Z271 u5 5) 6) u22 22)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R Z7228 u18 18) u82 82),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,(R Z2697 u84 84),Z3765⟩,⟨⟨(R u15 Z619 15),Z5536,(R u15 Z619 15),(R u15 Z619 15)⟩,(R (R Z1894 u5 5) u53 53),(R u106 Z3011 106),Z4158⟩,⟨⟨(R u20 Z979 20),Z5724,(R u20 Z979 20),(R u20 Z979 20)⟩,(R u44 Z2192 44),(R u63 Z3238 63),Z4524⟩,⟨⟨Z1369,Z5826,Z1369,Z1369⟩,(R u106 Z2393 106),Z3517,Z4759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1381,Z5857,Z1381,Z1381⟩,(R (R (R Z2502 u104 104) u108 108) u111 111),Z3536⟩,⟨⟨(R u15 Z309 15),Z5146,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1649 88),(R (R Z7237 u18 18) u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R (R Z2750 u85 85) u118 118),Z3810⟩,⟨⟨(R u79 Z646 79),Z5541,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1905,(R u63 Z3024 63),Z4174⟩,⟨⟨(R (R u20 (R Z993 u18 18) 20) u24 24),Z5731,(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,(R (R Z2240 u108 108) u111 111),(R u127 Z3250 127),Z4540⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4853,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R (R Z6754 u18 18) u82 82),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,(R u113 Z2537 113),Z3613⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5179,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1737 u42 42),(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u127 Z2847 127),Z3864⟩,⟨⟨(R u94 Z716 94),Z5561,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u54 (R u6 Z1944 6) 54),(R u44 Z3074 44),Z4346⟩,⟨⟨(R u88 Z1218 88),Z5755,(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2327,(R u127 Z3291 127),Z4588⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4894,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1479 94),(R (R Z7043 u18 18) u82 82),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u113 Z2622 113),Z3647⟩,⟨⟨(R u12 Z470 12),Z5455,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1812,Z7644,Z1812,Z1812⟩,(R u49 Z2932 49),Z3998⟩,⟨⟨(R u15 Z762 15),Z5586,(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2029 u111 111),(R Z3123 u108 108),Z4416⟩,⟨⟨Z1285,Z5780,Z1285,Z1285⟩,Z2351,Z3372,Z4636⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5111,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z7182 u18 18) u82 82),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R u20 Z2667 20),Z3738⟩,⟨⟨(R u79 Z556 79),Z5510,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1848,(R (R Z7753 u40 40) u104 104),Z1848,Z1848⟩,Z2992,Z4042⟩,⟨⟨(R u20 Z924 20),Z5712,(R u20 Z924 20),(R u20 Z924 20)⟩,(R u106 Z2180 106),Z3177,Z4492⟩,⟨⟨(R u94 Z1326 94),Z5808,(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2382,Z3458,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1390 u95 95),Z5863,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R (R u49 (R Z2524 u17 17) 49) u53 53),Z3553⟩,⟨⟨(R u79 Z331 79),Z5152,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7251 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u54 (R (R Z2778 u22 22) u53 53) 54),Z3823⟩,⟨⟨(R u79 Z658 79),Z5547,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1913,(R u63 Z3037 63),Z4184⟩,⟨⟨(R (R (R u21 (R (R Z1048 u5 5) u17 17) 21) u22 22) u53 53),Z5741,(R (R (R u21 (R (R Z1048 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1048 u5 5) u17 17) 21) u22 22) u53 53)⟩,(R u44 (R u12 Z2249 12) 44),(R u127 (R (R Z3263 u95 95) u111 111) 127),Z4548⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4857,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u12 Z1413 12),(R (R Z6761 u18 18) u82 82),(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R u54 (R u49 Z2542 49) 54),Z3617⟩,⟨⟨(R u65 Z434 65),Z5189,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u106 Z1755 106),(R (R Z7291 u18 18) u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2855,Z3875⟩,⟨⟨(R u15 Z735 15),Z5574,(R u15 Z735 15),(R u15 Z735 15)⟩,(R (R (R Z1973 u70 70) u104 104) u118 118),Z3099,Z4358⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5759,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,Z2331,(R u127 Z3296 127),Z4600⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4902,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1499 u85 85) u95 95),(R (R Z7050 u18 18) u82 82),(R (R Z1499 u85 85) u95 95),(R (R Z1499 u85 85) u95 95)⟩,(R u113 Z2633 113),Z3680⟩,⟨⟨(R u106 Z495 106),Z5470,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1817,Z7663,Z1817,Z1817⟩,(R u113 Z2947 113),Z4008⟩,⟨⟨(R u15 Z766 15),Z5605,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u106 Z2112 106),(R u63 Z3136 63),Z4428⟩,⟨⟨Z1291,Z5785,Z1291,Z1291⟩,Z2358,Z3394,Z4678⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5116,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z7215 u18 18) u82 82),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,Z2681,Z3758⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5519,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R (R Z1866 u104 104) u108 108),Z3002,Z4140⟩,⟨⟨Z960,Z5716,Z960,Z960⟩,(R (R u106 Z2184 106) u108 108),(R u94 Z3210 94),Z4510⟩,⟨⟨(R Z1338 u82 82),Z5812,(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u106 Z2386 106),Z3465,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u12 Z1397 12),Z5870,(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R u113 Z2528 113),Z3566⟩,⟨⟨(R u79 Z343 79),Z5157,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2815 63),Z3831⟩,⟨⟨Z671,Z5551,Z671,Z671⟩,Z1922,(R u127 Z3050 127),Z4315⟩,⟨⟨(R u88 Z1161 88),Z5745,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u44 (R u12 Z2260 12) 44),(R u63 Z3267 63),Z4566⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4865,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1427,(R (R Z6822 u40 40) u104 104),Z1427,Z1427⟩,(R u49 Z2549 49),Z3632⟩,⟨⟨(R u65 Z447 65),Z5421,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1789,Z7568,Z1789,Z1789⟩,(R u88 Z2892 88),Z3882⟩,⟨⟨(R u79 Z744 79),Z5578,(R u79 Z744 79),(R u79 Z744 79)⟩,Z1977,Z3110,Z4370⟩,⟨⟨Z1247,Z5764,Z1247,Z1247⟩,Z2341,Z3316,Z4608⟩⟩,⟨⟨⟨(R u20 Z147 20),Z5098,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z7111 u40 40) u104 104),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,Z2645,Z3688⟩,⟨⟨(R Z506 u76 76),Z5479,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u44 Z1826 44),(R (R Z7672 u40 40) u104 104),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2956 113),Z4016⟩,⟨⟨(R u79 Z788 79),Z5623,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2135,(R u127 Z3153 127),Z4452⟩,⟨⟨(R (R Z1309 u18 18) u30 30),Z5790,(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,Z2368,Z3420,Z4688⟩⟩,⟨⟨⟨(R u6 Z262 6),Z5129,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R Z7221 u18 18) u82 82),(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,Z2690,Z3762⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z5532,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,(R (R Z1870 u104 104) u108 108),(R u106 Z3007 106),Z4154⟩,⟨⟨(R Z966 u84 84),Z5721,(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R u106 Z2188 106) u108 108),(R u94 Z3222 94),Z4519⟩,⟨⟨(R Z1362 u31 31),Z5816,(R Z1362 u31 31),(R Z1362 u31 31)⟩,Z2390,Z3510,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z6741 u40 40) u104 104),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,(R u113 Z2532 113),Z3577⟩,⟨⟨Z353,Z5162,Z353,Z353⟩,⟨(R Z1733 u42 42),(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u127 Z2837 127),Z3848⟩,⟨⟨(R u94 Z703 94),Z5556,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u54 (R u6 Z1934 6) 54),(R u127 Z3061 127),Z4330⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5749,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R Z2317 u47 47),(R u63 Z3271 63),Z4579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4872,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6868 u40 40) u104 104),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R Z2593 u82 82) u118 118),Z3641⟩,⟨⟨Z455,Z5427,Z455,Z455⟩,⟨Z1799,Z7591,Z1799,Z1799⟩,(R u49 Z2914 49),Z3923⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5582,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R (R Z2024 u104 104) u111 111),Z3119,Z4404⟩,⟨⟨Z1264,Z5776,Z1264,Z1264⟩,(R Z2345 u111 111),Z3321,Z4616⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5106,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z7176 u18 18) u82 82),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,Z2658,Z3706⟩,⟨⟨(R u15 Z531 15),Z5503,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u44 Z1833 44),Z7742,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2978,Z4030⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5661,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2170 106),(R u127 Z3164 127),Z4464⟩,⟨⟨Z1318,Z5804,Z1318,Z1318⟩,Z2378,Z3437,Z4704⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u22 22),Z5142,(R (R u6 (R Z272 u5 5) 6) u22 22),(R (R u6 (R Z272 u5 5) 6) u22 22)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z7229 u18 18) u82 82),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R Z2698 u84 84),Z3767⟩,⟨⟨(R u15 Z621 15),Z5537,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1896 u5 5) u53 53),Z3013,Z4166⟩,⟨⟨(R u20 Z980 20),Z5726,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2230,(R u63 Z3241 63),Z4530⟩,⟨⟨Z1370,Z5833,Z1370,Z1370⟩,Z2398,Z3521,Z4763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21163 ok21163)
