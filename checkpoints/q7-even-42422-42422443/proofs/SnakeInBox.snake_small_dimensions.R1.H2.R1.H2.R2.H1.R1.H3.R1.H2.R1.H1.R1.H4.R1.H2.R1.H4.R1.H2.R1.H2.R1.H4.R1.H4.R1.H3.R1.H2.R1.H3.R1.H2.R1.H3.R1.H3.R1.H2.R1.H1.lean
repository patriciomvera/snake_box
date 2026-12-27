import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s36072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8657969217) (lf 6567671468958578475016) (lf 90117)) (node (lf 778263) (lf 864793393975787578) (lf 9003074047650059616292) (lf 778263)) (node (lf 125907840311429) (lf 105557411659816) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892515) (lf 14966128703) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 3162419) (lf 7453367386077380771848) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 864770297587630096) (lf 7453367412465659838520) (lf 1035927981531652258)) (node (lf 130305886871749) (lf 105559559241772) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 1062972117002059788) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956873) (lf 3539297) (lf 9002839847275296391180) (lf 9731956873)) (node (lf 1466419) (lf 819738698689380376) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 112156629106740) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 1098983323445657636) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410069) (lf 89620398899224) (lf 8117477200926966628372) (lf 3825410069)) (node (lf 35737953443865) (lf 9298239960631389061144) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855771) (lf 1135012667535917120) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 1004411581708681284) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335435) (lf 3350935) (lf 7453151213295266594824) (lf 1335435)) (node (lf 8191210140627507527822) (lf 927853684363739212) (lf 9002893904764476096550) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 105559559241768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443613413) (lf 891787499385962504) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3522875) (lf 8707854069482969071624) (lf 13624270987)) (node (lf 10920940896786378424328) (lf 927820693310439440) (lf 9002956965054864048184) (lf 10920940896786378424328)) (node (lf 1695823) (lf 131948912214060) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416012) (lf 882786897200971796) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5570453523) (lf 3441009) (lf 990868890815528972) (lf 5570453523)) (node (lf 31339638579237) (lf 963853888912785432) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 1135024762163740724) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 1098969576328912934) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 1080953531236483100) (lf 7305658340891777351716) (lf 1269787)) (node (lf 11585104751532957843482) (lf 927827290380206108) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398229021) (lf 9298140910026889052236) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180253) (lf 1098986074036666436) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 9002749773083725561864) (lf 11074084997)) (node (lf 1335331) (lf 119857706909780) (lf 882798992432857130) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1117010363385823272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 1099000913752653832) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098436) (lf 3293511) (lf 6789140486433576091660) (lf 81000834017453136398098436)) (node (lf 8633913991695749628042) (lf 981863889644453904) (lf 945863680867319876) (lf 8633913991695749628042)) (node (lf 16107815116) (lf 95663954493486) (lf 16107815116) (lf 16107815116)) (node (lf 16040943823) (lf 1062954525352886292) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004465157) (lf 3391869) (lf 6789149498030877360148) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 864774697781821464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 991319) (lf 981884780365381686) (lf 991319) (lf 991319)) (node (lf 16577880279) (lf 1099000916034355242) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944730714125) (lf 102265520603180) (lf 7453286336677250744356) (lf 15944730714125)) (node (lf 138551351525532) (lf 927827290783072284) (lf 138551351525532) (lf 138551351525532)) (node (lf 105181121531399715324264476) (lf 981902372551442516) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1056863) (lf 945866978798223434) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 7231925392399170682888) (lf 10134560903)) (node (lf 11074289796) (lf 138549404860512) (lf 7453367409167124955186) (lf 11074289796)) (node (lf 51132458688581) (lf 112155286732844) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133265261412394) (lf 882810539720867852) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5301985295) (lf 3293523) (lf 6789167508031340363788) (lf 5301985295)) (node (lf 11745419407) (lf 702645110390882328) (lf 1098989367538286666) (lf 11745419407)) (node (lf 102158438020456222074355730) (lf 963870381587218484) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974511) (lf 891802892548751396) (lf 1974511) (lf 1974511))) (node (node (lf 3691192343) (lf 89619861766160) (lf 7305739396888977145876) (lf 3691192343)) (node (lf 35737953558581) (lf 83569326850072) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978131) (lf 7896125303430559924288) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775554745) (lf 1099000916571226162) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506840682645) (lf 100066497314868) (lf 8707745998485074772004) (lf 121506840682645)) (node (lf 1441222253865320480) (lf 9150666010240467468316) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1827035) (lf 8855419057754612645974) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 1099000918718709842) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 155659) (lf 17249050817) (lf 7453115184498247565320) (lf 155659)) (node (lf 1319063) (lf 102265520914490) (lf 801732000116785190) (lf 1319063)) (node (lf 125357547602052) (lf 131948911951912) (lf 125357547602052) (lf 125357547602052)) (node (lf 8929278100447367282850) (lf 1004384089891045384) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83572078723204) (lf 3375413) (lf 8117459179931387346952) (lf 83572078723204)) (node (lf 31338833174565) (lf 79171279978512) (lf 8707746009480191049784) (lf 31338833174565)) (node (lf 130305886871693) (lf 927853678659469356) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 860277698713649172) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731940489) (lf 3309923) (lf 882782499758440460) (lf 9731940489)) (node (lf 32439150206995) (lf 963853888912719896) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852433477) (lf 981897974504865844) (lf 7852433477) (lf 7852433477)) (node (lf 16846315699) (lf 1004400584578973734) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462613) (lf 1116999920173121560) (lf 8117513229723985657876) (lf 101715094462613)) (node (lf 106115288719513) (lf 918820090991149084) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675162) (lf 927853679867445324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 945863686705791044) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 872488965) (lf 3293453) (lf 9002677715489687502856) (lf 872488965)) (node (lf 6509830173) (lf 1117004865827602467) (lf 945847188192903206) (lf 6509830173)) (node (lf 860231) (lf 981896874993221672) (lf 860231) (lf 860231)) (node (lf 16443547813) (lf 945830694914506760) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 9003074032256896827400) (lf 7453250302387237781643)) (node (lf 58827831877675) (lf 1080943082922737680) (lf 1062950674377801784) (lf 58827831877675)) (node (lf 12322920488879339913230) (lf 117654187327532) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211051) (lf 909832138022010900) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161191059) (lf 3539313) (lf 9003074034455920082956) (lf 14161191059)) (node (lf 64324987412517) (lf 1116976278525083672) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 131948912312372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136355885498596) (lf 1004403883382341674) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 6107389979) (lf 105564055535656) (lf 8707610890496253411364) (lf 6107389979)) (node (lf 12550758555) (lf 85768349843484) (lf 12550758555) (lf 12550758555)) (node (lf 53332555767837) (lf 9150666036628746534988) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 1004413780866187334) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 7748380183268449107976) (lf 13221601413)) (node (lf 417827) (lf 131952334995540) (lf 9002902914162754109482) (lf 417827)) (node (lf 120410416455883) (lf 131948912312360) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047274537) (lf 860277698176778252) (lf 7047274537) (lf 7047274537))) (node (node (lf 112710479093893) (lf 3260747) (lf 8117306059743079727116) (lf 112710479093893)) (node (lf 59926403915789) (lf 1134986279256752144) (lf 9003002007648207601732) (lf 59926403915789)) (node (lf 16107815056) (lf 918829987132964910) (lf 16107815056) (lf 16107815056)) (node (lf 16040714415) (lf 1099000914557960212) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840616371656237074) (lf 3539325) (lf 765693307493105684) (lf 83418980840616371656237074)) (node (lf 135802102669491) (lf 918817892505059352) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967253) (lf 1135007169977679926) (lf 8120967253) (lf 8120967253)) (node (lf 16577650871) (lf 1004410480989077554) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164982626875818004) (lf 10939433004) (lf 7231952429390097743908) (lf 10478164982626875818004)) (node (lf 532543) (lf 85768350105628) (lf 532543) (lf 532543)) (node (lf 139103053652125) (lf 1135024762163740756) (lf 139103053652125) (lf 139103053652125)) (node (lf 974959) (lf 111057654505546) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3522857) (lf 8117369107938839773192) (lf 13355835527)) (node (lf 1368103) (lf 7084234350616960499728) (lf 8707755013380910923826) (lf 1368103)) (node (lf 51132458688525) (lf 138546787024940) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726059) (lf 1004411577950584844) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3391835) (lf 765688909446594572) (lf 13892706443)) (node (lf 131403384938639) (lf 9297861658262689251352) (lf 1099008059235991656) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 102261024309300) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2105585) (lf 1004413778584485924) (lf 2105585) (lf 2105585))) (node (node (lf 10268893319) (lf 927831143100301328) (lf 828743702276407316) (lf 10268893319)) (node (lf 35737953558569) (lf 8043744270026546003992) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626072694859) (lf 927847081992372288) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315284664) (lf 1004410481391730744) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572181645) (lf 5637570595) (lf 891802893152731172) (lf 121506572181645)) (node (lf 17248559289) (lf 100059182366760) (lf 17248559289) (lf 17248559289)) (node (lf 12987084341976450695200) (lf 1117010363385905238) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 1062972122370768988) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 9002641686692668473352) (lf 1106053)) (node (lf 1269911) (lf 927847087293972544) (lf 7453313359374526644262) (lf 1269911)) (node (lf 56630687948871) (lf 100061195714600) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258181) (lf 1004393985495842824) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3473719) (lf 8117477194329896861704) (lf 2885787659)) (node (lf 57728185999399) (lf 963849490866208784) (lf 8707755016679445807160) (lf 57728185999399)) (node (lf 15906611405) (lf 112156629106732) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091627) (lf 860280997248581652) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805715081) (lf 3178861) (lf 8707754992490189996044) (lf 10805715081)) (node (lf 92487031301390908245950482) (lf 1134990677302935576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 1135020364117164084) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 1004411579695415334) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715094446217) (lf 819744752848519196) (lf 9003001981259928535060) (lf 101715094446217)) (node (lf 105565532897432) (lf 864776894657429532) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332555817045) (lf 1080976068271833164) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 990899676537126980) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 6789140484234552836104) (lf 1409392645)) (node (lf 4362346513) (lf 113260637192270) (lf 6789203553321033809962) (lf 4362346513)) (node (lf 565257) (lf 981897974504865832) (lf 565257) (lf 565257)) (node (lf 7986815079) (lf 1004423672310235144) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 3547567) (lf 7231790286609372577804) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 7527136352371890192400) (lf 891820485338775620) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 1117012562409111596) (lf 16040714439) (lf 16040714439)) (node (lf 7449960527) (lf 945837291984273428) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161240211) (lf 3342709) (lf 6789140490831622602772) (lf 14161240211)) (node (lf 64325255864341) (lf 7896026202248525037592) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 837769591886659638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1004411579963850794) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 117658683621416) (lf 7231889378995314442276) (lf 14698127515)) (node (lf 138001260109979) (lf 837755298235498524) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556749) (lf 113256140800078) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050845) (lf 1004423676470984774) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 9002758780282980319240) (lf 7231862348606289805445)) (node (lf 1466531) (lf 117658683703382) (lf 7231952437086679138354) (lf 1466531)) (node (lf 129207314800843) (lf 819750793317302316) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121032745) (lf 860280996711710732) (lf 8121032745) (lf 8121032745))) (node (node (lf 918820095555379338) (lf 3359055) (lf 6272640659568023879692) (lf 918820095555379338)) (node (lf 1433647) (lf 1080943082923098128) (lf 990900776652734534) (lf 1433647)) (node (lf 47834460741651) (lf 981880382318870574) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323242088) (lf 860285396368900132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657363) (lf 3506559) (lf 7231925398996240449556) (lf 86321931657363)) (node (lf 100617327796375) (lf 9150503878454858579992) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120868889) (lf 927843783457488954) (lf 8120868889) (lf 8120868889)) (node (lf 66528440393785) (lf 1004418177570586674) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86322065875085) (lf 10939531308) (lf 8117396144929766834212) (lf 86322065875085)) (node (lf 1581247) (lf 8043744272225569259548) (lf 1581247) (lf 1581247)) (node (lf 1135028616763637916) (lf 1135026961187029076) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105591) (lf 1062972121162809418) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122313) (lf 3391789) (lf 7231952413996934955016) (lf 1122313)) (node (lf 56628540153895) (lf 702640709391581200) (lf 945853785262669874) (lf 56628540153895)) (node (lf 59928551661581) (lf 100061195714604) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 945832893937762316) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3293533) (lf 9002812825677532119052) (lf 7600842263877932630150)) (node (lf 16174669969) (lf 864774695634141208) (lf 16174669969) (lf 16174669969)) (node (lf 5704933445) (lf 105558753935412) (lf 5704933445) (lf 5704933445)) (node (lf 7852679219) (lf 990896932388569124) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 89619862126608) (lf 7453367392674450538516) (lf 14429642899)) (node (lf 66524279136297) (lf 9298122867041077215256) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 1080969471202066496) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 990893079265796152) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 138546787024931) (lf 8707773020082839044132) (lf 270363)) (node (lf 680003) (lf 5637505064) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1135026961187078234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 134153237332072) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 6567707497755597504520) (lf 1138823)) (node (lf 1237135) (lf 1080969474624847936) (lf 8707691956389057855526) (lf 1237135)) (node (lf 1035945575865442498) (lf 918839882200645672) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693605) (lf 882810539452432392) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 3391803) (lf 8117513223126915891208) (lf 10403029131)) (node (lf 57727112224777) (lf 783705503489703952) (lf 8707773031077955321912) (lf 57727112224777)) (node (lf 121509793800333) (lf 113256140750892) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 801722103908155412) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3422724115) (lf 3342701) (lf 8707773006888699510796) (lf 3422724115)) (node (lf 1089973376620322978) (lf 864774695634239512) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5839151175) (lf 131948912214068) (lf 5839151175) (lf 5839151175)) (node (lf 112434676557187077582389332) (lf 1004423674323501094) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 828750302635278484) (lf 927831143905607708) (lf 6272640672762163413028) (lf 828750302635278484)) (node (lf 136352328261784) (lf 783712102706954268) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398294605) (lf 963882476886474828) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025498824900700) (lf 122608700686404) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 7748371176069194350600) (lf 4630683653)) (node (lf 10805813393) (lf 117658683621460) (lf 828755796904312874) (lf 10805813393)) (node (lf 50033081294923) (lf 131948912214056) (lf 50033081294923) (lf 50033081294923)) (node (lf 6912794663) (lf 1062924286098661384) (lf 6912794663) (lf 6912794663))) (node (node (lf 80999653353768227677749252) (lf 3293509) (lf 9002677717688710758412) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 918813495263854608) (lf 909834883848290372) (lf 837765199679471754)) (node (lf 16174932173) (lf 1117024657037197356) (lf 16174932173) (lf 16174932173)) (node (lf 16175194347) (lf 1004423673115541524) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004465171) (lf 3449251) (lf 8117306064141126238228) (lf 29139004465171)) (node (lf 1499191) (lf 8855274908481676066840) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 9150449851752004452406) (lf 5839167513) (lf 5839167513)) (node (lf 16712130803) (lf 1004423674591936554) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 138549404860456) (lf 9002776810074652622884) (lf 14698111115)) (node (lf 16980074653) (lf 8043699236229295472668) (lf 16980074653) (lf 16980074653)) (node (lf 105181121531399715726983244) (lf 963883576398102606) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980484317) (lf 1062958370959122502) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 765686710423339016) (lf 4764852231)) (node (lf 88253503491431971867082756) (lf 1135026963804553306) (lf 828760194950823986) (lf 88253503491431971867082756)) (node (lf 8634004080183119200394) (lf 95663954444332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 801717705861644300) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3162451) (lf 7305658327697637818380) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 9298275985030361579536) (lf 945866979402203210) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 963865984212058158) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723048) (lf 882810541331480612) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 83572884127876) (lf 113260637044803) (lf 801722104512135188) (lf 83572884127876)) (node (lf 9076653869361651925142) (lf 927825092565123096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991257) (lf 1080966172667183162) (lf 991257) (lf 991257)) (node (lf 66528306077753) (lf 105015306682418) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230797) (lf 138549404860460) (lf 7305793448880598712356) (lf 121506572230797)) (node (lf 1581121) (lf 9298140883638609985564) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 1117024657037197396) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 1004423677276291154) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2751602697) (lf 3359023) (lf 828737105206640648) (lf 2751602697)) (node (lf 88859811084653856798556166) (lf 702640713149677584) (lf 1062947375842918450) (lf 88859811084653856798556166)) (node (lf 14832738507) (lf 102260219002924) (lf 14832738507) (lf 14832738507)) (node (lf 62129722712109) (lf 105012756545548) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1224996691971784716) (lf 3440993) (lf 7748461250260765179916) (lf 1224996691971784716)) (node (lf 16107552912) (lf 83569326489624) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045651) (lf 1080969471201902644) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 90166933577764) (lf 7718199347) (lf 7718199347))) (node (node (lf 7896026202252887867526) (lf 89620398571544) (lf 8707745989688981749780) (lf 7896026202252887867526)) (node (lf 66524816023605) (lf 1080947480969609240) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 963875879816708160) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 1062972119954849848) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 927841589735833654) (lf 990882084955062308) (lf 221207)) (node (lf 1728707) (lf 131948911886376) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 122607492390962) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 5460866824533992112136) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 155653) (lf 8657838145) (lf 6789032397843495747592) (lf 155653)) (node (lf 778255) (lf 927843788759089210) (lf 6789167522324991524902) (lf 778255)) (node (lf 125358017388738) (lf 5637570600) (lf 125358017388738) (lf 125358017388738)) (node (lf 1990891) (lf 630578720997998600) (lf 1990891) (lf 1990891))) (node (node (lf 684626317392527492) (lf 3277107) (lf 882780300735184904) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 918813493921382416) (lf 7748515317645549535288) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1080969471201902636) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 1098983321835044876) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956873) (lf 3162467) (lf 7305793435686459179020) (lf 9731956873)) (node (lf 32439284441139) (lf 864774695634173976) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820741) (lf 1080976068271767604) (lf 6241820741) (lf 6241820741)) (node (lf 16577880275) (lf 1098968476817285156) (lf 16577880275) (lf 16577880275))) (node (node (lf 2214797321) (lf 107212584943640) (lf 909808495569223700) (lf 2214797321)) (node (lf 66524816023593) (lf 9298275989428408090648) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407790235) (lf 927853679062138956) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 909834889686761540) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335443) (lf 3227913) (lf 8117233999950018412552) (lf 1335443)) (node (lf 2214830105) (lf 112155823800355) (lf 8707755006783841157158) (lf 2214830105)) (node (lf 581701) (lf 1116998268757737512) (lf 581701) (lf 581701)) (node (lf 15906676933) (lf 1004411577682149384) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 3350935) (lf 9003001974662858768392) (lf 11476885643)) (node (lf 1400875) (lf 79170474770448) (lf 990893080071340088) (lf 1400875)) (node (lf 43435743043599) (lf 136347495596076) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930598604) (lf 1004410478975811604) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 3457393) (lf 8707854071681992327180) (lf 10134659219)) (node (lf 31339638579221) (lf 981868287690702872) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 119853210615860) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 1099000915765919782) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959660571) (lf 1134996726765027356) (lf 7748380198661611896868) (lf 3959660571)) (node (lf 12550824107) (lf 85767544537116) (lf 12550824107) (lf 12550824107)) (node (lf 68725718605853) (lf 1080976068271931468) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599021) (lf 1098986069003329604) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 6272640657369000624136) (lf 13221568645)) (node (lf 303139) (lf 6443139107) (lf 8707746001783609655338) (lf 303139)) (node (lf 99740291179273090748661770) (lf 1135024762163740712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 860268902083624972) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 3162443) (lf 7231862344203410636812) (lf 112709673787531)) (node (lf 24741897609229) (lf 79171280338960) (lf 9002956971651933814852) (lf 24741897609229)) (node (lf 13826097296) (lf 819750795330633774) (lf 13826097296) (lf 13826097296)) (node (lf 16040943791) (lf 1062930883168428052) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 3416479) (lf 7231871355800711905300) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 8855301930079440338968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 712729) (lf 100062001266742) (lf 712729) (lf 712729)) (node (lf 16577880247) (lf 1004403883919212594) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143888187405) (lf 105564055535660) (lf 801730900605157412) (lf 18143888187405)) (node (lf 138551351525532) (lf 927827291588378652) (lf 138551351525532) (lf 138551351525532)) (node (lf 139103053766861) (lf 117654187327572) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007735) (lf 1004418179181199434) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 7305712368694143107080) (lf 11208302727)) (node (lf 15302172834) (lf 1135039058432458864) (lf 882803390479368242) (lf 15302172834)) (node (lf 59928551710789) (lf 5637570604) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 882782499154460684) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3342675) (lf 7231889365801174908940) (lf 11745239183)) (node (lf 16040452263) (lf 8043483061248158040088) (lf 9003074068540780544074) (lf 16040452263)) (node (lf 133605361377491) (lf 100062001020980) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952557) (lf 1004411579561197604) (lf 17248952557) (lf 17248952557))) (node (node (lf 3691175955) (lf 819744752043212816) (lf 7453313349478921994260) (lf 3691175955)) (node (lf 31339772813353) (lf 1080947480969510936) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278171) (lf 918839883542921280) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283577) (lf 882806686598291512) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805813389) (lf 102265520603188) (lf 9002893903664964468772) (lf 10805813389)) (node (lf 1581241) (lf 9298275991627431346204) (lf 1581241) (lf 1581241)) (node (lf 1827031) (lf 9150566962934502342742) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 120953259155548) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 286739) (lf 17249018097) (lf 8117197971152999383048) (lf 286739)) (node (lf 1319055) (lf 1080966176089964602) (lf 8707664934791293583398) (lf 1319055)) (node (lf 1026932878448541828) (lf 138546787024936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 860277697908342792) (lf 1876069) (lf 1876069))) (node (node (lf 83572548509830) (lf 3359031) (lf 891787499989942280) (lf 83572548509830)) (node (lf 22542605918217) (lf 79168327221264) (lf 9002893914660080746552) (lf 22542605918217)) (node (lf 14832738501) (lf 112155823800364) (lf 14832738501) (lf 14832738501)) (node (lf 110016824881924623630630988) (lf 738671709124853780) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731940489) (lf 3342691) (lf 8707745985290935238668) (lf 9731940489)) (node (lf 63225878454323) (lf 981868287690637336) (lf 63225878454323) (lf 63225878454323)) (node (lf 5704818709) (lf 113256140750900) (lf 5704818709) (lf 5704818709)) (node (lf 16309182643) (lf 1004403883113906214) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462601) (lf 89620666974236) (lf 9002956945263654748180) (lf 101715094462601)) (node (lf 136902151184567) (lf 85767544438812) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 963882476215369804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 945863680263340100) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 6125057697579801018376) (lf 1409359877)) (node (lf 2214797329) (lf 113260637093966) (lf 990883184466690086) (lf 2214797329)) (node (lf 581641) (lf 112156629106728) (lf 581641) (lf 581641)) (node (lf 15369543845) (lf 1004418174752014344) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3473729) (lf 6051198665889813790732) (lf 1155085)) (node (lf 32438747488267) (lf 1134986279256490000) (lf 1098979471933636664) (lf 32438747488267)) (node (lf 13893198023) (lf 1080981565829988396) (lf 13893198023) (lf 13893198023)) (node (lf 7584211047) (lf 909808494965243924) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 3178869) (lf 6125057704176870785044) (lf 12013723795)) (node (lf 64324987412501) (lf 1134990677303001112) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 136347495694388) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 138554908754148) (lf 882810541734133802) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537361555) (lf 112161125400616) (lf 9002758795676143108132) (lf 10537361555)) (node (lf 16845856939) (lf 1080949679992504348) (lf 16845856939) (lf 16845856939)) (node (lf 68725987057741) (lf 9298276018015710412876) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050869) (lf 945864779774967878) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 8117315064743311228936) (lf 11074183301)) (node (lf 1351843) (lf 136347495596067) (lf 8707854088174666743850) (lf 1351843)) (node (lf 129206509478091) (lf 136347495694376) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121098345) (lf 738667311078342668) (lf 8121098345) (lf 8121098345))) (node (node (lf 702640716170477700) (lf 3293515) (lf 738667311682322444) (lf 702640716170477700)) (node (lf 1351104630041640972) (lf 963849491537641488) (lf 1062957271447568452) (lf 1351104630041640972)) (node (lf 16107798672) (lf 7896125293534955274286) (lf 16107798672) (lf 16107798672)) (node (lf 1974385) (lf 1004393987374891044) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 3359103) (lf 8707628896098669903892) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 7896125281440327368728) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510256153) (lf 1116992771199860790) (lf 6510256153) (lf 6510256153)) (node (lf 9150697582724241866934) (lf 1004411580500721714) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164982626875817996) (lf 5637693484) (lf 7305739405685070168100) (lf 10478164982626875817996)) (node (lf 516155) (lf 1080949679992766492) (lf 516155) (lf 516155)) (node (lf 138553297944780) (lf 119853210615892) (lf 138553297944780) (lf 138553297944780)) (node (lf 909407) (lf 122609103339594) (lf 909407) (lf 909407)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 801715507442368520) (lf 11208417415)) (node (lf 30239724216359) (lf 684626313834856464) (lf 9002902918560800620594) (lf 30239724216359)) (node (lf 59928551710733) (lf 837769590141796396) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 909804096918732812) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3178845) (lf 9002776796880513089548) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 83565836828696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 1080966172666970164) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1990771) (lf 945860936114782244) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 89619862028304) (lf 8707691946493453205524) (lf 12282175639)) (node (lf 35737953558553) (lf 963853889584152600) (lf 35737953558553) (lf 35737953558553)) (node (lf 50033349713947) (lf 963875879145603136) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905708437688) (lf 1004411580903374904) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14832345237) (lf 10939433012) (lf 8707755005684329529380) (lf 14832345237)) (node (lf 565315) (lf 102258474057768) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1135024762163822678) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 1099000919389798492) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 6051198663690790535176) (lf 1138821)) (node (lf 1269903) (lf 963875884313002048) (lf 7748461264554416341030) (lf 1269903)) (node (lf 47834057990151) (lf 100062001020968) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258149) (lf 860280996443275272) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033271307) (lf 3506487) (lf 909801898499457032) (lf 5033271307)) (node (lf 57727112241161) (lf 79171280011280) (lf 9002902921859335503928) (lf 57727112241161)) (node (lf 14832738445) (lf 1117004865827602476) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639757) (lf 765693306889125908) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187977) (lf 3244397) (lf 9002902897670079692812) (lf 1187977)) (node (lf 92487031319405306755432466) (lf 783709903683698712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 117653516222516) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867061) (lf 1004413778718703654) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101715631349897) (lf 837759151358033948) (lf 1062930883168501780) (lf 101715631349897)) (node (lf 136352328261814) (lf 85767544471580) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555817037) (lf 1117004865827668044) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025499227619436) (lf 1004423676336767044) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483134469) (lf 3490065) (lf 7231862342004387381256) (lf 2483134469)) (node (lf 6509830161) (lf 1080977171206242382) (lf 9002812842170206535722) (lf 6509830161)) (node (lf 7046995977) (lf 117653516222504) (lf 7046995977) (lf 7046995977)) (node (lf 7047274567) (lf 105012488110088) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3178821) (lf 7453151215494289850380) (lf 42333143965709)) (node (lf 102816082649227) (lf 864770298930003984) (lf 8707755023276515573828) (lf 102816082649227)) (node (lf 13893165199) (lf 131948912312364) (lf 13893165199) (lf 13893165199)) (node (lf 7449960495) (lf 1004418175557320724) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161436819) (lf 3252619) (lf 7231862348601457147924) (lf 14161436819)) (node (lf 64324987297813) (lf 819738701508034584) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272597) (lf 7527136373262611120182) (lf 6510272597) (lf 6510272597)) (node (lf 8121147447) (lf 1004413778987139114) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 10939531304) (lf 7305676355290286866468) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 864776895999770652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 1080977167783460942) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664527069) (lf 108864469794886) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3178789) (lf 6789167505832317108232) (lf 1105927)) (node (lf 1351717) (lf 117660831187030) (lf 7305739413381651562546) (lf 1351717)) (node (lf 120410416439435) (lf 837765192095219756) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487820840) (lf 765688908842614796) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 918820095555379332) (lf 3457359) (lf 6567788564747913576460) (lf 918820095555379332)) (node (lf 11142112669538808283150) (lf 1116971880478933008) (lf 1062958370959196230) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 95663954755630) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242088) (lf 1004400584444756004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657349) (lf 3539327) (lf 7305712375291212873748) (lf 86321931657349)) (node (lf 135801968418983) (lf 9298077831044803428376) (lf 135801968418983) (lf 135801968418983)) (node (lf 991329) (lf 927843784262795322) (lf 991329) (lf 991329)) (node (lf 8121147497) (lf 990896933328093234) (lf 8121147497) (lf 8121147497))) (node (node (lf 10537361557) (lf 131952334995500) (lf 828752498369429540) (lf 10537361557)) (node (lf 1564859) (lf 963856088607408156) (lf 1564859) (lf 1564859)) (node (lf 1135028616763637916) (lf 131948912312404) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105583) (lf 1098989367538212938) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1677795335) (lf 3457325) (lf 7305739390291907379208) (lf 1677795335)) (node (lf 30239724199943) (lf 702640710196887568) (lf 9002956961756329164850) (lf 30239724199943)) (node (lf 59929625468941) (lf 963870381587218476) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 1004418175020449804) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3318163) (lf 7231952416195958210572) (lf 1187857)) (node (lf 16174817425) (lf 918817891967893528) (lf 16174817425) (lf 16174817425)) (node (lf 7852433491) (lf 963875879145439284) (lf 7852433491) (lf 7852433491)) (node (lf 7986896947) (lf 990882084351082532) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159239) (lf 1080953530431176720) (lf 7748515297854340235284) (lf 12282159239)) (node (lf 66524279136281) (lf 981868288093667352) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 1116998268757901376) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 990896933730746424) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 138546787147828) (lf 9002920925262728740900) (lf 270359)) (node (lf 1614019) (lf 117653515894824) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1135039055815114848) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 134148204068959) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 6789068426640514777096) (lf 1204359)) (node (lf 1564823) (lf 1116998271643877440) (lf 9002839861568947552294) (lf 1564823)) (node (lf 963883583311200390) (lf 105558753935400) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564549) (lf 882780300131205128) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3440955) (lf 945830695518486536) (lf 11476770955)) (node (lf 57728185999369) (lf 783705505637187600) (lf 9002920936257845018680) (lf 57728185999369)) (node (lf 130305886822541) (lf 117653516222508) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 1004400583371014164) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570207763) (lf 3285391) (lf 9002920912068589207564) (lf 5570207763)) (node (lf 1089971177395601554) (lf 918817891967991832) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5839151127) (lf 136347495596084) (lf 5839151127) (lf 5839151127)) (node (lf 112434528969722038816768052) (lf 105014501376038) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 828746454143238280) (lf 89620667334684) (lf 6567788577942053109796) (lf 828746454143238280)) (node (lf 1531963) (lf 837755296490618908) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 9150548943038434689100) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245805) (lf 1062957277017636932) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 8117306057544056471560) (lf 4630814725)) (node (lf 12953329821) (lf 117653516222531) (lf 8707691958588081111082) (lf 12953329821)) (node (lf 58829979639883) (lf 136347495596072) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 1062972116733624328) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 6125057699778824273932) (lf 81000833945388945089052676)) (node (lf 1053944579064422562) (lf 9150503874056812068880) (lf 8707773037675025088580) (lf 1053944579064422562)) (node (lf 13893214353) (lf 1135043453861691436) (lf 13893214353) (lf 13893214353)) (node (lf 16175194343) (lf 105013293416468) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004497941) (lf 3187075) (lf 738671709728833556) (lf 29139004497941)) (node (lf 31339772796967) (lf 7527136356769936703512) (lf 31339772796967) (lf 31339772796967)) (node (lf 794711) (lf 918834385179476022) (lf 794711) (lf 794711)) (node (lf 16712130791) (lf 105014769811498) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 10939170860) (lf 6789203550022498926628) (lf 14698373275)) (node (lf 16980123805) (lf 918820092333621276) (lf 16980123805) (lf 16980123805)) (node (lf 105180088500219139439820828) (lf 981897974907617358) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445872513900345131228) (lf 1062972120894373958) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 8707628889501600137224) (lf 4764917767)) (node (lf 88255274378863047984037892) (lf 131952334995552) (lf 8707691962986127622194) (lf 88255274378863047984037892)) (node (lf 8634058123378647646346) (lf 100059182432300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742763) (lf 1004400582834143244) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3195219) (lf 747674510937079820) (lf 5301739535)) (node (lf 11745452199) (lf 702645107706527768) (lf 990902975675990090) (lf 11745452199)) (node (lf 102157552558725185994768402) (lf 837769590141796404) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200706664) (lf 882795693293994020) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 85771907383428) (lf 734172510832263184) (lf 8707664924895688933396) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 9298086838244058185752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449786155032) (lf 1135009369000935482) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8121131065) (lf 122607492726834) (lf 8121131065) (lf 8121131065))) (node (node (lf 14832345243) (lf 95668451049518) (lf 7453367401470543560740) (lf 14832345243)) (node (lf 1441187619047669792) (lf 1080949679992864796) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 778331) (lf 1135039055815114836) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 115455701016658) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2751668233) (lf 3408175) (lf 8707691939896383438856) (lf 2751668233)) (node (lf 88859811120682653817520134) (lf 9150287701274697891856) (lf 1098976173398753330) (lf 88859811120682653817520134)) (node (lf 15906480331) (lf 918839882200645676) (lf 15906480331) (lf 15906480331)) (node (lf 68726792478765) (lf 76972794044428) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1224996691971784712) (lf 3473761) (lf 8117396131735627300876) (lf 1224996691971784712)) (node (lf 131954281660560) (lf 1080947480969150488) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995624981) (lf 1116998268757737524) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 122606553202724) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 837759151089598488) (lf 9002893894868871446548) (lf 1253401)) (node (lf 31339638497305) (lf 1116976278525444120) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139035) (lf 9150548936441364922432) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 1099000916973879352) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 981884785264377910) (lf 8707854084876131860516) (lf 221199)) (node (lf 1613893) (lf 136347495268392) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 122607895044152) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 6051162634893771505672) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 90119) (lf 17249050873) (lf 7231754255613330292744) (lf 90119)) (node (lf 86441664369572614215221262) (lf 102265520816186) (lf 765703203097755686) (lf 86441664369572614215221262)) (node (lf 112163408068740) (lf 117653515960360) (lf 112163408068740) (lf 112163408068740)) (node (lf 1925283) (lf 1004379691844468744) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 3309875) (lf 8707745983091911983112) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 79170474672144) (lf 8117450199120411656248) (lf 1035927981061849222)) (node (lf 130306960629963) (lf 1116998268757737516) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722466349) (lf 1098955282677751820) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187983) (lf 3228003) (lf 7453367388276404027404) (lf 1187983)) (node (lf 30240126951443) (lf 918817891967926296) (lf 30240126951443) (lf 30240126951443)) (node (lf 7852499029) (lf 1135019264605519924) (lf 7852499029) (lf 7852499029)) (node (lf 16577880243) (lf 1099000915631702052) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410057) (lf 89620398997528) (lf 8707773011286746021908) (lf 3825410057)) (node (lf 66524816023577) (lf 85764860084252) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 7896134317226884448332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 909834883244310596) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 666607518621007880) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 112156629106723) (lf 9002902911963730853926) (lf 2214830097)) (node (lf 7047012421) (lf 112155823800360) (lf 7047012421) (lf 7047012421)) (node (lf 15906676901) (lf 909801897895477256) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624369291) (lf 3375425) (lf 1062924286098735112) (lf 13624369291)) (node (lf 32438747504683) (lf 981863889644191760) (lf 8707854095871248138296) (lf 32438747504683)) (node (lf 12322848423038629232654) (lf 138546787287084) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135039063399366860) (lf 891794096455729172) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10403094675) (lf 3482023) (lf 1062926485121990668) (lf 10403094675)) (node (lf 64325255864371) (lf 83569326587928) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164759) (lf 1080983764853276724) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 860285396771553322) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107144219) (lf 10939105320) (lf 8117315080136474017828) (lf 6107144219)) (node (lf 12550824091) (lf 963856087936040988) (lf 12550824091) (lf 12550824091)) (node (lf 53332555767885) (lf 1117004865827766348) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599005) (lf 1099000917779185732) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 6789149491433807593480) (lf 10000375941)) (node (lf 319523) (lf 10939531348) (lf 891806191687614506) (lf 319523)) (node (lf 99740291233316286277107722) (lf 119853210615848) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1108016365720617126) (lf 666609717040283660) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479093899) (lf 3195211) (lf 7305649320498383061004) (lf 112710479093899)) (node (lf 59926403964965) (lf 1080943082922999824) (lf 990899677141106756) (lf 59926403964965)) (node (lf 131955221430416) (lf 837765193840148526) (lf 131955221430416) (lf 131955221430416)) (node (lf 16040911055) (lf 1062972117538930708) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 747678908983590932) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 9150449835259330035736) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120885273) (lf 1080963973643927606) (lf 8120885273) (lf 8120885273)) (node (lf 16577781975) (lf 882810542271004722) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 113260637044780) (lf 8707664933691781955620) (lf 51129237020685)) (node (lf 16912957596) (lf 963856087936303132) (lf 16912957596) (lf 16912957596)) (node (lf 121510733389981) (lf 1080981565829988436) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007727) (lf 990902975072010314) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355786375) (lf 3375401) (lf 7453286321284087955464) (lf 13355786375)) (node (lf 125355399856260) (lf 5756068777307456864272) (lf 9002893911361545863218) (lf 125355399856260)) (node (lf 42336231399437) (lf 117653515960364) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 1004410478438940684) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892722831) (lf 3211609) (lf 7305676342096147333132) (lf 13892722831)) (node (lf 16040452239) (lf 702645111196188696) (lf 9003002015344788996178) (lf 16040452239)) (node (lf 1089990970954113218) (lf 1116992771199516724) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17248952557) (lf 909832139095752740) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838921751) (lf 837759150552727568) (lf 7748461254658811691028) (lf 5838921751)) (node (lf 31339772813337) (lf 1116976278525345816) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626206978123) (lf 9150503900445091135552) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754200477940) (lf 882810542673657912) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14832378013) (lf 105564055535668) (lf 7453376408669798318116) (lf 14832378013)) (node (lf 1581217) (lf 95660598984744) (lf 1581217) (lf 1581217)) (node (lf 1827023) (lf 9298140915524447191126) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 122610311299164) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 548883) (lf 17249018049) (lf 630578721601978376) (lf 548883)) (node (lf 1564833) (lf 1116994973108994106) (lf 9002812839971183280166) (lf 1564833)) (node (lf 5839118407) (lf 864791188308672552) (lf 5839118407) (lf 5839118407)) (node (lf 7315726437) (lf 1004392885984198664) (lf 7315726437) (lf 7315726437))) (node (node (lf 83572548509828) (lf 3408183) (lf 8707754990291166740488) (lf 83572548509828)) (node (lf 57727112241189) (lf 864770297587662864) (lf 8117459206319666413624) (lf 57727112241189)) (node (lf 15906480325) (lf 963882476215304236) (lf 15906480325) (lf 15906480325)) (node (lf 110016382146554406048989228) (lf 1004392886789505044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10805715085) (lf 3211625) (lf 9002893890470824935436) (lf 10805715085)) (node (lf 32439284424723) (lf 83569326522392) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433429) (lf 1080977167783411764) (lf 7852433429) (lf 7852433429)) (node (lf 2007157) (lf 882796792805621798) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 89620667007004) (lf 990873288862040084) (lf 88520954912905)) (node (lf 136901614297241) (lf 85768349745180) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956382669815962) (lf 981896874993287244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1004418178778546244) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 6272631650169745866760) (lf 2483101701)) (node (lf 4362346521) (lf 963883580894396494) (lf 1062940778773151782) (lf 4362346521)) (node (lf 7047012361) (lf 1117004865827602472) (lf 7047012361) (lf 7047012361)) (node (lf 1099008066820014244) (lf 990896930509520904) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 24740152582155) (lf 3506497) (lf 6272559594774731063308) (lf 24740152582155)) (node (lf 58827831894059) (lf 819734302656217104) (lf 9003074058645175894072) (lf 58827831894059)) (node (lf 16040714443) (lf 1117010363385823276) (lf 16040714443) (lf 16040714443)) (node (lf 7584211023) (lf 1004413777510744084) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3277173) (lf 6272631656766815633428) (lf 14161207443)) (node (lf 31339638464533) (lf 7084369463003828371480) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 138546787385396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 138555110105316) (lf 882798991828877354) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10537361547) (lf 113260637044776) (lf 6567806592340562624548) (lf 10537361547)) (node (lf 16845856923) (lf 1134992876326256668) (lf 16845856923) (lf 16845856923)) (node (lf 53332555702301) (lf 963883575726997582) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224653533) (lf 1004418178912763974) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 747672311913824264) (lf 13221666949)) (node (lf 1368227) (lf 136352529055828) (lf 1062942977796407338) (lf 1368227)) (node (lf 129207314784459) (lf 138546787385384) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 1004392886252634124) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7526974222789667537028) (lf 3342667) (lf 8707601870102859120652) (lf 7526974222789667537028)) (node (lf 1351139264859291684) (lf 981863890047156240) (lf 1098986069003403332) (lf 1351139264859291684)) (node (lf 1728595) (lf 927837186387722286) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 860280998322323492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 9002776801278559600660) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 8043699234030272217112) (lf 135802102669479) (lf 135802102669479)) (node (lf 991317) (lf 864793388674187322) (lf 991317) (lf 991317)) (node (lf 2039929) (lf 909832140035276850) (lf 2039929) (lf 2039929))) (node (node (lf 10478164980977407000588) (lf 117658683621420) (lf 7453313358275015016484) (lf 10478164980977407000588)) (node (lf 516151) (lf 1116978477548601372) (lf 516151) (lf 516151)) (node (lf 121510666272924) (lf 1080983764853276756) (lf 121510666272924) (lf 121510666272924)) (node (lf 115457138689183988937637950) (lf 1062960575552520266) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 8707664918298619166728) (lf 13355901063)) (node (lf 56628003282983) (lf 7895891089861657165840) (lf 909824988243640370) (lf 56628003282983)) (node (lf 59929625468997) (lf 864791188308672556) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 1004413776973873164) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3244381) (lf 6789203536828359393292) (lf 13892706439)) (node (lf 12953444497) (lf 83566373699608) (lf 12953444497) (lf 12953444497)) (node (lf 8929206034056095482002) (lf 1135009369000722484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986913395) (lf 945846088077295652) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429659287) (lf 963859940119330832) (lf 9002839851673342902292) (lf 14429659287)) (node (lf 66524816023607) (lf 8855401009271242670104) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 981890277923520576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754200477880) (lf 1004413779926663224) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14832345229) (lf 10939531316) (lf 9002902910864219226148) (lf 14832345229)) (node (lf 581699) (lf 105557411594280) (lf 581699) (lf 581699)) (node (lf 942183) (lf 1080983764853325914) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 129749620686943) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 6124985639985762959368) (lf 1204357)) (node (lf 1564827) (lf 981890282822516800) (lf 8117396146029278461990) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 1116992771199516712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 1004396184519131144) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033517067) (lf 3522871) (lf 8707773004689676255240) (lf 5033517067)) (node (lf 31338833158153) (lf 1116971880478507024) (lf 8117477220718175928376) (lf 31338833158153)) (node (lf 15906480269) (lf 113255335444524) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 1004396185324437524) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1319057) (lf 3260781) (lf 8117477196528920117260) (lf 1319057)) (node (lf 102816619585683) (lf 819738698689445912) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 119852807913524) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 1004418176765280294) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6789122479188201341064) (lf 864780749122306076) (lf 1098959680724336660) (lf 6789122479188201341064)) (node (lf 1116998273120780440) (lf 981870486713892892) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 68725987057755) (lf 1135019264605585484) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 107764958167108) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 7305649318299359805448) (lf 4630618117)) (node (lf 6510092321) (lf 1117005968225271886) (lf 7231952432688632627242) (lf 6510092321)) (node (lf 860169) (lf 119852807913512) (lf 860169) (lf 860169)) (node (lf 7047274535) (lf 74773770788872) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3227973) (lf 666609717644263436) (lf 42334217707533)) (node (lf 129205167055019) (lf 864770299735310352) (lf 9002902928456405270596) (lf 129205167055019)) (node (lf 131405532717255) (lf 136347495694380) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927727) (lf 990896931314827284) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 3277175) (lf 7305649324896429572116) (lf 7748434236364146507923)) (node (lf 11363716797751741530148) (lf 9150404799263056248856) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 712789) (lf 864791189650931766) (lf 712789) (lf 712789)) (node (lf 7986667575) (lf 1004418177033715754) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 131952334995496) (lf 8117333094534983532580) (lf 14698111123)) (node (lf 12953542813) (lf 864776896805077020) (lf 12953542813) (lf 12953542813)) (node (lf 68725718556701) (lf 1117005965339295822) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549869) (lf 108858631249990) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 7231889363602151653384) (lf 2617319431)) (node (lf 29140078370853) (lf 119853210615843) (lf 7748461271151486107698) (lf 29140078370853)) (node (lf 8634058124478226456770) (lf 95663149137964) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925227) (lf 1004396184787566604) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3490127) (lf 6789149493632830849036) (lf 1171471)) (node (lf 11142328850567594852390) (lf 1134986279256850448) (lf 1098987168515031110) (lf 11142328850567594852390)) (node (lf 50033618214931) (lf 1080959575597416494) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657386792662171752) (lf 860288694903832612) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 702645114753925252) (lf 89619861889040) (lf 7453286327881157722132) (lf 702645114753925252)) (node (lf 7010591510958326464662) (lf 927825091759816728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794649) (lf 981886979388637242) (lf 794649) (lf 794649)) (node (lf 70926621122617) (lf 990889780932476978) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 121506572230805) (lf 136350381572140) (lf 8707691955289546227748) (lf 121506572230805)) (node (lf 1564855) (lf 981870487116922908) (lf 1564855) (lf 1564855)) (node (lf 138553297830044) (lf 136347495694420) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105567) (lf 1099000918181838922) (lf 2105567) (lf 2105567)))) (node (node (node (lf 22541666230281) (lf 3506477) (lf 7453313342881852227592) (lf 22541666230281)) (node (lf 56628540203047) (lf 7084252365015470014480) (lf 990889781536456754) (lf 56628540203047)) (node (lf 12249124504285601153036) (lf 100062001020972) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234301610) (lf 990868890211549196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035172900632860393480) (lf 3375457) (lf 7305739392490930634764) (lf 10035172900632860393480)) (node (lf 12886327440) (lf 83568521183256) (lf 12886327440) (lf 12886327440)) (node (lf 5704933397) (lf 981890277923356724) (lf 5704933397) (lf 5704933397)) (node (lf 8255332435) (lf 1004423674189283364) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429642887) (lf 1116982327450206224) (lf 8117450179329202356244) (lf 14429642887)) (node (lf 35737953542185) (lf 8855419023669752184856) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439131) (lf 1135012667535818816) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 105015709335608) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 837769597188259894) (lf 945846088681275428) (lf 270351)) (node (lf 1630403) (lf 119852807585832) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 9298276037806919712880) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 134155384815720) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 7231790284410349322248) (lf 1335431)) (node (lf 1826967) (lf 1135012670153392192) (lf 7305793449980110340134) (lf 1826967)) (node (lf 1035941177349128326) (lf 963875879145439272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564517) (lf 1004410478170505224) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3473723) (lf 9002956938666584981512) (lf 13624254603)) (node (lf 10920940896786378440740) (lf 837748699420852240) (lf 8117513249515194957880) (lf 10920940896786378440740)) (node (lf 130306960629901) (lf 119852807913516) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399416036) (lf 1004403881905946644) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570224147) (lf 3375473) (lf 945832894541742092) (lf 5570224147)) (node (lf 1089973376418857106) (lf 927825091356950552) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7986667591) (lf 138546787287092) (lf 7986667591) (lf 7986667591)) (node (lf 112434676543674628493180980) (lf 122606687420454) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 828750302635278472) (lf 981874339434151964) (lf 6789149506826970382372) (lf 828750302635278472)) (node (lf 11585104751532957909034) (lf 864776894657495068) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51133398294557) (lf 981896875395989580) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 1062957271447494724) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 9463472261) (lf 3293461) (lf 738665112659066888) (lf 9463472261)) (node (lf 10805780625) (lf 117660831105108) (lf 9002839863767970807850) (lf 10805780625)) (node (lf 50033081278475) (lf 138546787287080) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 1098983321566609416) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 6272631652368769122316) (lf 81000834017446539126980612)) (node (lf 1053937981793255562) (lf 927820694518611984) (lf 9002920942854914785348) (lf 1053937981793255562)) (node (lf 16174932113) (lf 927837185984856110) (lf 16174932113) (lf 16174932113)) (node (lf 16175194319) (lf 81370840555540) (lf 16175194319) (lf 16175194319))) (node (node (lf 46731190542357) (lf 3219847) (lf 8707601874500905631764) (lf 46731190542357)) (node (lf 65424633258007) (lf 864774696976515096) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120967255) (lf 918834385984782390) (lf 8120967255) (lf 8120967255)) (node (lf 16712130775) (lf 122606955855914) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 4496719916) (lf 7231925407792333471780) (lf 8043618171440365453450)) (node (lf 12886425756) (lf 9150503880653881835548) (lf 12886425756) (lf 12886425756)) (node (lf 105181121531399715726917660) (lf 1117005965339394126) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1056891) (lf 1098987168514957382) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 9002776794681489833992) (lf 4765048839)) (node (lf 88255274414891845003001860) (lf 136350381572192) (lf 9002839868166017318962) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 102258474123308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 860288693293219852) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723147) (lf 3227987) (lf 8707610877302113878028) (lf 5301723147)) (node (lf 11745452175) (lf 702645108243398680) (lf 8707854105766852788298) (lf 11745452175)) (node (lf 102158438002440724053245970) (lf 864791188308672564) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 1004410480049553444) (lf 16175194349) (lf 16175194349))) (node (node (lf 85772108734596) (lf 89619861667856) (lf 9002812830075578630164) (lf 85772108734596)) (node (lf 9076653868811560468630) (lf 963853888913047576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 963872581281824826) (lf 1794139) (lf 1794139)) (node (lf 8121032761) (lf 1062954527366152242) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521223348365) (lf 95663149309998) (lf 7748515306650433257508) (lf 88521223348365)) (node (lf 1441222253865320504) (lf 1116978477548699676) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 778327) (lf 1135043453861691476) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 122609640210514) (lf 2056415) (lf 2056415)))) (node (node (node (lf 79790579942186610048679940) (lf 3457327) (lf 9002839845076273135624) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 79167790317584) (lf 9003074055346641010738) (lf 127005875364007)) (node (lf 13758980237) (lf 105558753935404) (lf 13758980237) (lf 13758980237)) (node (lf 68727060930661) (lf 122604942589964) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971768328) (lf 3490145) (lf 828739304229896204) (lf 1224996691971768328)) (node (lf 131954281660560) (lf 1116976278524985368) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158341) (lf 112155823800372) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 1062954526426628132) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 864780748853870616) (lf 891794097059708948) (lf 31337759285257)) (node (lf 66524279119913) (lf 1134990677303361560) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855819) (lf 981890278326222912) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 891820491177246788) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 100066497658934) (lf 1062939679261524004) (lf 778267)) (node (lf 5704884293) (lf 95663149137960) (lf 5704884293) (lf 5704884293)) (node (lf 1925351) (lf 122609103093823) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 6124949611188743929864) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155655) (lf 17249050865) (lf 7305541231908302716936) (lf 155655)) (node (lf 1319067) (lf 963872585778118714) (lf 6789203551122010554406) (lf 1319067)) (node (lf 1026932878448541828) (lf 6442876968) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 666607518017028104) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 3326259) (lf 9002893888271801679880) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 981863889644093456) (lf 882806689014251576) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 1135012667535654956) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792429613) (lf 1099000914021089292) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88520417976457) (lf 3260771) (lf 8117450174931155845132) (lf 88520417976457)) (node (lf 63225610018867) (lf 83568521216024) (lf 63225610018867) (lf 63225610018867)) (node (lf 6241820693) (lf 113255335444532) (lf 6241820693) (lf 6241820693)) (node (lf 16846315731) (lf 1004396186532397094) (lf 16846315731) (lf 16846315731))) (node (node (lf 84122774184073) (lf 107212585041944) (lf 9002920916466635718676) (lf 84122774184073)) (node (lf 66524279021593) (lf 85765396955164) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 8043708269816829296716) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 1004413780731969604) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3244301) (lf 8707529810309797806088) (lf 1089541)) (node (lf 4362346525) (lf 112161125564492) (lf 9002920926362240368678) (lf 4362346525)) (node (lf 4765294601) (lf 963882476215304232) (lf 4765294601) (lf 4765294601)) (node (lf 16443547845) (lf 1004413776705437704) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3408193) (lf 1098953083654569992) (lf 13624500363)) (node (lf 32438613270539) (lf 79171280076816) (lf 9003002001051137835064) (lf 32438613270539)) (node (lf 12322920488879339945998) (lf 981902372551442476) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 1004411578487455764) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3506545) (lf 1098955282677825548) (lf 12013707411)) (node (lf 29140480991253) (lf 1080947480969248792) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 1135026961187029044) (lf 135804116066455) (lf 135804116066455)) (node (lf 138555110105330) (lf 860288695306485802) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3959644179) (lf 102265520603176) (lf 747687705076613156) (lf 3959644179)) (node (lf 16845856947) (lf 981870486713958428) (lf 16845856947) (lf 16845856947)) (node (lf 68725987057749) (lf 1135019264605683788) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 909835982755938374) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 7231871349203642138632) (lf 11074117765)) (node (lf 352291) (lf 13087014996) (lf 8707755008982864412714) (lf 352291)) (node (lf 99740291233317385788735498) (lf 1135026961187029032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 1004384090159480844) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112710479126669) (lf 3244363) (lf 7453223273088327909388) (lf 112710479126669)) (node (lf 59926403964941) (lf 1116971880478834704) (lf 8707854102468317904964) (lf 59926403964941)) (node (lf 131955221430416) (lf 864786791604420654) (lf 131955221430416) (lf 131955221430416)) (node (lf 16040911023) (lf 1098983322371915796) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 9002758786880050085908) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 9298023787849274884120) (lf 101717107957911) (lf 101717107957911)) (node (lf 794709) (lf 1116992771199762486) (lf 794709) (lf 794709)) (node (lf 16577781943) (lf 882803389875388466) (lf 16577781943) (lf 16577781943))) (node (node (lf 10477894764999764770828) (lf 5637505059) (lf 9002812838871671652388) (lf 10477894764999764770828)) (node (lf 16913006748) (lf 981870486714220572) (lf 16913006748) (lf 16913006748)) (node (lf 139103053766813) (lf 1117010363385823316) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 1004423676739420234) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 7748434226463977652232) (lf 11208351879)) (node (lf 125355399856260) (lf 684626311687372816) (lf 891810589734125618) (lf 125355399856260)) (node (lf 59929625469003) (lf 6442876972) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726091) (lf 891789698409218060) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3359067) (lf 8117333081340843999244) (lf 11745222795)) (node (lf 131403384971407) (lf 8855139800492854706200) (lf 1062970465587101788) (lf 131403384971407)) (node (lf 981902380672499858) (lf 102260219002932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974509) (lf 909817291058266148) (lf 1974509) (lf 1974509))) (node (node (lf 10268893331) (lf 864780748316999696) (lf 8117396136133673811988) (lf 10268893331)) (node (lf 66524279136309) (lf 1134990677303263256) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398212635) (lf 9298077853035035983936) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284664) (lf 882806688410271800) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312397) (lf 113260637044788) (lf 8117459195324550135844) (lf 10537312397)) (node (lf 2105537) (lf 3490021416) (lf 2105537) (lf 2105537)) (node (lf 6510321697) (lf 1080981565830070358) (lf 6510321697) (lf 6510321697)) (node (lf 1958111) (lf 1062970465587028060) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952513) (lf 8707493781512778776584) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 1135009371618508858) (lf 7231952430489609371686) (lf 1826977)) (node (lf 5839052807) (lf 918834384642424872) (lf 5839052807) (lf 5839052807)) (node (lf 7852597349) (lf 860278797419986952) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3424567) (lf 9002902895471056437256) (lf 1138699)) (node (lf 31338833174537) (lf 79170474704912) (lf 891813888269008952) (lf 31338833174537)) (node (lf 13758931085) (lf 981896874993221676) (lf 13758931085) (lf 13758931085)) (node (lf 110016824868412175078228012) (lf 1004393986301149204) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1187981) (lf 3506539) (lf 891789699013197836) (lf 1187981)) (node (lf 63225878470707) (lf 1116976278525018136) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045637) (lf 1117005965339246644) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415221) (lf 1004410480183771174) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101715631349909) (lf 89620667072540) (lf 8707854076080038838292) (lf 101715631349909)) (node (lf 136902151184537) (lf 85765396987932) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810525) (lf 112156629172300) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 990899682979577924) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4630585349) (lf 3408145) (lf 6567779555349635563528) (lf 4630585349)) (node (lf 6509830169) (lf 981897979403911246) (lf 9003074048749571244070) (lf 6509830169)) (node (lf 860229) (lf 1135019264605519912) (lf 860229) (lf 860229)) (node (lf 1892455) (lf 990866691188293640) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 3522881) (lf 6789068428839538032652) (lf 42333143932939)) (node (lf 90068884478223274941366282) (lf 837748701165731856) (lf 7453376426261984362564) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 119853210615852) (lf 13893197967) (lf 13893197967)) (node (lf 7584210991) (lf 945860935041040404) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3309941) (lf 6567779561946705330196) (lf 12013756563)) (node (lf 64325255864357) (lf 819738700702728216) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 1135039055815114804) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 1004410480452206634) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 10939433000) (lf 6789167521225479897124) (lf 12550643867)) (node (lf 102816351084699) (lf 819740899725983772) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 981897974504915022) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050861) (lf 990900776048754758) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 8707610875103090622472) (lf 13221798021)) (node (lf 1400995) (lf 138546787287075) (lf 9003074050948594499626) (lf 1400995)) (node (lf 120410282221707) (lf 95661001654316) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584161833) (lf 1004393985764278284) (lf 7584161833) (lf 7584161833))) (node (node (lf 918813498284261508) (lf 3457357) (lf 9002749775282748817420) (lf 918813498284261508)) (node (lf 1351139264859242508) (lf 9298140877041540218896) (lf 9003074065242245660740) (lf 1351139264859242508)) (node (lf 50033618231379) (lf 963865983540953134) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186217) (lf 1004396186398179364) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83418980840616371656237060) (lf 3473791) (lf 6789203541226405904404) (lf 83418980840616371656237060)) (node (lf 135802102669463) (lf 918817893310365720) (lf 135802102669463) (lf 135802102669463)) (node (lf 696345) (lf 918836585008037946) (lf 696345) (lf 696345)) (node (lf 66528440393833) (lf 1004413779524010034) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164982626875768844) (lf 119857706909740) (lf 7748461263454904713252) (lf 10478164982626875768844)) (node (lf 516143) (lf 1134992876326518812) (lf 516143) (lf 516143)) (node (lf 138553297944732) (lf 1117012562409111636) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 1062960569982378058) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 9002812823478508863496) (lf 13356032135)) (node (lf 30239321546759) (lf 684626314640162832) (lf 9002920932959310135346) (lf 30239321546759)) (node (lf 51132458639373) (lf 918834384642424876) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 945860934504169484) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3277149) (lf 801717706465624076) (lf 13892968591)) (node (lf 16174817455) (lf 819738698689347608) (lf 16174817455) (lf 16174817455)) (node (lf 6241820755) (lf 918839882200645684) (lf 6241820755) (lf 6241820755)) (node (lf 7852679251) (lf 1004418176631062564) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 981874338628845584) (lf 7305793440084505690132) (lf 12282159251)) (node (lf 31339772715033) (lf 9150548914451132366872) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 105559559405632) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754200461496) (lf 1004418177973239864) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 8117288054694580748428) (lf 131952334995508) (lf 909817291662245924) (lf 8117288054694580748428)) (node (lf 614467) (lf 112155286667304) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1117012562409160794) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 129757338239080) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 6272559592575707807752) (lf 1335429)) (node (lf 1826971) (lf 105564055797824) (lf 828753597881057318) (lf 1826971)) (node (lf 127008023109831) (lf 102261024309288) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 1004400582565707784) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3359035) (lf 9002920909869565952008) (lf 9597722763)) (node (lf 57728185999397) (lf 1134986279256424464) (lf 909828286778523704) (lf 57728185999397)) (node (lf 130306960629957) (lf 963883575726948396) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 860285395295158292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 3309933) (lf 909804097522712588) (lf 1204243)) (node (lf 837769598262853778) (lf 837753097467363352) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 6443139124) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 990883183862710310) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 720660063086346376) (lf 918820090991108124) (lf 9003074038853966594068) (lf 720660063086346376)) (node (lf 1116998273120780440) (lf 85768349777948) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332555816989) (lf 8043744298613848326220) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 107759119622212) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 2483200005) (lf 3178773) (lf 7453223270889304653832) (lf 2483200005)) (node (lf 10805813401) (lf 1135020366734786638) (lf 8117396148228301717546) (lf 10805813401)) (node (lf 1663051) (lf 6443139112) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 122604674154504) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 3260741) (lf 8707529812508821061644) (lf 42334217805837)) (node (lf 129204361715851) (lf 918813494458548240) (lf 8117477227315245695044) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 138546787385388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 990873288258060308) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 3375481) (lf 7748371182666264117268) (lf 1220629)) (node (lf 11363716797751741530132) (lf 837753099212242968) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120885333) (lf 864791190456238134) (lf 8120885333) (lf 8120885333)) (node (lf 113038991888536552793096246) (lf 990885382885965866) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12550627467) (lf 136350381572136) (lf 765702103586127908) (lf 12550627467)) (node (lf 16980123835) (lf 918820091528314908) (lf 16980123835) (lf 16980123835)) (node (lf 68725718491165) (lf 1135020364117213262) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980549853) (lf 122608834904134) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 7305676339897124077576) (lf 4764803079)) (node (lf 29139809902597) (lf 119857706958938) (lf 8117396152626348228658) (lf 29139809902597)) (node (lf 8043708269824413548682) (lf 963865983540641836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449976939) (lf 860285394758287372) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973579) (lf 3539279) (lf 7231871351402665394188) (lf 1140973579)) (node (lf 11142328850567594852366) (lf 9150666003643397701648) (lf 9003074066341757288518) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 1116988373153251374) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200723052) (lf 1004403882979688484) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 85772108734610) (lf 10939293740) (lf 7748434233061047418900) (lf 85772108734610)) (node (lf 9076653869361651925158) (lf 7896134288639582126104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967193) (lf 102261024522298) (lf 8120967193) (lf 8120967193)) (node (lf 8121131113) (lf 1004423675128807474) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537361549) (lf 136352529055788) (lf 9002839860469435924516) (lf 10537361549)) (node (lf 1564847) (lf 9150566931048665137180) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 138546787385428) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 990907373118521426) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1677860873) (lf 3522861) (lf 8117396129536604045320) (lf 1677860873)) (node (lf 88859811120685952419553314) (lf 702640712344371216) (lf 9003001997752602951730) (lf 88859811120685952419553314)) (node (lf 13758980293) (lf 1116992771199516716) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 1004423672578670604) (lf 1941613) (lf 1941613))) (node (node (lf 1224988445433233416) (lf 3408225) (lf 7453313345080875483148) (lf 1224988445433233416)) (node (lf 16107700398) (lf 963853888912687128) (lf 16107700398) (lf 16107700398)) (node (lf 51132995625029) (lf 105559559241780) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 105014367158308) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429905047) (lf 1134996725959720976) (lf 882786897804951572) (lf 14429905047)) (node (lf 35737953542169) (lf 9298140881439586730008) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 8043744292016778559552) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 122607895380024) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 864791194952532022) (lf 9002956954059747770404) (lf 778273)) (node (lf 1663171) (lf 6442811432) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 122606552866852) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 1099008059235991647) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 7305577260705321746440) (lf 1204363)) (node (lf 1564815) (lf 927853678659469347) (lf 882796793409601574) (lf 1564815)) (node (lf 1035945575395639430) (lf 981890277923356712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 891817738707189768) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3506491) (lf 990866691792273416) (lf 11476787339)) (node (lf 10920940896786378440712) (lf 918813493921480720) (lf 8707809059874974351416) (lf 10920940896786378440712)) (node (lf 8707854107422429315212) (lf 6443139116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 882810540257738772) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5570256915) (lf 3408241) (lf 9002956940865608237068) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 83568521281560) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839052823) (lf 117654187327540) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028083) (lf 1062972118746890278) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 828750302635262088) (lf 89620667432988) (lf 7231871364596804927524) (lf 828750302635262088)) (node (lf 11585104751532957909018) (lf 918820090991247388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718605901) (lf 9150566957436944203852) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599029) (lf 1062972120760156228) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10000343173) (lf 3326229) (lf 8707601867903835865096) (lf 10000343173)) (node (lf 12953329817) (lf 119852807913507) (lf 7305793452179133595690) (lf 12953329817)) (node (lf 99740291233317385855918146) (lf 117654187327528) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781959) (lf 1098953083654496264) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136196747268) (lf 3211591) (lf 6567779557548658819084) (lf 81000834017453136196747268)) (node (lf 1053944578863022218) (lf 963849490866536464) (lf 8117513256112264724548) (lf 1053944578863022218)) (node (lf 16174915729) (lf 95663149187118) (lf 16174915729) (lf 16174915729)) (node (lf 16175194287) (lf 122605479460884) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801155093) (lf 3375485) (lf 9002749779680795328532) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 7896071238244798824472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510272537) (lf 9150503894947532996662) (lf 6510272537) (lf 6510272537)) (node (lf 16712130743) (lf 1062972119015325738) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 100066497314860) (lf 7305712384087305895972) (lf 1286173)) (node (lf 16913006778) (lf 9298077833243826683932) (lf 16913006778) (lf 16913006778)) (node (lf 105181121517887267174711324) (lf 1135020364117311566) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056879) (lf 1099000917913403462) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 6789203534629336137736) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 136352529055840) (lf 7305793456577180106802) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 105557411659820) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 1004403881369075724) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723143) (lf 3277139) (lf 9002758782482003574796) (lf 5301723143)) (node (lf 16040452267) (lf 7084252369413516525592) (lf 1062960569982451786) (lf 16040452267)) (node (lf 102158438020455122562727954) (lf 100061195714612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194349) (lf 891817740586237988) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 89619861700624) (lf 7231952420594004721684) (lf 1237015)) (node (lf 1515577) (lf 981868287690965016) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 918839882737614912) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 1098983324385181746) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805813397) (lf 95668451147822) (lf 882795693897973796) (lf 10805813397)) (node (lf 11806492703664705568800) (lf 1134992876326617116) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778319) (lf 981902372954128470) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 1062972121699680338) (lf 2056383) (lf 2056383)))) (node (node (node (lf 84122371432583) (lf 3506479) (lf 7305793433487435923464) (lf 84122371432583)) (node (lf 819750800901554310) (lf 79168327188496) (lf 7305793459875714990136) (lf 819750800901554310)) (node (lf 121509793849541) (lf 963875879145439276) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722662957) (lf 1062926485121916940) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731956877) (lf 3514795) (lf 8707691942095406694412) (lf 9731956877)) (node (lf 16107700368) (lf 83566373732376) (lf 16107700368) (lf 16107700368)) (node (lf 46734814781461) (lf 981896874993221684) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 1062972118612672548) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677893641) (lf 927831143637172248) (lf 9002902902068126203924) (lf 1677893641)) (node (lf 66524279119897) (lf 9150666008041444212760) (lf 66524279119897) (lf 66524279119897)) (node (lf 120410684874907) (lf 1116998268757999680) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 891820484734795844) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 1135007172595253302) (lf 1098968476817358884) (lf 188431)) (node (lf 97926681115943859833552900) (lf 100059182432296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 122610311200831) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 6272523563778688778248) (lf 8657969249) (lf 8657969249)))))))
set_option maxRecDepth 524288 in
private def p36072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c20445378aa2152429b8b6a8d731aec35c8608a82b0f540b58354a827018ca08c03f0105503e16d82baa81b1894133511b88c611c488d540b8c564272a04d17b09ea4b0aa03c7d10fb21eea274c70b09d150162f18d3927ea1d1429744e9826613a2a01d40317ba16945de54038b5216cc6d25401900e4e2c9f88608a7ff0fdc3398608a7fb011499b534780924d1a437c8a310dd4c06107821d0329102e027840aa5e74c0497984cf1bd14fee09484eaa7f34fc49fa53f78036020a9fac06305094fce2f085e309c94fc6320863d0fd90c461248310a7df08dc0ca4cb1995a133c65853ed87f204a4274538b900e4e2a9f5c3f909d14fa611e819ca7cf036416c531d8be209ec410890aa23319cc05382bea20f1b1c36186088563091c04882b090d70b1c4355105830a05fc8574ce599ca4414883846322454416672910508c2442a88ac2c7012211ac98e510588ce339267dc4ad08b9339688c911508da44125a2cb4527ce33ec66e838519c933ee1b5837319f54f9e5a28b29162a0db458c53e58fb21f3c3b653e38fe61e529f0c16d0a594f7e1e986fd0e020eca98ec3ef0cbe4c749ec52c788d2119496353dd806a4f5a9edc2070422065a9ecc247012a0ac29ebc61707fd21ae23886170cb60fac1238091006a0ac443583fe917323cc45c53d5840e08440ce53d3823600dc199850126864f4699e814a907b23cc41e4261808e09829e7c25102d204ac14285ff06354f361c3871aa7971edc39353c987d611bc0e29349270a4f1e45d883f914620fa84ec04f04cd426684c851309f6427284cd0990a02428a3c5c5fd0bfe1e2a69cc6431a714f160a181c8a7871abc1e780d905ad4f064a08943123d0f863fa83c9046a0f829dfc6af0d061b5a9dec7f707bd4eee2ec87ff0bd14ee630c865b048e02449b682af276f4c9c42953b5910220da9d9c0d3100a1fb29d8c3f50bca178c21053af82fe14340a553ad812a0aba996c6f10a1a046438e932d0625220649d888084cb099434186851b4d09966488681196d067e125804b04c9066e0cd8209033d4eae09984ec86830f341a053a98a6614fc5a452eb87924baa141c24d00de0b8c14153a7868a34e29d2c09d08ad4e8e4528879929a21e29d0c8f71087250c421539f847e4e460b6819c8ef31ccc9c840d38ef61de430440d181a2004c069539d849a0a0a9cdc09d08b134e61268d38a73307ec07c4c5795220bb462b5397813a116a9cac5d9046a4bac2f488ad11fb23fc47e5393808e099a9c8c3cd04d61abc16c81ff06854e3e0b5823f071206729c6c77703520e7a3c3c3d30f0e4e2e35c87eca71317841e987890fd9101e0268406a70f1c2c099831aa6e317c49b8868ea70b0cac28a811902994e0e309825ca703042c043537f824e4df602281e702b54dee08780ce8edf1dfc3f6476b8ede1f443b55379900e1eea9bbc91310ad4dd614c825aa6e71e44239868e8bf317e42f9841ca6e3244449d8902a6df1e44289871ca6db090c01982c904bd4dae32c868ca6c300f49b053698cb60b1c346536782f6052a9b2c23703314d8e06581d103ba08829b0c10b019d4d7e45a89139266244a9a9c6cb05f1041e0f18107019521ae9a9886aa6bb08dc11f83bca6b71d240bb8358a6b317ec2fb83a306394d5e0898086a6ab193c34648c391864d4e49d88b2a6a3071405f534f8032004c043534d918624ec429534b831a061c11053498c3600e428a83fea68f126420553458a02046c0a653438c3a0ccc12f53418e9205dc296533f829a4cf642c883b923620ea99dc8c31276209299cc049080d05763be858882af057400a8156a66f026c065408d8496093c816408b811a0044045533187ee4cc299ad335031e055299ac123044206240aa53338cb2119c34753318ce6029c22c532f81360b6c15e412582aa007c091810d0195048e092812304414cb6440893b12554c961f99324a5ff179436484b690c7094497f48219042218a460c8f311814cae3e686d91296253448e53299276230a45ec3f30815204e40988bc919f2494467531587e64c52993c93b10d54c962468623081510161f98404a6470f8c1cc48df82da088240cc81911bd243624b840a902f205c48648839032220a45fc817117d4c86315930ea63f231c49988dca63b110c40e886ca6371a3c98cc8c312762442430c93d10c14c4e1f99312a62f0fcc24793158c4e102a989c48f080d4c4612582609197049c0ad481d903a232a987c3f30811217e49d885e84cf092c133530d8252056a985c8fb1063249441846a582e205d401246a18d4a17d4350530982e605bc012530782d2059c01253058efa06c42c4530381b203ea69cc06f0509308e1e483e08e5b049c18d47278e5a17dc3934c0d981a0de41b08375182930366068d3906c6308a606c36706fa30325a2d303168a0dfc1b38b2c968b4c0c69c836516894c0e1bc836106ee2cd2980c54b0a9214cc5b74ac7958e2b0c29e8abea5ff049c380831aa5fb4bf4942846525294bf6234846f25014bee5a88da50a7e366a97cc23702d6067297bc1ad0362116a97ad2f5253211c494052f588d61194944425b8486096a979d2f30a9214dc6ef52f39bde14cc6f152f1808a056a977c4f10a064622976d2ed25de00a401690aaa5df4bb480980331ff14bb60158031006e3fea975c23507bd) (ReplayFast.packedGroup 6 0xe82a45c20b0432065aa44c16b06b5521e031939ca90b11242c354838fea16ac34493dda7ba0f32a40c1f1074151fe3be87490fd951f63118402a8f7519461154798fee308a07ad40501e951de3128262a8eb06c42c5547380f203eaa38c643083d51be224858aa8cf4ddc347545d84525172a26c7f328ce50da997c775265e1abc152891d10f2225ca2682d6a8db112436dc1bb0f12162a36ac6db0f7e1b52a35c22728d1519e47b88fb1236248ca3354699002308aa33c7970f8a1b5aa32c8331159518e11a88031846229c43882cb059a11cc9e754619006308aa2fc04104cd5176a1b93a103954f3e40193cea8b7066ca2cc16b0725515e06d84a6a8ab068c0e5545383964e841e654518efa162aa27c8af125134ae05b8685059d346e69585471a3551360fd83a0a8974ef404354498c9e511e35686d8a88b0f34a21c8fd124d5106468882ca87f044c045543d8d6e0b62434c869125150ee07d9439906a1b62a07c1cb281303f4a02c8311089500640c88b6a7f34f043cb53e7843206729eec79727af246c47b53d3818e07ba9e7cc23115a23f41e653c99172213a9dfc86f10a14ef602f806104414ee640d884ea7334e640e553af81f21b5c41ac83512514eb600c8082a72b036c07d538b80824c429c2c13327071c2c18e53738022006c0ad5363849a5002092c04502490ba61eb82e899f701149b143f787ee33ea979c24d280914de29b92f2a6df09349fc532d84924cb23bcc3710ef14d0ea0d9408805700ac9d7532f8fe64efa981c61526dd4b1e30a937287930f249ca456d8bb615b24a9c46b258d254623893dc929f1dec9c5494d849a503a4a5c3cf27cd250e0b593ce92830f249de493d84864f4a49dc3eb27ad24d616493b8926700e49e4492d8cbe4eb2492c037268523fe1219382820f00f408348f380724e1246ac03d270122c6127932e84b3090c12c42d7879e0b5a157c247055d111e1f784468bd308c498143cd8bb217a21a1c3cd068509ee122827a84ef091413b4279848a09e216cc3cf05b10b4e1e782d288870fbc221433f879a0cfa1cec3cb07390b561e782d484bb090c12e425f8486097a189c24906250f7e1e483de87bb0f241ee43db87920f6a1ffc3eb07fd13761f884dc882b0fb420a44d987e21362270c3f109c1136e1f884da8adf176c2b744a78bbe129a40fc8b1103d22be45888ae914322c445048959162225243bc8b110ed21a64588868906b22c441a420591fe0812423c8ff108d228e47f88d4906723fc419400f9146003a42ec8a310b920ae451882a910f228c443481b91e6206a478c8f311e120a6479882891c323cc4704923924a248a469c92511a521f6492887c90e72494439491b92862502474c94311d122664a1889890e3250c4384907929a241a473c94d11cd23464a688d0912f253444b488b929a222a39bc91b0e6d243e48d892c91df246c47748ed926623b2463c933118d209e499882691cb24f447249039276240a408c93b1021236649d88d88f9b253c3e6490b92a61f32484c9510f99241e4a587cc8e6f24d439b4661921e19822f8c9070be1241648285f09207240c2f84851921617c2427c9090be108164278204909b2134102481f90a20812007c81f001d206e40d800e902b205400748119022003a1cfc3cb073d0e861e583a0894b177c25244a98bbe12a2220c3ef088111161f78444887f0fbc21f44df87e2137a977c50b25dd508e1279422921b0fcc486440987e610220aec5e102b94fd612693f4a68f0fcc9a3440b87e6102a9f0c5e327c14ffe12793fea7f70fe49fd53a78c864e9a130c24b04c150de11993baa86b200c97553d98cbe4f629d2c3f727494eae38593aaa72f0fdc9cb534987d64d229b6c61926d950ce03285f8a71b0f2c9c6539b87ee4e6a203c3f3080d4ce61f99338a627012498953058b8e4c12a18c04b262150be026840485d70f5c17542638496098a25bc5e5096d0ae612782b8857b093c15e42bb849e0aea2c2c5e10b09100e1f9840288bb0fdc22e445787ee115a22ac3f708a91cb6128872c86af0f541ab435b87aa0d6a1aec3d506b913961fc84e487670f4c1d94285849a0a12140c24d05010a1e1268286857f093c15f431784a20c5a18dc251063513b61fc84ec89cf0fe4273427f849a09fa20fc3f5083d14c62f185308a5f178c297452d8bc614b21aac3d506a90d661ea8358863f094418f431984a20c6218ec25106390b0612782c088430fd4210441d87ea107220cc3f50831106e1fa841a88b30fdc22c445b87ee116a275c3f909d514a62f185288a57178c295458d8bc216322c4c5e10b11161e2f085868b1717842c552f787ee4bda075c3f501d550761c6941ca85b18949c953f387f24fca88cc24f223150ae314819ea683178c9a0538784a24e1a9adc3d526b550a60269314a84f07ac0ab42838c860a0a425c84b0409450e8a191470a16488249cc5ff0e49219e49c8866a80b05b4a028196911f24e4447542580ce0882a11c2dd013e0af2432c87910c9508641e892ea83f19043b3490d8c462432174c7ed05d20882075c06f0c861082073c0eb01ce0092a0ec3d50e7e05ac1ac541b89e61434284917289d30fe427451438a1a14248a15419849601049fa85f304cd505e11489010392212645888488adb06a43bb84cf0ad91aee11e81948813)) (q (ReplayFast.packedGroup 6 0x57647cd56298592096ab13c65b258d58962af8444a6ef4ddc346561b817e387e2d193329c1f383c70f83d507ae586ab11c0112c4317cc987561f9cc20b0c795561d8c564e4ab0dc2810be609fc008930eac331bfc9f556038122024c79596031f05585e197825cac2b197c9df93d89c3f387c707561387ae0f4417a56118dce0bdab07c62f050158361b48d46ac1706fc2ea47258c061c92b04c01100360562b03c7b50e55578e1e983d11e355326a648652850f0c6418b85ff00360a1a7d9c3d307aa3e84ad68f449c3f578c70f8f951f6655fc2138e32ac0b024405e4e1fac0a387cabf8e189c3f578c212957f1c3d5816af1842d08663df2b01c3d307ae19cc05382c0ac0300b419488feabff196c48155fd802222f2afdc65f088557e6408885304b957de28b92fb0a7a15145a755f58bfa1162af9c55f177157c62ab8ddeabdf14fc6f755a182320c9cad055ed894257ae07986cb098957a6429885b102220f4057814cabcf238442d55e59036216aaf1c3d507ae190c0378286abc300dc196817d2b414e5e3339396abbf188c2468406abbb0214aedc019019957661eb83d10dce043c17d54e3a9c60722aebc09310b620a405f55d589564cc2ae9c11301095746032841eab9f025432f8444ab9b189cadf55cb812602faae4c1ed0785571e0f683d307a257163db83c2ab871d5c286871aa68f189c9a355c18dfe1c8aadfc48b080556f61e983d52b7704cc385831e8d37199c34d55b9808622f2adbd5a9017956d624d88bcab670f4c1eb95a2ab630f5c1e8810f05e952de1e983d7296d4f3637881192b620c444428881107a24ac9e6814aab630dbc1b8814b28421c6aad7c1e7077956b63808318ab57024405f55a9904e215aad3c1e925e156963ab8d1aab47026c15c55a182964cf447f559f8c46125c201559d806e052c99e825cab37124c068559982520562acbc25f2b2b1c6cac9c90f10b156461e983d506320c5c2fb801504cd563e31384089c1f383c1eb83d12b1b044c17a4f1b8f6a0efa707ce0f086a3c6aac5cc0306d233c2ac4c6ff27f5561e2a38c02ab0b1f5c3f28764ab070104ac0c62904cd55fe1ea83d72afb018c13f557b900255e61189490aaef529412d54cd8e125332abac7750f2d55ce0598225039555c63139338a99f0384a67556f82da065aa5dc1fb01f54f5e2ca87730fea08a49eb94ba835706ec3c48588810306b40d5808100fe0092a32d46507bd55b60d18775073d55ae3a3835ca9c31fd42ca83cc868708cca7041658e6a05941a15569892a1a82ab3c85d10a1559636889230f99368e35686d684cb368c1328cb2aac7168c2ce8dd6aac30dcc0b087330685368e1328df30d12368aaafd55d16f615045b5555d8a8615646f4555b8aa6151c5b254478c9a511a96ec55525b9556629d8af68f331a0c3cc555782ee14c2574c59515d155563b993dca5bb154c5b7c53b16dd4ade6728953256e11c496e55538aae4beaaa8c131025a0882340c6850d0232eaaa7c5ab0b5a164c5ec554d8b5616b42d28bceaa970f4c0d78220aa9306c4226858aaa130594a845547854a5232aa2c1df0245550e0268158aa8354f46115461846a0a943bb81a928c254fe1d0953d9132229aa9dd3a305ad54e611a9460aa6f225c1d055358e021ca2a99c1a50b3a4f12a6bc90729ad4e661128833108e4e62a96c0b32a5954c613082632622502c2fa86250026117424f552f81b654b6112952ba97654a698580f8a9bf1ffc11994deaa4f213407c5525807a032aa04d409038d5466a8c81b5062d548e02a827aaa334e1ca8c8318aa4317dc9c9551f8ce20afaa8ec2292975546e3b98796aa331c242c448d391a623eaa8bc3550e860c72a8ac3032719544e49386d6aa23049c18b550f82ee14baa86c16d0a5d542e2d3944ca7af4f5c3ca53dd8fea4f72a7ed3d707994f0e15293c329fa0e82a84c7350681113e22781b90b15541e00d8154aa0b1fcc112868301624ebaa81d44101f5540642481caa9ff211c44f54fd913221eaa47c1a30eea523c0e5544d8d065132a7dc045019553e61808358a98b531422254f780922432a7ac03f277a0092a79d3bd010553c60218404a9df18fc20f546f8efa51baa76c16b033153ae2fa86030e5153a63148262a9cf4c4413180130bea0af2474c8e911ed5396115807501f5538e42388aca9c3036c07c54df8d5a036c9d754dd835606b401254db8dfe4fb241ac64f00f21b5441a80fc909b20c442654d991a2535e48e86d6a877193c03c943aa9ab127c3138728a9a720ac48c54d18e821fb2a67c6b7094d533638287eca9971adc16b54c9902e2152a63d2f7096d531640e884ea9872044429825ea983036435793aea97f036407c54bd8fc20baaa5dc5af29731fd41e654b78cd20aeaa5ac627261d237e2f188dea9671fdc61187972963246c45354af846202d4a4854ad82a6054401254ab854a0e8203bc07701f552a60d8946ea79f08d49e754a780921012a35c80128d5529642e88baa94721e4416419584320652a50d30906b5527e07084a8a93b089c2d793cea9371e242c6545d845202c4a1b945d11f607ec41880f8a93305ac1ac54578d5a515aa4bc0db095210b436c549581b25242a49c04501995246611946501f151aea3588e7a89e1b5a420c8e71081523e3cb884990922522a46c1a90eee) (q (ReplayFast.packedGroup 6 0xa2c74bc65b04b64edc1584e918dde4db4429885911b2243c26c871d0aba1e343c885cb2319395e194831b22b139462668e57083e145c9a08e971ca2429474892e89d2f449c8068e9182fe3a42728c11b1d2e05fc8538e5120793a5e08d8e9123fe3a5c754d3d126d93a5e193831b24f53a4608d86ef09ba238c41f814b06560ccc18d91c29caf395c88791e925a64b5484582c902fe24f272bc11b0a3210ac85290a7207a4034728c6ef04860b2426e95e71249390e27a84f3232938f63a495569c6717d42f984ab083a006422c4e138076097a705c0930cb211ac98d84429a6300cc016900499cf383c1ea83d1051a0a2c1c881911c6533162178e7898a7218442a47eb8dfe0c3e2b893fa84eb200c1e642718fd609c413a42ab803e033a153c61d0de20974188888110a509d67308e6f1e8a3a7c19383d704ea32fcad98f2b07a6382c67342759d3e0f4c1e8850d0a0e3e847688f8e84e31fac73782a71c86142c7378e570556394408c83270c3e00ec1f58e0f07a60f541eb8cdf19ce32fc187826b04ba214c42e827484df0914137827127710aae08c83270a16383c1e983d507ae337c67382ab197d0a9e1538503054e142c75a95c70a123b1a156c10901090aa608780d0854f56cc30f803b1c1e0a9c7928e91064e0464154828d2b4209740bd885b107a22e40a683ff086606fc22f95911c250aa6ad98f3a854f0a9c2178f58854f0ab430f803b07d6383c1228c531d2e0464153828d0c6a568412e817b10a6216c42c8881107a22e4487814d07fe10cc0df822308be0aa4378871d0e36240c18985b70fe2196ca4742a99c7a58bcaee42a7855a3a5c6298ff10232187c01d83eb1c1e09141e983d70de23aa4492825d1a6209bc138826b198a0a9c15493b89d531bc408c885b10b220f4487814b0ab21c6a74bc42f1d750aae1558e9698a70ca41938ec6855b187c01d83d307a20ab462995c71d6a11841ff88bb10ba3bc416283bf0f6a3b02705c2a518c5314e04a8e0f07ae314c7058327023234c465f8e978c3e00ec1f5824504d609ccafc4d3187a60f541eb8d3119860a946384e0b87a60f4478d8f5c98a7187c01d82c508c60ffc45d885d04be0c9cae38ede855b0ab430f803b07d63d3475483272bc63f341628ee4855b3a5c7058ec11eba187c01d8e0f07ae0f441938c5307d60ab2705c7b51c153a5e30f803b058a3bac74b8ef110a6216c46c88b907fe117c2368eb503da1edc2e9855d0ae23abc744c1211d113bc630f803b1c1e096c1468eba9dd70b1430f803b07d6571c76f83271dcb097c156c2ad10a53b7e30f803b1c1e3d4c23683ff1176217412d828d1eb13b460f695c49d9b1edc2ea4e898df2137a724c6210e550ab6707824507a60f541eb8cdf19ce32fc18782ac8583118c32c868e84eb383c12283d307ae09d413988511022195404782c09c17188424486670d45314e12e828d2c720bd25f5cc5304d62faa3f5ce6f1da23b647058ed51dbe3bac09086f91c9257241e987eb07a256cc1df83bd1d9a079c0f693051d123bc4aec8efd0f6a58f49cb8f011dca0cac2af8d14abb31f7c3eb86772c861eea76fce492bb23924ae481192c8224bcb218f010de20cac76f564380720464ae483d307aa0f441df83bd2c8606fc45d883f028e05ec1c8564180720f4c1e8883d1172590478083bf2c871edc3da8ef11dfa11b449d564187a60f4447981bf07793b7e30d803907a60f4438e878d078606fc0f6814d1de220ec98188b71dfa0ffc22f84611dca02743338ef708b210942558ede9c17392470595c9ac820f4c1e896431d121444ae4564387a60f440f383c2ac83590477583d307a2590c77881ed0779590e28895d99d120114aec564189fa13dc78087b71de158fe2fa8724abb3079c9864e0b9c16185c30d8efd2bc63c02aded3b50621382e7248e0b1d120f4c1e895ae9c173b44707833b1c92046401c83232b7a3bac0878e0b029620dc41d8881116e0c441ff86eb08be576477e846d08c63bc4772857109d607b47c14e0b82f605f40458e0aab7b0c8c01c81191c1e0cec37c8311110a20f445c814d02960ffc0df817b02fa117c705959182165772737ce6f2b2256f4724563d88be12742448ef11dca025432f962d8abe137c98f8444ab93572477855bdab7a0f4c1ea83d707a20c5ca888319003e180c38082c11d9a0efc7758ed91d1213fc3ef83d30fd61f5c1eb83d1077a07b49828ef10f7658b4772855f1aaa33441528c9cac27217c13c4e6f860239bc30f861d1f6539be7379612ac6f196c34656338032033aaeec03d2bb93e0e00a801f01993a0e1ff935f0d1939beb1b803b2c663e0cade9641021e39bc721963d2c7e3a0ab1ec3332c7a0972b20d6391cf158fe1e983d52b5958e6707828b021238cab1bd6332b7a0c047078e611f123a7c01b96352c2658e4b1e825d051658dab1ec6ef0a02046c429885b10b2236441e890f09ba052cb1dc5450e3558e61808fb2ac6f042470c563586663ecab19c3d307aa5442156c275055a240ab18c5f70c061a8a7c1c42f1f0558be0858e3c9f070c041e983d51f0654447d983331d3d3e0eade8f8907e239847078635051a0c0412283d307aa0f5c18b951106323ecc08b801f1d3e1bac30180370a020b0447f8f2b10a6236448184df0cb6197c2ae8f9b1f0658b62449396ac57) (ReplayFast.packedGroup 6 0x408481180930cb21e44963855f26e2244431784109e0305f4201441187e24ca446c8903088e136425084110a2e108480f4eeb899a163c7754efd87460afa778c77d0b093bae2c2855f08d23632772c55f1b193b7e33486a29da319a434f4ec190a6096a75dcb490aae363a75ac3330486249447f82c3051a416c82782db1d5f0af474bc5fd2739395e339845a82fb0124021804f009a009c00a80130022189c311840100e613d40be4e43a73a41424f4c6cb0995205632c846b081e27a4305c09308d602f226dc013057905f6721817d09e640a20bec5f70bea182c2f9817d09b613cc40a4e518b9606c42ea4c538b9617542e9c1b10b19136e26d84f3232d136e629913f0dde13e489c84db119a2324994881d105620642169135083e145c488846b0cb2024c1f885d3109e18d48958e510d1e02fc3c6960a9ca30b1c89682db0579174e005824909c244bc2ae85d289b7103c250841d09b5314e235865901260a64164825b10a6216c42b93291052244c20780bd13d357b4346417d89e642e2039c027002a004c7288073086a05f2430c3a3063920568c384590956191e216917e8ba7172c2e683b90639136e2169134881f024c32c8eba82fb17dc2fa860b07e2409c80990291ff20b24377817d26da214c42d8859264e2364414890f0e3a1e343c89023081e4064744855d08b6174c81081bf012611ac05f440f863a0e6c1d182b1202d05f612185f70c160ca4197901920360c6c18e834507360e8c80a90170c6a196c9df82b080e717dc2fa860b0be6009c00a80130022046c26d86ef00e605f481f8ffb081e238c46c883f10de24ac323832b205e0c741cd83a3056240b2323d03f0dde4d1438e9303037e1e342ea903a881f0fc426e84df0a2e157420f845b206a40dc31980930cb211ac511840f277105f6377811b07e2090c199817d201e191c26e84df0a2e157420f845b200e402431986590abe17c4805890f10761c749a2878d037e174a323c3330486238c40c88d910ba24ac47f89250e3a1c6c323867b0be105f619986ef02fa238c46c885d125623fc328871a82fb05f4377811b09ba145c20f8519211905f619986ef26da02be42c890f2b8501ce08d85f70c1617cc0be8073015e0ccc74b40af8dde046c30585f3102a27a41958861107a23849a281bf038a10b405749e98bea17cc62988dd118e395c23591c108b212ac4f44e578be610b48df841d1c6612848e080930cb2110a629c4dd0a2e107c4f4c42d237d218649789e8902b1bbc8e2832b102a24bcae1481582362052039c60b0be62184039829b0526314c8ea8e912351314e377811b0bee17d430585f31cae314c18e4e578bee0c6a629c293053610b41f88c5310da238426e84df0a2e157420f845b1d5d314e1cd82b11cae0d149ce82db235d01ce2f9860b10c21bbc08d85f70bea0fc4039833106360c7462988e309ba137c28b855d083e116c2168eaf8736472c8f591e5068a0e8c23591a12366288c31a82c72c29314e1cd833910de20846298e57068a475415883a3235d395e1cd91a905620e8c8cc42b18cb60b1c15840af89ba137c28b855d083e17348f3407382360fc472b892f126220f49a2814b00e602ba72bc60b13d31bbcae140af99fa27a4057800e910f10b48f5486182360fc412183330532395a0bec6ef02360fc4430888702fa3a5e14c825d10b6205641e802a82fb20540be829b0526430485d8e91868a0a1240ac6ef0236238c40a84dc82fb0fc43778887023620fc410814b02fa430418d8339068a42ec629c6352a45221e199833106360c7486690c106720d141d190bb217a091431a829300aa196c98e486190c20cac19990be90c31bbc08d83f110c20a4c14c90bb217e4334142939d04920ce416d8311217a2204443865b12562144323871a90c31bbc08d817f029620dc41d88d910b2137447f88158a2e107c21690c489b7046c2fb860b0be6009c00a801109b6433c8088299102a43c437c832704ba214c46c84dd0a2e107c2169112902b046c86782992bc24404894829906360c7419c83450746437c875863500aa0b1413d8c5304b5136e08d85f7004e00541f884db240242a412182992bc24ab4748927d06360c7419c8345074648bc927863500aa024413d88611029395e72b825c9d230a64013817f2b41136e2fb860b004e005426d90411d2241041648c629d230b24193906f1d220c74828839b07460a3474b905c9d230cb418d834520f9136e2fb85f50c1617cc00a801109b63a4423591f31c6610b48f64e91823610b48f6841d083e12ac250851723e6024c32c84431192206426e86f9238e128418e839b074646e488a84ab23e5136e08d8027002a004c00883f104860b2414c825b2bc2214c99488d91cae0c9c748800500aa015c757841d083e128428b84dd09b617bc2ae845b1d6a3aee23584429d5f4a4c9358eaf24493ad694d926f244e3abe1a2831a9d23236442f8027002a004c00883f1102202440498e9106360c7419c842d1d5e107c28b84dd09b617b42ae827b08b6489c1a2929a9d5f0e8c9244e9180260044937845b0aba136c28b841f085a49aa72bc85b107a052c03995e9184939462fb860b0be6009c00a80111ca2464c8ca913b204a42d472b8e910a2e107c28c917c9caf0b24194832f1cae45648b4831d068a0e6c1d191452292)))) (q (q (ReplayFast.packedGroup 6 0x178c2f085a50b2216a46cb8bd11bca123c7cc8c9703ce3afa6f2c5e31fca16442f085a917a2083c10b81ef2292054c7ee84f709f23e64a5a8ff496d3178c2f08b690b222daa57bcaf709163e6451d8c971d7e45247ee84fd1fea36162f081eb19971edc2e74af794761de466585e315ee2c22665cd851f324bac2f08a6d83d6173251dc7790bc62d745368a3b1f32332c6c2d4f1285e4c02665c48b14db17842f18dc11b861f743ea820f042e3f942c9931d0b2e362c6f28bc514da3f2c2af8fdd27e6452437f81ef195712543dd4a6d9fca178c2f08dc11b86165c5e2931d1bca164c6c587dd0faa083c10b847d08f639f40f78fef0f76054cac093d1193528ee51d8fcb08f2178c9cb8d8a9477163c2f085e31b82370c2f28dad147610e421e8d8b14da3714356849109263fbc73e8951006a22ec4158b57157f1ffc05d8921845224841e64a6d8d96178c2f28dad0bc2370421c8d8b097e12442498abf1fde39f401a8e83059202c477d8bc503d64e2c98047798bc629b43bc8ccb1b0a163c2458f9919560f8c9dacd6b279e370a655ccab25d7325c75f4caba29232aa6c2c45f0d963f946c28495091e11f47f78f991f96185c9758659276a4c7434589171172151c1ff53b58bc617846ef8dc30abe14442878fdd1d7e56247fa4d859fca1f743ea85e3041e085c2f08e7d1b0a377c6e1859d0b362f4c6f581ef0d2e1eec0a9958119524f447f74d859cfa3f942f1931d1bca1a5c7f78d85276a164464d53b58bc617842a38dc0a63b178c2f085950b4e37026f2c5e30bc237242c88de4a5d700ec01c8efb28623afa6c2c5e10bca0b24a988efa9ac34f1c0a34ccb8ef24c749da835f0dce178c2f28d851b323fbc08782f305e2323473e8d6119960b1c40192eb281b038435b953aa7a30b2477d53b79f6e0a2c0758f1ca76b4ed47e586e71fde11ac0878e7ca76b17842f2845508ae4e5c2fa8013117a3e629cbc5e10bca4e9484c8e7d08e23fba98ec5e5098532ae2788fdc8ef31de462b4c978a2a13fc7fa8c73a31a3f7262bc5e509812d5e3ff94371243510c36c477994da0d7c70085e30bae17842f28b57195632a46538c970ffe1ab436c8921124e2474494888f11fa228c43c88af286a31fc1c4838f17e631cc65687330ef2241c62b80db286e15942534b5796ae3fbc6f08e7d2637043c924c3e305fd37862f185e505923bec1f182ff28164c440898f99002238dc20d84271f6d2d5e1af85e30bc219dc2488fe507c62d5c6f38de10b2237125abc5e30daa24a44578b571af22db640083dc96af178c2f094351aee16446b54a6d86be178c2f28b5716d62c245368b6d0d5a1ffc98e4a6d94da2bde2f285e316ae17845b48b4b2636492421c8e7d1fde3f2c16393311e7929b62f18af7097e022c53680791c6d4c7636c8929115e50d41f18b3ea49317942f18b570bc22da484c9248a63717942f18b570bc22da49d29249969610e47e5522f81e61322913c23510061dcc2ca8941244b52c43ca51e78e9a178c2ab955ca0a3414473e51e580c602228e0c063007e0644ae951498bc617848a4518d8dfe4fca8a4c12909cd44e61fc93aaa22b1ee4889c1eb0b9d437e020940c9cd30ccc12e4e4f9cd203ac72750a38c4a067a84cc5e10bca199c22a505d8bc21ee42e550518bc6179421984251c0a39a4817c0650835408e5e790218b2a2f1a741c6590c2e3a0a80cc06f28e12ba65718ae915c9405e405876c8edf201c3b7501582321bc4195814b276a0c4a809c60f2b853fc61cd82be9d6b20f44708eb484f3017413c4f5d812611a4b124f59859224927a9c899073d3c6e161905a9c87390c194832b2025390e80c8333205d1bd6049811b038a11a42af814d106e4ca446c8445082317bc26f426d8dea1be41cf40af808613347808411015e122c84c40af809e010c057904108223c0422f8027002a004c13686eb0df241bc7ac8f1b212e120423f90a921463d4c4129327063a0e6c1d18e429eb30b2416190a920ba19a477e4f1b815e010c2088f011e3607147ae4f1b812602bc021802704da17bc780845f017e209499484450abe3d72721c2b120b909b602180af1eb241741369097009e4104208811b1e02009c00a80131c860b2485484971fe2428c0e2855f1e360532721c043015e09b484b80930822046c780845f004e122c85181c50abe390c05f4ff1864e41bc1d18fcd863a3e3e30182be9eb3010c057826d212e013c82084111e02117c01382c31eb23d7624590a29eb3046c0e2855f2b56390e26f88d9104909b60278043015e4104121841102363c0422f802700220fc4240847f2152428c1648619038a3cec193906f1ea62094414932710b6096c7ac905d0cb60244157890305a209b43178e429eb3004c3398efc9ea70714ad5905d1e9b0e8c88c4f3ba67e4db2057cf01091a02ba78dc4df11b220da057c4110086013c013801300223c6c81f80af21493ad60a5854509b902be30e83330dde02bc75a4f258eae1c6278dcf2508223c0478d848b08221404377811b1e02117c021804f207611dc81b80932c593c96027841100863c0478d865908ee40da78dc6150a021bbc08d802706664db4754885310b22364487963b09b91046780848b009a010c8148f01204613e42469027009e010c026901305921bbc30e824308be00441f884770916) (ReplayFast.packedGroup 6 0x139c7ad8015022e0cac486814b1f3220ec45b9348a963178c2f085150a023e647ee890d002a139a9e6ca6d1f96117c232947d1f311bd67f786f5006200d475f93cd1f311bd67fa86f5279a52c45bb553187c60f1aa58ca6d1f96157c7fa8f990a1e52963bc85e10a76372a9e6ca6d1fea45247ee84f91f961f742468eea8deb163c0558a6d1f96178c10782170bc23afc0f781c50a2652947cc83f328163bec30e83330dea053c7ee883b107a4eac42c892f1eb609743789015279a1c741cd8f770f1a0f8c1e154a58a2607145368fcb08d224cc9a48f5b11764e0c41f8fdd0236051a709c3ff294a384a9dbc2c72c4d489e2f185e10bca115c22a801f0c0613b2536c5e30bc229b47ee85e5244e117400f84e6a44f29b47ee860327e529b62f085e514da39f4665c47d27492c2e2f08bcf1ba2165c6eb4a6daa463cf49138ebf285a3fbc53682c719963f94585942b1fea1e4427c8ca49617489c75f942d199629b43ee87d51615332e9138ebf285a3fbca918f3d058e196c1f885e103d6332c3c687b71fea18542e6845f08fe1a3c7cc891709fa22e44a84ccb8bc2173a536cefb244e3afca168fef0bc2332c22f847314da3f92665c03301be489c75f942d1fde0b2430c95231e7a024432d87790bc6179466581bf03d602fc7f2882b1052246442d868f258e096c3c68ff50e4e52c40c88e370a324edaa58c7d50fc61db2665d2271d7e50b47f782c90c32548c79e865b199620944158829264e246442d82b10d1e4db41cd94b0aa4717842f294cb814e19cc22e4ccb8066489c75f942d1fde0b242f2960501e6332c7cc84770985332e1f885e1299613dc27e8ccb1fc9532e32d82c90c32254443588bb116a0e6c42e891326da1a3ca58c78d07820f8c7bb832f06423fd47ad9491824e51c6380831ca44f489c7f7942d88f64262913d2271ac24c047cc531d88fe2c72980c47716393586018811b07e213fc6b089509997332c7fa5227838a3f940df85e10b9a071423c8fe497a31e342e745378032032a06fcbd118e6037c3bc930117a21c343ea87e30a6e1db41af84cf16c2489c1f18b3ca60317845b9853316bd2f463ea87e3263a1d9475f853716ef45247ee4b538bc6178426986f11fba4eac7ad4b4d8bc61794218841b00ca38da3a8c53b1649037e06f8b530ea21de42f185e116ee2d345a484cf1fba4fcc27491490dfe3d6c75f8ff506562c6a5bbc5e10b9a3fbc1608f99163a3f2c23581ed1cf92c762f085e508ae115455fc0130bea22f2160d39708c63f2a06fc75101be172458e8ebf08be2d4c7f7858f0bca11e4249848b1f9639f47cc86590062024c30b8c9707fe2d845708b55117622d4415891305821a2ca2e86ad157d037e58e8ebf0ea22d9c64b848b1f31037606e80df10212c763bc85e122923f7458e8b77099e2d9a58ec7510b92055a29bc7790bc6178429b8b1c96b71f543f1930096a717842f28bd121323f2ca168b7716b610e45a9542d8f721d4298ecff50ef21f543f187650a1a2c72980c7652bed2f4624887518ea23f942f08bd11fca17849808b7297a3165498e4b11841e085c851942d03dd2bde314939295c70e8c1df47519fca17843a88b7716222df23a8c7dd0faa2bdc77d875128ee1eea3a8caf71df61d4475f8fe5041e085c2f08629272639f40f781c515ca2b8c2c8947095ef3f943a88ebf15ee0c9c7ad93831fba13ec5e854718bc251c29c1c5e30bc244e2594c5e30bc2179420c841b0bfa006422e47518ea2055a591c3a307792c5e01d957707fd1d463ee87d50ea23bec8518b0ba8561eea3a8cb291eb6079c73e83bb07721d441af8fe50bc22c5c1948ff50f6a4e0c7f782c9161a16445854b178bc22c945918b1716322bfc0d48777100608d4161953f07bd4e0e0f38e7d0f6a3fbc1648b069653079c73e83b90f1a3f94093831d27061bac2fb87011fba067c7fa84f91df618740198b290e9a1c6449788b927a2550c7cc53d188de0ffa5e8caf504aa2c1a594cfe51fea3f7427c8779163b2d8429e8b6495d3049c0ac4a3ba8421c723a8cae90fba1f545e887bb0fc61d9c7fa8f771fca380451d8b290ea22c943fd8b1c94770cc451d8ebe963b19dc2eb85e10bca2c8c58e85970b262b7458d83b90d2e2c5c59387770d5a55925e8cfe517a24f42a47c23301b652429e8cfe50bc24f42574cae915ed51c65af8b610b2e2b829e8cb7316ee4c762d38b5e97a32f445be93018b362d825e8c595162316445b34af79fca17845928b230b222c7a574cf771fca17845e88ae915ee3bec19683211d7e3d6c0f38701024e39f418e83a31e7a0b0c5868b0b0b2a2c4257bcfe517a22ba47bb862928562bda975c7010e552ba62f08ae925d63bec31493931cfa07140cf8ebea5d74c047bb4bd19eee3f945e892eb1df64c0619681571d7d4bae2f08629272639f40ab8ebf038a2b94571859115c13796a168efa97a33ddc7f287790bc21ed41dd8fef17a21c8457b81e7285639f477d82c9161a2c2c2c88b0697a33ddc10e85e30fc617945a2835906b613a40758fdd0a323eda57bc20f042e3afc0f7939315ed2da607094ca95ef0cb477d4a3b8fba1f5438687bb065e428c77d47798ef2178c2f08a3b15ee3f945b48bd11bbe16646cc8de522923f742af84f71f9611dc7cc4de59d7e4c0428985111fea563c7cc4bd19fca)) (q (ReplayFast.packedGroup 6 0x16543da8dc9149e36dc26a80dd0a3614642f3881f11ae1292665c5e11b1a363c2ca87b51b2923ce8c68fc31f8e3e1c27b846f015619dc479849f19152e568c680ab041e085c2f08eb91d5a07bc759855f172a332c2778bc699973ab475c918d1d66157c05587dd0bc2332c7758dcb0b5e37443da8ec5093e0b24313909d1d19332e8c684ef1d652e562af85e1193a2e542d48cae98e7184c019825e96ef157c744483b88e600d41ff88b3117622d4994882b122620ea5adc62f27623ec251dc127063923ce164942b1dd120ee04986591eba111441d82c928563bba41dc0932c351bd6373869c8583121484c40df8bc21794665400181be23cc7cc862700022d3475f400181be23cc7cc8627000205fc2048e3683d3306c1b58c1081bf178c2f08ff501be117c5ad8f99272e186c1608fcb1fde11842328fe51cfa54ec2e685cb037e07a43c68ebf00721bd451d8fdd07f24eac9f98f5b0dd620ea51dc6ef14764d125adc0df08be17842f28b5b1cfa4e947e58b771fde119ca7b8fe496ef037c5ad87551cf92d6e22f800116b63f2c23584691fde3f94a9f86231d7e56e40bf8e3696b7117c58e44d1891e13423aac0490c4656d2268c5e507e7043c26140df81be23cc7cc80010faa1f8c3b283f3091e13421f9c7e30faa1d9463983f30001037e63980010faa1f8c3b280df07e7151429f8dd481bf3fd44798f9918e639f43aa87e30faa1d9406f83f31f96000423b84d182f6178c26843f3800205ec2f183f31fca122c8f392fa9073122c45e43f3812624347db83ed00860fcc000817b0bc617842af8fdd275645247ad8ebf04920cac08c8031038a053441b88391022209c02980bb01e6020a3aacb5b1f9623cc7cc800102f61f542f187e30eca11dc3aa4b5b9c6e2d6c7f2800101be05fc2af8b7696b723cc7cc8c73000205ec2f1848b16b6362a64bc5e30bc2139c9f9801b0bfe4ec2639cff518e6143475f4c739fea45242798fdc94db0b1cad5475596b61346aa98d9881bf00043ea85e30fc617843b280df2bde378a06fc5e30bc21514af8400194da3f2c268865918e63e6423187551fca325c7ee855f09ee000406f8ff50dde137c0048003088a230c49d40df81be378477d400188c6196446e8819118e22dc22280011275037e06f942b1d7d378606f8ebf18e63e643aa8fe5192e3f7427b8a6d1f96157c26884630cb200ec49d88b3265223642228e89012a3d6c79e88618e02049c43040df98e63e643aa8fe5192e3f7427b8a6d1f96157c26884630cb2037c01c811b127622cc45d932911b220fc7ae84451d12137c0a3814b1cfa02547ad86eb0dde06fc79e8ff507462bdc1de83191df60e241968f76992f1d547f284d114da3f2c6398f9908c6178c2f083f927563d6c8a48ebf0072144408c893b117620fc0a3814b038a0cac1938e7d1fea2bdc77d4b538bea0afa3bcc06527611d566398f990bc21d542e78779192e07ac75f47798bc21d542e781bf18e63e64a5284931cfa00d45368fcb09a2118c2f1893b117620fc0f58ebf1ac2051c7ee811709cd1d566398f99294a124c73e803514da3f2c04984d10c2e118c32c87791c02175c3c687b71fea54ec49d88b3116e22d4994890f12261114207868f0d161b2c3568de11eee2d4c7ee86ef0ad21c64398875526552d4e6398f992a76134430b87790bc617841fc93ab22922d4c7ad8ebf06561c72a9dc51509fa2dde5bb8ebea94b17842e685cb0b1e13446398f9914da3f2c23181eb07763afc64b8d8f279e357a639c5e118e6122c2e681eb294953de2f0849903da1732639cde51fba31cc7fa84d10cee29b47e587dd0faa17847f287bb09f2157ca58c7911ba152966f28fdd01be1de410e820f032e14644868fb69bcb178c2f084e727e600542fb930e98e7379463954218c4e2d326f2c62701be1de410e820f0a323edc4868197169b0134987490d8bc6179481748f3969a108c7db46f586663792268c4d11cfa3fbc2f185e10dea3f741fc93ab2292139c9f9918d1eb63afc00a801b0bfe1bac2fb8ff527623edc41d8fe5092a144c5368fcb0ef2179445e8f9908c210346c1483b8656178424e94f72962172c2e68f990f1a06fc30d871d284223ca37ac4d11cfa3fbc37a8fe5093a417237ac83b1fea134473e8fef14da3f2c2f0855f09f21bd43118f9908c212546c6483b89a239f47f7890d10763f92486c5e10f6612742e5483b9fde18842688e7d14da3f2c2af86f509f613dc75f8f99093650a237ac4d11cfa3fbc5368fcb0bc212549898d8d08c23e62268cfef14da3f2c26886f51fca20ec7cc918d1fba157c27b94a490771bd43108a6d1f9612347f284690156178c10782170bc222f4a1480151d7e07bc27381c52be63f7237ac7b30bc212442e544d194da3f2c0498fef01be1f543f185e11fea1bd47f2883b22923f74268953f1f3213f401a861b1a1e22cc3b2890d02a654eaa9fc497279b188c2034d0f88ca0ffa268d1491fba1de426884d50bc2372c3ea87e30eca14f46e7490d8bca178c3bc85191f6e03ac78e824511b21bbc5368fcb07de037c26f881100a601549d88e370be618bc0c8890304ce3ddc21d8efb0eb60cbc687483b9fea4f3475f8031121a3f74a9f883b116e4d247cc849720b954fe08d94b1006217840a381bf2a771ee42e7490da962178c2f083f92756) (q (ReplayFast.packedGroup 6 0x3725e8c5e110b6215c4148bd0996300fc9fb815889af38747b491c11e1d003e5bb8c971dd2361400085e103d632c400784d6996345247e180010c1a32c46f2c1eb1bc706440ab4cb19faa1bbc00087d50bc61f8c2f08f6d0ece0a5c3ac832f04b632c4aca4de1a86203725e8c913017e1a3c0df8bd09bbb10cc0004dad891653c264bcc97006a00cc7cf940b1dfd332e3099374992f36b471d8fd10002325c77f82990c26332c7604c97a816325a665cccb01260fbc12186131022096c08b885b1052377402684331f3d37762f2815b037e02e405f80f308be130a6e4c61304b536b601f8d870036365e0f5815a9b0f00fc9ab4d83807e574a665c5e30bca015c02a8fbb01d63c7a5deca4f001603745de85e103d6003c64bc5e71f3d2ef606e800b0bc22e5406e82c92862179c76e4b778bc22ddc5cac1eb001d2dde0198035004e4c4476e4a4f81ba293c0054b5b8322020a527c5e12229292ea158fa4948719a415f4a3f8226130a426c6350c66158e76580eb1dc5135e2b18f8681bb002c26b80dc903b213407d44d789ae3a8c212800089af000424bc48b085a53c470440dd9d5a002c0008ea701ba207475184d71d8a188c24b8a398bc61794afe841a89af17942f180eb1d1e24347048055052600a464b8eb3048a024c1f786f50c1a196426b88532c523a34479c62b009e20e226bc81109ae240a40ec81d1d4d037675380dd1d46207646b800081bb17942f180eb1d1e091404983ef00021bd42f08c9709163acc2e5905d0f6e3b14764860d0cb211ac37794c4801f122c2e6400b800203740078eb91d5a002c751881d1d4e235e48684331c1120762128ea28deb178c2f286350c663a3c0758ea680173b2400580008d631ac46ea85971799129e5de85971b49002e30784690bc617842f28de51d66157c37784f9094e3a9c319800b0cb23b142468d97081a361a253c5e30bca106420d85f30c5e004445e800b091a1964762400f81ba003c37a881d094e11a48a487d50fc617843b288d70abe13bc6e748d78fba1f542f08fe10a0a373c6c98dd50b2a377424687ba894f003c06e881d2292178c2f088d71fc213bc25348d78eae0002430c7570eba3dea40ec001086a10a4713890d1f51002e2af83ef1eba232440e8819109e002c26f483b8bc6179431a8633103f3c3c0758f808deb003c06e80010faa1f8c3b285e71f0e3e943ab85050d62157c8a48f8c8d6317846e745e7885e0002253c55f1b9614f46e044438bc6179479180eb1f7d003e06e800e887738c44868fb0801f003c013803500663e4c9908ef4801f3fac8a48fd90dde00043078fc70126003c25385e7279a3e4c27e84650bc617842f28d8b1b1a360c1ff84d50876110c45944a7a2923f647f4846b1fd600043ea87e30eca13cc3ab8d92801f3fac8a48fd90dde00042b0860f1f8e024c1f787d50bc61f8c2f086b11fd219643b284f30eae371c6e78a4b09aa146442884a7001d1ac6358848d1f251ac62f3845f22923f6437785610c1e3f1c04983ef043a1f8c2f084fd07fe22cc46c89030caa197c3588f391b963a2426f8f57022e4f3c1d18d6d129a0c5c1f1835a8d6345247ec83ef0bc61794358843b1b59179e12190a31de915862f185e50c6a18cc08ecf1901d63ec206ec001231a2e54a10811d1fb23e4c27880dc894f15847d840dd815600045ca942101ba04747c984a7093e119401a8611231a3f6404983ff11664ca446c85e7088a3a2432f8f5710c23ce22f3c5e70c420004308918d1fb20fbc2f185e50d6228f46d68a3908761bd409084d71eae240c380862f0e561a4c30446f5800220442b084251f611ac626a88110ac214647d8456180a6178c2f2841a88874ca41f785610885179e121942b1de9129e2328035000218448c68fd901260fbc2f185e10bca129c6c58d8d1b06288c1ff84d309aa10ec45985619022240c029841316b5129e2538465231a3f642f185e1191e133c64644a7a8563bd416482c31fd23ce43108660823b03743ee811d094e18442b085030bcd19863da8ede8cbb17842ce85a91b39179e234918d1076332c7ef456189ee3baa253c469231a1f742f08f8d0abe3bac6ce85a71b421ed47cf8c8f28560b2476e411d823a13bc8c684a58a063e3208ec0ab093e03742348093231a04742af8f8d0c2200d49e888bb1056129c05f81bf0b461292253c62128563bbc1618f350f6a1b9c08fc6690d390476055849f0c4203742348093231a04747c68611006a4f4445988b7265223bc2228655094e16fc3c686f4823b02ac24f80dd023a17842f18dc1147e17946d7862101260fbc85187b51dba1cac01985ff0e023d245bb812111c6003c029841327623e0208ec5e50bc236bc6e580ab093e188433b80dd08d2024c38685d70c2200d49e888b3117622dc99488d9105623bc7ae8b770bde197426f811d023e129c2df80bb0f1a1fd406d82330f261cac4a387011bf20812253c5e11b9602ac24f81bf0b5e12963da8b0a81bb46347e18fc71f0e184401a84f727a222cc46c88f31fa2188406e8e891e9e1c04b0340dd9f8e46347e184f71fa200d430893d111660fc42f185e50ac212946e18db11486134c26a80dd0bce3ea43198413120620443588091094e228c33045e78bc6179420d80650ac710cc71344a5a31a3f0c7e3856307e237f42f185d70bca) (ReplayFast.packedGroup 6 0x3c4441d884d28be560c2fb844306620cac6da8e271bf920ee193832d1bfa20ec6da4de18ac20c841918de09c4f3c441a2831b00363a426fec5e30bca37f270ac5610c6618d400580dd09aa2f44426832126fe3d2a708c29904b9382619c83451e9604641884e01ab2609726f0c0dd1099158631986350ac2378422148859e2220ee0318e908ac318cc31a8561231a37e22b0c5610bc620ec68b853f1a2520ee41d8561110a18d431984351bed2dbe2479428910b2dbc31986350bda18bc4868f1127ea018c748833928163d2c42681210622221441e8e01001613545e894290322504c06381569c0300dc0a5483b885e20ea2b0c6330c6a3804221918d0ac237e4278883a9c0318cc31a84f30a1a38046fc45618c6618d48c68df909ea13bc0058561268e2f425b7c6330c6a2dbc0058bd11c1237e470884ef09e213cc2b0883b268e110a708c6350c6636d45b780dd109a0a5c3ae87e30faa1db461d4e0996de38068a484d49bfb3d2c0758f0896df08741078137033218cc31a8db503021f8c3ea876d0eba2dec2f18b6e9bf3178c2f28f1501d63eb26fbc5e30bca388c0758e109bc31c343ea87e30eca56926e7c4d5024e002c9be8bd09b6b178c2f28f6b01d63c2a64bc2992c0132260f3933697a3178c2f28e4e893b12743dc85d0977b0a3414c8e10972b026c77e484d8bc617944264b778dce0be2594c09b05792b1e3109606949f13dc2308ee4949741447324a3b83220424a0948d7892a235a48cc3450631235e2f286e711ad1356000800b1c8e13542688ea2922f17842f2809d08b9120e2f085e509064e9246bc10f098d21ae72a95231cd920760938d968deb196448144d7848e1834aff40dda862037224bc31b076509b67e8855f1fbd037600582611c8d002e005942d0002037400584d526023a8a06ec0dd0182002ca91800104da3b3c26b8ef5092e4c0476e449788e6196c16380910c1a0fac01a84971e0a452477784f712a221ac45988bb116a0e6c46c882b1226524405f868f1da6168c74446498b4615ae2d78dca89af4c74269c42f1db909b600080dd001617842f2930104da179c23c845708aa00642fe93b108523e02136d30100021834a91826d09a63ce479783eb22923cd427b8951116e243c2b586ef09ad15aea91942b1e81135e3c8871889a74c04000914909a6292c00093012292134c324860d09ae15ac375942b1fc213dc37c886b1ec20e6c51d4649800218d4319942b088515ae238803507d6196c1638247120a240c9b88827116656ac2da895089af50ac7f544d38cb6091c30684d307d6125c2b08fd909fa1bbc9e4895089a7196c16382470c1a3e3441d84d31f2509b6980826c89a70fc423987910dde4dc2136c0010eae09b224bc3eb0a1e4edc9af895084db0004a15842f1f490376000826d00150306005800101ba0304136cb2908523eea060c0c10122002ca9180dd0a3600cc00086130486196c13686f509ae3acc26a8b291d463a9c23b849709a611cc75c44d784da002c000922709aa11dc75144d591ae109475344d387e2178c2f085e5191e322464684d50826134c9dc426d8182196c005952301ba146c01980010c2617842f2826d244e115c22a80130032007c2fe85f52762135c324962919960a5c146856b26a9192632d85e510b6215c41489132c0a57ac34644d788e2101c019861304863e0441d8f8d07da1924429962919960a5c14684d68c93196c993890305621be4377839b1e9252447d2456b8122244448b932710520abcad582d1037e4e740aa8e1103223c2a136c45f0182196c005952301ba146c01980010c2609b4ad5882b1052246442d856b0d1909b600580dd0182117c32d95230a3600cc00086130bca11dc136868d0d96192442d8829245e5812324c0330c2615ae327962884db196c04880330c26090c488891712324c9c414885d05620abcb0296291996068c06c8225052e0a3426b80fb07d620b42128649112e45245948fad04da240a060c00b2a46037474a95231e7e000428d80c1149e184c12185e10bca2b1c913845708aa3cd400c86550bfa17d430183f127623cc4319856b10a6215c48189130dde20743474ac7aa46146c79f800101822b1c23b8f391e7e146c01986131e5e15ac42d88b927a213dc8a48f34958f11e42f085cc949f178422f84730b9a3ce22b5c0330c2658a414b856b1e51030601986132a4617842f281bf03d6293c79c8f2908e60a5c12d885b10ae20a448980bf0182023c079845d0caa1a3436584c8949f06fc01986132a4617842f281eb1e7211cc2b5885b10ae20a448980bf011e117432a85f50c061a3c963881d8f1a1cac7a0456b8066184cb148ccb051a38548e08f068a370b241618f3e81bb50b4005400f8c561022005cdf9001603745278bbd192e3784007846b0cb2024c1f78b77000218348a48bd10a3658a414b828d103a15aa430d329081d207600087d50bc61f8c2f2811319621d940c88f7b10c23dbc78584f301d6371c28c8f6a8ad7332c121860d2292178c2f085e51c56390470886ef01d6388c0f586330b9e1e349b8451b9bf2002c06e8a4f177a37840079149000217847778f050eae146c7068b951bc2377476e451b9e0a37dc3ea85e30bae1f8c2f085e500e2044c3b284f31baa2b1c6e38dcf1b6a08cc06d851b0ad620726fcc00b1b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x4dfe037939ca62f01ac98b537d8e420f1a9bace4320814dc684790a7084a421a9b7c1bb03620f129b3c3a506394d7e2aa955a8a6f004429b535586ee2fb29a3cb0d0a7a2c2299fc37f17cd4cb62ab854519514cae895919b8656466a990cb0f196a14fc656531d83ae032a8edc04523b54c5e1a58284a60b4c14819842320694c16215843123b14bee00993aca5c70ea415f522fa24e42d419590eea44f07b406851e7824605528edc1e702aa470600f80caa22b04fc5c950c788f238ca84ed09d23b611ac861509d88e2118c863505d8136033a828d2cf25c61194894502382560c6a7fac03d019d3fc6256939a9fdf019420e4fe58de204641894fdf829a002405f4fdd80320af279dc0331e753aa60198ea887ef19ac1fb42a786520a9a741c4631d053f2e2ca95549f7f00dcad047998fe61e627ddc23129293edeabf936e9f5b0cac9964ebf825e3afa709c61f1c2537de2cb8df69c23184c7084fa9821254927ccc0332c511de631087789a1f00d4687476f87a61dba7acc2431eb13dde01a93d09eeb165cab14f31858e3cc2665c02d199519762d9865c9a6300ec6984f5d8b8a55227adc22728f13d2e2e1946e92a31714a5443eb87d62542496c2471259249612189249e8304dc06e4f3f8bc24c1278ec0891e393cf6128824f1e6b0efc1e381af07653cc6048865b055d3cbe2b8845a9b2f012c6cb4f238246056a78fc7492a1d3c56399834091a70f3446984a89e2701b420d4f11842208240f74f0f8b8a13aa785c63b08393c2603482209e0f151c2aa8a6a9dfb3bf46eb854f16f93bf62a3855516cd3bee77d8329064e45fa77dd153066649aa775ceeb24f60ccc8ac4eeb86520c9c8ca4ee5a56a0ca492f4ecb9c1e0a341448f749d8b561c6034cc5998a3982760d3f1050a05a4a124ebf842e0854753d4cd06393a8e2f280e504413a5647688dc973b2e7474a8cf102762cf274ac143027a2c625cecadf173a04fc5d9433786060cda748c6ad01b622b445588331146248ca4b80fa9d1f1b0430443c990060f2273ec6830fe61b5a72ac0db0d5a12a2727c7010e45391e23c8e37814a15e422d4e138076384a713c09b057d38263e987db0f7537f6402876496af1ab45ab4df7834a37da6fcc23329c137de11481ca881718ac2054dcf86660cac7694db580924c5a66fc7dd042e23041d94c898b2e2b025e8c38903312dbe01b933f04b928e61968be69183079c9fe4885a0462f22441c6f909ad213631086690ef10ab601e8063055920ee01e8063270120e616d82b8903f562c66f456387460f12208c55f08223d72044c4290111126e1a2844387c60e4a188c425088503ae04484250622463407584f51f190c4624d8613048603ac04483ed0ac2178c2f085e50ac63c3c7d283330a023e341fc93ab09ce4fcc7a48117003e006c2ff86eb0c0611747c3842d1c3a4fd419c939d0622220c2f882db0cbe3cba2b1c4250111126e075849b0a1614347d2449b893603ac044918d084a3e3224dc0eb011213fc2808edd1f4a560c221c42d1c3903ae04480eb0bee4fcc31384431b5a126a276c48b080903ae20480890bc61784075849b09ce005441c449b885a13d4715444388863fac2808fd88887144c27d8fe08583230442d40eb81d64634283850d1fd503ae28384f51fb1022607582c1281602246fb8433103d0b062f185e50ac503ae27684d501d645246fc40eb89da002c5e880891bee184c121856107e2213422186ef01d63c44160890310a6325c6e78dfc8583195448b82c11f5103ae27685e30bca03ac41d800b17a202246fb8433103e188c24d8a389077213422186ef07e213b40058bd1011237dc01686130486158478f88851206214c41d8cca910b195432c89171e25213627684d500162f444268b6f103d213604484331bed20ee27684d500162f440228f1f058a3c1c0878c88903f178c2f2881e89db02246fb817f053204dc107821d032e178c060d55915f10226089890d01823b8c7888063011217fc2fe85e30bc2179426484c30d96117c37380871f76004c00a8027007a00fc021845d09da2f4426a8f811f5237e416484ff1d051de63da869c8eb3079ca7d42c18cbe22c479840c1811217cca2f40898ef23c4403188851bfa4e0c4268df91b6a030477180dd0082560c22183310eb20224a058f8081131bbc08d8611007213fc38d892f011220f49b340c1910a37f43bc8f11018220ec6e740c1910a37f44268db50ef21f543f180c11f020b0422187670eb2346a160c7d50fc6189c3b69534818322146fe884d1b6a0a5c30993831bf20fc43bc803b04ba216c45c8e2717a2030427f8e0912a24f447d48fbb05823ec2713c03b0c261794713845f0216130a713c8851bfa4e0c6fc84f107fd3856280871a9c1313fc68748858ef23c44031821d0fc60c04442835905093786440824912060c4c32a8ff0910b1de478893f5290e22146f08ee32b06110c1958f1100820c040318089283a560c68d8757088537864428613064e0b44788806305b63cc46f088d517a1378601b82c30122097c429932711020abc2f78e08910b3c4400584d514762f422b0c62f0c6a18cc21a8df70ef2158400584d517a222146fe8de11b6a06440f38156910b18bc31a8633086a37dc3bc8561109a38546da484d8ef222122b0c6350c6610d46fb85610c5e) (ReplayFast.packedGroup 6 0xb248d751a585220a5c8d24d9fa4360a348eb44a7894e367a8d8d21525460a348e85115a22a2c1a871d0e305920b1c8d850e3a1c60b14861541ba3fa592c892534380ca3c2a434c8690541462e9a1941b0a1613c48c556959ade2ecc2cb8d6cad27188c204565d80c65972b48c5b92d1f23b445a568d8b4216b46e5568b838a053400480baa4434b341469220a1af435c861828d22115a16b42923aaccb5934b1d4d4b86d20e0c6a5503ba076599414c828b24554efe32f93bf125951163ff94450dad5a263ae8c3aad0f14e461f5685a35e0b1c8605657a72257cab26cfff2c9a595c9025683960e150c64d4ffda01a0a447fe4c0f985a30641b68c0ead035a048528291209d5a0614d828f245959feb4091d52cfe40fab40d6812cfe0a248275681a0f60a2c90c567f852a0a3c8d4523ba3aa43fc161923aac9b0b24b265657858e599a7ffd6571ffd5936145964cacfb2fb41e48bf6acaf0b1c164902cac7758ec91691fd05164292b1dd63b207e0a34827563b8532595aa34d63b28d159eeb1d83daacf3143c1ff5677a00e109480656758866109c96a56738ca2193c6ec566d891a59b2b1dd44f2c7557ee04a95faace313d428392e4a313143428284f32311412e286901ca077412c81d828d213d59be865828b21b559b63118e8eacd701749dc56699ffa0a348065667a1960a4c85d5665a3f20a4c8d25657a3520a4c8fe51a7a2be45b427e9164a057469c826903d20560a44818504dacae0a5c144904cacaf595c83c51a7acca0a6c1478295234d5996b31919d0526474ab31c2990516485ab30c6170c2247f2b2fc6130c32187c965565d8c7a4e72b2dc63d05c64e72b2cc17f16c1595e1469044a543595c28a84ff2541595e94585012505480e90c82c524055956378871caca722cc9948444ab271bbc38e4b09ab262c22af9d5f32ca315042a98c3eac9f593c2a9855515f9593e57c855918954816902829305324662902d1b7051648127ffcfff058a3feab26c2c521a1592e161924c9e37403c78d903eac934c1c0ce54678592519ab16c70b2c59591e30c825cac8b187c9f94ae5a46a0b148e44adf95ca2b7ab21c5971b19590695482c923a557beb208da495bf2b7caf75641969e15446c7563daaa2139aaf5c61327e54d7e9af95eb16c215345bd563b90021b5aa21d4430da953fe213910ea7e70b0c9f94ae595be08b41138ae4a8a74e34a7f9532a57716ac1e64f53842208640549306921719ac256845491433d4c78a489587961ccc1b383031216225445092b79e2a07e60fc839e99cb08cca29495399ca4adc4a9847308de4aeaa29c0b30b5a514ab1cd3851c7909ee02e827a9ea73d4c446562f90fa2242b16c13309d552a602e94a8ac5300f404248d38fea234aaf5c5592bd5576e00895daaaef1f6c3f09576ac4f109477d562590020f7ab0dc7290f7558562329178ac271c0418d4adf846a08a41178adeac173c7c96e555f8c76106296ed2dd2abd5646ad09590abdf2d041118bb49af735ec2a095eeac0f16dc2d18d9c8133026404b8220ac0304bc1d28316abff01a420e55fd8cda0af2afcc3032a1157de2d68c24abe7312c29d8c40abe3028c11055ef8a6a35ca6bdcd7b0a9a35aaaf6cae502862c92af5c5550a9e3752af4c24f04a228549c08a00abcf006420e55e18cda0aeaaeec13b027e2ebaaecc6830d0a3412ae4c047266d05961358164ab8b007420e5363824e569a3f4c3771a351f9e3f487db0fce1f8435c9363049e0944ae255c786b20d5c0b9939cab8b57141ae48498b6a2122ae2c2110765570e331869cab6b093412883569d1f198c34f46c58d8a3a3a584cb070a6a2c22ad2d5a5161e153c65155a58ab2153458341758a5a14a40ba841cab430fe41fa852893af27544eb8608ab2b05ac1c693e8995b32b42a08535194532b664d854d1959564e2a791158aaa327a56dd11515fe2c1c0a18adaab231a94297558b836207ba53ac22914e9561e2e1858aaaa714bcaa98528aaff027c15e55778b1a084429847118e221c4c58f48498f2a21240e455658eea0e72ab1c1b10b8a162aaaec5c728e9556e00f801b01e155660bb835caaaf3bac77d842d1c85505eaab94171755555e09d813d1a31505e09f8bcaa22b505c88a8b8ea82f04ec09e8c62a6eb505c1e6513587161d9a775ceeb226a555c8ff4e439c864dd2aabc32b0666470aaaac3b7063941ae81e832920d53a8e11c8ea2aaa705c42755549816e16b4aa4416182c23c52aa4c22928a9550e2c58585036a4faa89aceeb22753bee77d9134aa7700ec1ff550f824605e2a80d2f521fe43cc23190f68f1f1e3c48354c5a14a424c235900ca95318e420a54a588c624eaa4bc1bb036613aa7f8c47d1fe152560bb835aa8df189c24f542dac26214aa12c02d0066403a13cc63904f14cb69969320a8274b7c892846525954d9e0979366a7fb554427553f380665814ad4825aa7a30694a80951aa69b4d34846842321094d36218842b2565390e1298e4320520c9c83741cfa69a11120e6c1cd03e2073a9e6c03704b54f260358284a3db4aa483d8433251146fe1c7808aa26b47b489a832b237d4c7604c931ca75b389c1da9336a7574e141ae51f1a3c2433423291f0a73708bc7e54afb95f630e42a58c489b2336443418d94a72f170c3dd487790ee24a29c0c1bb0765)) (q (ReplayFast.packedGroup 6 0x4f647ec8f3909ba0e8c2098d52823b39dc01983370c3e096c42d88b90cc2343c08e8fc68cc319847f5918d09e23f62330c51509fa1d7c75c411d87fe0fac22f811c822f045c7e393010cc1047684c8fe8822f045c7f5861d1cee022408e46619bba3e4a08ec09307de047401983370486096c42988110402002a08bc117023b178c2f2805500ae047208bce770cc23f1ca918f39012237747c98627231a3f641f88713022e080409088391d71198673b83ef012637747c987130402198241ccf57009a5244380815b07721caa389c033066e090c40d885b19960002330c627169a3ae219bc33709bf3e4c21dcddd1c6224342118fb0866f0cdc313843b1cee0b241618fe91e721234330443b9b6a0cde21d8f39058a0b0c19b443b9fd6548c7e3871309be39dc16480931fd219a4199803704020cd4121843b1256404c000443baa463f1c1f78881102220e44a68f1900ba015421d483987360e8c1898f5689bf3fac38983330402548c7e383ef066a187404d84df1eae222c4408de1062618bc444839b10723c62445c333006e1874429825d112a222c4588f18912b1874199803710a6097441b82010bfa222c78c82db290e00ac718488b851a000226fc09b066600dca918fc707de0cd430e824327060e8c7ec82bf057219542fe82db1e322224481883710a64d1412e81bf0516137a444c5e30bca18e420c8fb08ebf45247ec47338c3a3804ac947139d72002c73b809b03ce043ca7d44df9f5238c219bce7711ae3fa2100c11b02320802044c001051a022219ac6f10dde08067ab93831fb107c608d8501034f1bbc26f4161a85a096a0a3c36706061ccc3ba87f10e26222c4448937127e0cdc19a875f0f2a1e4c283860d02c2226cab6839f073a069c1628651006e096c42d883d0ab2051a0b0c7130eea1fc41818367111624fc3c98733126e1d7c4448337066a04dc0fc81f1128220b4447833f02c23c5414681ff02be080444a86cd0aa62be46248c21047e065c179807101f62a220f8c367060607c2445c88b112e4ada420cff101de01ba2b6c59d2a6621042b6572d8e7a14a2800c3d70d8e1fb20dcd00120220ca47fd41b5837206d2b80c03d2e015cae0b69729846e065ab93c13b1a2d5c96b8d860908a2162ab91c62708054c7e313930f002e1822270c5db0bba3e147c58e630242138498f96fa85fb0e3c17e4ebd8a1a3af20dac1b500495c462829710ae43142428284f31f2215c47c54531843214c2b8fc2130b19526e0dd949aae3b176c2ec8dcaae371e043c28608ae33177c2ec8db0ae2f0b6c7f85715adf60714464971391de16ea703c50d1c0d5c462868eb68dbf1b7c3f6570f8bbe176c04a865f088d5c36b7e88eb2dfd5c2e405873d0ec95c26021969eac2f0a5cb0b5707925a5c1616882f89c17382c38b936c9c230ccc70856fb8bbe176cb7d57038a2a0ccc00156ff8bb61764b7f44d98bb6177437784d89d2b176c2ee86ef09f25c0c74a84d8ae07176c2ec879109f216e2b80c09d004950062ed85dd09fa1bbca00893aadff1e442dc5401a8021362b7ec5df0bb6196421f56fb81261102b7cc1c50b755bde22088eba65223aab7ac12900495bce2ba84eb09ce1d04a86407f80fe4fa2b78c65908895bbe35685a912415a660709698a77f091c9df56ed8082018c04356eb8e3e1c8436256e987aa1cfc3f64e5784aa1a0c8ea4643814e395a037c06f0c855b9e39e87668557005415556e5802e008406751bda37a0ccc1949150a47f1d54a1781eea0ab48fc920842d20a9190e321841cadc701ec03c8a669df73bac2148efaadc31d14297551f8756547a8ded133065646f2b6fd4cd06315b7603c8e42ab2f1874acb518fa0c6108c8305179a31e45e42309184adb71c1c38187ecadb31bf437d87ecadaf089405881caadab18a439556d38efe0ecaa39c23128e550f6070943c92971adc135894aada31cec39c8608a8cb08c4a3256cf871a5222a32d46501f50c161828340ad9b0f8c3b356cb88a612dab64c8050f755b1e0cc96c5807e5a7ab61c71f1bf95b061ea8397168a3b2c76a56bf84aa0b3ab5ec52300da107ab5dc73d0a5d5ae62f985f702ea554c275801b08395ade20c955f2d6b18fc3f64c098bea180c60456b3a7b607bab58cf3f0efa536c3dd561b82a605441eb80e7044206b4a564c098ef6586a325c64b18115abe12682eaad5b005c00e8086ad57446417556a9846251a2a5ed4bd06b95a9e034841aad4b08c461156998d6e533cb4c82d8a67b40641754145a67a0512392c6210e4a1a72b51c6ff09c9571630095c4a8f751ec07e56a18be617f434e569f80ca021a9e8cc3b0c9630e2450c22501624f420f9c66f08a907c60f981f1114107e645488a5111e225c0fc8340a75705dc78f93411fe24eaab4ec16b07315a6e5b494cf2d33228c43f48e7a81a54e20a7c0890001052640088e707b9000e0a7800302915796af2825892431ffc4905697895a4cc2b36c38106d22ccab30c64f0da9557636e966ca93f187cb30416186e60582a4ac6b7293d38460168e109f3318647cc537f8efa55729a3c74929293fc6321937e9ebb19ac7f84eb58f0a3d726bdc11b1d6934fe87e90f5084a43ca699cd7b1a960da41c185471a8d303e6078d3f1a66359269fc369070634fa699c3711a654cb62588f0aa6434c849969346ac97) (q (ReplayFast.packedGroup 6 0x42ec865829107c6430226fcb37053a29ac0b78ae1160e02c416a8b63002600f41778b1305720a9485e433f960e2bd458f825502de055c1db829d14d62b84058833f04c2098c7fc862907c640441989002867f2cdc14e8a6b160e05bc57080b105aa2d8c7fd82ef16260a94ad1902c85ab2c1c14e9353053a29ac0b78ae10162089419f8b670d060b5219fcb61053a29ac0b78ae1067e2d242d6945c867f0cfc5b2880d02de2b841e889811306137c2c7859716be17843be86af0f761c8438f91070fda1cf4b68844d889a550a357c16f15c2137c2cb8b5f0efa178414e8a6b01620cfc5b2880d07a226044c186770d261a64a6f96d116aa1b243f644df853a29ac0b7945d15c10cfe3a6935e85ab20d457a429d960e0bb414e8b13054a2cdc16a8b65076e2d9c58f87270e220f8c16a8b6505e62d8c57a864d06fa4aaa16ac2ed05aa2d9c583829d16260a9446b42d5960e0b541f18af50d061fcc58f825502de2b843c0878d053a0a8c1e282ed1626137c597836304d61abc3cb951b0f861dc45af936f07660c049c3833f29362234448887110fa34aca1e8b4908922d52357c6af128a248c73e44df901a0bb458986af15ea1a0c3f9878109be2514491864f0da5137e39f888b0f310a7614e84df16ce1e04583875f101a0e2c39f82f315ea2d8c3418b1f04aa0b344398767128a1c343cc475f89be2d9c5b287f1160e0bb45898b1f05e62d8c57a86af0d060954326875e89bf0bb426f48399d1a373c78244df853a202457a8b0702de20e41c5873f02ae2c7c179825516c60edc43284df10ee53a43b344df85720aec00f84de90ef3b3c89691af2dd20cc43cf91b890cb0edc57a8b07163e095439f838b10125784432876729d246da432c64f15e920e614e883916ca1f845b0853d16ba0edc9d5483996ca2bd4589816f15c20bcc5b186af0c9a20e42f08b5f16c2165c490483996ca0bcc5b1829d10122bd43268b130d5e05bc57083d116c2248429e859716ba51fc5af475f859a21dc369429d853a0b561798b62853b20e45b38b07165e2c7c57a836304aa247c3af87c90c9e227413582d510ca0a7248fcb1f0606235e1db8b368ebf2bd45978b1f06c61d7c44ec2ed16251d7e357826b0ebe0b5241cc839160d1e060b7878115c120e61798b630d062cbc57a82ed162609ac35782d510f621c41668255163d1e062d78b6082df20e45b2880d07760f443c08b6305e60bbc1da83e302de226ea74876a82df2c4c5838b37054a29ac06c8b1f15ea09540b782b90576004c00c801f0bea180c04181590e560c74b6e416f96ce2cdc3ba8b1315ea2c7c8d78363165e1cfc0b78301064a571c8dc88958be617fc395416f9d9e0e748d6889d10fa0b4c16b82690d4e0d6c0b78ea691130a0413f85fd1fb91e061f183bb16ce0ed45838b370f024cbc589478187762d9c41c8b65101a08ec1da8b370eea0f2c58383d105da29ac57a8b610d061fcc2ec944d0b5616542c78b4916be06c444480ab03de1e045aa86ad1b46247448f890712361cbc3c9888b8e1a1da23c0c1b10bc21b24077895108920884aa287810b0e12dc29193ea911308cc41a484ba88650da41ccb0707762d9c58f87110e9a1c9c1f18af504aa0df48eb931104c2098c1da8013220217d431282bf255a0b1c91e481181de5b6c9fe47e98572027caf8475fac5e0cfa389c38b0e7e1db2340c57309c9198695091a689bf17f4301831d2b8d0e161c287e916a10e161bc8385163513763f0965d06b51346a878220887718142fd86a28827094c8de9265064e45ea19bc61f0c264a1a19ac4f10a12447a186c03304be56a405c42a78d0a1a246ed42738d0232e43448df484e3093cb5742598e7e5222123d0e324864784161910a8447088c76c83d5048e0a9c138960300660c3474f82731e8a3ecc199825918b509ce70783d5064e0cd41398c5a861b088c76c82710066580c15382471c1e0f4c1ea95111e8a0cd41398c5b06423d946738be884e70914186830304d609cc4de95e4866b0f541eb8c4f06063142138c22307a60f4473095af04e10a9e1118ed9054e3984ad98f2b058a58aa12cc2231db2383c12c828d1f2909661ea83d32b763e241f882231db2383c73780332c06046c12283d704b2214c408827317c9091e111824704e20a9c74f8ed907a631741939634848f091c70783d307ae2fac1e983d1054e56bc730424784460f4c1ea8c6b054e39bc13882471e890a9e1118ed901560b24b0f94b71f35091e1ea83d318d6088c76c83d119b60ef419481e71f423984af182c91f35088e1eb83d105ea0bdc131938b26223e542f98e19002212f4216841d1ef9080630c93771f3107060b583d50e921fb41ae83b11d7d047632d868e822f2edc6ca85af1b1d03ae04e936080b3016426f4089848e0244408405980b2502c77a405b848a59aa02cc059087613447c940598112045c71885e10bca04747c980591f8e016c22a85f52b71016e08e8f9300b211dc7e3405980b2184c00040599cee024c08b8e31023a3e4c4868fb107da00cc19b824304b6216c00582011036017402d958f00b23faa02dc0eb0001016619a83370066096c42c890f10b620f442988d9264e024c1f682431bfe175c2f282010666206cace814d0e3a565c02e805b00b2088c0e0884b040a226444985572ac20a9c7ab956d2706) (ReplayFast.packedGroup 6 0x5992aa2c9db049a093c35f82eb01aa26c43739539115a20cc11a9541272a25ae4b6853312d526c629d89b0aa8301c4125824d049e58ecb26947312bd54b64ed952993be1322a8dc5a7139154462d3896aaa1f5b4c1de5503a79e16a452454ed8b5225aa522c6ad2cf529069e785a71491266e90c92a9051a47522cec99b14ae16744cf499b948226742c8899a9483165c2d48a408b3b16745224e918462200474854e3a1d20b1486554d18496093c88d549f84625892a49c0170bf64c3aa3fc24b049a3e867d096691ff551ee10c82ea93bf03bc364827093b7277c2a389daa88708d4a3443f98b460fe2a1bc5ad279d50b6181825104960d8c12a91ba9f2b1fcc7ca5275837649d2a0ec5fb0c0e1caa361c6c305d550163fe9464a7fb1cf4a86816d047e0bcc1c796c7273d0c5618a83b2965319c4594537785b60bda9bac09d29254d0e70c948889bb1afc26e53018fc21f4c3b246458e76191297fc043010d48963fb922507b94b0e4019464a3470a4c8d1498b92b601e44c549b9937201e44bb52bf8a1213cc95f52bd8a0a140c27792c28b6b16742da85a91be14ade077838f01ca0bd2950c4b90ba92ad61148227044a2ad293ac251049e1e241d9527387ea086407480ed033a07d40cc4e919d225892938d5d3205549864579624a4bf044c17f524384665302917c42d24fd47c620996271dd543d621290f4a3c30e3c17f51bd8b4a0f228d3d073084a41e28b9c42708664a3a8aac4b70991447eaa0938ca2373ffc78d510d88664912828c80d10160bea7c4c73f06b5294e97e90fa949b414488d92bd08d64432523c37b070e346a0b2c36302c928f627a92be931313bc8b94983842206621fac3f51305261e40086d89307261c52345598ffe1ab42ac43f58a760fd22acc90911fa25021faca3d07ea3e244c48a4d0ab2260a4c4c54f07ea3e242a68988947b294c2a38a3ca21706946fa50e3a9c65a9285ed1d7247a0b0c88043f98ee61fdc3ca43f587ea0fe47c9509daa7a55b2834c2f1010d419e10b87eca0cb1b9c17f43578e7e0d5a816c1cd044a03d2809c2430c321964ab3825e962f187c58b4ff9805a18649bb825a8d1b1964231868c9fd7079c0654fe98c3e096a7eec7d90f9e1da213dc63904f5197e04a865f2ca53f661ec82fe9f8f08cca9483cc9f67193c36c4fb1869a0a127d0d667053259ba7cdd4051bed3e5634195749f2705b42954f898e7a568252fc1430e2e21224c3c3f90a8e153c2a68535130e297c4a68a529efb0a947b2c34329462da27abc0ef25fd3d16a9e938c9e7351c49c2812f02b93cae1c5873f07aa0d641ab821d02e6596c3f64f19871a53b278ac2372a953c3e84e91f09e0308dcac54ef59dea312c2a68c369deb154c2a38c3a9db3154c2a38d729d733c3c0f74ea98c421a7a74fc94d270a507274bcc070aaa2bb273bc55515fd15f63f6857d0fe11e863d687a10fd939be2ac8553164939862a98d169c634dbc1d6878a9c3318fc3a495d09c030e24a0a4dffa69607ba6fac2290b2e4dd26f0c5af04524f726eec0a508b935ee31f873d2ba1223623b888c9a5716ac2d28c3c99cf1af49a14413a37a104a331c6630cca1fb266ec5a7185d336e3108cb98dfe1caa635d41715ce050c5934c5d900a1db2628c8050e55313e04f80a10ce931063f087d30ed92faeb2f949f23c218348ef4be58e3e1c843044713901a1c4a5b3c5490a66310259ed17b0a0a45d258dc7b72da926f68bb850d259902f604980bc82df05bc59e498189ea35ea242c4850d3525467808404929b05b4296c73d0a5925061148597079924fe34285ad288924de1b88cdc923f05ac9e448e98e925562209c41323c522762b8962c80e72274039847111d210d483048e988be044c261807308e211ac93084ab24be10a444e48d785a23cc2458c66f0aee116a44ec07308e2498a448c11309951fc6b6d84ea88af0284257845683e715dc0f9407388be50bc039915908d611cc22f87f1085a01cc235845f11222234a179152912350bc8aa488d9c6612ac45e8011002657d420e407388be01cc00a840490cb0ccc754407391222194039488b8c4e1caa039c88b00e2117c20581370cee02ac2019723080a01cc21a927090cb2274446888b08d6219421a926c913b222c239843524e92246446845f08d611cc28684f511222274432972324dd227622f972324ed224622f972324e5223622f85f70805222e22f846b08e61fc243bc45f29e121ce37f88658ae213aa3f8c40329e210142fa906920ca004c0be8f2f20cd1f0e39f96ce8f2f16a41e44781846202c4a3d475fac724d6a388c5f50c061caa24cc48b285d101e24c84068da7143c7bb46af8bc653422b7d4cd063d137e27b861f1eed07d601f96f481fb0b6c74b88b081ef03dc0fa80fc867f036cabd42d581b6540c72a429d879a23a42b7416f867e0a745358b0702de2b840588b6105aa2d8c5b3952f16aa0bbc58980d92a5a12e45a4433f853a29ac57a8b0702de2b8405882d516c6055c58f84df067e1abc1308263262217cc2fb862900220054aaa922f05360a4c17783e3273a4352357c4df160e2bd458f8255076e2cdc14e8a6b02de2b8405882d516c60bbc1f18b1320560364152826905a60b2c438887a89bf2c1c57a8b1f04aa0edc14e8a6b02de2b84058938b09be020c00c80630196)))) (q (q (ReplayFast.packedGroup 6 0x524135808d137d0f760108979148e27544dd8023002e05541de898d05e604ec4e9864d22d10b6601089bb02920b441af83e30fce0e3417b82f51386275416687fd077a26341ee9275115a273c07ac84705b22722046c24d04a223a44e6941506ae25e42a289d4804341340a482d104a2092c010824d049e005c5bb9271282a4afc17a808d04d603d44c883b5019627844b0898f016242ec86882c521b9278612a93529323278c12a919881eb007400b839b2332021c821408d8292007400b89e104aa03d44fa82a5010e023207ac14912c60364010801724ea0ed41db89fb019626444ff8fe9044a02c40d285a300e203d4b6b52bfa4e22ddc08992bea6a70524125824d04d60d8c8ce5203a176480c8d4527187c6052416882f5021e49c25bbc14905a22ddc1f1961096ef0524168935316ed46660a4826b04960934127919d23320d8c47353538226092c126902aa57f043c7f4408d84960934127808d23313fa6125824d2cfe410c12794d11fd20a3c85d9203858e4662795c14905a209441268601049e3caa046c24b049e46bc147808ca087092c126824f2cfe0b14821828b052a480a821c24d049e414c14490428fcf052416883e305ea052416883e30fce0b3417b47e787ea052416883e305ee181c12885fb049a419c1cc83bd078e1cfc3f3835d043a1dba826c14905a241341f182f5021e4134938c14905a20f8c17b824b049a093c938964d0dce58ea938c14905a20f8cac6506787c60e42826c24d003a092c00b92709fd3092c12796849e570d54ae382110fb20eca77bce0f1dee0a4476a4eb9a1aa0a3487e4e01842a419a509c505257d28364068f2a860b184cb0b416382c60c124bdc0db28e50c564bd904c836706cc18a470780763fa2340c7070d01281e3be95868da7186c369407f82d201fa4fbc7392d85039e1fa82d10292039a4f2c0312d1525ee14a96628f8716ccb46443b8a1a59c216cc2272a650b3608782d9059a092c126824f097e10ec089966485b30b344ec89d105e6270ca8d93ce859b0524128824d07760b344f284bd0f860a944e189d1138a1adc07082d904d626fc474853b13991f0e4f284bd04a20ee41dd8149049a28045048a030d6e038416c826b13ea23a4503853f0a7a25ec3e18a0c93cb0eec70049db8c2e1a2a473c14913c60a944dd42cd8776052416882f507720eec0a484bd13ca276c16689c311ce2712166c3bb077212f44f289db0292092c126824f04aa466413582cc93b705245048a1714620dd45b4887b10f2226445289db07b61ef4a4042cd897a08e440383bb04a20074125824d0c02093c16689f7142223a42108a13081a46ca166c251077205243038023049a54e4a3188a5114e21e44388b69059a0b2c5018a2113f219dc05594610b9223a45178f3f03625ac475c49e5829227b44f288e713cd490e9e789669c0338040a45205816a1a149d74feb8ffe490a7ecc5a914090b66a9c93a305b13ece11493ba9c030b4417a4a1b9c0216bc50d4e01933a16544cf4a1b8b46295a4efc8ad07b5276e128824d18460f74a9c822d06be26cc50d8984936f0944126838b06ad26d6128824d1c0125f60a4895d85a24d4a0a4c9db13be25745188149142e0bb44b880db13a226cc2ef8251049a0f8c4be83bb076e267c4f68a090162068c11283cb285a549c4fe815f06a925f64ae8149142e0f8c4ed89df14620bb44b880db13a226cc1778a5b0d5a094400e824b0bf61814126801714c21a7434195052cfe267c04183b5282a28244f6942d13f905264ed89df12ba28c400e824b049a005c0a482f112e226cc06d823112fa02ac07c8831010e22ac815835f07b525f64da895d049a276c0a482f1136625f400e824b049e005c043964c936b257412689db02920bc44d986e7003a092c00b80872c7505264be89db13be25745188251049a296c3568fd90226043c4d989b5045a26144db814906be286e1b4941513f926de4ae89b304960934127964c936b276c4ef895d14621ab44be824b049a093cb26946892fb27444aec97d13b6257407182710d4e0bb417889b513a6270c3ff95391156248c7d949b592fa25744ed82ed01c609c4087811305e226d41258605049a093cb2685532c761de49808a1a936b25f44ed895d01c609c4353824f021e044c17889df049608d44da94d11ffe5574a3489ef2b8a095498249b5849a093c4ed895d12fa043c08989df049610d4ae2947f240a10ac16191e892fb276c4ae80e304e21a9c12782ed021e044c178824b136a26944d487ff046a54e4a3488ab1ffe248c21a86d892bb276c4ef895d099125d60b696ba92bb25744ba89b70aaa25f24dbc24d049e276c35f82eb0432082c4e186e71352092c01080172d5a58ec0cb8feb2c9925d64ba89da93631ffc3569439068525d6177952892db44f419191c492d714744b6495daa5a54e44568833046a276c4ef824d049e1afc37382eb01aa08644b5897512ba03ec4d895c52d76154c4db49b1849a093c4ed86bf05d60354aa0495d849a093c4ed86bf05d6035400e801712ba257caa0808729a125d6126824f13b61afc175821901aa200c4ef80ab2af25714b5d855312e925ae126824f13b61afc17580d5100626c4055957912d526c64ed824d049e1afc17580d513621b9ca9c88ad106608d44ef824b2a8a25a44e280fb00e2) (ReplayFast.packedGroup 6 0x1b9c302467b802258ca32ec60f0c263c12302c6050c6e197433d8fd108c23e7a33dc46d08ce3e1a32ec5f5267118de31b8e8108d23f4231bc47308ce39b2302c5e10bca4e9458e86051f3e11cc732460588da11bc74046018bc218045e48bbb0b322f52300c5e10cba1f0c6c7416582ca525445188928bf3101420180110bf1167636485e507ae20422a2cecb1ded10f62a383cf8a9e2d3a1cec6e50dbd0c2689482c3249d0b5e349869913f50b4e01e94f2859b16ac1e442a59fe23c7a13dc5510a9636f2120c1e3266d05c682681710a550736058952a83975a741ae41398b564f3a07ad0c122020ca487640e18666453a06cc77d272d016e8d682c7238900761639200802f016c01089a5003a092c2fd824f002e1b9c25c89ab117a5b9412383fd135d02b6977917480b75c140a4401d92fa052407080d9015a007402d81cb046603d44cc89952a7222b441988a3134203ea07ac233029203d409c80b1297e20c447d88ab2a3a54e450e8a010efe57a207ac59701ea4f3c4e141cb82922744504899f016249d411294bf14ae20bc0d288430b3a072a02dc0e1015a00740a4805b13a228244cf80b124ea0edc11294bf14ae298441781a51436050642196d680b700740a480e101b202b4119805b132649d41db899d134637e447d8831131603ea02dc2330292016c09c80b1297e20bc418884311f654740a08a031eca239c7ec82cd0399050693a83b714b104e64e09275139d016e11985d9029203641e781a50b2e03d44e089c512ae0edc35b89d9137654743fa8fcb0ee6234c9eb88f521a237d432c89070e2a016a07ac233029202c47cd94be81c302b400e8149079e256c4b4895512e2259411485df01c21adc93a896f034a165c4af9243076e25dc4b0951d0fea3f2c3b988d327ae23d48688df50d0e19ec483805b8e1e03d421e8141027218dc02d40ad815a00740a4895b12d225c44af822903460a945b4887f10f623f444c94ab0f7a53b41e640ad803a05240568a3113a2267c152822501622da4a5194be815b00744d680ad028f00844d240ad846605241528f6516d202c443f883313164e5200ec149015a0ed41dd801d12ee27645078a3714c20a941198b6910fe20cc4dc9394803b02b41da814904a20934120801d1462274450489ed054a2da443d88992aca0c0c4fe88e9136a26dc52889850a8a297200ec3b5003a00844d3401d803a180413d89e7083a051c29d8a2c828f094412688e913f2051c2aa8a3512ea25fa13dc7750fea17640a483cf04a2093435b827b10fe24245b482a505a6273447489bf12962692169c6070bf6181430087310e6a275c4db89be84f705241198833114626849ca424182920f3c128824d12d225c44af896512c2177c35b87f50eea0a945b4887f10f621f445188990f9a5254ab2830312c623a44b540ad92e60524056896912e2259ca9c93cf115a228ca678437048254444bb424182920ee49bf896512be51844b740ad829209ec41080ad14c228c41dc8a0913a20a94b4d8b69086e21ec9bf88992a8e295a056c14901b2092c12088032a723eec45688a5106621e444b85e9005226a44ac8a370772279c50189c528c252bc15280ad145e288416b82d326fe1a5c3e286b50d6601541ce847706120c2c5f593b893530524a9c88ad106617a445189a0904305245088a1d077228044e182a52d362da421b887b26fe2264aa38a1484f7274c4d989a92a724f3c45688a50b56169c2ca88a310f228ac0a494cf292a2da4a1e95cf119a2084010827a936700844d949d38292274c50b8a310fee5a944528879129626ca4e9c149135254e49e788ad0b4e20cc45185e914562686215949492e725cc4d081491466296c7be8a630fea290450c83b513a6282c4f78775054a2da443d891b131e2922520ca5b14663df45208a629efb05241dd83b91432282c4e99539054a50324b9c97314b628cc95f8a631efa540c50c4f7d82920edc4e98a0b01623df295fd52f0162274a938c423221d26b601089aca20f17140d891069e1301b478448a18b46228290bc0b32731466e4ff81eea333029c33982bca20f08e49e950dd84d2053c9f840ed81da0092868c1a504520a72826c5291e3e1d0418d49a9804226a20e0c217038141161d683c0a0871d7c0379346927f08a449f4fe98fc21f4c3b34be5809a566231dc63b2d690fd61fa8be483eb0fd40fa4f5387ea4c7a795c3f52e012dde1fa9724940b0fd4b8d41b587ea06d24ffc3f529b927ee1fa96d093eb0fd4b0d49e387ea52824f0c3f52dd527561fa964893930fd47a946c587ea1b12040c3f5010126461fa94ac931b0fd4883497987ea53d235cc3f50d711a961fa93b281a70fd4069460987ea4c222f7c3f5260d0f761fa86a4804b0fd4012435787ea182216cc5ef258d0b360a18a0481eb0944125824d0666466a046c023002e0562010c2d90042052416889bb06c6023417b82f513860b341de898d24ea089c4e783db01ea22b2046c2d9004226ec1b1808d0c0e09442fd824d07c64d4c90383030652270490d83b70e550b66046802104a200741268017137e26ec16c8f2b282a0d5c4bc837b13220f744af808300ea41124c8c02113aa02340a482d1049a274c17b864d07c6485a4c7c7170b4e1e523f3d169051a44c2046c14904d600844df82d901190f7616683dc811b)) (q (ReplayFast.packedGroup 6 0x13ec2888fc309063e32063c58f042e083c24081ef07e612542c78217041e12040f78af7231a03e438a83f3018e032405581f90bca12a419f88790b82229432f80df04d9197e05588790bca0b1432f87111aea245c9d68f328cbf0ee41dd8d4d156635a43bb81a912960e822e0c58f042e083c24081ef15ee03e406f8ee8867f03e438a83f30b1e085c107848103de031c05581bf08be17842f28ac31b62372c6eb85c107720eec4778d571ade24543bb81a9067e234c7748eff122e120c32a89db1db912a62c78217041e12040f78af701f207e43c68711122e3ba47e8887d058a345c7998b95112503e638a83f30b1e085c107848103de031c06480ab08be17842f280f90d0e20e43df8af7095236bc560887901b61e343fa87112af2123c24a8d6d1dba3bfc9d680390c2e0ffc32f8ece8f7f20e407c868707e6163c10b820f090207bc3ee87d50bc220843df886b9a2a16546558d1c904320e407c8687086e0fcc2c78217041e12040f780c7015621ac782882110f21e4424a8efe90d7163c10b820f090209840f7483981f21a1c21b87150b1e085c107848103de1f743ea85e11a2e372c2af84a90f7e1acc7f08b1104da1eec3c88dd68f7f178c2f084e52a4220e2343c7150b1e085c107848103de13ec372918d15ee3bba254c0f9086e163c10b820f090207bc8c68af7104103e60fc85e10d0e03e42d3859b1a46095462240f98e2a0fcc2c78217041e12040f780c7015607e443580f9095234b412a8c4c89530eec67b8255184103e647385e30462255406d957901f21efc416883111a222ac25483db065a103468f49558bc217946dd8dbf1a160ee419683271aa63d141ed48e7954e0954544486b8d0e0fcc2c78217041e12040f780c703f217842c8886b154a0954543486b8b2207e42f085e510d6342412a8c3090d7163c10b820f090207bc05580db10d616440fc85e111ce095460f85e10776311a473cd27077633d2343c3f30b1e085c107848103de031c05585e10d0e239c43c8dca91cf1a1c38a83f30b1e085c107848103de031c05581f90bca15942b388d3114a239c1da83bb1a3a36dc5648d5b064e0e7c4a5c89f10660d0a473ccf104aa306a452c803114a341ca478aa2914b0cb41939435115a22944198897271a239c1a18ac907722aba473cdb707723542469cac31a2e375c196832707720eec6ab8d6f073e08c4a9e83da8d0f07e443e86871a2d21f60fc85e10b2a21f244cc0db0d5a1a0c9d7487d9a2a095461a48798bc217946d78ac11ba2036c1dd8d6d10d7200cabc47c38902163c10b820f01be07ba38ac48109a91b962c78217041e12040f783f30d6e144c288848f1f491ade2828ec88a37178c2a984cf8a82370a240c1f91e8245240f381370b1e1f743ea85e10016133c35b8481169a189c31187bb1d0e52c474044818902146a35bc58f1131133e8a48137099d1206005887907e6163c0058899090239b2343c255186d133e00584ef1ce507e637281f90d6e166c34383f30b1e1f743ea820f042e17940f780ab018e2a4c64c8cb7099e0eec640833f19661a5c3dd918d1d6614442478f8c8dcb1a1c09b81e72292133c3e146b78d0e1784657468783f2164434385e30bc2329a343c53303f3178464e8687194a0eec63e85e31936318c64f8803077231e43bb823503f231c410e87e30d6e0d64180911e8d6f178c64d8c6310061ddc11a81f918e214fc583838d0a7a328a343c595193d180674383291cb5133e2f185e1195232bc2678c9e87bf2b042d38ace83f31cd41b0830303f20f7a1f9c68707e634042c787150d6e1b9430046b78bc2178c43591390d6e0fcc3438d9d1922179428d93a510f91c5635b858f0fba1f5438a486b8d6e163c3ee87d510d61c563dd871490d717842f196a30b1e180437286b70bc20fcc3438d9d1922234c28dc86b11ce548c28d8eff058e3b3a473c26d05922082469c58f0c021b942f083f30d0e36742f293a51042224c2af8f5103ce0c9c75948939e9e079c1938eac90d73a047268e73058a157c43548798abe39ca372c20f042e50ac57b81ee8d6f0fcc343858f0d6e188443c86011622234c44986e51a79234e3ee821707723b7c1d94893843a1f8c1ae8269029d1b966488d4f06061b94769487d8dca208243cc6b70e022b1a410cee90abe3bba35bc60107e61a1c2c78c91162230ac12a8f050a0a363a1c2c3851aca2cec1bf8cee8d0f17841f9887d0d6e18042c785e510421a1c4498edd107221e477790992a464e9427b8eff1d9e39341638c8a9073178c2f0914927065a8c41c4893841e085c1308f4103dd1a1e30083f30b1e1f743ea85e1163a102c4498ee90f764634a148eef0d0e3a32410c8210b22323c12a8c28904320846454899841e085c0f78a4b026e002a449c20f042e48fa43fc03d2c66021a43eccff0b2233f243dc3291dad1c561f985e10d6e1c546ce48798bc23bbc76e8a4f1dd1208612a8c2490234ea45a5854b1b151f366cc85391b1d1f0e0058e728e2b369c2cd8d8e8d6f1adc2d385911b411b9612a8c2a8dbf1ad45df859517711ade6ca85951b191ad62cb85af1b411ace7f083331ddd1a1e2af84fb1b1918de3028ec91d1a0ca474d46059b9e3d841938f048c030fcc2f086010c0a16a4b214605977216445db43f398ae17942f0860508aa1b9c1f986368c0b) (q (ReplayFast.packedGroup 6 0x10cc7c042178946388a0d3d40b001505f624589508017002c0be87d50bc61f8c07cc76525b903760d380008017031c02c821d041e03740cb81eb026e03e41368217024e569c0ad80110016178c2f284310a3d002e0058e64842f03740be82171da612a42188f4884db031c02c81eb026e085c02694f702b6049c0058e5a81f317840638059043a083c06e819703d6173424584a481bb037406380591bca13540be87d50fc61d941cf87d502fa1f8c3b2860501ba03e424d8f1c81f31f540be87e30eca000406e828d1e0a0f8c3ab817d01f21acc7828501018e35cc9e78dd482fb00040be81a7885e120a0bec17d018e01643db82170c4e1cac380814f1c2d05f600085e72b1e120a0a7c435000103e6266918d2292120206ec4f701ba03e41318ed681f305f406e84f701f23dec000860f0ac217842f182171e8644e47b786ef07e2031c02c824306663a74005814f03d6397c7b485d104da13f422f84871ef254ec2108f6c82fb13dc07c8f7b042e3d0c063805902fa3b5c1998e9d0016049cad38e5e82fb13dc2f085e3042e3d0c89c8f6f01f23dec0be8f6909fa031c02c87b91ef2037400085610dde0fc49c98e5f07d622cc26b8f290746099c00980151f9905f627b80dd01f23dec0a7833328163b5a0a7c0c700b23a7400584071cbd037607c87e30faa1d9c27b8f7b0bc2178c10b8f4322723dbc0638059029e1ee406e8ed70c5a0ccc0be881d1d39037606380590f723de43c685f50002183c2b085e10bc644e47b786ef07e2037431585011ed212740d3845f269222cc26b8f2907464d6400f82be834f140408d860f0ac21bbc1f88dfb0bae17842f284551eda19642319349116622d446c89031226069c50f89971452289434585690e9e156224ec0c700b21ee47bc85e10bca07b42e48e5f08aa11c41f58f6d1446108637a88b2829f03e43f187d50ece000427b85e10bc6085c7a191391ede031c02c814f01ba18943158f791ed210840df81ed1cbe35840bd92dc8843158427b85e10bc6085c7a191391ede03e47bd86ef07e2031c02c85d108be4d2445984d70ac63ca20a7c4f701f23dec06380590bc23b5c19991131d3903e627b82171e86031c02c821d0bc61f8c2f287010002053c134835b0636006c3db92eb0be6189c21080f91ed1085e10b8327000212742148567086a38322b3c90d1dc512769c5821729d20cac72080010656502c2198fa4842f085c26a42498022541a10bc0c700b2361427b8f41042e21ec7bd42178016031c02c8d850602085c124860084db031c02c85e109390926063805903d60f8c1de810f19bd085e06380591b0a00047a0865d0ac245241248eef1e0a0fc437c875709e6085c3c687b90e323bfc495826d12050e7e2f1839f2ca22d9c62544f789ee037419880010ace502c7d2938b086639022b3c4f701ba0c8c31480010ace099ca0580411e9210cc70b4567818e01643808b1a89ef0d7c27b80c700b2159c3db87d50fc61db439345678ace3c141988e8c8acf0cb41978ec88acb00fc0ad44f78aca13dc0638059026e002c2b3832f1d0e4d8c7b04567826e002c06380591c9a4d8c7694565818e361402c451f8836388a208d32911b2104227bc32506423c12277c3651a6d055601f815489a70eec17f44a99c820ca470b44a58856108c70e44a3884a3872241c4290bc617947c08435205e387210bc4d50016085a240c5e10bc618dc89c86b31d650e2eb788009034d0cfe30e83292ca9085e10b8e4c84db196432d8ee92a463b3a10bc1e72a6107e6308803907fd03e62128f6a818f03e406382170a3503e613680f903f2560c0a7800107160a3426941f983f203e4390814f000209b4131833e818f085c06386b087e70e0cb06438b871609b4000814f28160cfa136c217018e1784136439f8bc6594461d438bab1e03e219fc269177a0a4c706426d971630dc2cb8c34842f13bc07c918d094a03e48c686270a0e2d3475940f98faa1f742c781f90f760fcc23d80f883f3031c10b81f91615085e2f085b5042e16442cd8bde842f17842da8bd90b4e2f5207cc0f9067e085c8a4826d0a261ada136c3f31d921444136433f87e613e427b826d891a3e9210bc3f31fc2143c2468f8c81f319dc06383f30bc217940fc8b0b0d2e03e410b8bc917822f1c5e585650ace1ab4a219695076e2ec41e585e517821ab45e487ff0bc62f1410e85d70fc61b5ca6b891d0e621cd444b8bcd175e0e7c1c594f8842f031c0fc8b0b07e61a5c33b85e30bae17842f282170b2e08a46e08daf1b9a1ffc35694692d2a0edc6aa83cb034609b425195130a3e0812136c5e10bca36bc136892711463954a4a8ac105da3342136c5e10bca36bc35687ff0dad085e2f08dcb0aca17946d883f3018e07e458586971ba61ab433b85e128d65a541db82170796355a10bc2170bca36c435686770faa175c3f194d70ff25b346ea42178bc6370c3ea87e30e621cd46ea91351a8507e606385e103f240845e441f98bc2192207cc0f9018e2f241f984951cda071400540f98bc6178407c85970a76370207cc0c70bc614ec5e240df8d5a1ffca6c9456818f0fcc2c787dd0faa083c10b85e1090207bc06386e501be21ac68b40df81f2031c3e18fd50e2a0fcc2c78217041e12040f780c906664c4477440c781f21c542c78217041e12040f7918d018e) (ReplayFast.packedGroup 6 0x298615d82b90bfa579a332c7a30cca1a8a52ec1770ab1296e7308d1a94b3363c1e48d5e94af10c42158ee494a3028c9714a4f89b622f2525c521090d290633a83568f4b1e942ea4a3f81460afa0d9c9f9036528de022819a946b26ac8c84a33813a12da518c3a911be1d2a517c54f1a2d28b63418fca8e8b0f4c243849d0e891e0e3c183b2930b26143244a2b93f61d92514c7b50c422896331869c943319c450c4a23825620da510c7892701287e04d83b505710b4e01e931d05a505e600c8178943b088450dc34f090d28661d582ba942f179c9f54a15a82e31ac5b14a11901a175a507c0b117551ade40686b694172034a0f4a098002107a501c01f01e128062f287290be61d2a4fec6f504fd27e63ec83a706b91ec63d287b093eb550c27249ef80ce0a124f6d1d723760cac89849c5938a59dc21994fe93cf0edc988826300262d4a4edc5ff27d52766085810713af00f42f0499fa3aa267c8b549d3900a175a4b7d31104c600444b749d18d7e0b440a483d7101627ec24349cfa1ba0a124e6c229044a2a224e2d103221210b480249c3869a121a0b8d38702e113be67b84ef16811d163c183568d5f1abc3a28356938316bc5cf49bf937e440c2149108937f10bc93845398a72476421491de8a7310bc21191e8890312040b78d6b0a7e35ba240c4810a9614e46bc43df87be16442ca8ac89377169c9ee49b982ae08fc2e0499d857e17f44ce49b78bce26d628f93ea8f631ec424349b3ac2a46124d7d0b1216e118c85949ad846e07ba4d5c50b0a1a141c96449a98c7610724d3c9a722ee4094213917c934f269c2198425203d269e80e842d22dd26963a3874306ad268e168814907ae0acc1d485ef0441268640282d102921d8431b83f48cdf19bc243499f864e496a4cec6030e9526663b08763090d265e8e491d3084a472a345c2370d15265621a8429200d264e334835682f3007c0bc498b87520ef24c2c3a9044125fe3d187af090d25f61eb85ef0f41149e036852692f30f747894977a0aa25dc886905692ef1094213905892e74294214908c92e327ec3b3465d8cc61974351496f8be60a124b5c6411f6125a695692a50a2645aa4b3c5632712172a4b2c32d2b39258e0248961891e41724afc23711bd256e4fd84a292b317bc32f49578f4e17924aac623091a1a7a4a7c5e506ad252e0c9818b013124c60c9891d8316088248bd0170ed618844fd490d93fe0882086c10d01fe0882482c6271971239e473890514ce050c5324905827a04fc53948e794d62a8c09d8a7691a7234c866860d2195234e3098619224922d611c81af03dd1d463a887d681a7034c3dd48a58bde4d92451c87d10b5224e7378d1a90fb00c441e88291fbd21ee94e81c521f121e630e80371cd121ae5fb853b17e51f5e6798b2106d6338205ec03301791da63f287d70ed105d639e81748fdb1fb468d41cf8cb2073a41cc0a5014215a241bc56106351f763ee883722220b0c9234837858a0b2487248218a8637aa22ec66f08b916062c08e00903b301429d8c068fe328142c54411823607140188411106e0532107c093041d0e2e30a865907de157c37789050be2231c40c838a8fdb154c2a08d1e8fd30ef42b183c68fc743048e881c522611f7686291eb058e46ca3ead1b521920b1c8fd474f98ce14ec63245278a4e53ba066c045030e063404c874f019a074427b47c38aa6319a0cac20b03291efe1ea816b04411ee611c85588f4308f407182208f0f11443c2971f096d1dbe1d193848e9f005c04c80451322033239ad4f1285e065a398c48700024cb238dc61f2a751c6607382ea8e2b0b6c8cc46f580d6019c11046e5875e088236fc01f02b11b5e05182208d6f1cfc89a46b381b61ab4a1d439d8c42392438886fb0dfa0e7434e46b199ee0edc674436d981a2ffc68d836d180100060008f0885a70004169463b800218ea1cec00107391a9600096de8d2f00048f3468b800237fa331c0010cc515f6000857c8d0f00043f8465f80023c5232ec0010f41134600084d08c9300043f4456f800215ba31bc001200118ae000963c8c0b00047534601800227d204cc0010131179e00096da8bcb0004b6c45e380025ada2f0c0012895175e00096e88b830004791456980024d2a2b3c0011d81158e000876e8ac30004a6645598002552a28fc0012aa1146e000897889ef00049de42e980020ba226ac00119f512a6000894e894b00047db44a380021a9224ec0010f0d126e000933482470004091412580020492243c0010fd908860008220890708dc788819889032d042998b3e818303042408c370a7e30ca240c54b2d0d10863dc80c6880f00fc5ad43ebab7611dc36d439f800207448f3431380023c2420e4311aa9e1b7a10ec033006244c206ec17b287d031e24886a080b309acb4c400181ba000406380590bca122c51f4217ab6e31ca107d36d006656da0a7c3c919e503e629d8dc68003031c02c814f000239042f395cd1c39000610e87d50bc6083c3f1870d0002065c07c4001842e383430e8001229238ac37784f306221c6c498885d0626179c70e4313842e383400080c700b253dca9f8e0526da38ea188d1491c5613cc28d426d8df20c4a10bd40b01b9069e58f8b250a662c82005c5ff0e51000600582630002002c2f993b100224c42000c00b2716069c00082170622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4634a869100b2005c1ab410184d20402623c22521c51fe63fc944684030b241004c3b87de4efa618c1312de530be1e896c0985b1d249d54b3d846e5aca51ac503146926ae4d58b3c983f307c8af84f52505290602c801714810fce1f98d3506e235ca51ac5091469307e278850b22c9303e00a85e0968f0dd41bd8b46981b36046b185b11add2fce38594972709278eada89e289df15c489c436b89de0dac592836116650dae1b5837719c5256e4ad83f50ed12f66097822083d307a457a4bc78c16534c9b54bbf887a2d22267c38106d22cba24bc4cf1ba906de00f81b7092d2ef6838847120f5290635c8a40841f11ac10749eb8b4e359a303c6072012118c807460788e2119484a4117aa9a045a07cc5470aa603e2011c60704a2008c125941d27d6462c8f889ea9773147c3434117822e169c2d48bbe96cf16ac2d28d74923f1cf462e46af8d5e121a3d0c91f047a1bd43d0939c94bb0df40e08c8494470e9c18c49678dea4e7248ec3a70c091ee61e387b9077d1d2e78f8b088ab339dc6334545a22a151c2a78b0c810302042a3854d196907061ba83831a3501660e0805905e31d2c5fb40598ab21ba408a811300b20bc40e085450e9f4e4465645598dd2044c02c82f103821d3c2ac8aea8e9f56942a2c76b202e4f94a74873f0a891d2e2a38bf08ab3070425fc55517ed12f63df936728291036a8783c6842f00cc10b42f3a20211cc953414784d20a04080ce0f21b9016602c8101100e070417982f1097a1b9c37083bd07a61dfc2b181470e7e05963a48cac828f0d7c1c989990e7a1eec2c7874f16ce31645fb8c75193232a420681648103328c2a98c9e80b30bcc02c8399072607040a383d5010205ac11c8197020a074c3df4059820212f411c81c1028e0bcc178855920ce12fc089810f020a01640cb81eb03a6088439a8223198a1d2c2188e2c8e97140c2378c8a80b30d7c0c4816d1e22163c2e380588ab31cfc6fe89f70f3e1c8435c89d2893b17f4301874b0939040617983c7097e297411e82f312ce04040b681050ab20efa080c1c11959020611e8101010224724b3ca5d05e60efc1e981af1446259a02ccb67192231645fb8c75193201646574a23820a257a4b3c2f314ba0efc1e9838d101608f4178810f020a1b842ac818902ce288c78889670b961f6439c8a2127d646642e94baf8c7628225cfc3ef20252e56581807b17d922d645a83be96d31cfcb91876496cf0f245b34a5d85e629741e34b678a7631fa52ec23905e607040828a5d16110a9615288e8882313ec20840a9842202a430447238c421c8a5adc62116412d4e83b92a30532474252ec3bf14ba419a5a5d4c911fd2cee59d8b890b4a2e2a59dc5a92bed2c862f2872295e72bcc6178c2b273630a20e0c6e703812c7691c90fd0586474a588c03921552c2e90791c9051a4a1a57bc291052e467a567ceb921812b0691a90f305864722543c6bf2cb929ae1e9822086db30341b64a658b222f62530cebb1b2528de16282c921d1287651b89d48dcb17bc01281230331155e94490f3058e48d221cc671090d09ae16492888383043c21c81c104d612f4089810505e61b8408a8557281628722abc80b0bae446c39f87650f3e10ac1df83c70fba0e9c2ac806f11d23c4a21cc26b0382202c17886e11432175a135c10f04d5016621c805884d709ac089940b038212f42ab89c529d21aea135c4bf097a09ac53546bb90161d943f286e484d7044c08a86e105e6041417881c1101612fc25e8a6107a61aec1c88ac104d529865308a8714c92b064cc8671057a0aec00981b70442237c789931514c909ae25f811305e212f40e0880b0eca1cecb85841914ca2a1c14087e505e6045435d8391020a0ea41d182210312555c40e963b097a0bc440e81c10e760a0420c835f05e612fc1359531116a163c0a78d2d0d123402135c3b9280e163c0a78cc11a3e342c5d48d0119c609ac20680b721b1053e29d814e852b0a6c14a941b157f432c16391b682f30ae40bc864894d7044c88d84310856091c2fc87dc8dcb202c3b2970b0dc91aee3b6876b27ca1f9439e97230bc629920e0c1c1097a1aeca058113021e287613193110be6004420e89c5938a25dc163934c8d7707042abc2f129cd0706089810f097a0bc408286e10dd204542ab86bb143a1efc88d81c100de293e21587dc838359940e095f2943b582cb27806f2cc91b963ec85e28d771aec37283d514320ea450e4a1b80de1064789956a926f23a40378f1e8dcb0f5415d86490ce2286a35dc6bb27aa1efa35dc3d50d764b740bb86e526b51aee530960a8aaf0bcc25f85570726044c0878a31168a303c52782470d7629aa1b6c36d1a360e0c49b4a6b946234ccaf94a4f949e3ffc238843329c5293e78d8433283528c691d8a31058e592a518d0c1058a43822abc1150dd21b84179810502260bc408784bf097a155a35dc11302da50bc35d455794d6155c1cb8a651582293c51883d3150f0aec55f82b8946328645188486949f17cc2fe8a4e946328c45434ac18c0617dc5274a87857619243018a6382da1d2a2abca6b0aae2994202804d03351516815854514c529ae50c8a6107a618ec53083a906252996982934d059227122abca19168a155c81596c114c743741404557a662155ca80840500260af42fa84028aaf2bcc61585571859) (ReplayFast.packedGroup 6 0x67c17a8d4d00420b8c06180590f42190450e40c3833e4194010c19f05ea353416d802107ae069c0cd93d504fe0134040829501860fcc97c848f01a10fce0d3819b04fe01340cf8d4d05ea00841eb93d501860fcc11b89d5018a50ba061c7a112fa030c2f988bc87e7013429b9621050909fe040819f034e09fc0b593e905fe0bd46a6827d25f20b6c14a8afd0a7225dc162934c84ff067c6a68d39191e0fcc2a3854d1a9635fa0cfc02107ae069c0cd93d5047e4e3c0ce816904fe35344448d3913fa4f2417682e30be6190450e819f0e9d28764bf96a08e9f1d3c14a8a1d013a3d5c2644d4d834e35340cd4a5d9b5e400a0e0c1c114ba317a6e7c3bd078e0ad44ad4dc798e20d8c63142b7856e0baa6d7d0fd0532430263bc37d06c631da13fc2ef04fe3536a18902a99e7374c3418dd699c31b247ab80ef2d552cb6596915f0a1a4a2a60ac80d07ca1cc439e8a0896d707b458e4b47891a51f21add34708323c4c31f835a94e302dc05a8a7085371b2414d4b3f8e7a107a57ec0590a6e034425c841c853703bc175428f95fa3ff414d828f21b50a5614a8a30966b0bac17a4b3388fa033a444c2db11112cc625d811506250076867801d23712cb6284850b22d92c76087959a95fb43f4801829321a92bbe24a82a8945f0bfc51782f494d314345b04a2f820a0baa508c10f244d22865b5853516c11da634187f3114104963428d8e81ff03fc092437f86fe2bf41b38aee86ff0dfc60a437ba7ca31043b685d70e7627ec9e482b50d850d966358e48862b0b7cafe4295852a446a0d3c54526be0c5474b8315034e28bc7f48fdd19c215541b28d4d1422304a18ac1a7145e0c547f48fdd163a15541c0836f19ee28446714315834e1da47f48fdd145e0c542c7837b06ea2cc4406880b168214ec4068805168e0dec1ba8b43165a51345344b31890e175c5984b2d86f60d8c1ba8b2d167e274c9a38f1f02ee21043dc41a7834e28ba579caf3203128be59a8cf304aa28ba18ac31526bd2bce9a08d390a5214ac32093c8920b1cf480b4315862a15123a8cbf70aaa2baa18ac75118824f9448280591016405c2eb873d19e6030412a83152dc634e483c842920e524163a88cf3120a0954579864f20f201ec58ecd8516492bce6948555164d2416599875127ca36bc4828c5d0e7a0302482ccf329d2241421a8431250e4c4c58e90fd023e0b249544905a0ee41e4217842920e241cc4469313120a41d4801858508d20b24579848d20f536be310872115f63bf434192a91b4310d483d43d787a20f5c17a47519666069e59a8da118824f946d781a705fe202c3a89016834f203438981a70ed936be1b1837b06ea36bc17f8b2d0e7e405a6d7c80d0e261db4598c73d166136866d08a2e87c322bc1f04a2f9b0a28bc5924d858a8e36126d0d4e906c60dec1ba902b18824f946d78b2d1682274c29d8da09b5f203438982ed028d36861ba837b06c62cb417a8b3f01c636560bb87b89aa71a0c36a4d4d86ee34ce2aa8c2099e733cc21a843123a6502c9434cf3a06241e4a05842f20e12cce3b5935e961f02c46fb4aff9a66291c587837d15fd2cae5998b2a94cb20345324b35966a338657c854715e92cd62a78555186d069e39e81a70a860dbc6704b338aaa34b2598c37b06c62cc429d8b3296032cd41bd836316012cd6575836517d12c0e57f8be706de316a3a8c5d70e7a1d42532c80b05fd28f6095831c8faf35345818cf28ea31f5c2a18750946b291c1be8b3485ef16d42d38a6485eb0bd402c82f693131cfc6a940ada5de02b42838988815b4bbc51e80ac935728d44d54d53931a354a635c60318d51e2e3c5841e9b0b155458f4d7989e6143489b4d758d0635d26b9cc7d0792327a6b6c61d25d10eae1d583be9aa7354c2514bff868e0e941104bd98ffe1fcc6eb478b8f1618ea576c1e503b608820dac1b50b1924e60f181d704410e1e2f9893886e7346c1c38d1b17fe0dcc576412b82562f62091c12302b135ae39f876498a317cc2ff8c50994f0404a434b159e1e0cb44d74a53a5fa294c653846121ed0e1e1c38b14936745a48e9832724b126be4d789b308d611c48b84d698c42198c3cd869c9aa709f432244558c0611526a7c5811771353662f8aff07022f9a69ec6db270929aeb098701025f04bc0958a6b0631192e68d86510c9534de335845a966b0d8c59a4c15948e0d9460a4b0386f60dd45814d3397f64cfc5754cff900a1d9a67dc3f50b9d19bea2f86290ed519ae335866e99eb15c42734cf3a6aa2baa66fc9d3072133461ae8390998b1e7c2674cb98bae273a582cc910aaa2c12338c6710cda266265ac5d7072132ae1ba837b02dd2c561b88b14994f4bf48794c8f991e4a1c651c423251d323e214842f24fd31ce01d8c72990b1f14a594c75895657d47f74bbfa7d6462a44ec747290d20469ad889d1c7907a663a81e88f9b20443e68b4e887b10f45df85551b1d31d624080c12cda0e041b4853316612c4601a8b1098e700cc01b90b0899f1f643e7876483d307a42678d3506de05ba29fcbc9178a14fc5704c6b8bee1a72152d3412c5a0a92632c01527ed31668f7926d064e460a62bc59721a1263e3fa898e9447082c9394601846e18024bcd5c512f11ad62d686b48f0f2004a2446c18e12288a34ac6c10f0d11fe2b8847f0bea116c00f85f709d5)) (q (ReplayFast.packedGroup 6 0x30fa6e7d6071b9d385e03192fe9c1f29cc2d68aa69c1b4d9c0f74c0fac02303c18b4e0583be37fe0e984f69bf702cc8164131826200926fcc349074e121a6fbc3d3062d37d6032932c9bcb0f041e98de49bd3005c7c18f2a9bcb088482284869bab421c19490609b9f369c2d08df0940713948c545c1a6e61704501815a9497179c5254287868a0a1a304c6df02b21824093835c9aff0ec470082209a9b0a348234417882e3c7a044c05d011103b607480ec8adf04ac2b741cb83960e4a24bcd7f1a2d03e624b80f90a9a14d46f44a4f9c6e293a0f0d26f08ca43c20eac1e103aa088236fc0130dbd292e9fd8573149635326e3c3c91db136be31a81609aff352c66e43df87be2a9a1d8c221076228f26a6c5e727d9284e95e8a129a9734742ca8d148b2316442d38d26985730acb124d47929a4d041c94cdd99e20f2468b4a1394264b2427892e493d716944f54c778362161a628cbdf0b362f52625c47b22a91cb6396831b02ce065a61fd04123fe0a4c8d54c33816603da615d44f0da930a624884ca984f151c678412f825e0c6a24bc0f9092d305e14d8d391ead2b4e232847125bd0de656980b317b907060e08378982b0cc4609d3712cea4ad421692cc980b2f240588ac2980717d451f4bfb985633746124bf9952602cc5cb4bf5957202c45dd41cd846607325dec2f50dc20baa2a0cda50a8236625c8c4790ba92e2625983128e3b1a2438e437997da2fec1bc8be6970b17bc9f746d7813e1b5a5a8c015238114f629e8c771a360dc462d4b3f86fa0d8c6a34ae59b8e2fc2541c0c9018a17ba04cc09929f529c6538900d085e4012538c431086a44224bbc97722e6469a530c73b167d293e2578220946b11f49ba47a18e761e82519ca71171202c454149cd812e28ca21cd5b30872389a4becbbd200525de943922f20e1255e91c843320a502a610c80a88d23255c3cd863b0d210dee1bd897708de11c49524977a1fe11b487d4373972202cc546436786ce28d41b9496795ca4a224adca612bde152c2a48b50922f027406748bda50e41c414c91c88a4b41ec90c82932551136e6158c19171230a41bfc59707910dee944928508e643ca1b3c37f06e5031e3d980c686b70d6c05b80b514ed0d6e5db80b1156d0bc64d183be85db1b9c21042b78202259a138d64121f9086e954843320f5083629289b4834f01bc1ad4021804222f45fa93e50ed61ed479e876b1c921c4448b8c6a833f01342e040c39826312c1b38c068043086c17682ff034e0834010821b01860a549ea895f03360bb4af993e50ed6067c6208153046e0bd45178271134625f415b83bf18ba1c8439d895a85db069c0618237033650c414a820d27aa257c01083bb06f6079c17683b507ce57cc3b593e50e220aec5d782f086f7030c1dd81a703360a5410693d512be086c01081e703d60ed4af9876b18824f94406819f0bca0be4175872b2232189c4a9849f139909fe6088c1b06c2300a061c27f18821dac0d38295149e4fa406182f504e20ef41e388050e420dea061c1a7033609fc3b593e902da536c0b3959510c608f4a1593e504360834010813727aa203417684db07660f143db92f102ba2ebc06144db89b60edc4bb82b889b71c4426d815a949f086c17f88bd834e4e7c45e49b9886a41fa13fcb85034e086c17f93e902da09fa2f1c9a307791356364933d1ead086e0d3820d052a00840cd93d500b2005c26a85e30d7a086c11b895f02a62754a1889b9202e1cec50484b7014e293a4dcc1a704360a5410693d512be09fa10dc5e30d7a135402c81a7041a00840cd93d513722fd43b593e51016405ca1585d70e761cf443194db07660f141de87b702ba305450e8bf10a8e086a4dcc5e300b2005c0d389b905ea2fd43b590170e760ef41e382b507e926e635e820d052a08fc17783f3033a4664293c527096d178e26a81a7041a00840cd8bf50ed64f94405901728561cf44dc886b0bc628724dccbf5034e066c3b584d500b2005c4dc823702a6275405384c303d652d424f49b997ea405c39d8c410ed6016400b81a713720bd49be8dce93731dac106829503360bbc4dc8013057a0ae41db871097eb008477a4b85834e08fc010965689ab069c0cd84d503ce016425c80d089ab069c0cd829500b213541068b8503ce202c9f28c41008a016429b8cb905d626e417a4b85834e066c0f381a703360a5402c84d5004214dc3708b8505ea0bac03795f302da3c7cb708284970b08fcb2b42f1943a0bc2527ca1d10d5030e0618a1d949e446a061cbf717f22e140618bf4939b30ac6138533184925de009815a917b00842b6c56d187e14d461b456d8a76151c619421b980e30fc61b8b8d182e31144e6856c841b083410d819c8f431f6439c8a408e9f196c10044d5849e011404d95b30bde135229ecbfb17d20d9c5f343f387ce2864243429584164f9a13fc0212be501fe6028d1b0a7a301a010c02107ae069c0cd876b27ca50ac815807f033f4f5497c8237033a159c62893c880ff067c17a81a7033600843b5942b20560b6c9f28c4107ae4f5413f82ff2b2a01fc4318cb9076620141e1427f833e0bd40d3819b00421daca15902b05b64f9462093d51016175c43183b30779067e01083d7034e066c9ea823f271e20343b593e52856159c81540c38ffe442a010c1a7033650c40d393d507ae) (q (ReplayFast.packedGroup 6 0x59147934cdd9cba11bc7b94c6981160082439c51f10e530fe24383490d49304e9f593ed025a0662600c03304b5130e260805909852fce1958fe4810f005400d808697af017c078440780ca101a5d7c4310846422a3f8cd6d0fe240f25c7c45b05323c3a07fc02301fd28fe51f8b25045a33da5b2c105022a2ffa58cc5971a2929662868b64854f0a9c6c84a3f845e08d458c4a07946e10d488d49c198ce317c63082cd18d1028e1a380a304412686011935e932309cc6d586831b51253e21a842b25a51fc621591e88e5b1cf46fe45efa2064abc23592b28b432f5c2d045cb940e5a843f845c788b605fc4d7445d81b211743dd402387ae008a178c991033108f68f88cdc833f0bc417a419787760bd2011c113021e008c0828021033e08f40a7c189134101462a68d1a8047067c11e8b8f033655bc0cb948b167a0e3c0a784bb0b92122c23c8f130046172ca7480510b8e27022e5c23d291655bc0cf814f220e18ac0cb84bb1e262cf4248848b0b92163c5c7819b071e0d7c02c918b1ae64d344a783c919e5171e1788e4c829f08f40cb819f167a163c5c7819b071e0d7c9ed956f2b2a171ca0595bf2b9a17cc2fb8a0927921cb451f83ad029e337429a8d1e8b8f0164260823d032e067c0b38b3d27b6522cab785c72c321edca0e94e9112a172c0288a090bde114cb6587db18a5171e02c84c1047a065c0cf8169171e066c1c7835f167a4f6ca45956f099e4c042108e4d0b8e29642558a0918a617fc4da4a598b96163c7ab8571231629646b982a72699171e40285c7175e32e472d4b8f847a065c0cd83e328b128fe1c79557180126860e98220929f35d46b8489d86aa2274a4c46c3947e0baa206c61928ce3e620cfc3d70226067c01041cb8ed63174395419f8226072c11e86c3091a122c2068105033d103611e819702d64f6ca4583e305ea0b440a4839305ea0f1c2068cc513ee1004b64898d13311b0e1f181cb1a0a08f439a82f502da086420185f7136a08442f98a09262e05ac2fa8405002651f4a17972328160164260829b1eae0afc32181ab0b1e0d7c11e872d1c823e84b1d83ad171e33741648e1c8ce3189c3b18671129d0eb67218eeb05320a4c9958c3e8397044c1f18c13020a043c11e80591a6a062411081cb2b2a4dcc1d643af8c76107a1d6c2f5077a0f1c4c583ad100a273c3618a2f13424c020e5c105047a043c6098d350312088402c80f907264d043a48bf303964ddc1d78c6d01013806218842f207934d611e956f032e4f6c028816b01f210361e3840d13ee1cb2609c105047a0164a18819702d64f6cab7817b072653a4988826312de4c0400980270be617d42fb8a2f14120afc39689b50736462c4d38c13202a2afe8c784350862498a52bcd1713d714ec68949c183122702303d30514ae2afa22dc60713d5029625680a508b6380240fc81f06ea0d8c69a4e818836588c20c4e7781265bc2739d145245213fc90f4de9ace64f426eaca31146e0a4414b92029a0b123ca5343af9c9a0f8c1e383bd07261ebc3d183a5075e52f22c1c3f5078d116e2c1845a98db446c1238433146d2e461ba836318d9002e2f9800a93871e244e149c98efa550a4e1c1ab172216324e0c05113910ebe17189c28147028c1d78f8f147912f61c4941529121c1425e45b7938216dc6f449c19a0a27046804abfa60a37542118abe9cdf1f7421182469cdb446c12384270fb939a6144921e95a72b4c23592b89ccb40cc21a91de89b740ec26d4e61a0320bac14d955e9ad335a4965846f25cd35a6239847125891f3e3ec87cf1ad1397e9519169038a43f26a5cd4b2361396e7ab86430535178e9519077085a4a32206c2f50bc61032726c3e305e939066008e43086a3baa71dc60f1e4937de836903f065242a26f4cbad0b5a34b255fcabf2069373e6e78df7085637a267cccf9079234a26fbd06b214d37a68f492d50652499a6e7c429086a35b455fd0630652423a51bd41b146e2afa6dcc6231da135b621a8429206928de51b941a84bb0974b238d6c9a9747e4144922a97af2f5c253478f8d9a1e3a67ec6e1106d300660093cf180d33be16290ea981b0b744d1427d8bfa09f4ab582bf28f52d9e2368463230127ae842908108d640120b8cf1f02e104d66068b671abe27ac60640cb802e009409a80ca906f37dc41b4a2587ae2892628d1a320712f8e0588be28e8f1d1c31b4bd58dce49225b7c5d90bba177c6dc46b587ea27ec31b459f89e244da188c6b506222eec5ef859f17a916de2d585b71751292667783c91a0127fe4ff8d171a5a16c468049ff93fe33f42d38d0493ff16942d58d1c8b37046c27d8b6e8b23352c2c88d2d0b36348a09ac9ff02690e2e233838a873f08541cf48998fe62262442d5db1bd11ad635a8dce8cdb1f3c442420f8592083a173c66d05cd28062c789529327093c4c9491d802e016452444f98fa228021c5c4f907150e7e103839e910b1f6c48e42f7910a0bdc6284d4b9a96345a054c9a5015138de0588ba886b30c5424340a981520d62716c0b3151d38ae0598bee971f318c62f8c670f2e2e3a6bfc6c901de35fa5eec0b118c12d4e05a8a7285cf0b9cabf4a5d85ca0bea45ecb53117a11bc52e45a197ba16846f74a75846629d25ebc5ad0b262f5a713c9c90339388e0958316815f010c057909b20720a348244e1d9af2) (ReplayFast.packedGroup 6 0x1f6c44a8285166907760cf8237036e3c64b948169071e0f4c44a828505ea0b7c0ee951f13310eb663f853b1901067e1c7802305fe4c042678e8d0d1606dcb94816702d25caca45838f046e3c640d783d30046202c41b856707660eb417a819f056a27441af86e71016133cb1d862d0802258c4e083af1f420b243f84e8d8d1606dcb94816702d25caca45838f046e3c641e9839b004605eca05931104c60984a7480270be617dc788831b0b1e26d48c58e8d15672b0c9e78ab29d1b462c20f8e8d134e01e480a918e8d1706dcb95856c8c030e3c6d441b7836e054c0a881890cbe039c72641b782a605440d783d3046e008c00b89d50032008430081b70e7e41443b641b787a606bc11b815102a62754345876b27ca4f7c0db468b846e0f4c0d7815102a627540f5809b013e1a2c01049d58046005c28d89d49d3729ac1d94e9780460ed417f4e1585220a5c8d04af795ee2c2a67fc087063928ee1088215130928e601183988fa300cc16196048e37117c20547078f6e33fa1cfc7d1069220da159c6ef1c2903f69f28c411971019e16d80fd05ea019c03583e513090ab664f853b1935078610582190331077600f801305661c62066c0630197010c9ab408580ca021205cc1132d3d01ce74e91c701964834039828d24f501ce0ee926500e610c483740738226033442d88b91d3a471c0ee926500e6117c38d850b1d2e5b148ae407383ba499474e91c7017249f430c80cd10b620a415680f30226043c83790f1084e0b24039926b03c24fccaea9232855b077493282ad24d6109493d42ad819a214c99482ad21e23a748e381dd24ca00ec42d882910ae244c05c927d0592186440a926f00e657542559233098a1b2c9b442ad855a00f483781dd1d350ab60ee92651d3a471c05c927d0c32033442b891310a64ca482e9233058a245c93784630d1a57ec36584a1098907760ee8d0521e1093624794f083bb077412694f120dd077605c927d00e6077474e91c70c32033442b891310a64ca423b848b24de49dc049933319ba168cb78424d9d3a471c0ee80cd10a64ca4019885b1052215c48980b924fa186440a926f111a0ab493540b9819a216c41488531d3a471c373824d03ba123431196931da241bc919802d073e03cc08790f10122577c05c915d038a3a9a1cfd69320de1b9c24686231da248cc994875521e2131425082ad24d6223493795fb08d2567c93b42ad885a49ea126d265085e49ea066d27b019a0774217926483bb3a748e381dd21e20b0c164923324fa12343738db883bb3a748e3810f12c648cc162875524f9033674e91c70c263d7c3838ccb1b9230049e6926520de009c878915d0216123c06681dd2ba507868788e9d238e49bc0f080bc8197032c93d413180e20082065cec105b648cc74e91c7019641bc09882c31d7643c2098ce9d238e032c8378ec105b648cc1688ccb10a64c9c496926f086610b4932888d24d5032e74e91c70c263b0416d923305c20b447af839f058a28e406590f11e6201cc993885312223e6432796368197018c126803d055a042451d818b0326252c0658131044128e61cf80631d820b6c91982d11d910e7e0318e9d238e3b0416d923324fa0e7c92e829726ae497474e91c7007a00fc878915d058628e2764d25d26ae3a748e3803d007e43c48ae832d12693b0693d8ff1085249aa75dc4331a0a4992759c02302a22d4207fc0ff23b53ab602093569d4f108493b4e9da71641bca058e9b886249924a5c94b25f53a5e935842924f50e7e0898bd483bb092402f8011073e077427b4b8983c62e2449c4759807a4c749a781070bc1025e01e931d0eb2025c2b492fa9d1b3a34853842f210d3a36218843525991abe35783ae9d0f11f40684d379a6e007c3434e5da68e3fc43af481fa87e008213fc81f04fd280eaa98a0281a717f42fa94eb01a52d9e8bc8b6722ea119c8b84e2d807a042c2f0445da9d611726a5d68f07fd33ce7ee87ba99bb00ccaeb8c0085cf547c17384868a4f08642934389871208fc0974a1384462f545094b459c5a322a509c2230dce17cc010808b168a1a8423d84c9142608fc17c8f572ba25a7c0b68b65807e06625a2c2230dce1a642654a13844641924e9c20d0441181e11280b1281117ee8d891a51a951686161923884470e541f18222894f168425342238046088c310839507320e44267930113a60f1a111c5fb072a17ec3738b450d4212ec23d8e8705da397401180f30c46189431085f70be6088c089835f0472008c1cc8391099e51d466e8313077e3c7c2728a13092e2d943034cdd8422084c3dc4b459cba17ec01186210f5e2d146178d6b073130be0118390968b17ec1cac1130041088e31186250c420f541119585296e30bc5a2839519ba33ca743c10f0bf539762fd8e5b822637fe1f1802098d31f8470c84b68bf71b9c17f83e30dce0be4373906507761a84ab48491004217ec6ff848318d137fe11d83d11bfe020e01f860101051b0e10981af0d8518060c386008b3f396c285859e9cb7477427a91329c87044c720c0412d3d06ae9c381ab2a31387601184ca972f01640454b939726151c5cb4da980460bfa6c8c6671d5135d60118544871718d41c5426ba39209ac8794359aa3e0d626b9d0ad216e0b148554b1198e62c426b6d09d1eb534d6694837716f133ce1118e5d1daa)))) (q (q (ReplayFast.packedGroup 6 0x2424c90b48013117c00495cd224d002619989250566214c42d911d265220f4a78900d0056002408c90ef2c5a157422384a1085617e4887470b8d12564a1c4c45f14220616003846308ce4b1423587df22410036003846308ce117c00692c5081647e2006c00d000e118c2358b6b22110036003846b0fbe23cc8654007800e1f9488b867715a6117cb9192e10ed64a5c3ad845f29e2424c0c2942f2306066c52c40078fca445c23992db000e509c3f291170cee2b4c38d86770fca445c569845f08e64b6c8c191ef29e2424c003817f2b9a4b842868333163d001e3f291170cee2b4c22f94f10fca445c23992db0cee2b4c24c87e5222e19dc569847325b6424c8c1871b23de0b2430c8029004605eca4595cd25c214344928333127a219442d92d900120034003883d13ae000c38580b307122aca4ebd1ef0486460c9368c590232530a4c0c6e109951f963ef92b908da4b6c087959b0fbe4ae423681ed25b51f7e22f94a68e3b043c82e44f986661854377850103e2238c46c885d12561c7449242b390b2243c42d803706661bbc4c082b2842b08543f242e78fc213e20fcc51103f1019e30c8066843f087c173468d842628ea30bc6170d19135607784d4897b08fc25e43b18fbe0ec2106c20904190e7e3f0839e93a311e432f408580860212293c7e10a4d27061fd8b10934b03a4b65466d8fbe19b208fc059023d03fead880fe815f08d456f802314e9013e02780ae93130f544c44609811a18221f9c479149d0f461e883f28fcb081c6a744f98fca13e21d8c70907610266ad880988d23201c348420d843208324b1caeb004629f24aac3f52d91245e026930c844728cc5c98e2b14f9047e08994b7004637fc11182df00420e441cc873f12fe047a111cdff05e9047e111811e833b01c40ce45a18b42474a3edc2372335126e24d8237029d1e0e64a86831b6d07e623081f88d1739a48ef43719a360dc4671402d805a245c8bd465f8956130a0e7c4ab1fdd00b60168d05217100b60169029039e461c222c47729e1073e01690290cbe44fcb499197039e3e6442b891310b620a44299329059200cc8ca86130889073e016902902261a2a033c46b01263e6403381ce8d1700b4814865f227e46541468e17228d019e32c846b059233742d1840c805b4654033868b21721e0c8cb8623281644fc01687db1996214c994842d22fe1234adf806f111a36e48c884a1230e453423495fa8fb7502c89f8783232e188c34590b900ce0b0c8a6848d1da11e0e34590b9232a502c89f82c90c1a00a414c8ccb10a6216c42b93291052244c216878322fd1a2e8ca961d227e0124033810f06aa258c3aa9187229a465c1628ccb10a64c9cb8345d388be10120f9c46b178d019e033917b03e640a4219919480cf4654033914d281644fc0f99029005a10b4b8b917e80cf07cc81491950ba642e4247961d227e00b4216917f00ce3fc22e9c6e7232e465432d868b058e1f6c373919703e640a43658ff9085a11ac2e9917e8fb7502c89f468ba32a07cc8148299227e07cc814940b0d1507ce4aa806522fe1f6cb4981f30cbe44fc8ca895500c6451c146806522fe18cc02986130d96465c4e090b90066080416481610cb6196416889a493832554032917f0fb60164247867a934b45348cc918692ab016448b92ff22f5245e217919483e721dc8bd805907f61f6c8bf806519ce07cc85c887f807a5a7a0f9c059002e11c48cb86e303e51f6e8bd8425232907ce22f8ec708de11948c89187218e199c25581f30d5d174e446918680cf465402c80d110fe0b8476389392052174c03387da8ba70a64216917f1a72174c5f347db8dce465a033cec7058a019c8a6477180c64d5a32fd40b22f6465402081132d3e10948bf464788f23d5a149c03d122d011e023937a805b00b485c84331a0a45ea016d1470cbe191c01682931b92215c489885b1052214c99486130ee2465c3458783911a461c222c46b0cb220540498cdd081a111424585a323211dc62198b4722f5197e32f90b905920b0c8cb914d0dce19a44aa868a8cbf1dc48cb8495892a197a3b8c10f058a45344b1868b886645ea32fc6e70d42043c2698aee8ba70d2c1a8916d0b3f0c8403944858cce15c4797890b003e13ac34385f70f5a1b8c2424531aaee174c25b87d90a61159e2ff8059002e2694ab5856306390f4e80c829b2d4e39821aac09d166505ce0b98354875b2ef417f414d8a2200e40a693c707fd04465dc84eb0222021a17ec17109d106de01182fc82cf08dc0db8f1907a6067c0cc819b18821dac9f2821900c205b41d68e97076a202c80b83b90746179439d95d1050a08dc0cc888b0336560c0b3816d2c32323c13f85390ace0ecc762456785120a5c73943b38b3e0cb4190915109e2455a1d6c1af1d35067e0d7819f0316197c2b383ad099e0ecc16e8e4c875b159c11b81b7033e062c32f83b9035e0f4c3b087630d1607bc17383b30f06222c3b883d30ec21d8c173858f0e1a4e2c06a818b00e20e3c1af8023158e1cac95b94332d7639bc1d68cb7190e4b0c54b43ada44a0eb2173c09f05cd1a2e0cf8023046e06bc1e989d68acf008c1c780170ace180c2fb87011456202c6d44567833e008c11b81b71e32021c18d41dd85ba0bd20cfc3b9036e5ca40b3816929160e3c11b8f19035e067cb0981dd0766) (ReplayFast.packedGroup 6 0x23547de805300c6105431c8f2084b317646b1408b8a620d7c045938b177a1a2c0b1846d03da17ea045c08b06be0bd41da938b0c924d8415c8dd518c20d8c1be8c6f04b2324a324c4f5269d0f4615d83d10c9217f4301816b14c5022e27a808a8a6313d4b84808b2b724bfc11b85f500be13dc97b8a1889eb044c1d9c35f00410d060d8823702da237c1f984b30a610c1ea2d9728828b00dc0a2825e85e303847758b3f2d110a86016807309ea0c9c8fb429f83b617820ecc03d03b21782137c99d06b1095e1d98c1e83ab008c00b8011003205a40ea88a481d308dc01180170432017c07482f083ff07fc2178bae83ff07fc2158429210507fe4dc92b08003000420d41638ce21a2a06bccd301ae155458940d796aa049454d8b6106be0e3c663823107b6049454d8b5516c22ff403c8cbf071a330c1c78cc706be2774456883312f633344c380d719aa202c95b8cd30a76333c10a8b99186612e466440d79156248c454888f10ce01e432788010daa519436c82a1053e18640ff80d70f92195c12b834102c60c1c1374987824a2a6c5aa8b61071e331c5fe88ad106625ec66688ab12461a9c35e8cd50c9e261a5b0cb5505ea20345fe812518aa296401082f90eb255f43b5876d29d2563c6bd8acf191e14e416486e7177924360b68237121a2d949c84b5599ae154c6694b4982da14ac51184b68f0f2d84b938bc8824b049461b80230aaa2bd2092c059004604945b182358aaa374a092c023186208d4092837507022c7a11ac235045a2d82092cc3f1862008cb1288ab124604945aa96610d0a12ec5a44125986258944558923187e15543c38db109760494b304b558f0e2d5261fc0232229273e37a89ce9863396c011816f0aaa35ba614c6832889303e3cf8486887710ec8c4802c97ff35cc16382c922592f1e21a919284bb23fc12e4b0b886a44922afd1cd239e157c8e8492d858624b24f6d21321aa45049088411242903864f680e1005a0c9c03940e18652038257bc61915ed1f7e81387df201d2bde30a91d6959f2ee4567468b96162bdc3454bbd978e0a2414b922c97732ef4144829721b519c65dc8671177a11c45e3d1fd052246a25ded0cb052242ea5dcc99b08e22b3a338c289052e436c238922c87af0f5c338471b87ae1c6a2f6c3d70bd924c61eb8930890b0f5c242411187ae04425c4c3d71d45048e1eb812293ab0f5c4ea449b87ae126a41cc3d71071025e1eb809696d70f5c7024b5b87ae2e224e9c3d713a51b5e1eb86d68d5f0f5c3574b4587ae38b207ec3d701f91d661eb875886b30f5c1ac4b3587ae30fa1d7c3d7075d028e1eb80a296670f5c5ff487387ae21ca0a7c3d7029d2cc61eb8e2296430f5c6fc4b1187ae2d6a0bcc3d702f12bb61eb8d7e94970f5c52541d587ae07522e0c3d70b8115be1eb856e87e70f5c1f9469187ae1a42106c3d704190ade1eb82b68f170f5c3c54a1787ae285a51ec3d714792bae1eb8b3082570f5c0954ad387ae2bb23e7c3d70f9d26d61eb89b492730f5c49c466b87ae19aa559c3d7197128a61eb8a2892ff0f5c4bf498587ae261254bc3d716411b961eb86e48f630f5c3d84a0987ae2822169c3d705a527661eb89d893530f5c4d449cf87ae273a4ccc3d7133127f61eb89fc92bf0f5c4af46f587ae1bd232ec3d70cb91cc61eb8730821b0f5c086439d87ae0e72189c3d7062500061eb80008c770f5c31d46a587ae1a9234bc3d70d2d198e1eb86628afb0f5c2be468787ae1a1a268c3d709a119261eb86488c570f5c315460587ae18122f3c3d70bcd17961eb85e48bc30f5c2f048df87ae237a2b4c3d70ad115861eb85608a3f0f5c28f451b87ae146a27bc3d709ed12a61eb84a889470f5c251448787ae121a110c3d704412286171965c8a8722842a785431b8526de1eb89b6842b0f5c4a6873d042a257a2dac3d7181e4e2c8dd456b80ca235217bc2f71eea16d42b58dd094fb0c84196915922a210948a9422b865e00b203bc22b00ed29d601191e118b929661c6873f18ba1c4c527c3c71477059c1df4a2b8c2636ba486c3d7046e243250cc4c3130212da4f2c0430171275e284850b0059218643088528e170f5c385494b87ae0b6c50c82f507ca0f9c34682b6927b0bd472d82f8924b0714199883f105621744f2800300ea21e21adc35b168a2e4a432c6e718511f9e3f391408fcb428421a92e68fbf0714850475b893e12e4a6546818d02462a38dc0232d3e30c42f0470b8bda4d8234fc6250d13199c373847b0d3d19c62b88479121634da2fcc47902264d3c63a45ed8226252a28bc08709d50f46af083d088ff39f434187f327f1111e9e096608807008c21e43d59c320d721c4c3d50e9212a218ad4071bf90ace00d801526ad061623f95be8013117c004840b219500ae30c88e311b22174495870b04bd002622f8009285e42d2004c007111a443c129867708be53c480680572e4625442028403224e447400980150bea17dc23f833308b24fac89084a10a2e003443c892500123e82006c85310b2204c48784150bda4c0a004c715146d001e33b845f000e118c235800d04a606141c4910900121a2451b94f10c3200841278e790056449c98a87b72796004c44a83150ce100ae24c90b512a21014201911d002617d43b782bf21de0e6c7d64009800e118c23583892212061400686190cb2)) (q (ReplayFast.packedGroup 6 0x1ec09384cd02aa10fc199860e82ab05f427e85d908e6363a093c18529e23f2421a8e2480f700ac187817d09fa0b0403d8fc109b2238c46e885d11da11547e2848b285e102c7558f591dcd01ee0158477111a53c44a88fdb0b7238a2015c30f02fa0b0427e86150bb617742ec8f8500f63e2c1f886ef09b2238c46d881910de22fc09384c309563dfc3388f0d0056190c52a8ddf1e5a38f432d8f310be20b44b07402b861e3e1416084fd00f63e2c09384c309563dfc257817d09b2237447684551f2200ac2ee85d90af2114c6e18155041214aa0aac24b04420f747cb80410669049e22f84791d2a3e4203dc30f1f0a05f427e807b1f2211cc2ec971d2e3211246c7407b861e3e140be85db0bb215c46e5402b85823b6c27e817d061e3e14279802b1f1611cc7c882c90ae214c2015c4731f2200cc2ed84d909f2238c46d802b1d42217447283291f323d1c09381eb00f61d5c7cb407b8bba17642ad817b00f6055470d44f3859200cc30a84f31f16136474a88e311ba3e44437882b10ba244c23c8f5926da3a84194832f1e8e3d9c0f583e304b22c8c796811d056235b4ad544f3882a3e443c896ff11de23c448a892f276e0cfc796876f1e8d0c3e0be84fd08d617646c7817d058213f423585df081e232447796ff061e3e442ef85db0bb236c46e584b90b86374c6eb8683193d110625c84bb1ba62b0ca1d8c36861f11ac2ef840f119223bcb7f881909b21764187848b1b1d0c3e7eb830f28163bca187c5df081e233442e882b08d600cc1648f592b963adc0df891682fb13f416085df0a2a05f428497111f2250bca0584771de61b747e2417d8a2a13f4160817d0a1213cc24c81290da63e1423c830f088233d430187031e5e543436f46d38bbe1b4c36ec40f119a217430a82c91c1513ce284850d0bbe3a84a05848b030a3a2ca788ebd1d560b247038861199505f60be850909e505f6245942f0a1a05f2279c4f31f151b4e6cb8eda8d13176c2ee85d91b3237ac2e18dde8ce3177c2ee94a88cbb2b3432bcded28763112312c68301622b42311c46b08e23e12307c5df1de64db44299329081e3f1423b888d29e23ebc7f1842d1c5d16e62168faa82fb3adc0be8eb08a2b141416041f98126177c2ed84692dee07e227ec08f09fa3ee42148fec89fb023c27e8f9d0a2a279471c4515811e10d47f644fd811e12162178fec88ab11ccb7f444189565c84187847908a910fe7738ef3030a3bb2210c2c9199510562ed85d90ae211e46ce424f849e092c00b8f2d1db603cc3e84335885a386a182c1131c05023e210808f168e10541608335060a186c2848489080f10bc73d43059cc63a847c884692df6233442e90a31db600cc7cb843508520c1470d843f1ece044c2034335858210545a38421066a10fc220846188523e5a220c423087f3dfc21f8e66866b13f45098491090a10840478b47082a0b0428a8a4b066a3e2c27984d911ba231cb8784411e590cd627e8a13092212141608415168e023c21085151496197431f843f1ce20cd426c846111ba1e3446396312e1e264c72945159d4210fc72244fd89221b8c3d686a0890b1b7474744618582142420a86ef09b223644958e3b1cf510fe30d8509091110865a384851f0a10bc7e4408f968e121420a82c10bb6176404784211f0a14541768fc50da611bc2dc4421858210542428b47011e188c30784fd087e144c210443f8c46183c04784fd087e2324b7d8469084110fe047843f0c4511063738ed0887f183c27e88ef03f210861768f9083f3176c2ec84692df1023e31185df0bb6398c73581f908be4d24459888126525c3c220843f1ca6023c32a82bf07360e8c5f98e5883f3108445b88c903f25c3c73a8e53023e2192210c6e711de1454350878d08c2108473a46239cf614343118fc88b7316e445b46239f2e186c24445b9838a5c4a27ec5150911137e2ed85d91c4a38bc2349714890b1054160847b0d12188c37386a10f1a121473d8f9709be10847f144df8bb61764369846f0a1e5a42242c47b0582105434486250c4638cc37384851efe10b44488e1a890b1b9c24284df0a1e13f42108fd689bf16e42128ee11f56136440c8433116e388426f811310ca3eba242c4850b731094733448588f6121437386a10f1a176c2ec85b9084a3ebc369846f2d2116e623d84850a1e10947d745318bb61764657448988ca5bec4618d0e882b043c20a44618bb6176423085b8882b1b9c20a80ab0cee2bbcab487cb0bb607dc10187c10bb24dfc6f693af15991056373848909950b0629882c11fee1054a3e8fa2882b105471f84331fe514c61608ff7082a38fc2468530882b0b047fb8ff32d261052324c47b0cbd0b067f982c11e06195c71f84330c91195e32b82c11c863c0a30bc40f2632185a32bc2c11e063ef47f984250c93502c7d1463980821dc2298c4311f450b062988fa308620b02231c4632df914c62988d051d0914c67f982c90582177c6658853265210b42078fbd111a3f4a160ce3f02263fcc71f82c1082b10bc7d142c18a623a1401982c90c323fcc31c8fd3111a3ef41608e171e410b0631985df0bba0a3402e825b0582105231ccff30a623a142ef840f119a217470b8f99051a3c82298c531049a3e8a298c5311fa6042e01e810b06a914c601e810b0bbe176c2ee865908c610fc46288bf2d3e) (q (ReplayFast.packedGroup 6 0x3413d8ef10b0a127c37e8e4884f705d4015808f006a1f2c3e385df0bb2163c2e185c504c22f245e18bdf09722f6c13d847f02a909ee047803909e23f02130c1750b86163c09b800d0e1a1f2c3e385df03fa07dc10187c10bb2072442389470f2a36fc25d84b915aa37cca1d8c4c839f003438687c703fa07dc3e085dd0bb2370c6cc82610d1217140e742618bb21774006870d0f8e07f40fb87c11de231dc6f581cf90922f4a0bac5db0bb2372c0ba854f16e505d62ed85d91b9617642ed85dd1bbe0034ac4894d0a9a37ba0aec08f005611942378fc48073098401c82b1001a177c2ed85d905b20c3c6d88dbb066a05d45ac827b0e7a58240ab841d1e1606c444a815d100a04a42be4175861e008c26483350bb617642ef8dbb1b62098401c82b105b200343e381fd03ee1f0468581cf1b7e1c9c44a8a5f02ea57fc5e1857f12bd073e403877d0c7626a4aff81cf0022006c9b980210362126a19ac5d9061e177c1308039056236c416c85df0bb2153c5ac89750a9a36f213dc5df04f50c3e25584af095a098401c82b105b2023c1fd800d0bb20c3cac4857f134a1124513833512b61cf4ac8803f03fd0cd62b481fe861f12ac130803905620b642ed85d90a525cb42958f930fb208442c48dcb1bde15445b942d98bb617742ec8b6f1b3211246ef426188f2023c1608261095600343f5972d27950b062ee85d91b320ff46e142b1811e00ac238846f1fcd092e0ef822083f31bfc563408f8056023c125845f001a11dc24682b12b1e0034a1081f91d563b0c05e940b1d1507e600695cd0582137c18782d928163bcc0fc8ee6861f3f9c0fc8fce85b3176c2ec80bd08423f1442d81c511e216ea160d40b0a0e3f1477980bd1fcd0ac67e48fed017a502c77c424b801a5c8c047cf9705b23e44015800d086a10a470d8f7f0496560c76d803305623e7404786491f0a11a40aa81bf038a378c75042b1801a560c76d8df5056212ac0e794330bfe1ca4395824f8f3e2662125c4351c3610a47bf8df5001a093c12586910dc60f72127c00d0582073c127879f0f5618ea160c02b05823e72127c00d112a073a125c4351c3610a47bf8df500ca0b64015800d0c420c3c22f847b1f0a5bec466882b049e0cd41ee83ff0e46393cae086eb04950ffe00680651bea117c23d8f852df62334415824f066a2034b508fef097641921eecb111af61db219ac6210f4e1a4c3cd86ae861f3e4400687b5001a188434d8f8508d20c1620184ca85b3003416c8f9d09221ecc35082d90dce3e7216cc02b05820b6470d85f908c23dfa16ccf97085a27447bf42c1801a0ac4a748eda85633e1431180bc84c311e4261424b89c23d1a05ec5df081e4ca448888cd10ba20ac3e581f704061f0430c82c91f3202f4a1d936a83db1edc0064155adf64cecae5408f801a0b0c79686e7109900e6373847b1b220032015c02b080e398a015c00d2b1e023a006c02b007207b40068e75091653c4047ce7b086a380a006c02b03da0554722808f1cfe00e416085df0bba144c1258e6b08ee2234a78840b1cce39ec7018e4b00ae3844199800c82ab07b401c802b04c2380c0aa940b1c95098613080390056023c0f68e7f058253c424c84771cea092c7354261807200ac0f682c10932141473a4155805607b401c8e7b009a023c73f82c10bb617640aa845f08ee122c7358e752dfa1e4446688c910ba23bc64b85bd1cb206fc46541ed9a0a00e20aad42f00730b040f68155007214147c8415582aa00e6218803882ab0b040478f9d03da3e441258f850072177c2ec81551efe12ac6d84155885a3e5a01cc2b103da00ac04782c10072398c7ce8f911c36055412582d91f09092e233970c82ab00e40f685151f2100e6160850902aa0ac40f6808f04963f9c71780391d6e0984779803b02fa3f140f38a348073023c0f68fe7056200e40be8fc505b311f4149424b82aa023c24282c1049610bc01d82611df10ac6158810f00560c12158c1ed00560b6401582c1061e0ac4287810f1ce90ac601782c1056205f41258fc508fa197c2138fae8497186c125430f8056023c0878e7e85b3043c73142b18582186c015808f1cfe39d4125c46d1a965bfa0f6c24b03da2c74125c02b02aa398a0bec463118652920aac02b080d049e084888480f73d6419988a280570b0427e861502fa00ac01a847128020ffc24488b711de115403d8fc11fae11e40aa407b82fa00ac16084fd0c2a11c4244807b024e10547558615091210c42118e251f4e00fc05c4127806a185423883ff116e23bc22a88bb10ba22cc4099327024e4db41948f55270a1dbc1cd82b11e6d01ee16084fd02fa00ac01a861508e20ffc45b88ef08aa22ec42e88b310263d6409382c109fa05f4015807b08e20554b8e85d90b8a5c645e484b90976189464f41558bb2363a03dc0350c2a11c41ff88bb10ba3d6445b88ef08aa22cc40985db00f6049c23c85711b19049e7798127086238ba093ce4302265bb47d786711e2d01ee01a861508e20ffc45b88ef08aa12242ed85d91f8a372c6c785c31bad00ae16084fd02fa0c3c015807b091611dc7e2845511e224bc47789150f22502c7e48ee705920b6471d407b80f600ac187817d09fa0b042058127285e05547458eb70f22115447788f1122a24bc9db833f1d261dbc74c4155858213f4187802b0816) (ReplayFast.packedGroup 6 0xafc4a9838514622c12078c6bd01e1075e3da871f0e4207e40eb41e980b2005c35c41d78f3e20140ae873d03ae502cac1958100220ebc0ff41d783fa1edc3cf89990e4205740eb84830e7a07a4010958f12a6127c3e641e983fa1edc3cf89990e42057440281d709060ee42eb873d077644640f48b0884074c5400a961883af20142eb81df03a6080c011815102a6275400b89fb189e075c110420384061cf42688105196200820f4c1e91461080e008801900362754b0441fd8f3e0eec38f8721032e05244cc808f05fe042401041f9832e05261688149131907de16f95e083af06240c38020839f322c649854919210036006878e83930034a9341c1801a08120bec00d121105d6006890682bb1eac607406180c2504205ec7d7038202f452c8b9117da0d845f4415585d20ada063c6f5050902f65f38c5f0fae07041b48a5918b5023e02c80170e3e1c8435c824f0f3e1b9c405872100b2005c38f86b9090e27ec04780bd0cea026ca928020817b0164743408f9016016400b86b9090e1cec373808f148211f402c82930041023e02c808f01924c741208b450041023e04d9361004101de14c901a8057075c5ad400d801a00ac03b8e34801b10bc006402b811e15ac015408f811e00342178fb480ef10c4006c08f0056003403b8db51efd01de03b802b017a15ac70d40bd80ee10d47cb408f8846118403bc02b1b6a003201cc4790ae2115c439402b807200ac2ed85d9011e0ff46ce85df1b7612ec56681f704061f2c3e084b90cad00e62ed85d91b9600ae3e585df03ee080c3e085d902ba00ac2208db0805702f401c808f005613c4758402b805602f4063815d0b8600342ee85d9027a050c3938d1f129a2c92015c0bd018e05742e1849108f2117c03b802b011e00d42ef85d917862f245ef81f909722f6c34181cf02aa13fc7e040bd801a1bfc063815d0b8611e422f858f00ee00ac04780350e1a1f2c3e381f704061f042ec80bd2e32375c25d84b9158630146e9943b162e1e544a2892302ea05f424486110da105d60068b1b1dcd02f6063800d0dfe05742e1849108f2117c01c802b03923aac76180bd2daa3a2a0aec0c700ee3b3400640c780ee023c01585d9018e057412c817503fa2eea12cc02b00b2023c2ec8ab903fb11bc2178fe282eb031c015807700b205742ec80b102e90576063805900ee00ac2ef85d909722f0c55e80b11931031e03b808f07f60034063815d04b251b422484bb093e005c31087cf0b96113c2c2821314861bfc36284b704c207f42908725144a20341e141fd8f8e07f42ee85d91aba2b2c6f384d527863362130c6210f4e1a4c31d835684b3031c03b802b0bbe17645e180b1157a008c5ac854f2e3105762ec80c702ba00ac03b81ed88062fd20aec00d02ba364415840c7818e008c0f682590bb23244006815d05621144754425980ee00e4047802b0bbe17645e18d8916b25c64237813d1d6d07b606385df0bb212ec64c40c7811e0fec00685dd0bb2031c0f684c90892127c3108ca90f9e161437f87b50e461a7439e880d0cc507b603b802b0bb205d65fc8c90818f01dc04783fb00561f2c2ef85d9193232cc6408bf915263244224849f0cee5aa203bc00d02ea01dc25c80c703da3ad43bc41ed801a031c03b87b50cee05d425c870d0f961f1c2ed87c10bb237b46f88793128a248c73e8cae818f05d403b84b908be06fc04785db0bb2031c23c85c50b9237b46f88dcb0a16073e01c802b011e00d47558ec30d060552063c17500ee12ec25c808f07f61f2c2ed81f704061f042ec849f0892197203bc1750072176c0fb82030f8217640638f11039e0ac46ce81b11e022e240f78b4f157208ec12c8c23115a20cc03b41cf818e00342ed85d90c421ed435186650cce51d40ae8d9c818f00340e78175011e0b0406387b30c42016437186bd152e2f5448241cf82ea023c2ec81cf03620b040f68d8f04c209ec259895f087909ee01c808f0a163a92130c423011d07e601c808f0a163b0a0f6c08f005611942388fcf0956108c7dc41cf811e176c2ec8d9d07fa372a0bac4c30bb2177c01c817508f2023c6d881cf0a063ada0e7c5d90bbe36c40e4c50b011d05d62ed85d90bbe36ec0d8808f07f600349bf84c30b8a161c66d849e8073023c015800d007205d422f846508e205747e787b3061d05d60ba8039026e023c1fd800d0e1a1f1c0fe81f70f8217640e786ff27da07b416c8261097609ec0fc849f0b1e509c9e589750962292c40683350f2a251c4a48847115e07246118bb4866b07f43e085d917be2b546238d8083f300340fc81ce84f7171413d426183da00340e78039011e0fec13d85d90bbe05d42e2826117850b660f6800d039e05d401c808f07f6170c13dc1f9093d07b600681cf0dfe4fb40ba803903da09eca28937f05b2055c011898085b3084c2ef85d91b12003425b85210f56160213dc5d91b1e04dc006870d0f8e07f40fb87c11b4e0b6400681cf0dfe4fb409485df0bb236245138175036209ec21e41ed83da0c3e0f585d484f7257c0a980ec839f05d401c8137001a17640e7827b1b1e0c3c19a879d0b1a08442ec852d0a9a369219ac137007205d413d85d91b1e0c3c2ef8d89039e314c2ea878506820f3a187c5d9001a1c343e381fd03ee1f047788c771b4e0b664248bba84f700e40ba808f07f6))))) (q (q (q (ReplayFast.packedGroup 6 0x36b498d0521fd000e0898e172d2601c4033958f00ee36b400794f108be11dc006896900050036033833300620b247ac885b1052003443e95cb0a264a52006c0671eb2215c489885326520b24199861d04a600c405581c50386397c7b892150bf64a5431a8659041e2e7c207936b081a1bb49ca86cf001a20b2001c33304a600c4954899b254a23fc0e2885b085220f4948800302f60212007cdad2d26003c098d40b23a9003ea0594f108ee003c43b958f00ee02ac089806723a647443f191cd0a261e4404984090bee04c463284eb0aba5bc447585be826310242fb800f2b1e02ac089969302622f3ca038dfd179a19445c541319e02145a007c0430ba6563c007407b8c320b2466e400f801e044c70b807729e2122c23b940b00ce04c494e851300f504c603380310156046c377850102620b241998f3b13da071472f8635173e4a52098d1d123a646748e68245071501ee055887b239e0b2403d400f8086019cac78077080a5a4c94f848b08ee4a9494c84110666003c8ea4077826241f4021807700ce502c8eb811305e60a044b0818485e74a9ca0591d7006e5a4c9568af70086044c70b921b070a4f34429885b10be20a41c3929b111a0d54949910105e609e40e282d12b56466491e4387ad264ab4a058af723ae044c70b8385279a215c4898467070e4dac24789e8870f440414081c508d23372140d10104a642f416481cb2559061691e8253217a0b143aa92ac80ef122c03b94f120f901de21a92aa80cf019c03b915f030a567c8b5418580ce01dc8af818511e644c20c2c06700ee457c2458185142242ba0c2d1690c1a019c03b915f091653c401982c92036332c429885b10ae4ca44148913102a458c0c2895122c9019e140915f080e019a140d40b00cf019c8af8077885e45a2033cb4722d644c41c390af22ce01dc0339163111a45848b48281085a406a03bd169050201da205d36912ba3cc2203d1690866109480d8e4322c10e1e0878d0522be10c4211901b10fe4582140d16b29e2122c8b3847722c6044c70b828100ce502c8984281a8161f9a0a3c15d070d00ee3609601139d00d614089fd1c62051a017c035005e00ec7fd43ff8f3a1ea424343fd85de46621fbc11312ed0f7673e93c10f310f3e5dd8547176d0e861038982870b367c95542f1a40e0a3492c42a189d24d1c9c341cb8dce047c83286691426008434e83b7269e290a097c23f06fe066410c836125e64fd42ff89b50c8217cc097945f0396002caf987ed195a0a8412a8d7905e10dfe0318d8685430d84abe941927ea17fc170823f25e60f8c11f89b506c21fb409782a105e10d8611f816b17a10d260ae83ab13310d06011839907221cfc1a5897f0f71067e47a88fb112e20c4a5d83a0819f132c32384c880d3008c00b816d27224f840cc8065269e07d2024c9b5231500ae0cf806900b219ec01588d509862734067804903fd067e03480591301023e01080590eb101a602c87590056123c0ff402b8056016415580690682067c40582d90eca405c0478895083a12cc047889506924c5c49c4349853639321a0c02b00b203420cfc02b00b20344405932d05b2121c21c8765202e2ca43bf8789033e2254177868707224d0420f406d81de130a034c02b00b201b403489392bb500ae18d802b09721aea015c4b9011e0f8c01583c6866b1b84243431ba02e35ec010402b819203144bc889500550c3e21784351a990ba61748431085e4292174d2cb086a4212172ce011cc90b663ec873d075d0b06ac7876a856f2654887842b20190ac6879842f21f90a4e02f84b684f7150429d85531b3501460288a5a83e300dc43c885b107a214c46c83330e6607c42d1934484c34bec01e9629263a041c27b4259895e2f5a115c32d04550946502858909c62dda120c4c30d2a1732105c61b2cf107de0fb8605003e07e409541ab81365492099cce105f104361518677058a1f52051c0a314d5034e3cf813301a61eac2eb87010e4209444c6871305e9034e0d581330e421edc3cf87b50e020c6c00a930f2b5a56043d5801b270e408c29683af0746218c9b380ad2d06034c0868e6e81a71edc3cf87b502664e1c38090230a5a56b40d58721063600549878863015a5a0cac087ab00360ebc1d180d31cdd06ae09987210f6e1e7c3da87010636005498795ad2b021eac00d9387204614b41d783b7074606ac43181d70046034c0568e6f172631c464e8c6318fa327c1b0837e82671c0439481332b5a1c0418d80152b020e8c3da862704162684069420b8102069e123842f146d04ce07c87b70e021d249a08f1f02ba04cc9c2955509d61b6c25a81a714721d240ae8f1f26824e143db8701026613ac36d84b50f3e1eac037863b2bfe55543b783ac840b0d4c17441fd88d211cc84a40d383fa0edc17f80d30dc20572069c0d30a6e2d44380831b0692235401041fd8e02034c5a8831c81e304049ce40d38e020ee418e80d301e211f415540f187760ee4a4887010f6e38341058f39063a007c06983f722320c640ae83530759034e38083b9063a0c6400d801f0f561e7c1dd80d312320d2459a8359075a0b940788a5c81a70ee4380831d003e034c9b389d9004107e616e82b881a71c043db81d729aa0ee4a4887010f6e0c7400a801b04a21f6cac087ab0776075c380831d003e005412880d3262a) (ReplayFast.packedGroup 6 0x154c6c7421586d20f6417a812505fe1afc6128ab700f2322c5328d8f10064b0c3c0853b01aa0f3c10a8d8a86d330941c18369087a296469d4503829e2cf204fc09f014e12da063c2e10f7e031a280c213298d0e2e1c58bee89ff57449ea8a0889fb08fc7134247901a091a0d5c1090355131e0a78564820f041c35244839892151c61c4275829e120a0a0c5af0281089e113859704e90e0e61283831b25041e18b810716610d562f6952483a31f0c68d400d871e0be44068017007a00641aa80b91eae03f462084c703a2003227cc38f0ed50e1e0a78023070d135626c957c849300fcae98b6b0491134600e82c919dd12fe40696e6887f08fca18843e892f125c974842913ca4b5a24bd2cf085e4ba2244c24b049100260049124890b2b0c6448a7688230f8c033432f9966151c65040e18822122424b407381c201cc19784d084e709cc242424793f61db2106c15304ba144412341dfaafa083c26c4185897e06141dd84bf030a135461b8593186a30dc0928a851e7e06c43be8c1b10060bfc17a8bf1100e1afc05a8487041a54e4abc88ad01aa20cc110893901ee08dc0ef8af5010a441226ac4bf030a163c2d28599184231143be81b11e7e13e402c80230472312457c8bf705ea1a1411680e309aa3bd4402848709f71a9ca3444f98efa3bd40eb90652d9112fe25f84f90b6630da27ccb8d097f117c59d43dd897e258a169c79d0b9d0266011818f03120262162c06307590a5635683dc84b327e479a421b877a09641e341d38dce1e8207ad1f30532425a03bc4672de1016e03b80f5003a0c9402d41538faa086c16282c921cd053e0a78153046e074c01185e100410546a8b9488829f0f8c0a8815305ea039c0a74259a80e158a0e8c1e303a20b4c010407b88d601ea081c10304b103a60748294896b1cec3b6412d825a12d200fc013003d05364e0814c83f3027c0fc4207840e1a32083c059020d0836381820c8223179c08844f38be6159a274c1bb1385138e5de899a8107005c04144e1900a33ca26fc28d1455029633580a489b305ac44e427d8d8e09f2169c10905a5135638189d286a704243ac414f831e053a107c83706a6083a268c325066244ba19fc33f2375133617b85fa8523019c2668297052244aa266d13b05124512039c02d00e60c8c07044b58a46276cb5e44adaba20082105c3e3146103d607a80770416433a24dd38b0041126653e8538892f2f7454f448989121042248c421152a02dc53d4489884202dc54544859322324a0e6cc8528d105060e6951d03f6050447b446f8162515c236d44106851196aa493a11f65118e1199482888b1fd495d4439845216bc3418c290f8a3782219c2a314410b6616c876485db5c24010401f803e026c38c42d78a16019a161c10901a10b06198832f2279074606288a5046e074475989d48437448c161924a84170c9485f415b900a1e7c39086b482b3044c043803f26ae2dac0ad40ed8312063c110402f805e34c481980292185009e1598113002e082c01380ed02b215a40e9815a830f201416b848680c3061c03041238046055c11c81228417082c4e0814d05824bb2105d2ed0226086c10584c8843727040a692ed004e086c00b808701da27941768445096d0bb6ac793008437044c976420b938205341058027296a4c02105d2ed13820534a7892ed13820534405820b00b2009ca1f819326ae017cb848975089e021c41b91bf06be11dc245821b261d087611883db115a20cc9ca85e91979086e2fb8627136a133c21d93790b0a3bec24b420b938205340139324829b31cc86180312265041e35f86bd2ab5006600c8011020e042498e84f681bb118c10d80dd2bbe2b04219842f0b41037606e8b4704350376033846304360bb42198ac10416187c1619237038a11bc2888f77117620fc0a690bd124a5c0c06e9052829b019c1619237038a188421c923102320c9c0a6420b84361b9c10587790c062b1a0a6c46f029a18442d0420b88c62b0421982ed23a211bc8d780910fc60874033821b217a082c49988b3117646ec994882b017603cc373846508f64734ae7855d2c5a157a232c6a109a60f3a231c21b21be0082176c2ed043510ce10d8b470561086e10d843308c243ca219c21b1462118c21990031c8643d2219c43308c743f410dc21b08c2155a10dc21b08c60b1c4ab421b8436118e9c58a3088c3502c518445799060164546445588ee130a229c5e51115113e1c6943e88831b9c0b1429380ca0a4a21fc04b0046066c1d085e080970104025819a80d305b4034852e88731c04069872a885b06044b24427847e0d840f08a6a884302cc05a8b92882b342c5228d2888230f3c5a98b92881b055c5ce8066880f02bc55a8bb487d72b6c0ab8066871719446494387810e15921c2d3731b0d0cfe74491ce8497074c12542f3916a0f1a140cb710a762df212ecbff1ae644f4161914a849b2ccc51e4245800e4b9a107c487074e18120f8c34b145d070e5fd81859a5631342d88c36810b337c1cc4077865e167a007d49b0a424e22006cb51266e1c62001c003001a0934a0590c0801b36b4682800d00ce094c00181131c2e2b3c87d90f909f607c4ac78076801b019c00181131c2e5a4cac78077001a003c42c890f049a43ec2898791067e43b4b1684e929e24d1c1f5400f866600dc12e87591d71)) (q (ReplayFast.packedGroup 6 0x2c2c8074055a8160214089848d09760154b1d806f12e6021425d848d022658ec037894e80ab502c042848f2842044c976848b08ee123425d845f1dea1d843b1805700aa2f1a02bd40b010a016401180c11cb6123422f811301e6429481f95eb20b6087c9bb811520ce028c474405580aa024c21a92de80ab03cc0bf80551046209c05d81c50fc9015603e805500ae10d4916806f25a503962359090810b5c8c01184c301ca0e5472d83911342133c98080851b2a0a043e6835f059a12021fbc34b0f710b36166854287c3193c77a439d971e0e0e003941286eb008c72d839886cb01bc0ff426d81ba0ea488c4121824209b21b1c10911810cfe1c18ae8845b034c57141cd845a0732195c9d7226614348f1431994a60c6422f837b0dce1314255869f060622f40c285e28633294c22f83f700b212ac260430382260c0c22f84ca844f089ca0843038dce0dea180c96d23a90be612982c9133e0a9e196832122b508d696587b50739089e0c6803f0322008c00b8839095e1b920e5c9d70825070e315843a827b57b409e813f1751065638f8149094505a690b89de82b734e414185d6825f27840ae411785fe035e06b800d02ae0f640b781171792345c09d83e300ce32ac61b40d781ae2a1406b8a8f1546003405a8cab04aa0ed41dd83e3159204bc1b28c6b28ee1adc5578aa3155a0c6418191ba825f1a0c1f1812f1cae01c4a0591ec827310dc06f413383960372097c68320f64e2c72b40d781ae30dc08bc3d9001a15540b740d7816a00341ec816f03ca035c03a864f0aaa345c64f8cab1aa6095443440d78aaa375a006c0b514b20e3c11f800d02ce0eec5ec80d7151e327c11982f918f231c4631830317e22b9432786b3192a03bc598925881af00341dd814f02ce08fc00b80b501ae356c6ab8aaf0d0608cca2685950b1e16ac6aa8f01042a06c40558a8311323fac11085231aa1035e00683bb029e02d452c80d71a8635245568233289a1654341858f1a823c0405588351821035e1c7800d0776053c05a801701ae30f461b8a85289a16542c781c3186a3c0406480c506a62e1206bc00d0776053c05a80d71a3a2a8c68b8683289a08cc41a858f0b2202ac78040d7871e053c0b38a59047e203412a8363060616d4289819502d22cc48dd84c929d225bc3b38a610265003605a800d14ee0be409c8bc917262f3c341944d0b1e045c17b83c50db651b421b80df1781003617c813901ae329456480b1187a0e3c010812f001a2b3ca7484f882730e3c0108017001a27dc27c87b7158e563c0ad84cb0992112c24f40d781ae02d45f88439186d035e05a80d71586327c1128683016220d2086c9b709d1035e17c80b50b5e29643f9878d071e08fc406951d087223e447b88fb138e272c6388a8f111e246c4918c6306c6193c490884b16ae144435386a90d5619f43c193e301de1c3438796e7109e326c4db88e12a120c04194832b00ce442ca18833e816b04e405a80d71a32120c086823501ad043650a81571956104206bc0d7021a376a06bc125158a35c424180b51796089468c837507b622b4419897b1b660a9c1138dcd0efa374c2a9853b1bb237142f488050e7a035c3648486844f049456280b5179608946b88d1909060dd41ed88ad11fa089c6e9410d824a2b1405a8bcb044a35c468c848306ea0f6c45688fd02190a9e0928475158904e609c8dda846b02d428b8bca827302d45e5832f024a2b140a08dd2821b02d45e5951d1ba502d60928ac5016a35c411884451bb61fdc11a8b631ba604342c783cd120222bca3c40b59ba611146ed87f5024a2b1411985531bb234642aa8b63021a02d40b3858f14b217146ac83cd1a8a373447a88972a2904361538dd3027235c405a84451bb61fd40a783b51ab21dd41978125158a08cc11b8f0103de37340d094e10b2a3f2c14e88f50cee10dc44b849f291a502c08642a7827235c405a814f046e247454183e3033104e60928ac51ba608cc40183e1042a04e46e68593079a24044578125158a200cb52413987c208546e981391bb60a9c9bf43e19ba6200c0a78125158a11141f085291b9a36cc78080db015655e2294c4451ba6200c0a78125158a24741f08dcd1e0202ac54189391f76148e07780d687c3376c0928ac5046653841f089008a2f374c68c823f024a2b141db8d590346154c6ec838f14b23514181832f090601e412a83630c0e16d409b81951662417a23ac079090502d605a8ca0854f08546e98125054e16b423a8d59076e4f3c6b844758b5a049456280b3086e1df448e81a319ca55cc3f788030ff621146b88dd91062233c1c784b508ea0d0c33b8db308a22552222c12509a50a9e2698bca816b0eec2418d19024a2b1410a80b51bb60a9cb5f887511fa374c11984448a2b055c50a80668a27053c9f745118f7a1f1436c450f8bca1caa140c2810aaa20821c1c14f119503fe5f2814f122d02660f3809901fd047e08f8bd4868301941d7411f80b20e0c72d811f145e04141a04509935604921c1c0591cb6008c3e987e114524c041cc436fa31604921b4cb2506de338a0f2c4d303ae1b9c0f284cf26f107960f286e10e761ec20f2c5c909861b843d8880507721f6439f873d032e076c0f289cf14123382182c15711ce019a10ac43d060a08546af8d8f0aa6364c9fe853b1b15085621e82151b26) (q (ReplayFast.packedGroup 6 0x4d622b8c8701ee08cc98594b88263189ca9a4125892204942a98bf8824b108405b855314f1048e0a782488237053c78041158ca6044e31986352439043e2bb85d0820b053c0cd40f3977e085205dc6131695028e5548a0f065d022608d8088811b1804042404fa8421daa011c0a30046005427640239016008c042838d19f9008e04680850046005c05d80a30916202c079942f009d03ce202801105b1013e0118017010a023405d80a30056502c267970b1b5a202c245840512a2004400a8ab3142e555c7628fa1009e03cc914828b23e903ce14c8c5081771d843b1862707fe1794388889506ad028e2458e1c811b008c2458980810b1daca1086270812066a03ec45f0585015e02b832b00fa0a64046407d93ae412c843405780ae02348a1807d274e34e40e5844f0ca2346a03ec0572286018c4b588a1010a01f4374918b1356179c2438573140501f603e808d93ae26f203ec06312d6462c4d588a100fa55f49fa82e10bfe280c2ba8931287d02168c582fd039501f64d5858f089e3c7c68d86810c9a121c1f48cf880af09a419589d724420a34286917680ab2c0c1f540298b1e36aca2884a6800313d401180a3087a021403e80290a120234042805700fa015401481130046043c0008067165a59644be400180fa000472d8029185e28e4402873f07ae0dba046c08500ae01f402a80290226008c08789af149a171c53440858046509c02a807d0002008c0ab81050496079c72d802900b238241bd8953077244640f88c2e80af015c042407d810a045403e805700fa045401180011342075c0ab80a31cb6015401480bb01c6034c3b087b7077a05745b380f3121501f608a8e5b004600044d081d715be0214091836b011a01f439f868509f60572091c115000226840eb80850046048c1bb93cf286e16945704123822a008c00089a103ae0214a1b8add07022e1a08ac0a3080503ceb4b8a208147028c1ca40e382ae019c05dc13d0f0d028e72d8a390976000472d80290226008c051876101a602ec0ff806f19a102ee3b08805042208240ff879f0e61028e00088051cb635ac61740859cb6008c0428b410a9e35ba000c4f5000102366338377161901f601180591a69000672d83c7004601f421e8d75021e023472d80e3116a02ec1ca9431042212ec08a810f1cb6015401481130046016449e83990722028c0bb80011cda0eac16f89991b9d038e0828e5b0f72163c25d8115011a00a4089802300b208440f580e301e6049438b812316f20a545ac4123827e1c5c01688950626269a079c0231df9038e1e48085804602142a3816e811b043c08280f301c602340148113024607fc014811315d617cc53882c904c60b92091ce5b04221ee2071c0e301e701f472d89ff1491038e72d8023147e016425d80e3082a33da071c0231b0902360118558810b152c092407d872a01f422f8e5b00aa00a4011810f072202340428382811b008c03e8059065e193c3a84085898612ac3a5407d9cb630bc046805908be01f413280550226021405d834b2c7502ee0828e5b0f71028e0828e5b00460e441a387b8811b04540828e5b00460e4413185f7049a098c2f9802900b2117c03e826500aa0dd40118e5b07221cfc08a8113011a0d74474821114124d32046c0231cb60e4408283f6810b396c011805918422be46268185039a120a03ec07d010a117c72d837500aa00a4011813509021cf4051810f12a622d4046943102a65a5c3218715266257541a481b10c8a18b412840a38046396c03e8481010a117c72882391cb604141108177185d021672d83c680fb0d7c02bd1bd02490156089811f004101365fb8683189900a61ca8e5b00460e440148055009a02142009493072a396c245848f0976008c02c839905e6034c38f89371d02262449e4029872a02142458055009a0dd424684cf2d9201640928085281600a4245848f091a044c0118efd0a8a015c341815315f6252c81d405593420494042930f072a52d424584770976133c02a40578a0e141401640558bee17cc72d8023185e1cfc02a89f508765824304812301c64e7202ad341126e34f4b5c402982260ecc02a843500aa016401484831cb6008c36a8057125222bc5b6818315e1015e02c8483004630ac6998af080ab00a402b8055010a123408990a5091e502c079845f201e40fc23b9095215218749f9905b012650942458e5b0046016408281151296413c31a893d05a2028c05d81bf00fa1f7a051c82510be09dc19c8c2e8053015ca0580851cb601542478477091a117c089805901e658ec01490a5201e40fc84a80930146085c6fb8345185d028e9bb911a8053502c0898085091a12ecb1d806f0052221c8fe407d809a1a5a014c085091a123c02b940b014600a4089963b00aa11dc22f80f305324ba496f861d012601f40df80bb104a4c9c4a58a37249a0c3449693d906520b441cd828724f101f6042848d0532123ca0581132c76396c011805915be24f416d8a3700f9028e8668299224901f60118059065e1b5449492611729015e042848d2552044c042848d1b410156042848d0226015483d92a900ae0a640984057810a123402a92a902620214246848f21fe044c83d802908be03cca10806709164a940e284772532024c05d882910b623fc6e482f908c2396c1164055810a123c246811300aa) (ReplayFast.packedGroup 6 0xd4c18340bb811e1afc24782ef005612e402c835516a214dc4038399072605ac0ff806f13522bf43bd84f280d308fc39e8068813f000426540978dce312a045c109012d021602c816280832e5c11b80590dce010422f8085011606bc27b88d525fe540432f8c8e8117022c020845f09861af40138059010e4d3c0428b97029e000c3748605013e2354756830308823b149e58072813f2e5c0a78059002e0044452408b8082117c26180591c2e0214373883b2a0212bc9a7830311622e5c37484a502d62b4a042c04108be009c0428039017502165cb8059010a022c26a94870bfe33fa045c2ef007202f2042c08b172e0164177808506d9022e020845f0dce022c77a408582d6021c0a8404180822e5c1a98274808300e404f8041010a2e5c29e80bd05de1362042c09f0072021405dc3b50179021602c80870072027c5cb8317063a05ac26e8561101e02f2020cb9700b2021c4058167008251c407440418cde009c5cb823700b2076409f89750082207404285c5010e139c0f28039172e053c0b3809f02f606fc37380bb09aa1a2c5678291177a060c2858e131ac247d2020c0270b8a01640438b97046e04fc4ba84e7101602140b38039029e0104ac1947104ae0ab205dc2ef077d027e05d809e8083021c02080e99fd21812020c07300820a7a05dc059269e2e5c0a78237002e0e840f08199114a13dc4868a831e22010c07c85c90b8a202c0b3878b191d027e01c8027039d022601c808080c328c49904039822619bc5cb809f06a61b9c51b8113101601840e580e90072052c196813f011205ec3b580bb0a16563c11a82c9137d018604f83530dce28dc089802709722e5c02c814f007e01840c6818502fe0ad417783bc8397044c09f876b2b1e14e20aed1c321de0b2493c411386a6022401c8b9700b2005c9a78087022607341b682ef047e081c28d81e103d5027e5cb8089013e07540ae8059269e072c01c811303e1057602c8087269e1b9c0a7803f031a5a7c2f08207075206f41778ce102b907c60f083a106da07ae40782ef047e0f4415e88df093907560e58b9701120d4c0e6c6e700b23bd46ea9431087e07841d641cb813e1daa0c2c6d702fe508c4d182be82ff1b5c5eb8984813f563c02c95830226021c04f817f2c2604fc5cb8975011200e40c184991039060e34584251c2905fe02c934f022600e45cb836d05de08fc0bf83d1057a0edcb1f417fab060d4c04486e702df375477a416383ca28ea0aec3c30986201c06c414ba16a0b248c940bb8dce00dc0ae82c909c602ec7df8119245a10b40a5833b0bd656f205dc6e70d96482c05d927882bb00dc37386cb1772234cace811921a643bc05dc6350eba02ea0a9d58f1cdd044e5cb816b01123e249a380f881d30e8c9ae80dd874607da044c06311aa016470b80590112018c16d934f1d5d02263738639034d00e61a980dd271600e43738271011209ac69f8997084a0b2494840898112013c001408981d22e5c02c934f09721ba404482ef047e0f445eb8207057a237c3df849c81131b9c02c934f010e03a404482f505ba054c0898a51075209b42fa81bd0812170c24f41138072044c5cb4153807202245cb83c30752044e2b48112807300e409fcd7b202d00e637380590072000c7208271085e09aa074c0890dce016401380e905da0ac406e95d52a020f3c5fa80b10aa62aea074cb9701d20634089c003191d03a60898027172e1b9c02c83a103c2178446f80e90f7e000c06e80412be622240b14113804e00e2074c8df04f5022604480dd022617d420480e882272e5c11b942314a2237c27b80f902ce0aec15f801320d103a62fe84b91fde323a044cb970986009c0a780e90742257c07c403980b200fcb4f8059012e2e5c0c6803f00b217840438061002e1b9c07c950d0a561f843a0871b09d615fc5a494970986127c5a68c0308c1009ea788089004e2e5c40580591302130c80b876b0e7e35ec08981e1096e05740b381d5046e44642b794e901fa00e414d86e7042a307c12b808b1d89044e3b58905029e536c0a940898112027e5cb8059010e131a044c027202e1ce44828059010e08549f580ac804f130c02c8981013e2e5c9fe8113095604fc1778a592afa08fc015843f004e0222089c2931b0e044a044c02b0ed61b9c261874d07fa12bc439815d03d6069c044413f8dce027c1778b9714b20164abe802b0986254c255843f04ea110411189be822700ac3a686e70d960a4c1c195011d5a009c7878b15052e02ec31786350c6612b47ab94870226488c23890d8813f2e5c02c89810986005c80b8d7b027e027c0b7817f1eae12dc15e80e9144609020bfd11902ce05720b7c76b202e1bec40584b5120a00ac373895327fe1c5431484410ad904fe80b8d7b27ca202c25a876b120a2e5c01580591302130c3738017027e078425b816f04ea05fc0c184510b05060e80b876b0df62414272417f815a0d6c4df416fa02e35ec02c880b1302130c5cb81e1096e05740ea80fd075905762e6857102a7202c25a876b00b2005c2e6869507ea4a8209fc017029e00fca6d813f0526254c33a81b519f504fe11384af058904f651b84290fb9045601f85c0811314e44df86e717d61b2c0b1825b10a6215440b813d022a4ac490f92c1248245dc1f68088827b1b9c365842f08464b4c92284710e9d)))) (q (q (ReplayFast.packedGroup 6 0x25ec0b48db109720852064c01709c23f747f48186815b005c3b5404b802e201406c8214802f005c01083e3010e1c7c39081e9002e33144cc8020802f005c62080170e3e1c840f48149036e50fa00bc24f0f6e005c0eb891f2b1e0e1415996190159005e3db879f100a076c0ca85d704fe075c00b93730f3e20140ed8999090e1cf41d79421191d005e0eb8195002e1e7c40281db0bae2664243873d01a6032439d87210336019c07196a30096049c193925724aa04ec28c95d124a504ee6e18dc10b2e2f12093c19b024e00440218a61191d049e0cd89b3085202e48e5404b8096099a071c1d7032a005c3cf880503b6175c4cc84870e7a034c06483a103361c7c39081b31392162410a812704060c62064c157081a038c161853f00ce50d409d81af115222b44538b5d111e211c43895092bf20c9c0648b07161e02c45af84330595076e38f872103d2045a0d9c73d089a08d200bcd17032a005c67841afabba2cba0cac05501ad032659b813b1761005e0eb83d9100a2e8c10381af279e165c29d85551a2a344c58f877d12ea1cf474f863b1d8a09fc00b8195019106be0d7853b0aaa344c58f873d14e906be38f872103d2158c39e89ea82a305ac0a84103829e0932034c38f00d102860508102835b125c854419786a208120b3c6e70eb503e60a78306810b0efc72682e113f1018603080e7029e0f8c1834061810a076c498818b01ce110c03085c501f21d242979341108258b41ea40e787c6059c0f283be819b1ba419a40c980f20872062cefb14ad0216062814f07c6025c11b8259010a023c40381ef023606b406484c30d7a3afc0cb839304fa140c2ce8c091a8e574428040c9829e08dc12c808f03de06b41f18085032e201c35f84b90236025c28180c9093e033460486c28193025c22e8ddc818b053c1f1823702ce06bc0f7801f018a032413682ab07260bd40ee82e10366039a12cc14f07c608dc1df81af03de007c136893907c602141c983bf0dd21b8417a81dd16420b8412c424b886a116a036c24b00d902be2cb945c80db02bc03682b085230f9c171820e812f047c01086e7012e0ae408f820908f6284c14895c307ca0f9c1498a250a4e0b346c38198812f1b9c10482db0f461ebc15c86930d32025c364806505310b6e373893c859b047c40f42b98dce027a0bfc2b9079e324c058817e85531654a2640978dce1b240778097013d08c6406876c832b1c840ca42278e7a089a0f3c6e70d964a2491a868b23921d3c879400d87c6079c33b9583076a08ec1dd943f04621c9c44a8711001a01a413482a9057e24f40638dd48553120c02686830a66310a118c1db04e907e60fc82e11ba9079e1f18040822746b416390be80db08c4089401fa6361c2c1f182a903ce00ac183801e80c301b4726401fa63600ac3748e4d07c60aa41cb806d2636393435f83e312720d2c1a7829f003e0d62000c00100c101660008058812f000404b412f80020f7a00bc017025d04960008124814700040514195802e0652123c017048d035e00080d6822f000408b42c5802e13f2161c00106090036000800c857b000426941e58002079215dc0010909061e00b81868573000424842b18002101a070c00101c10ab6000840a819f0004067426180020982155c01712b10a9e0008a6484470004111429f80020eb214cc0170d5d020e0008082852b00045eb429180024192054c017015106d600b81b485170004707428780020de2140c001146509de000837284db005c541426980024d3a132c0012b91095e00b874484a3005c4b8424d802e2292125c001156907d600b81f4847300041554235802e27ea116c0010bc1089e00b9590843f0004783421780024922108c0170a35082600084c8840f000455141f780022a720f8c001155507ae0008aa683c300045334025802e00920ecc00114fd07560008a8083a3000454541cd80022a4a0e5c0011519069e00b8356830b000454c418380022ae20bfc001157505e60008aa082df0004554416d80022a220b1c0011521052e0008a9e827f00045394129800229ba08ac00115b1044e0008a788213000456b410780022ac2074c0011549005e000801681a31a1410a40bb933e0a9c18040b7825200fc2639598810f000417f4061943e0bea02cc421016e29e202ac0bb29d20bbc05d83e3011e201c3738059076e034c3cf8055141a39746ff84d925f60ae40308aff194e05ba02ac6e7017603a437d83e307760bbc1f283b70f6e023c02c80d1120a0084ac78055182600e404384c7015a0ab202ac179034e0fac580805481a302ec07486fb0dce0f8c1dd880705de0edc3db808f00b2302439482bb0c4e03440108107097200e40438b930a7a131c72f837b0715041e07480bb05ce1b9c04783e307760bbc1db87b7100e302415d80d102da0f940108059022a0662074c80701761e7c19a401d803a134418440bb87c60eec010838501760f8c3b583b70042126c11f880706c2041c039803903a102ee17780bb076e201c02c8e4d1bfe126c632810900e603a2084c6e10c0903a63b5889281a30d9c51883ea81770bbc0cb8156811f023c02c80d100b2023c05d80e90056079c1dd8307073103a62f68ff48177023c02c802100820342047c059011e4d3c05d8fa8811f00840478e4c8177065c047c02b05de023c04c80bb0732) (q (ReplayFast.packedGroup 6 0x1af40088269056617440de856318d22984221407d89861af4a1f803d002212bc3748931014a25ac03e857f022101f6a1f84c3008200f4021938b04d231d429c818b03263e4c03e824107e501f601589bf0dce35a4217856d08520a3490e407b80561b9c2f7403d807a009e01c8027010101de05e8c8e807b130c9ab805f00ee1014031943f12620f8c14f802b007a446203bc6bd052500ae1a9802a808350fc0308040805737fc01580770732008203bc02107c6023c1e380610041017621a80e480a73fec2359036807b19cc0dd8e4702ce190a01dc4350852422201bc0610a2500ce3cb8214800f5734ab88006806315cc06640258856427a00cc06f2bfe0baa002c35300410006001849b00420064940800521e600f404b92890002472419b9287011602e4033927f006e20ec907868b00ba372426f885705a2244c49e86cb008201f49b540058032001400180210936025c944800123920cdc01992f50062252c91a802500c624f417a80410dd2015407883a7078900c600c80210006126c04b92f525124a0432c800123920cdc907868b180201ec1ee820110a60894365885f265224f420782d104f20b5200cc0050006008424d810b003248d401880a1007624f417a86e903ce018cabe80f106a20f941d8403b8062042c879800108be0c6401d842107ba24f417a868b0dd20154031810f01e100ee020893c8063025c944865b021643cc04891c90066000419b928704860b44157932710de214c7cc868b05c2009418c85f924fe0fb431988510dd600c45c98041010e0ed411d8a3c8063042c18c85f921e602cc93f817102c614642779282804b196c04882d1055e4c9c488886d105202fc08e9369037e1e343658087078a0f9c1f283a7074a065c01d40199e9a001600180210936025c944800123920cdc943925100ee042c8798033003200fc033832726da214c42d885f1052009491a87152332483c34582d10c6a058413c800524fe2744942831926a100968e4810b21e6025c9449251003200fc033832726da216c4148853264e04640198337250e090c048865b1e620b44012920f0c6a029c018402585a21354a1f4019821643cc9288097251200048e48337250e0064429885b264e024c012868b0e2a479491a88d709a9009601280a71052217c993810b21e600cc121809500ce046402992350122196c79882d1006300c404d4053821643cc01987152332483c168816104f2014c93f84ab20d20822053c88107e21be409084d70736446491a40959102042c879809505a2466491a80a707e2220a053c0b7250502560198935246a1c5488c80a7241e0e6c0b0812100a607d49414093821643cc00c8853250e009492880972512472419b8243064e019c05b928307e21be448184d70caa48d4a118a510ad2092200cc0972512472400c8f9880ef000c9288021093600048e483372502024c87980fb246a01dc0998037025501de04a800321e6008424d8097251200048e4833710a6215c994810312262c745c992851c3e01da099c25f064e04ae04580668207000c94380210936025c944800100820cbc36686cf21e600f4012865907de472419b82431ec64c9c48193d90dee1bcc1858175105a03dc0e840fba4a200048e4833706c606ac03381bf02320c9c0a2817b04c1024e00180210936025c94492810cb20fbc928800123920cdc94382431ec600cc97a8093020648d4095885310b6215c99488291226103c0b980bf0c164dac34780db0ee6089407d86cf0d9a0b5441681750c661bcc481412ba3923e644a5868a8207000c24d91c924a2008404b928900020cdc94381031f324db4345832700c6019c6c1803f016e1354012928305a21be461d410390a6215c99389130559026e94192850bf215c493f83ed0c66206c481805d0de2483c945957d10225a8a012c633017249fa00cc7710d1500060008495026500068e4833704d6259c01e871d06c6026c0d5849300ce06fc02081e30032252c9428001004a1a2c16e851f02564a0c92883270b35000e0108003287e010c1348103070905de1998066806311cc018417388d639da018c1c5006229b20a1c14302d30d8440f4155a6b605dc3a48155074e1c248218aed1cb905569ad81770e92121c0aa8283074a1d7a0a1c81f047e4e3c01f826926ae08b43b889e302e61c149b340e581ca402c8048467201d03960fe80e50fc9001e0038009048a11a496f413b84960e0a083c4ff0c7e1db2073c09f020e050c0368d671ac6039c1e7951d11f620c460c8079027603da073c143087a039c0a4c0410041050e6b185531ac904ee08380b118f5049e2368e54823f309c67b406d83ca038c0368bb503ca151c5d9406d900a038c0f2806d015a047c00b81270efa0364b64858f027633dc6108d6f1ac601e40a180b31bf607eca07413b802e02b408f877d2d92163c2a3853b0e5a4ed2093c0e3002e049c09d853b0e5a307209dc12701c6005c09d872d0a7635da09dc1e500da038c0d28079024e165ca0780b10a8e31f2093c0e303ca01b4056811f002e35f461081a500f237f4a03858f281e02c464040e383ca01b4056835f023e005c0438dfd0e5a501c2c793cf01c6049c29a8bd2824f0f6c4568833108e05a49cc80b12cfa4f3c03c897b01f607ec9e28d0b09723402071d3cf07b622b44198c371792) (ReplayFast.packedGroup 6 0xf1c1de88070efe12e44d481fe80270024221801307c60f1c1de877f019a1d2465680130032006c00383e3078e201c25c800908860ef43bf8e4d0e8e03343a4841900561b9c3f6813d04aa262c16e89310fe1006e003801300320f8c1e388070972002422183bd0efe39343a380cd0e9210643a186e1164200ac373807f027a262c16e82b5126207fc7a98dce80330024991401380120184991400f87324d1c96e400980120f8c0108009000e50fc9c58269008200e417793fd14b212e414a886b2afa1b849fe823f00aa202c1e2810d0035002601180130082079400786e1101600245278027004a293c01382f500de0f4c00c902b053e1cf431b839104320212012c013008200ac3738a1d0049009e4a583ab009240aa012c0130082008401d83908047004c02081e50dc2202c004802b0dce502c1319311149e17cc0088021083a01241c883ab138a00ea00dc5cf0999004e00786e1000e00ac37386cb0026006c0118025004226640138beb005e00c481d8fa12c7611e4172830f059200a484990831d0613c484d857305a500c6009802300120d92013d4e9004b008c00980090d7607fa011c01b0026003c004880b287e4e2c15980230ed61aec3b2835f03220e7c02b823c80371b9c2c7801b078d004e4058009000e1b9c22a848b0026008c35d84cf0eca5c2c3dd8739004a550c17b4023802e0f1a009c6e10196004ca1f819304d22794021822700be113c40582b3106e06440c5940b000e122c00484550dce008c26787bb07821b6c0e180c48047005c3b08de4802702b41e3400f801e004c0a483c68027003c00980230dc2202c2294023801e1b8440584cf149e0122007c0070026122c007835f0191006e00b83148027006c00981fe803750fc00d835f001e293a00dc013007201da009c6e1101600240378013287e00841af83910092003c00d88e916420efa00dc41b1436006c33640138012004c817831b1e2600dc1af800f078d004eb858017149d003e40580070dce005c0f280d900da05b401e85470575002625c800780f60f8c03d800907220e644058d6b002e003c00386bf08a5003e004943f002600ac373813b0879001e003807b00120e6440583910026008c78f82a50dc2003a011c009004e50fc011402780f600241c8839910162da2003c07b00120e6440583911ad650fc009802b0dce30b43e680232b9a01740034023801200c4009802b0dce03041ce87cc80130024b91801300561b9c02980230062009c1ce40538062008c3738beb002600ac3658027005e29c417282e9059200a402990832126185c25084c280a700ac0138a710dce0ba416481ff00f60c3c3288d39071a324a014c431086a01e40f992b8804701ec015802700c2088c53840098062004c01586e7004e00a40118009073a3bd2004c07b07c6009c01180f9088600a4018801300561b9c0048053298a3bd403e809100b211ac0d64091802600ac37394c50eae05fa03ed66920220d143ab81b91a35002603d83e3004e008c07c802900561b9c21a81250011008e014802700f60f8c01586e71016133c03e80230a061eec1e3407d802600ac373813a8053130c370802700f60f8c018801300c20244a4593db096e00a403e844304f61d2406687a50dc21b9c10d407d80f6018437483e306be004c3738023099e056c3dd858b00f900a600986e1004e0244a4584b70dd200c4373862d01265c2c3b282d90e7200a2049c07b00c21b8437483e3088609ec6a384170e92179c0d3825709520f02048c07b00c21b84374802707c600c4373818f031202443168093088609ec0ff8d47082e1d242598de50bce0e240d3409380621b9c316807b00c20f8c00992b70eca03b44c581d2812301ec0c4818f0e6901f618884da80b303d497040318dd21b8403d940b00b250c4a7482630bee4c4400a807d088608544d5918b177e1a1c78f8521006101f6b8580f280b300aca0586e700264e2c09d405380561b9c029903e802701ec1f180590986004c255803b072201844ba807d17261b2c5f680e70396320413b85ad00da01e409a407d972601f4048853b286e3232048c1cd01c632da03ec78d078d00ee1c6874a804b00ec01292d080b3004c0404049996a0e62014c01b01e5004e03d80290dce01240158a07009200ac373940b2716098c98885f50026116425589c48093466417780492232190c3c496972baa1ba403d8059133235ac1c8802700c20a0407081ff04aa502c3f8405980fa01840bf855300b207b203ed60b072d01ee01380208093009caea802b056d00f60ea83c902d9009e014802680670b5c0004029a87e09a4020803d007e010c261807b005201241f180328093064c40592b7126231d405289750e721d8402482148053130c35e943f07c6010401e8011005201f440592b705b235ec2438931002e4112047c549042901f61f1807b008200ce1e780710066039c6d281830ffa1e040e7403387c601ec0738041079e0d7c0194029a87e0f8c03d80e700820f3c26186bd06be01c425b80d504264adc03e83c9293a154c014407d9b4a50140c1407b8056010401e80430dce01f49c58a0112a6130ca1f83e306be00441c18429085e01ec2598931011e15ec2ba80cd15e62984217802b1b8e3bd4328828721ad023ea1f802b008200f402186e700fa130c259893112a6))) (q (ReplayFast.packedGroup 6 0x6fc0138439006207c41e2945d0b1e16dc2cb8d2728da1b6c688843708dd00c600c83e7007600c401e8039029500f600c83b7006207dc0138023037e00cc1458464807300cc04b80651a3615241034031807600cc011802728ba16b404b85a9009600c400c83e3004201c401c81a10c0e04dc1d0943e80733d2c01c403b806200641db8033004e1ffc011803d07ce0f941f181f701d2068c3bb894118ae23d421b8897295652340c282a31eae0a6c60b8155203100c600c802700460f8c019803100761ab401e80e903b2165c490864d015a346a01ed45d0b522c6201dc179015e3422018c023006202c401d4031806200ee0bc809700320f9c0198023004e1ab449f814b00ca346c0ec864d2dde081a018c0330046009ca2e85ad012e16a40258d0700c226c2013c023037e028401e8033045200641f1802100e2050407b8031105e0edc421805528aa00cc2d4809a804700641f280330076014401e805707760ed401880550eea118c013801b01de008c0d885c508925214110812d1ead008e01980510032015c1dd80310046165401e83b500aa1dd43fa804900760f8c010812300e206a400d83cd053a067c21b81690546305a028c051003201d41f183bb006614ec2a9881f1a4201a468d407580320f8c0288033175a14ec2a98ba5123e346a028c049007600cc3c686831f960144a26858f00ea2e9c1e2946d0b6d01d60198051289a1e3401d801907ca01b400d859101de163c0d8811b044209b44ff406d80320f8c40f4051809200cc3418019027e0ed40fb87751376081a024c03b003200cc117823303c200f409f83bb076a07c405a81f70d06061407781d90092111c7ca404983e200cc2c7812f0b56046c0a5826d127100ee00c8033007600f40bc813f0d5a0eec1da81f103ee1dd423f85a7040d00ee019823300a200ec02b8ba10ffe1ab406d9205079e01242c785c318522eb2024c03300ae1ab411987ff01b648141e7801907ce025c0248065175a0f1434181390db5019600b80d88093346c0198549174500ee0198019077600ec0248d112a16341a024c03b009202ac2618033036200641dd83e5012e171405381ef00ca10dc06f8683165501962c380ff093d012601d801907c60eec019823329be0d0c44c95d9105a20cc468892728ae10dcab18c0b27ca1fe468d403b836200641da83bb006608cc02a804900621dd4a4180270b8a00ec2d3809a80771fd406d877504660f347e393dd01560b1c053819f007601d40444051806608cc00c805100ca0eec03680550092008c01887750352036c3fa94e10b2a3f2c47a8fc7058e54da036c03300da34441548d0880db1ab403c892700da39f4693407980661ffc11988fd0b220f32036c0db0d5a00cc3ff8233113e249c73e8da30db227c44f98ced0cfe19e41e581a90eee52349c6817d058e1bcc3188127039217c43a9851d067a1cda032c033003208cc02883e507c6025c1e2805717422e9c5cd87ff0d5a06a43bb83cb170e0194493817d0ff21cbc68d87070119019606d823310660704a72939502be067456e4051876a0edc02b8ba7145a2eb201cc033011e346a019c0190066014401c8c0706e2291c592814f06c100e60288c6707ca00e40328d2d0d061fcc01981eb175202941128769298222646918cc11a164dbc0778c0704420dc4523816b16490146633803900ca34b401981eb00f233a41da80a5180e0144036407998ce00e40328d2d265e3304603839b078a00cc1af807906d201ee39f823080f307ac01c803318ce01946968c0700a201b4055807a80db03dc341882f106621c449382cf052e354a032c3d918ce00cc1af81eb012e0eec4048ba9014a089435881a300ca005c0108fdd0f7601c42c7940e80cb0f643588c67180e07ac01983bb175208940528371148e2c94032807901ed01960d1882f1086071c09b8360806700641f1803280a302f40f540338042345c028807100020fec019806700ca0922019c071026e00ca032c14f03d6025403681eb0072047ca4f88a712363a446858d2d1752323c9f2876b0e1a12ac1fc8d23004200fc03280b7036902560348d1f0a6a025205ec079180d02d60fb932f03a1023600b84e0806b19440464029805202c401a40b394620cb412e40a7829e26b2052ce3703d5028e068809a80f708dc034880d071e041c03d8274811b0f840444007800e0232050c0070145027e00380d68137001c05a4095800e045a049c0071121024600385148113001c2414087800e0af2042c00704e501fe003832e80fb001c50a407b800e033a03bc00724bd01be0038de880c3001c325405f800e4c6a02ec007042d0166003820880af001c5d54055800e33aa029c007167101260038d0c8087001c5bf4041800e2de201ec00702dd00ee0038b268073001c6944037800e2b9a01ac007021100c60038d2e805f001c5ba402b800e2d0a014c00717c1009e0038d02804b001c5c04023800e349200dc007127900660038086801f32ec5f181148013027c003c00926be003c03083e30012110c003834d00321afc3f440199c9a003a009c22b05824802007c007001e203c02a823f05de00843b88035007e05a2007c007001200840208a8700720f1c1de88070efe158c0b284a4800f001c00480890042001e1f1801326220044a05938b0012110c003800f00c2) (q (ReplayFast.packedGroup 5 0x266ff800b0012001ca1f4009804637fc007800907c6002c4068097003650fc13482b306a629640349613002a0d641e98152802b35ec24c8c8e801f00240059581002a003c3899612801f002401186292716002c00b83e3101a003c02c84b10a1d004600280590536006a004c3e507c6002c40680971fd23f74008862d0066094402c80090896037433a401180160f8c40687670e7612fc9c580232622004420f802d12ed002e0058018801f269c4bb8323157d002e1f180050036002c1dd881f029e0ed4082938b04d20acc02c829b19c20afc9a18603063e58fc019400b80363bd4002881f001a0094005902b00b20a6c132800f051d009677a8097000a4e2c13484e31f522b3c007c0290d06003a006c23f012e001440483b7001a4e2c0ac835304d20acc6ea81f902a209bc1d088de801b00348154013802647540bb92ac803b0a6c02c400d80b2279c14d400b812e0014b408524800b00641f283e30046002c4a58009012e0014006849b005e09740c083230662007401b8a370eba00e438080d3084e4d9c01280270dea0a143898b7b02622e0c24f858f289900e60598113017500de2f985fd0c7a19041238146801700641f1800b007e0082005c01907c6252c0048097000a003401c803d001600ec01b403d800a252c00c8097286200bc1f18023067e016a01dd4eb27960cfca3780a880730f9c1f193e5020201ec01bc3e3050a4fd44f7806b058a1222019c07300450036006938b003f0174010400d801a11ec006847d00321c5400f800d08f211dc1068a37013e01ba00fc37f001a11ec38a847d08ee31b2006c03300360b841718019003e025c38a94e907c60f9c01085e500c603ac0178a370eba3bd414b800d006e05fc3db90cd2192500c051400d80320f8c1f2801b076a020c0118a3d001a02ea019c019054e0f8c010806301f9007e00f801907c6050c9c580332816025c38a8d39138900ce04e8046803f007c0194037812e05fc0428ef5052e4332019c715012e00bc1af8093004100be1058018803f027411c937b1eba011400f801907ce008c1078072805b30544d3402b8132022c010400580be0012012c02d004a01fc0158037004e0504020402b805e010401993cf005500ce0168025004600cc3ba83b500a500ce04d802d004a01043fa8027046600bca7e898e805f00b4012809b0b4e0102016c09b008200b42d48087006d00b6018843d0082026c0168549008500b601380410466025c04d8017100a01949e7802f00560eec1db83e3006e014c0118157012201f4a298325005900c622f8008804f087c0944023804e008c63140278a8e00ca011c0330046) (ReplayFast.packedGroup 4 0xa006400083e31135000600c83e300da4f940108069101a0d040038539003e0d4c0028001007e0024124814f031a02b462083c50ee20acc00d8c0d0e310006004802300060002004d43f00ee0e3c0024001800a1d340048253029a025c005943f14b22fac12d885b117200640188001101a008c1298427002a1db2000c00114164fd2001c0032b1e08aa000c02300e2094c019822b00260a8400086611275002e03b83e30046002c14b8253287e0a341c38067064e0ccc159823f074206641f3800d1142077c4a180c7006e01ca006d21b084e0bc2005c2b304d2008ca1f823f001600fc108837f0172084c25e9601001e0a24006400f80e2328c000400b804650fc007806706660c9c92c82b32556584c069800a801f0acc011943f05120c8419683e7228a4564450829103bd003619092088017296439340058102006c00c83e3000a007440f82dd00420d4c004800b012e1d3421f82710aa600140068011001e3bd2006c009012e1d3421f800b00420d4c2a98271000a003425e80c2802300441be802280230134044400f977a4e2cb40400b8e9a00d2004c019001250c4008800f001200ac1f283e30016203401180dd27ca1db401080170e7a0d0200bc097191e14e44df8321059205742149268801f00241f1804f0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36072 : (runProg 6 (evenMask 217) (s36072,get4 s36072 0) p36072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h84 h86 h88 h90 h94 h100 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3273 63),Z6718,(R u1 Z4 1)⟩,⟨(R u15 Z737 15),Z4470,Z7292,(R u15 Z737 15)⟩,⟨Z1757,(R (R Z5224 u84 84) u90 90),Z1757,Z1757⟩,⟨(R u113 Z2533 113),(R Z5942 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z178,Z3553,Z6840,Z178⟩,⟨(R Z965 u84 84),(R Z4773 u84 84),Z7644,(R Z965 u84 84)⟩,⟨Z1956,(R (R Z5369 u86 86) u112 112),Z1956,Z1956⟩,⟨Z2767,Z6096,Z2767,Z2767⟩⟩,⟨⟨(R u88 Z385 88),Z3764,Z6981,(R u88 Z385 88)⟩,⟨Z1235,(R Z4939 u86 86),Z1235,Z1235⟩,⟨Z2146,(R (R Z5555 u90 90) u112 112),Z2146,Z2146⟩,⟨(R u113 Z2947 113),Z6230,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4094 u106 106),Z7148,(R u44 Z581 44)⟩,⟨Z1411,Z5055,Z1411,Z1411⟩,⟨Z2340,(R Z5749 u112 112),Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z6536,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3328,Z6740,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),Z4590,Z7361,(R u79 Z757 79)⟩,⟨Z1817,(R (R Z5264 u84 84) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2572 113),Z5995,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3596,Z6879,(R u65 Z233 65)⟩,⟨(R Z996 u24 24),(R Z4818 u90 90),Z7677,(R Z996 u24 24)⟩,⟨Z1977,(R (R Z5400 u86 86) u106 106),Z1977,Z1977⟩,⟨(R Z2803 u86 86),Z6131,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u1 Z426 1),Z3828,(R Z7031 u116 116),(R u1 Z426 1)⟩,⟨Z1290,(R Z4973 u90 90),Z1290,Z1290⟩,⟨Z2229,(R Z5576 u90 90),Z2229,Z2229⟩,⟨Z3002,Z6291,Z3002,Z3002⟩⟩,⟨⟨Z618,Z4178,Z7179,Z618⟩,⟨(R Z1471 u30 30),(R Z5107 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2357,Z5810,Z2357,Z2357⟩,⟨Z3211,Z6566,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,Z6763,(R u65 Z64 65)⟩,⟨Z811,(R Z4654 u106 106),(R Z7450 u116 116),Z811⟩,⟨Z1893,(R Z5301 u84 84),Z1893,Z1893⟩,⟨(R u113 Z2635 113),Z6028,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z273,Z3649,Z6905,Z273⟩,⟨Z1075,(R Z4884 u106 106),(R Z7756 u116 116),Z1075⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R Z5427 u90 90) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R u127 Z2846 127),Z6162,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z476,Z3874,Z7056,Z476⟩,⟨Z1364,(R Z5008 u112 112),Z1364,Z1364⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5633 u106 106),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3056 127),Z6348,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z676,(R Z4266 u86 86),Z7219,Z676⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5165 u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2374,(R Z5838 u106 106),Z2374,Z2374⟩,⟨(R u63 Z3235 63),Z6607,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,Z6808,(R u65 Z116 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4718 u112 112),Z7589,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1929,(R (R Z5331 u86 86) u90 90),Z1929,Z1929⟩,⟨Z2724,Z6062,Z2724,Z2724⟩⟩,⟨⟨(R u15 Z320 15),Z3704,Z6934,(R u15 Z320 15)⟩,⟨(R u88 Z1161 88),(R Z4914 u106 106),(R Z7816 u116 116),(R u88 Z1161 88)⟩,⟨Z2109,(R Z5515 u90 90),Z2109,Z2109⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6199,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3994 u90 90),Z7109,(R u15 Z518 15)⟩,⟨Z1395,(R (R Z5038 u106 106) u112 112),Z1395,Z1395⟩,⟨Z2301,Z5719,Z2301,Z2301⟩,⟨Z3101,Z6448,Z3101,Z3101⟩⟩,⟨⟨Z710,(R Z4370 u90 90),Z7255,Z710⟩,⟨(R (R Z1630 u24 24) u30 30),Z5190,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5854,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z6672,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3294 127),Z6723,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R Z4498 u112 112),(R Z7329 u116 116),(R u79 Z743 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5232 u84 84) u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2540 113),Z5960,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3563,Z6852,(R (R Z191 u84 84) u100 100)⟩,⟨Z972,(R (R Z4780 u84 84) u112 112),Z7650,Z972⟩,⟨Z1960,(R Z5382 u86 86),Z1960,Z1960⟩,⟨Z2773,Z6102,Z2773,Z2773⟩⟩,⟨⟨(R u88 Z391 88),Z3773,(R Z6998 u116 116),(R u88 Z391 88)⟩,⟨Z1241,(R Z4946 u86 86),Z1241,Z1241⟩,⟨(R u44 Z2150 44),(R Z5561 u90 90),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2956 113),Z6244,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z594,Z4116,Z7159,Z594⟩,⟨Z1426,(R Z5064 u84 84),Z1426,Z1426⟩,⟨Z2344,(R Z5792 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6546,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,Z6747,(R u1 Z36 1)⟩,⟨(R u15 Z762 15),Z4613,(R Z7385 u116 116),(R u15 Z762 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5280 u84 84),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2576 113),Z6007,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z244,Z3616,Z6883,Z244⟩,⟨Z1032,(R Z4823 u90 90),(R Z7685 u116 116),Z1032⟩,⟨(R Z2002 u40 40),(R (R Z5404 u86 86) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2808 63),Z6138,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3832,Z7036,(R u65 Z441 65)⟩,⟨Z1297,(R Z4977 u90 90),Z1297,Z1297⟩,⟨(R Z2236 u108 108),(R (R Z5581 u90 90) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6304,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4210 u84 84),Z7186,(R u15 Z634 15)⟩,⟨(R u94 Z1481 94),(R (R Z5111 u90 90) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2361,Z5814,Z2361,Z2361⟩,⟨Z3215,Z6572,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z6773,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4662 u106 106),Z7460,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1899,(R (R Z5307 u84 84) u112 112),Z1899,Z1899⟩,⟨(R u36 Z2657 36),Z6034,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z291,Z3666,Z6913,Z291⟩,⟨Z1095,(R Z4888 u106 106),Z7765,Z1095⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5474 u106 106),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z2852 127),Z6168,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z482,Z3879,(R Z7079 u116 116),Z482⟩,⟨Z1371,(R Z5022 u106 106),Z1371,Z1371⟩,⟨(R u44 Z2254 44),(R Z5637 u106 106),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3063 127),Z6412,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4286 u86 86) u106 106),Z7228,(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5174 u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2394,(R Z5842 u106 106),Z2394,Z2394⟩,⟨(R u63 Z3241 63),(R Z6619 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,Z6814,(R u65 Z127 65)⟩,⟨Z917,Z4740,Z7603,Z917⟩,⟨Z1933,(R (R Z5339 u86 86) u90 90),Z1933,Z1933⟩,⟨(R u113 Z2733 113),Z6068,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3735,(R Z6943 u116 116),(R u79 Z341 79)⟩,⟨Z1174,Z4920,(R Z7852 u116 116),Z1174⟩,⟨(R Z2133 u106 106),(R (R Z5528 u90 90) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6204,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z543 79),Z4018,(R Z7115 u116 116),(R u79 Z543 79)⟩,⟨Z1399,Z5042,Z1399,Z1399⟩,⟨Z2312,(R Z5725 u106 106),Z2312,Z2312⟩,⟨(R Z3120 u108 108),Z6456,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z715,(R (R Z4393 u90 90) u106 106),(R Z7262 u116 116),Z715⟩,⟨(R u88 Z1650 88),(R (R Z5195 u84 84) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2478 u40 40),(R Z5858 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z6696,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z6730,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4522,Z7335,(R u79 Z747 79)⟩,⟨Z1782,(R (R Z5240 u84 84) u106 106),Z1782,Z1782⟩,⟨(R u49 Z2544 49),Z5968,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3577,Z6859,(R u1 Z200 1)⟩,⟨Z979,(R Z4793 u86 86),Z7658,Z979⟩,⟨(R u104 Z1964 104),(R (R Z5386 u86 86) u112 112),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2781,Z6110,Z2781,Z2781⟩⟩,⟨⟨(R u88 Z396 88),Z3810,Z7007,(R u88 Z396 88)⟩,⟨Z1259,(R Z4951 u86 86),Z1259,Z1259⟩,⟨Z2154,(R Z5565 u90 90),Z2154,Z2154⟩,⟨Z2977,Z6260,Z2977,Z2977⟩⟩,⟨⟨Z605,Z4138,Z7169,Z605⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5077 u86 86),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2349,(R Z5799 u106 106),Z2349,Z2349⟩,⟨Z3194,Z6555,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,Z6752,(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R Z4634 u112 112),Z7411,(R u15 Z766 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5287 u84 84),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2596 49),Z6016,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z261,Z3620,Z6891,Z261⟩,⟨Z1048,Z4850,(R Z7738 u116 116),Z1048⟩,⟨(R u104 Z2009 104),(R Z5410 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2820 63),Z6147,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3849,Z7041,(R u65 Z450 65)⟩,⟨Z1304,Z4985,Z1304,Z1304⟩,⟨Z2241,(R Z5591 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6316,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4230 u84 84),Z7192,(R u79 Z648 79)⟩,⟨Z1492,(R Z5131 u106 106),Z1492,Z1492⟩,⟨Z2365,(R (R Z5819 u106 106) u112 112),Z2365,Z2365⟩,⟨(R u94 Z3219 94),Z6588,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨Z87,Z3467,Z6778,Z87⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4678 u112 112),Z7568,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z5314 u86 86),Z1911,Z1911⟩,⟨(R u36 Z2667 36),Z6042,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z297 u86 86),Z3680,Z6917,(R Z297 u86 86)⟩,⟨Z1129,(R Z4898 u112 112),(R Z7791 u116 116),Z1129⟩,⟨Z2087,(R Z5489 u106 106),Z2087,Z2087⟩,⟨(R Z2880 u40 40),Z6182,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z486,Z3885,Z7097,Z486⟩,⟨Z1381,Z5027,Z1381,Z1381⟩,⟨(R u44 Z2258 44),(R Z5680 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3075,Z6428,Z3075,Z3075⟩⟩,⟨⟨Z702,(R (R Z4298 u86 86) u112 112),Z7234,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5178,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2398 u112 112),(R Z5846 u106 106),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3249 127),Z6624,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z141,Z3528,Z6819,Z141⟩,⟨Z926,(R Z4751 u84 84),(R Z7620 u116 116),Z926⟩,⟨Z1943,(R (R Z5345 u86 86) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2744 113),Z6079,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3747,Z6970,Z349⟩,⟨(R u88 Z1218 88),(R Z4926 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 Z2138 44),(R (R Z5535 u90 90) u106 106),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2921 49),Z6218,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4034 u112 112),Z7129,(R u79 Z551 79)⟩,⟨Z1403,Z5046,Z1403,Z1403⟩,⟨Z2326,(R Z5735 u106 106),Z2326,Z2326⟩,⟨Z3124,Z6477,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),(R Z4417 u90 90),Z7270,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5865 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z6706 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,Z6735,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4542,Z7341,(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R Z5259 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2548 49),Z5990,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3591,Z6870,(R u65 Z225 65)⟩,⟨Z986,(R Z4799 u90 90),Z7665,Z986⟩,⟨Z1968,(R (R Z5393 u86 86) u112 112),Z1968,Z1968⟩,⟨Z2796,Z6119,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z414 1),Z3817,Z7014,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R Z4968 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2191 44),(R (R Z5569 u90 90) u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2986,Z6280,Z2986,Z2986⟩⟩,⟨⟨(R Z614 u108 108),Z4158,Z7173,(R Z614 u108 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5095 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2353,(R Z5803 u112 112),Z2353,Z2353⟩,⟨(R Z3203 u30 30),(R Z6560 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,Z6758,(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R Z4650 u106 106),(R Z7431 u116 116),(R u79 Z786 79)⟩,⟨Z1873,(R (R Z5295 u84 84) u106 106),Z1873,Z1873⟩,⟨(R u49 Z2610 49),Z6023,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z268,Z3639,Z6900,Z268⟩,⟨(R Z1070 u86 86),(R Z4872 u112 112),(R Z7745 u116 116),(R Z1070 u86 86)⟩,⟨(R u104 Z2059 104),(R Z5415 u86 86),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z2834 127),Z6156,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z465,Z3861,Z7049,Z465⟩,⟨Z1341,Z4999,Z1341,Z1341⟩,⟨(R u44 Z2246 44),Z5606,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3045 127),Z6336,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4250 u84 84),Z7201,(R u79 Z659 79)⟩,⟨(R u94 Z1536 94),Z5160,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2369,(R Z5824 u112 112),Z2369,Z2369⟩,⟨(R u94 Z3223 94),Z6595,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R Z6790 u116 116),(R u1 Z101 1)⟩,⟨Z885,Z4706,(R Z7575 u116 116),Z885⟩,⟨Z1920,(R (R Z5323 u86 86) u112 112),Z1920,Z1920⟩,⟨(R u49 Z2706 49),Z6051,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3697,Z6923,(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),Z4903,(R Z7805 u116 116),(R Z1154 u24 24)⟩,⟨Z2104,(R Z5495 u112 112),Z2104,Z2104⟩,⟨(R (R Z2884 u24 24) u40 40),Z6194,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3943,(R Z7104 u116 116),(R (R Z509 u90 90) u106 106)⟩,⟨Z1390,(R Z5032 u112 112),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5690 u106 106),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3086,(R Z6438 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z706,(R Z4310 u86 86),Z7248,Z706⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5850 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),Z6660,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3536,(R Z6826 u116 116),(R u36 Z160 36)⟩,⟨Z940,(R Z4764 u112 112),(R Z7630 u116 116),Z940⟩,⟨(R u104 Z1952 104),(R (R Z5356 u86 86) u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2757,(R Z6090 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3760,Z6976,(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4933 u84 84) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2142,(R Z5539 u90 90),Z2142,Z2142⟩,⟨(R u49 Z2932 49),(R Z6223 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z562,(R Z4058 u86 86),Z7135,Z562⟩,⟨Z1407,(R Z5051 u112 112),Z1407,Z1407⟩,⟨Z2330,(R Z5739 u112 112),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6488,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4438,(R Z7287 u116 116),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5205 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z5902,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z6713,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3274 63),Z6719,(R u1 Z5 1)⟩,⟨(R u15 Z739 15),Z4482,Z7295,(R u15 Z739 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5228 u84 84) u90 90) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2534 113),Z5955,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3559,(R Z6845 u116 116),(R Z188 u84 84)⟩,⟨(R Z966 u84 84),(R Z4775 u84 84),Z7646,(R Z966 u84 84)⟩,⟨Z1957,(R Z5370 u86 86),Z1957,Z1957⟩,⟨Z2768,Z6098,Z2768,Z2768⟩⟩,⟨⟨(R u104 Z386 104),Z3765,Z6992,(R u104 Z386 104)⟩,⟨Z1236,(R Z4941 u86 86),Z1236,Z1236⟩,⟨(R u44 Z2147 44),(R Z5556 u90 90),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2952 113),Z6231,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4096 u106 106),(R Z7149 u116 116),(R u44 Z583 44)⟩,⟨Z1412,Z5056,Z1412,Z1412⟩,⟨Z2341,(R Z5789 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z6538,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,Z6744,(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R Z4593 u106 106),Z7368,(R u15 Z759 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5266 u84 84),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2573 113),Z5996,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,Z6880,(R u65 Z237 65)⟩,⟨Z1023,(R (R Z4819 u90 90) u106 106),(R Z7682 u116 116),Z1023⟩,⟨Z1990,(R (R Z5401 u86 86) u106 106),Z1990,Z1990⟩,⟨(R Z2804 u86 86),Z6132,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3829,Z7032,(R u65 Z434 65)⟩,⟨Z1291,(R Z4974 u90 90),Z1291,Z1291⟩,⟨Z2230,(R (R Z5577 u90 90) u112 112),Z2230,Z2230⟩,⟨(R Z3012 u106 106),Z6292,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z621 15),Z4186,Z7182,(R u15 Z621 15)⟩,⟨(R u94 Z1478 94),(R (R Z5108 u90 90) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2358,(R Z5811 u112 112),Z2358,Z2358⟩,⟨(R u94 Z3212 94),Z6567,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z6764,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4657 u106 106) u112 112),Z7451,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,(R Z5302 u84 84),Z1894,Z1894⟩,⟨(R u113 Z2636 113),Z6030,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z277,Z3661,Z6907,Z277⟩,⟨Z1082,(R (R Z4885 u106 106) u112 112),Z7758,Z1082⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z5436 u106 106),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R u127 Z2847 127),Z6163,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z478,Z3875,Z7058,Z478⟩,⟨Z1366,Z5009,Z1366,Z1366⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z5634 u106 106) u112 112),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3057 127),Z6404,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z682,(R Z4270 u86 86),(R Z7224 u116 116),Z682⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5168 u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2382,(R (R Z5839 u106 106) u112 112),Z2382,Z2382⟩,⟨(R u63 Z3237 63),Z6608,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z6809,(R u65 Z117 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4726,(R Z7594 u116 116),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1930,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2727 113),Z6063,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3706,Z6936,(R u79 Z334 79)⟩,⟨(R u88 Z1162 88),Z4916,Z7817,(R u88 Z1162 88)⟩,⟨Z2121,(R (R Z5517 u90 90) u112 112),Z2121,Z2121⟩,⟨(R u104 Z2899 104),Z6200,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z524 15),Z3998,Z7110,(R u15 Z524 15)⟩,⟨Z1396,(R Z5039 u106 106),Z1396,Z1396⟩,⟨Z2302,(R Z5721 u112 112),Z2302,Z2302⟩,⟨Z3110,Z6453,Z3110,Z3110⟩⟩,⟨⟨(R u94 Z711 94),(R Z4374 u90 90),Z7256,(R u94 Z711 94)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5192,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5855,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6691 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3295 127),Z6727,(R u1 Z15 1)⟩,⟨(R u79 Z744 79),Z4502,Z7330,(R u79 Z744 79)⟩,⟨(R Z1763 u106 106),(R (R Z5234 u84 84) u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2541,Z5962,Z2541,Z2541⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3572,(R Z6853 u116 116),(R (R Z192 u84 84) u100 100)⟩,⟨Z973,(R (R Z4785 u86 86) u90 90),Z7651,Z973⟩,⟨(R u104 Z1961 104),(R (R Z5383 u86 86) u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2774,Z6103,Z2774,Z2774⟩⟩,⟨⟨(R u104 Z392 104),Z3774,Z6999,(R u104 Z392 104)⟩,⟨Z1242,(R Z4947 u86 86),Z1242,Z1242⟩,⟨(R u44 Z2151 44),(R (R Z5562 u90 90) u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2958 113),Z6248,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z599,(R Z4122 u84 84),Z7162,Z599⟩,⟨Z1427,(R (R Z5066 u84 84) u106 106),Z1427,Z1427⟩,⟨Z2345,(R Z5796 u106 106),Z2345,Z2345⟩,⟨Z3175,Z6547,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,Z6748,(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R Z4622 u106 106),(R Z7392 u116 116),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5281 u84 84) u112 112),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2577 113),Z6008,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z247,Z3617,Z6884,Z247⟩,⟨Z1037,(R Z4825 u90 90),(R Z7686 u116 116),Z1037⟩,⟨(R u104 Z2004 104),(R Z5405 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2811 63),Z6139,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,Z7037,(R u65 Z446 65)⟩,⟨Z1298,(R Z4978 u90 90),Z1298,Z1298⟩,⟨(R Z2237 u108 108),(R (R Z5582 u90 90) u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6310,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4218 u84 84),Z7187,(R u79 Z645 79)⟩,⟨(R u94 Z1482 94),(R Z5112 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2362,Z5816,Z2362,Z2362⟩,⟨(R u94 Z3216 94),Z6579,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,Z6775,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4665 u106 106),Z7484,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1900,(R (R Z5308 u84 84) u112 112),Z1900,Z1900⟩,⟨(R u36 Z2664 36),Z6035,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3668,(R Z6914 u116 116),(R Z294 u86 86)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4890 u112 112),(R Z7766 u116 116),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z5475,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨Z2859,Z6172,Z2859,Z2859⟩⟩,⟨⟨Z483,Z3880,Z7080,Z483⟩,⟨Z1375,Z5023,Z1375,Z1375⟩,⟨(R u44 Z2255 44),(R Z5648 u112 112),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3068,Z6416,Z3068,Z3068⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4287 u86 86) u106 106),Z7229,(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z5843 u106 106) u112 112),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3244 63),(R Z6620 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R Z6815 u116 116),(R u65 Z128 65)⟩,⟨Z922,(R Z4744 u106 106),Z7604,Z922⟩,⟨Z1934,(R Z5340 u86 86),Z1934,Z1934⟩,⟨(R u113 Z2738 113),Z6071,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3742,Z6945,(R u79 Z343 79)⟩,⟨Z1181,(R (R Z4921 u84 84) u86 86),Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R Z5529 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2912,Z6210,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z544 79),(R Z4022 u106 106),Z7116,(R u79 Z544 79)⟩,⟨Z1400,(R Z5043 u112 112),Z1400,Z1400⟩,⟨Z2313,(R Z5732 u106 106),Z2313,Z2313⟩,⟨(R (R Z3121 u108 108) u116 116),Z6460,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4394 u90 90) u106 106),Z7263,(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5196 u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),(R Z5859 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),Z6700,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z6731,(R u65 Z20 65)⟩,⟨(R u79 Z748 79),Z4530,Z7337,(R u79 Z748 79)⟩,⟨Z1783,(R (R Z5243 u84 84) u112 112),Z1783,Z1783⟩,⟨(R u49 Z2545 49),Z5970,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3578,(R Z6860 u116 116),(R u1 Z201 1)⟩,⟨Z980,(R (R Z4795 u86 86) u112 112),Z7659,Z980⟩,⟨(R u104 Z1965 104),(R Z5388 u86 86),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2787,Z6111,Z2787,Z2787⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3813,Z7008,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1260,(R Z4959 u106 106),Z1260,Z1260⟩,⟨Z2155,(R (R Z5566 u90 90) u106 106),Z2155,Z2155⟩,⟨Z2978,Z6264,Z2978,Z2978⟩⟩,⟨⟨Z608,Z4142,(R Z7170 u116 116),Z608⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5081 u86 86) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2350,(R Z5800 u106 106),Z2350,Z2350⟩,⟨(R Z3199 u30 30),Z6556,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3397,Z6754,(R u1 Z41 1)⟩,⟨(R u15 Z767 15),Z4638,Z7422,(R u15 Z767 15)⟩,⟨(R u36 Z1834 36),(R (R Z5292 u84 84) u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2597 49),(R Z6018 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z262,Z3632,Z6893,Z262⟩,⟨Z1063,(R Z4852 u106 106),Z7739,Z1063⟩,⟨(R u104 Z2010 104),(R (R Z5412 u86 86) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2821 63),Z6148,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3854,Z7043,(R u65 Z452 65)⟩,⟨Z1308,(R Z4987 u112 112),Z1308,Z1308⟩,⟨(R u44 Z2243 44),Z5599,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3025 63),Z6320,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4238 u84 84) u112 112),Z7193,(R u79 Z656 79)⟩,⟨Z1499,(R Z5141 u106 106),Z1499,Z1499⟩,⟨Z2366,(R Z5820 u106 106),Z2366,Z2366⟩,⟨Z3220,(R Z6590 u116 116),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z6781,Z88⟩,⟨Z864,(R Z4680 u112 112),Z7569,Z864⟩,⟨Z1912,(R Z5315 u86 86),Z1912,Z1912⟩,⟨Z2669,Z6043,Z2669,Z2669⟩⟩,⟨⟨(R Z299 u86 86),Z3684,Z6919,(R Z299 u86 86)⟩,⟨(R Z1150 u24 24),(R Z4899 u112 112),(R Z7794 u116 116),(R Z1150 u24 24)⟩,⟨Z2095,(R (R Z5490 u106 106) u112 112),Z2095,Z2095⟩,⟨(R Z2881 u24 24),Z6184,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z496,Z3886,Z7098,Z496⟩,⟨Z1382,Z5028,Z1382,Z1382⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5683 u112 112),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u44 Z3079 44),Z6434,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4302 u86 86),(R Z7235 u116 116),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5179 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2399 u106 106),(R (R Z5847 u106 106) u112 112),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3250 127),Z6627,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3531,Z6820,(R u36 Z150 36)⟩,⟨Z934,(R Z4754 u90 90),Z7622,Z934⟩,⟨Z1944,(R Z5346 u86 86),Z1944,Z1944⟩,⟨(R u113 Z2745 113),Z6080,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3756,Z6972,Z353⟩,⟨(R u88 Z1228 88),(R Z4928 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2139 44),(R Z5536 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2927 49),Z6219,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4038,Z7131,(R u79 Z555 79)⟩,⟨Z1404,(R Z5047 u112 112),Z1404,Z1404⟩,⟨Z2327,(R Z5736 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z6478,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4419 u90 90),Z7271,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5202 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z5870 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z6707 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,Z6736,(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4546,Z7342,(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),(R (R Z5261 u84 84) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2549 49),Z5991,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,(R Z6871 u116 116),(R u65 Z226 65)⟩,⟨Z990,(R Z4806 u106 106),Z7666,Z990⟩,⟨Z1969,(R (R Z5397 u86 86) u106 106),Z1969,Z1969⟩,⟨Z2800,Z6120,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z415 1),Z3823,Z7015,(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R Z4970 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2193 44),(R (R Z5570 u90 90) u106 106),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2989,(R Z6282 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R Z615 u108 108),(R Z4162 u106 106),Z7175,(R Z615 u108 108)⟩,⟨Z1447,(R Z5103 u90 90),Z1447,Z1447⟩,⟨Z2354,Z5805,Z2354,Z2354⟩,⟨Z3208,Z6562,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,Z6760,(R u1 Z45 1)⟩,⟨(R u79 Z787 79),(R Z4651 u106 106),Z7432,(R u79 Z787 79)⟩,⟨Z1885,(R (R Z5296 u84 84) u106 106),Z1885,Z1885⟩,⟨(R u113 Z2632 113),Z6024,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z269,Z3641,Z6901,Z269⟩,⟨(R Z1071 u86 86),Z4874,Z7746,(R Z1071 u86 86)⟩,⟨(R u104 Z2060 104),(R Z5417 u86 86),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z2837 127),(R Z6158 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z471,Z3866,(R Z7050 u116 116),Z471⟩,⟨Z1343,Z5003,Z1343,Z1343⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5618 u106 106),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3049 127),(R Z6338 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4258 u86 86) u90 90),Z7215,(R u79 Z660 79)⟩,⟨(R u94 Z1542 94),(R Z5161 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2370,(R Z5828 u112 112),Z2370,Z2370⟩,⟨Z3224,Z6596,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,Z6791,(R u1 Z103 1)⟩,⟨Z887,(R Z4710 u112 112),Z7576,Z887⟩,⟨Z1922,(R (R Z5327 u86 86) u90 90),Z1922,Z1922⟩,⟨(R u49 Z2707 49),Z6052,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3699,(R Z6929 u116 116),(R u15 Z309 15)⟩,⟨(R u88 Z1156 88),(R Z4905 u86 86),(R Z7812 u116 116),(R u88 Z1156 88)⟩,⟨Z2105,(R Z5509 u90 90),Z2105,Z2105⟩,⟨(R (R Z2885 u24 24) u40 40),Z6195,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3978,Z7105,(R (R Z510 u90 90) u106 106)⟩,⟨Z1392,Z5035,Z1392,Z1392⟩,⟨(R u44 Z2265 44),(R Z5692 u106 106),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u44 Z3087 44),(R Z6440 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4342 u106 106),Z7249,(R u94 Z707 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5187 u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5851 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6663 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3538,Z6827,(R u36 Z161 36)⟩,⟨Z941,Z4766,(R Z7631 u116 116),Z941⟩,⟨(R u104 Z1953 104),(R Z5364 u86 86),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2762,(R Z6091 u116 116),Z2762,Z2762⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3761,Z6978,(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4934 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2143,(R Z5540 u90 90),Z2143,Z2143⟩,⟨(R u113 Z2940 113),(R Z6224 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z565,Z4074,Z7136,Z565⟩,⟨Z1408,(R Z5052 u112 112),Z1408,Z1408⟩,⟨Z2331,Z5741,Z2331,Z2331⟩,⟨(R u127 Z3152 127),Z6492,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4450,Z7288,(R u15 Z732 15)⟩,⟨Z1712,(R (R Z5206 u84 84) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z5906,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z6714,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3291 127),Z6721,(R u1 Z8 1)⟩,⟨(R u15 Z741 15),(R Z4486 u106 106),(R Z7304 u116 116),(R u15 Z741 15)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5229 u84 84) u90 90),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2536 113),Z5956,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3560,Z6846,(R Z189 u100 100)⟩,⟨(R Z967 u84 84),(R (R Z4777 u84 84) u106 106),Z7648,(R Z967 u84 84)⟩,⟨Z1958,(R Z5371 u86 86),Z1958,Z1958⟩,⟨Z2769,Z6099,Z2769,Z2769⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3769,Z6993,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1238,(R Z4943 u86 86),Z1238,Z1238⟩,⟨(R u44 Z2148 44),(R Z5558 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2953 113),Z6232,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4106 u112 112),Z7150,(R u44 Z585 44)⟩,⟨Z1413,(R (R Z5057 u84 84) u86 86),Z1413,Z1413⟩,⟨Z2342,Z5790,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6539,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R Z6745 u116 116),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R Z4605 u112 112),Z7369,(R u15 Z760 15)⟩,⟨(R u36 Z1821 36),(R (R Z5278 u84 84) u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2574 113),Z5999,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,(R Z6881 u116 116),(R u65 Z238 65)⟩,⟨Z1025,(R Z4821 u90 90),Z7683,Z1025⟩,⟨(R Z1999 u40 40),(R (R Z5402 u86 86) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2805 u86 86),Z6135,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R Z7034 u116 116),(R u65 Z437 65)⟩,⟨Z1292,(R (R Z4975 u90 90) u112 112),Z1292,Z1292⟩,⟨Z2231,(R Z5578 u90 90),Z2231,Z2231⟩,⟨(R Z3013 u90 90),Z6298,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4190 u84 84) u86 86),Z7184,(R u15 Z622 15)⟩,⟨(R u94 Z1479 94),(R Z5109 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2359,(R Z5812 u112 112),Z2359,Z2359⟩,⟨(R u94 Z3213 94),Z6568,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,Z6767,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4658 u106 106) u112 112),(R Z7458 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R (R Z5303 u84 84) u112 112),Z1896,Z1896⟩,⟨(R Z2645 u116 116),Z6031,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z282,Z3663,Z6908,Z282⟩,⟨Z1083,(R Z4886 u106 106),(R Z7763 u116 116),Z1083⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5447 u106 106),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u127 Z2849 127),Z6164,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z480,Z3877,(R Z7065 u116 116),Z480⟩,⟨Z1369,Z5010,Z1369,Z1369⟩,⟨(R u44 Z2252 44),(R Z5635 u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3061 127),Z6410,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z689,(R Z4282 u86 86),Z7225,Z689⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5172 u106 106),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2383,(R Z5840 u106 106),Z2383,Z2383⟩,⟨(R u63 Z3238 63),Z6615,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3508,Z6810,(R u65 Z118 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4733,Z7596,(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5334 u86 86) u90 90),Z1931,Z1931⟩,⟨(R u113 Z2731 113),Z6064,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3726,Z6937,(R u79 Z335 79)⟩,⟨(R u88 Z1165 88),(R Z4917 u112 112),Z7839,(R u88 Z1165 88)⟩,⟨(R Z2130 u106 106),(R Z5519 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2900 88),Z6202,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z531 15),Z4002,Z7112,(R u15 Z531 15)⟩,⟨Z1397,(R Z5040 u106 106),Z1397,Z1397⟩,⟨Z2303,Z5723,Z2303,Z2303⟩,⟨(R (R Z3118 u108 108) u116 116),Z6454,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4378 u90 90),Z7257,(R u94 Z713 94)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5193 u84 84) u86 86),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5856,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6692 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3297 127),(R Z6728 u116 116),(R u1 Z16 1)⟩,⟨(R u79 Z745 79),Z4506,Z7331,(R u79 Z745 79)⟩,⟨(R u36 Z1770 36),(R Z5236 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2542 49),Z5964,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3574,Z6854,(R (R Z193 u84 84) u100 100)⟩,⟨Z974,(R Z4788 u86 86),Z7656,Z974⟩,⟨(R u104 Z1962 104),(R Z5384 u86 86),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2776,Z6104,Z2776,Z2776⟩⟩,⟨⟨(R u88 Z393 88),Z3794,Z7000,(R u88 Z393 88)⟩,⟨Z1247,(R (R Z4948 u86 86) u112 112),Z1247,Z1247⟩,⟨(R u44 Z2152 44),(R Z5563 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2965,Z6255,Z2965,Z2965⟩⟩,⟨⟨Z602,(R Z4126 u86 86),(R Z7167 u116 116),Z602⟩,⟨Z1430,(R (R Z5069 u84 84) u112 112),Z1430,Z1430⟩,⟨Z2347,(R Z5797 u106 106),Z2347,Z2347⟩,⟨Z3177,Z6548,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,Z6749,(R u1 Z38 1)⟩,⟨(R u15 Z764 15),Z4626,(R Z7395 u116 116),(R u15 Z764 15)⟩,⟨(R u36 Z1828 36),(R Z5283 u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2593 u116 116),Z6014,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z250,Z3618,Z6886,Z250⟩,⟨Z1038,(R Z4831 u106 106),Z7687,Z1038⟩,⟨(R u104 Z2006 104),(R Z5406 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2814 63),Z6140,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,Z7038,(R u65 Z447 65)⟩,⟨Z1302,Z4980,Z1302,Z1302⟩,⟨(R Z2238 u108 108),(R (R Z5583 u90 90) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6311,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4222 u84 84),Z7189,(R u79 Z646 79)⟩,⟨(R u94 Z1483 94),(R Z5114 u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2363,(R Z5817 u106 106),Z2363,Z2363⟩,⟨Z3217,Z6580,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R Z6776 u116 116),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4668 u106 106),(R Z7486 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1905,(R (R Z5309 u84 84) u112 112),Z1905,Z1905⟩,⟨Z2665,Z6036,Z2665,Z2665⟩⟩,⟨⟨Z295,Z3670,Z6915,Z295⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4894 u112 112),(R Z7767 u116 116),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2083,(R Z5481 u106 106),Z2083,Z2083⟩,⟨Z2860,Z6174,Z2860,Z2860⟩⟩,⟨⟨Z484,Z3881,Z7081,Z484⟩,⟨Z1376,Z5024,Z1376,Z1376⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5656 u106 106),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3071,Z6418,Z3071,Z3071⟩⟩,⟨⟨(R Z696 u30 30),(R Z4290 u86 86),Z7230,(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5176 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5844 u106 106),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),Z6622,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,Z6816,(R u65 Z129 65)⟩,⟨Z924,Z4745,(R Z7609 u116 116),Z924⟩,⟨Z1941,(R Z5341 u86 86),Z1941,Z1941⟩,⟨(R u113 Z2739 113),Z6072,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3745,Z6959,(R u79 Z344 79)⟩,⟨(R u88 Z1216 88),(R (R Z4923 u84 84) u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2135,(R Z5531 u90 90),Z2135,Z2135⟩,⟨(R u49 Z2914 49),Z6211,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z545 79),Z4026,Z7117,(R u79 Z545 79)⟩,⟨Z1401,Z5044,Z1401,Z1401⟩,⟨Z2318,(R Z5733 u106 106),Z2318,Z2318⟩,⟨(R (R Z3122 u108 108) u116 116),Z6464,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4406 u90 90) u112 112),Z7264,(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5197 u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R Z5863 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R Z6703 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z6732,(R u65 Z21 65)⟩,⟨(R u79 Z749 79),Z4534,Z7339,(R u79 Z749 79)⟩,⟨Z1791,(R Z5245 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2546 49),Z5972,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3579,Z6861,(R u1 Z213 1)⟩,⟨Z984,(R Z4797 u86 86),Z7663,Z984⟩,⟨(R u104 Z1966 104),(R (R Z5390 u86 86) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2790,Z6112,Z2790,Z2790⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3814,Z7012,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1273,(R Z4966 u90 90),Z1273,Z1273⟩,⟨Z2156,(R (R Z5567 u90 90) u106 106),Z2156,Z2156⟩,⟨Z2983,Z6272,Z2983,Z2983⟩⟩,⟨⟨Z612,Z4146,(R Z7171 u116 116),Z612⟩,⟨(R Z1443 u90 90),(R Z5083 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2351,(R Z5801 u106 106),Z2351,Z2351⟩,⟨(R Z3200 u30 30),(R Z6558 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,Z6755,(R u1 Z42 1)⟩,⟨(R u15 Z768 15),Z4642,Z7424,(R u15 Z768 15)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z5293 u84 84) u106 106),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2598 49),(R Z6019 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z263,Z3635,(R Z6898 u116 116),Z263⟩,⟨Z1064,(R Z4855 u112 112),Z7740,Z1064⟩,⟨Z2015,(R (R Z5413 u86 86) u112 112),Z2015,Z2015⟩,⟨(R u63 Z2824 63),Z6154,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z455,Z3855,Z7044,Z455⟩,⟨(R Z1310 u30 30),Z4989,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5601 u106 106),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3037 63),Z6328,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4242 u84 84),Z7198,(R u79 Z657 79)⟩,⟨(R u94 Z1529 94),(R Z5144 u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2367,(R Z5821 u106 106),Z2367,Z2367⟩,⟨(R u94 Z3221 94),(R Z6591 u116 116),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z6783,(R u1 Z91 1)⟩,⟨Z875,(R Z4693 u112 112),Z7572,Z875⟩,⟨Z1918,(R (R Z5320 u86 86) u106 106),Z1918,Z1918⟩,⟨Z2700,Z6044,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3686,Z6920,Z300⟩,⟨(R Z1151 u24 24),(R Z4900 u112 112),(R Z7795 u116 116),(R Z1151 u24 24)⟩,⟨Z2096,(R Z5491 u106 106),Z2096,Z2096⟩,⟨(R (R Z2882 u24 24) u40 40),Z6186,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z506 u90 90),Z3895,Z7099,(R Z506 u90 90)⟩,⟨Z1388,(R Z5029 u106 106),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5688 u106 106),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3084,Z6435,Z3084,Z3084⟩⟩,⟨⟨Z704,(R Z4306 u86 86),Z7236,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z5848 u106 106) u112 112),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),Z6628,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z158,Z3533,Z6821,Z158⟩,⟨Z935,Z4757,(R Z7627 u116 116),Z935⟩,⟨(R Z1948 u40 40),(R (R Z5348 u86 86) u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2750,Z6087,Z2750,Z2750⟩⟩,⟨⟨(R Z374 u24 24),Z3758,Z6973,(R Z374 u24 24)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z4930 u84 84) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u44 Z2140 44),(R Z5537 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2929 49),Z6220,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4042,Z7133,(R u79 Z556 79)⟩,⟨Z1405,Z5048,Z1405,Z1405⟩,⟨Z2328,(R Z5737 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z6482 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4422,(R Z7280 u116 116),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5203 u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z5872,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z6708 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,Z6738,(R u65 Z26 65)⟩,⟨(R u79 Z753 79),Z4550,Z7353,(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),(R Z5262 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2550 49),Z5992,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,Z6873,(R u65 Z227 65)⟩,⟨(R Z992 u24 24),(R Z4814 u90 90),Z7674,(R Z992 u24 24)⟩,⟨Z1970,(R (R Z5398 u86 86) u106 106),Z1970,Z1970⟩,⟨(R Z2801 u86 86),Z6124,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z421 1),Z3826,(R Z7024 u116 116),(R u1 Z421 1)⟩,⟨(R Z1286 u90 90),(R Z4971 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2197 44),(R (R Z5571 u90 90) u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2990,(R Z6284 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R Z616 u108 108),Z4170,Z7176,(R Z616 u108 108)⟩,⟨(R Z1469 u30 30),(R Z5104 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2355,(R Z5807 u112 112),Z2355,Z2355⟩,⟨Z3209,Z6563,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,(R Z6761 u116 116),(R u65 Z62 65)⟩,⟨(R u79 Z789 79),(R Z4652 u106 106),Z7433,(R u79 Z789 79)⟩,⟨Z1886,(R (R Z5297 u84 84) u106 106),Z1886,Z1886⟩,⟨(R u113 Z2633 113),Z6026,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z270,Z3642,Z6902,Z270⟩,⟨(R Z1072 u86 86),(R Z4879 u112 112),Z7747,(R Z1072 u86 86)⟩,⟨(R u104 Z2066 104),(R Z5423 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2840 127),(R Z6159 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z472,Z3868,Z7051,Z472⟩,⟨Z1357,(R Z5005 u106 106),Z1357,Z1357⟩,⟨(R u44 Z2248 44),(R Z5621 u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3050 127),(R Z6340 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,(R (R Z4259 u86 86) u90 90),Z7217,Z669⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5163,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2372,(R Z5833 u112 112),Z2372,Z2372⟩,⟨(R u63 Z3232 63),Z6599,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,Z6792,(R u1 Z104 1)⟩,⟨Z888,(R Z4714 u112 112),Z7577,Z888⟩,⟨Z1923,(R (R Z5328 u86 86) u90 90),Z1923,Z1923⟩,⟨(R u49 Z2717 49),Z6054,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3701,Z6930,(R u15 Z315 15)⟩,⟨(R u88 Z1158 88),(R Z4907 u90 90),Z7813,(R u88 Z1158 88)⟩,⟨Z2107,(R Z5510 u90 90),Z2107,Z2107⟩,⟨(R u104 Z2888 104),Z6196,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z3982 u84 84),Z7106,(R (R Z511 u90 90) u106 106)⟩,⟨Z1393,(R Z5036 u106 106),Z1393,Z1393⟩,⟨Z2295,(R Z5694 u112 112),Z2295,Z2295⟩,⟨(R u44 Z3091 44),Z6442,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z708,(R Z4343 u106 106),Z7251,Z708⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5188 u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5852 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6664 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z162,Z3540,Z6828,Z162⟩,⟨Z961,(R (R Z4768 u84 84) u86 86),Z7632,Z961⟩,⟨(R u104 Z1954 104),(R (R Z5366 u86 86) u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2764,(R Z6092 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3762,(R Z6979 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4935 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2144,(R (R Z5552 u90 90) u106 106),Z2144,Z2144⟩,⟨(R u113 Z2943 113),Z6226,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z579,Z4078,(R Z7142 u116 116),Z579⟩,⟨Z1409,(R Z5053 u112 112),Z1409,Z1409⟩,⟨Z2338,(R Z5743 u112 112),Z2338,Z2338⟩,⟨(R u127 Z3153 127),Z6534,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4454 u112 112),(R Z7290 u116 116),(R u15 Z734 15)⟩,⟨(R u36 Z1723 36),(R (R Z5215 u84 84) u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2530 113),Z5922,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z6715,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3292 127),Z6722,(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4490,Z7320,(R u79 Z742 79)⟩,⟨(R Z1761 u100 100),(R (R (R Z5231 u84 84) u90 90) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2538 113),Z5959,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3561,Z6847,(R (R Z190 u84 84) u100 100)⟩,⟨Z969,(R Z4779 u84 84),(R Z7649 u116 116),Z969⟩,⟨Z1959,(R Z5372 u86 86),Z1959,Z1959⟩,⟨Z2771,Z6100,Z2771,Z2771⟩⟩,⟨⟨Z390,Z3771,Z6997,Z390⟩,⟨Z1239,(R (R Z4945 u86 86) u106 106),Z1239,Z1239⟩,⟨(R u44 Z2149 44),(R (R Z5559 u90 90) u106 106),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2955 113),Z6236,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z593,(R Z4108 u112 112),Z7151,Z593⟩,⟨Z1414,(R (R Z5059 u84 84) u90 90),Z1414,Z1414⟩,⟨Z2343,Z5791,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6540,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z6746,Z35⟩,⟨(R u15 Z761 15),(R Z4606 u112 112),Z7376,(R u15 Z761 15)⟩,⟨(R u36 Z1822 36),(R Z5279 u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2575 113),Z6000,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,(R Z6882 u116 116),(R u65 Z239 65)⟩,⟨Z1031,(R (R Z4822 u90 90) u112 112),Z7684,Z1031⟩,⟨(R Z2001 u40 40),(R Z5403 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,Z6136,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z440 65),Z3831,(R Z7035 u116 116),(R u65 Z440 65)⟩,⟨Z1296,(R Z4976 u90 90),Z1296,Z1296⟩,⟨Z2235,(R Z5580 u90 90),Z2235,Z2235⟩,⟨(R (R Z3014 u90 90) u106 106),Z6302,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4206 u84 84),(R Z7185 u116 116),(R u15 Z630 15)⟩,⟨(R u94 Z1480 94),(R Z5110 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2360,(R Z5813 u112 112),Z2360,Z2360⟩,⟨Z3214,Z6571,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,Z6769,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4660 u106 106) u112 112),Z7459,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R Z5306 u84 84),Z1897,Z1897⟩,⟨Z2656,Z6032,Z2656,Z2656⟩⟩,⟨⟨Z288,Z3665,Z6909,Z288⟩,⟨Z1086,(R Z4887 u106 106),Z7764,Z1086⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z5457 u106 106),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u127 Z2850 127),Z6166,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z481,Z3878,Z7067,Z481⟩,⟨Z1370,Z5011,Z1370,Z1370⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5636 u106 106),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3062 127),Z6411,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4285 u86 86) u106 106),Z7226,(R Z692 u30 30)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5173 u106 106),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨Z2384,(R Z5841 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3239 63),Z6616,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,Z6812,(R u65 Z126 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4737 u90 90),(R Z7602 u116 116),(R (R Z915 u86 86) u90 90)⟩,⟨Z1932,(R (R (R Z5336 u86 86) u90 90) u112 112),Z1932,Z1932⟩,⟨(R u113 Z2732 113),Z6067,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3733,Z6942,(R u79 Z340 79)⟩,⟨Z1171,Z4918,(R Z7849 u116 116),Z1171⟩,⟨(R Z2131 u106 106),(R (R Z5525 u90 90) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6203,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z539 79),Z4006,Z7114,(R u79 Z539 79)⟩,⟨Z1398,(R Z5041 u106 106),Z1398,Z1398⟩,⟨Z2304,Z5724,Z2304,Z2304⟩,⟨(R Z3119 u116 116),Z6455,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4390 u90 90),Z7261,(R u94 Z714 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u44 Z2467 44),(R Z5857 u112 112),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3260 127),Z6695,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3299 127),Z6729,(R u1 Z18 1)⟩,⟨(R u79 Z746 79),Z4510,Z7333,(R u79 Z746 79)⟩,⟨(R u36 Z1774 36),(R Z5238 u84 84),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2543 49),Z5966,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z194,Z3575,Z6855,Z194⟩,⟨Z978,(R (R Z4792 u86 86) u106 106),(R Z7657 u116 116),Z978⟩,⟨(R u104 Z1963 104),(R Z5385 u86 86),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2778,Z6108,Z2778,Z2778⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3808,(R Z7006 u116 116),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1248,(R Z4950 u86 86),Z1248,Z1248⟩,⟨Z2153,(R Z5564 u90 90),Z2153,Z2153⟩,⟨Z2972,Z6256,Z2972,Z2972⟩⟩,⟨⟨Z603,(R Z4134 u90 90),Z7168,Z603⟩,⟨Z1439,(R (R Z5074 u86 86) u90 90),Z1439,Z1439⟩,⟨Z2348,(R (R Z5798 u106 106) u112 112),Z2348,Z2348⟩,⟨Z3182,Z6554,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3393,Z6751,(R u1 Z39 1)⟩,⟨(R u15 Z765 15),Z4630,Z7397,(R u15 Z765 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5284 u84 84),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2594,Z6015,Z2594,Z2594⟩⟩,⟨⟨Z256,Z3619,Z6889,Z256⟩,⟨Z1046,(R Z4842 u106 106),Z7733,Z1046⟩,⟨(R u104 Z2007 104),(R (R Z5408 u86 86) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2815 63),Z6146,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,Z7040,(R u65 Z449 65)⟩,⟨Z1303,(R Z4984 u106 106),Z1303,Z1303⟩,⟨(R Z2240 u108 108),(R Z5585 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,Z6312,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4226 u84 84) u106 106),Z7190,(R u79 Z647 79)⟩,⟨Z1490,(R Z5120 u106 106),Z1490,Z1490⟩,⟨Z2364,(R Z5818 u106 106),Z2364,Z2364⟩,⟨(R u94 Z3218 94),Z6587,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z6777,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4669 u106 106),Z7488,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1906,(R (R Z5313 u86 86) u90 90),Z1906,Z1906⟩,⟨(R u36 Z2666 36),Z6040,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z296 u86 86),Z3675,Z6916,(R Z296 u86 86)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4897,Z7768,(R (R Z1102 u24 24) u30 30)⟩,⟨Z2084,(R Z5488 u106 106),Z2084,Z2084⟩,⟨Z2870,Z6176,Z2870,Z2870⟩⟩,⟨⟨Z485,Z3884,Z7095,Z485⟩,⟨Z1377,(R Z5025 u112 112),Z1377,Z1377⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5676 u112 112),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3073,Z6420,Z3073,Z3073⟩⟩,⟨⟨(R Z697 u30 30),(R Z4294 u86 86),Z7232,(R Z697 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5845 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),Z6623,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z6817,(R u65 Z130 65)⟩,⟨Z925,(R Z4747 u112 112),Z7611,Z925⟩,⟨Z1942,(R Z5343 u86 86),Z1942,Z1942⟩,⟨(R u113 Z2743 113),Z6078,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3746,(R Z6968 u116 116),(R u79 Z346 79)⟩,⟨(R u88 Z1217 88),(R Z4924 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u44 Z2137 44),(R Z5533 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2920 49),Z6212,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4030,Z7128,(R u79 Z550 79)⟩,⟨Z1402,Z5045,Z1402,Z1402⟩,⟨Z2319,(R (R Z5734 u106 106) u112 112),Z2319,Z2319⟩,⟨(R (R Z3123 u108 108) u116 116),Z6472,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z719,(R Z4410 u90 90),(R Z7269 u116 116),Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5199 u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R Z5864 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R Z6704 u116 116),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z6733,(R u65 Z22 65)⟩,⟨(R u79 Z750 79),(R Z4538 u112 112),(R Z7340 u116 116),(R u79 Z750 79)⟩,⟨Z1808,(R (R Z5254 u84 84) u112 112),Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z5980,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z6862,(R u65 Z221 65)⟩,⟨Z985,(R Z4798 u86 86),(R Z7664 u116 116),Z985⟩,⟨Z1967,(R Z5391 u86 86),Z1967,Z1967⟩,⟨Z2793,Z6118,Z2793,Z2793⟩⟩,⟨⟨Z406,Z3816,(R Z7013 u116 116),Z406⟩,⟨(R Z1282 u90 90),(R Z4967 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,(R (R (R Z5568 u90 90) u106 106) u112 112),Z2189,Z2189⟩,⟨Z2984,Z6279,Z2984,Z2984⟩⟩,⟨⟨(R Z613 u108 108),Z4153,Z7172,(R Z613 u108 108)⟩,⟨(R Z1445 u84 84),(R (R Z5084 u86 86) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2352,Z5802,Z2352,Z2352⟩,⟨(R Z3201 u30 30),(R Z6559 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,Z6756,(R u1 Z43 1)⟩,⟨(R u79 Z785 79),Z4646,Z7430,(R u79 Z785 79)⟩,⟨Z1871,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1871,Z1871⟩,⟨(R u49 Z2608 49),(R Z6020 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z267,Z3637,Z6899,Z267⟩,⟨Z1065,(R Z4869 u106 106),Z7744,Z1065⟩,⟨Z2029,(R (R Z5414 u86 86) u112 112),Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6155,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z3858,Z7047,Z459⟩,⟨(R Z1311 u30 30),(R Z4995 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u44 Z2245 44),(R Z5604 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3042,Z6335,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z658 79),(R Z4246 u84 84),(R Z7199 u116 116),(R u79 Z658 79)⟩,⟨(R u94 Z1530 94),(R Z5158 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2368,(R Z5822 u106 106),Z2368,Z2368⟩,⟨(R u94 Z3222 94),(R Z6592 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z6784,(R u1 Z92 1)⟩,⟨Z878,(R Z4694 u112 112),Z7574,Z878⟩,⟨Z1919,(R Z5321 u86 86),Z1919,Z1919⟩,⟨(R u49 Z2701 49),Z6050,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3688,Z6922,(R u15 Z302 15)⟩,⟨(R Z1153 u24 24),Z4901,Z7796,(R Z1153 u24 24)⟩,⟨Z2102,(R Z5492 u106 106),Z2102,Z2102⟩,⟨(R (R Z2883 u24 24) u40 40),Z6188,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z3911 u86 86),Z7101,(R (R Z508 u90 90) u106 106)⟩,⟨Z1389,Z5030,Z1389,Z1389⟩,⟨(R u44 Z2261 44),(R (R Z5689 u106 106) u112 112),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3085 44),Z6436,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4308 u86 86),Z7237,(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5185,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2401,(R (R Z5849 u106 106) u112 112),Z2401,Z2401⟩,⟨(R u127 Z3252 127),Z6659,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3534,Z6825,(R u36 Z159 36)⟩,⟨Z939,(R Z4761 u106 106),Z7629,Z939⟩,⟨(R u104 Z1951 104),(R Z5350 u86 86),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2753,Z6088,Z2753,Z2753⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3759,Z6974,(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4931 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2141,(R (R Z5538 u90 90) u112 112),Z2141,Z2141⟩,⟨(R u49 Z2930 49),(R Z6222 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4046,(R Z7134 u116 116),(R u79 Z557 79)⟩,⟨Z1406,Z5050,Z1406,Z1406⟩,⟨Z2329,Z5738,Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6484 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4426,Z7282,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z5886,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z6711,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,Z6739,(R u65 Z28 65)⟩,⟨(R u79 Z754 79),Z4589,(R Z7359 u116 116),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R Z5263 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2551 49),Z5994,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R Z6878 u116 116),(R u65 Z232 65)⟩,⟨(R Z995 u24 24),(R Z4817 u90 90),Z7676,(R Z995 u24 24)⟩,⟨Z1975,(R (R (R Z5399 u86 86) u106 106) u112 112),Z1975,Z1975⟩,⟨(R Z2802 u86 86),Z6130,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u1 Z424 1),Z3827,Z7026,(R u1 Z424 1)⟩,⟨Z1287,(R (R Z4972 u90 90) u106 106),Z1287,Z1287⟩,⟨(R u44 Z2198 44),(R (R Z5573 u90 90) u112 112),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2992,Z6288,Z2992,Z2992⟩⟩,⟨⟨(R Z617 u108 108),(R Z4174 u112 112),Z7178,(R Z617 u108 108)⟩,⟨(R Z1470 u30 30),(R Z5106 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2356,Z5809,Z2356,Z2356⟩,⟨(R u94 Z3210 94),Z6564,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3420,Z6762,(R u65 Z63 65)⟩,⟨(R u79 Z790 79),(R Z4653 u106 106),Z7444,(R u79 Z790 79)⟩,⟨Z1892,(R (R Z5299 u84 84) u112 112),Z1892,Z1892⟩,⟨(R u113 Z2634 113),Z6027,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z272,Z3644,Z6904,Z272⟩,⟨(R Z1074 u86 86),(R Z4883 u106 106),Z7755,(R Z1074 u86 86)⟩,⟨(R u104 Z2072 104),(R (R Z5424 u90 90) u106 106),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z2841 127),(R Z6160 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z475,Z3873,Z7052,Z475⟩,⟨Z1363,Z5006,Z1363,Z1363⟩,⟨(R u44 Z2249 44),Z5623,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3051 127),Z6344,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,(R Z4262 u86 86),Z7218,Z671⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5164,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨Z2373,(R Z5834 u112 112),Z2373,Z2373⟩,⟨(R u63 Z3234 63),Z6600,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,Z6806,(R u65 Z115 65)⟩,⟨Z889,(R Z4716 u112 112),Z7588,Z889⟩,⟨Z1924,(R (R Z5329 u86 86) u90 90),Z1924,Z1924⟩,⟨(R u49 Z2719 49),Z6056,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3703,Z6931,(R u15 Z318 15)⟩,⟨(R u88 Z1159 88),Z4910,(R Z7815 u116 116),(R u88 Z1159 88)⟩,⟨Z2108,(R (R Z5514 u90 90) u106 106),Z2108,Z2108⟩,⟨(R u88 Z2889 88),Z6198,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z512,(R Z3986 u86 86),Z7108,Z512⟩,⟨Z1394,(R Z5037 u106 106),Z1394,Z1394⟩,⟨Z2300,(R Z5718 u106 106),Z2300,Z2300⟩,⟨Z3093,Z6446,Z3093,Z3093⟩⟩,⟨⟨(R u94 Z709 94),(R Z4354 u112 112),(R Z7254 u116 116),(R u94 Z709 94)⟩,⟨(R Z1629 u30 30),(R Z5189 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5853 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),Z6668,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z172,Z3542,Z6839,Z172⟩,⟨(R Z964 u84 84),(R (R Z4770 u84 84) u90 90),Z7643,(R Z964 u84 84)⟩,⟨Z1955,(R Z5367 u86 86),Z1955,Z1955⟩,⟨Z2766,Z6095,Z2766,Z2766⟩⟩,⟨⟨(R u88 Z382 88),Z3763,Z6980,(R u88 Z382 88)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4938 u86 86) u90 90),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2145,(R Z5554 u90 90),Z2145,Z2145⟩,⟨(R u113 Z2946 113),Z6228,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4090,Z7144,(R u44 Z580 44)⟩,⟨Z1410,Z5054,Z1410,Z1410⟩,⟨Z2339,(R Z5748 u112 112),Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z6535,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4466,(R Z7291 u116 116),(R u15 Z735 15)⟩,⟨Z1737,(R (R Z5222 u84 84) u90 90),Z1737,Z1737⟩,⟨(R u113 Z2531 113),Z5938,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z6716,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36072 ok36072)
