import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s28088 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 107214866546746) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405666967755) (lf 95669054717996) (lf 131405666967755) (lf 131405666967755)) (node (lf 1117024664621465828) (lf 1004411578487455764) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624369291) (lf 3277139) (lf 13624369291) (lf 13624369291)) (node (lf 26941055131685) (lf 1080947480969019408) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995624981) (lf 9297978763947629002798) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 1004418178912763974) (lf 7718199347) (lf 7718199347))) (node (node (lf 954848893111279762) (lf 3408255) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135802102669491) (lf 123151745384464) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 138553095848026) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018089) (lf 936830091722620948) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506572230805) (lf 963877533915988008) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248526521) (lf 783712102170083356) (lf 17248526521) (lf 17248526521)) (node (lf 942181) (lf 1135026961187029068) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 9003001993354556440618) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 113262784528460) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434573) (lf 123156845821996) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846250155) (lf 1004400584578973734) (lf 16846250155) (lf 16846250155))) (node (node (lf 774704907278172292) (lf 3539291) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992677) (lf 11543085072) (lf 12684992677) (lf 12684992677)) (node (lf 16443416725) (lf 123157516910646) (lf 16443416725) (lf 16443416725)) (node (lf 13724936103172250681428) (lf 6272631652368769122316) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7896026202252887867526) (lf 107214866432016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405189058262908968) (lf 1080987063388209168) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725987057741) (lf 113254932774984) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 8560036937906308562980) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615890572) (lf 963877534184423468) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 963856087936204828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 9150566958536455831630) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 990906273405468720) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999399) (lf 1080977173353726030) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843385361) (lf 981879282807177260) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211051) (lf 122610311200816) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035389081661512728588) (lf 3260777) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 130853629116558) (lf 12214255632) (lf 130853629116558) (lf 130853629116558)) (node (lf 16711868629) (lf 14227767368) (lf 16711868629) (lf 16711868629)) (node (lf 1135043461982748884) (lf 828739301008605196) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1515673) (lf 10939990040) (lf 1515673) (lf 1515673)) (node (lf 94905178124557991190806554) (lf 10201169944) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218709) (lf 1135023662652096584) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598973) (lf 8560118002699601379364) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269911) (lf 1008913530592428078) (lf 1269911) (lf 1269911)) (node (lf 57729796874311) (lf 8265105201110486532124) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 8855446079352376918102) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 909834889485434940) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11275387012) (lf 3457357) (lf 11275387012) (lf 11275387012)) (node (lf 32438747504683) (lf 1080987066810892384) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 9150593961442522431532) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129454063665) (lf 111063828521034) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 11289920815357227327522) (lf 102259413696528) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278219) (lf 119860592590926) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440295481) (lf 990899679557025804) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1286173) (lf 107212853280796) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 8043708241229526974488) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 1080977167783411788) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 1044926379994775590) (lf 1007711) (lf 1007711))) (node (node (lf 15100813469) (lf 16107044899) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212802) (lf 131952670539816) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908841) (lf 107761535541260) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 945870284111102032) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 1008913531397734458) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405532717255) (lf 7895990184446622285868) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621465768) (lf 990873288258060308) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 24740957921293) (lf 3424597) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741897609229) (lf 10469212176) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804051) (lf 1116988373153185838) (lf 14832804051) (lf 14832804051)) (node (lf 16443662515) (lf 1004418179181199434) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 963883575726948368) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817037) (lf 136355548954736) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302812360888) (lf 909834886801080340) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638229) (lf 13087637548) (lf 103914654638229) (lf 103914654638229)) (node (lf 17181409440) (lf 10469572636) (lf 17181409440) (lf 17181409440)) (node (lf 106994141370981130044981282) (lf 1117024657037197388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 1044936275599491120) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 119859854393420) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523123217) (lf 819749695013699628) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980467885) (lf 1004411579695415334) (lf 16980467885) (lf 16980467885))) (node (node (lf 3154255887) (lf 3375457) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 954857684640038928) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 12482838586) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028083) (lf 882795696313630732) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345598996) (lf 113262784528400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622839) (lf 1135039055815114768) (lf 16711622839) (lf 16711622839)) (node (lf 51132995575837) (lf 123151745384520) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846119099) (lf 882798996459175972) (lf 16846119099) (lf 16846119099))) (node (node (lf 516129) (lf 1135001675037114412) (lf 516129) (lf 516129)) (node (lf 47834057990151) (lf 927827290380402716) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 9298239990318203011150) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 882808893003497522) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 3342663) (lf 1237127) (lf 1237127)) (node (lf 57728186064937) (lf 1008922877850550356) (lf 57728186064937) (lf 57728186064937)) (node (lf 132506252353743) (lf 7896134299634698403884) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 1004411580500721714) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389090458612408332) (lf 3375473) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 62125695688749) (lf 13825064976) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711868569) (lf 16643981384) (lf 16711868569) (lf 16711868569)) (node (lf 7986667575) (lf 990868890009862156) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 927848735823216664) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393259) (lf 123155503644696) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520916) (lf 1135024762163740744) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050845) (lf 909834887874822180) (lf 17249050845) (lf 17249050845))) (node (node (lf 1826967) (lf 13087719478) (lf 1826967) (lf 1826967)) (node (lf 50033081294923) (lf 94569274638376) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274535) (lf 8855446081551400173658) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 8117504244514963456060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 1135030264486920288) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092925651) (lf 102266258800686) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991730552880) (lf 122609506746448) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10182728842672787832836) (lf 3506553) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 837769598262853778) (lf 5100863504) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 138552290541646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259417144) (lf 7674755338759085572108) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537050976269) (lf 963877533110681628) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 6420223628153316507676) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695248) (lf 981901273039798348) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105595) (lf 8117504232420335550502) (lf 2105595) (lf 2105595))) (node (node (lf 1335331) (lf 16643981347) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 92364077596712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 1004417075508805644) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 990907379896516690) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 116559171977288) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 100067101294636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7181262891) (lf 1098959680724262932) (lf 7181262891) (lf 7181262891))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 963856087935844368) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007206611) (lf 9298276001523035996206) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 990907373118521426) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 94568939094032) (lf 10268893331) (lf 10268893331)) (node (lf 1107986675685179542) (lf 1008922871206674448) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605909) (lf 1080963973643829302) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 1044942875622440980) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 94568939323436) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 117658213859356) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 8043735292514105196622) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 108864805060656) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1613957) (lf 3359035) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 131954482479180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395977) (lf 94563100852268) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980418733) (lf 107763548807210) (lf 16980418733) (lf 16980418733))) (node (node (lf 13892706443) (lf 3490145) (lf 13892706443) (lf 13892706443)) (node (lf 91277957943850287122137102) (lf 1116987273641295888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134471) (lf 117660227125306) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028053) (lf 6272640659568023879692) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416393367) (lf 119859854393360) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 94568200896536) (lf 16711622809) (lf 16711622809)) (node (lf 105180088500219139439820828) (lf 954876376337989704) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 14020102025499227619420) (lf 107763145768996) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 778267) (lf 878301994572759086) (lf 778267) (lf 778267)) (node (lf 98531217821735768159698950) (lf 1008892084881031196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 8855419056655101018196) (lf 1908965) (lf 1908965)) (node (lf 3457287) (lf 891820490707484728) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13355835527) (lf 3490121) (lf 13355835527) (lf 13355835527)) (node (lf 12416524455) (lf 1008923977362178134) (lf 12416524455) (lf 12416524455)) (node (lf 131956429430990) (lf 8265096202707324796972) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194287) (lf 1004411580903374904) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 26941055115281) (lf 15033171984) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711950489) (lf 14362001484) (lf 16711950489) (lf 16711950489)) (node (lf 16712130743) (lf 6936804511016068513804) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 783715955829489692) (lf 10537361547) (lf 10537361547)) (node (lf 846779546229620890) (lf 963853888912949272) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1135028616763703452) (lf 1080987063388209224) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 1098986072224727076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830105) (lf 1335372) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385855918146) (lf 95668786282536) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638257863) (lf 9298240000213807661152) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 936857587298205766) (lf 3473689) (lf 3473689)))) (node (node (node (lf 5033517067) (lf 3178833) (lf 5033517067) (lf 5033517067)) (node (lf 129205167038635) (lf 10200743952) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605092909203) (lf 116559910174766) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248952553) (lf 122610312052828) (lf 17248952553) (lf 17248952553))) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 119852807815184) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 138552693194836) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130793) (lf 8560226075896518934540) (lf 16712130793) (lf 16712130793))) (node (node (lf 85835946946058649289785356) (lf 1135014318951071772) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12684992669) (lf 94568469331996) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450596896) (lf 1135023662652096588) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056439) (lf 936842186350526506) (lf 2056439) (lf 2056439))) (node (node (lf 417827) (lf 16912769148) (lf 417827) (lf 417827)) (node (lf 51132727140365) (lf 954855485617045544) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205487591464) (lf 1044912086343999500) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195173) (lf 1098999268511744092) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3260721) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 123156241842248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 113261241024556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925291) (lf 1004411579561197604) (lf 1925291) (lf 1925291))) (node (node (lf 774704907278172292) (lf 3359067) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11611234469) (lf 783718697226534928) (lf 11611234469) (lf 11611234469)) (node (lf 16443482325) (lf 113261912113206) (lf 16443482325) (lf 16443482325)) (node (lf 68727597867123) (lf 666609713886167052) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 1335312) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 1117010363385823248) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 981886979388571706) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 6272640672762163413028) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117288054694580748428) (lf 927848737165393964) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 136349911810076) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 8855401038958056620110) (lf 1892547) (lf 1892547)) (node (lf 2105593) (lf 120959433146416) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 981897981551394894) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750395921) (lf 1080958476085690412) (lf 53331750395921) (lf 53331750395921)) (node (lf 138554573144236) (lf 1004423674591936554) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 927837190347636870) (lf 3260771) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131403384938639) (lf 95662343831568) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430036119) (lf 136351925076026) (lf 14430036119) (lf 14430036119)) (node (lf 1135043461982863588) (lf 6936741460621285212172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1253525) (lf 138551552344080) (lf 1253525) (lf 1253525)) (node (lf 67623924949019) (lf 8855220865286147522584) (lf 67623924949019) (lf 67623924949019)) (node (lf 123709890977949) (lf 963886874261880904) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824769596) (lf 882803394505752612) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319067) (lf 927848737299611694) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 8043708243428550230044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007269) (lf 9150666041026793046100) (lf 2007269) (lf 2007269)) (node (lf 3375377) (lf 1044942878038360120) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11342651527) (lf 3260747) (lf 11342651527) (lf 11342651527)) (node (lf 15637749925) (lf 1008926176385433690) (lf 15637749925) (lf 15637749925)) (node (lf 50033618231379) (lf 8855401020266358947884) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1004418178241675324) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 100060390408208) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136353804877976) (lf 16643981388) (lf 136353804877976) (lf 136353804877976)) (node (lf 16577781943) (lf 891820487754694668) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 10469531676) (lf 12550627467) (lf 12550627467)) (node (lf 1126002723126591642) (lf 963853888912982040) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778331) (lf 954876376337989708) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 6936741474914936373286) (lf 1056887) (lf 1056887))) (node (node (lf 6509830169) (lf 14228676692) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 11274879016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 122610311200831) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 945866985576218698) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624254603) (lf 3342673) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 927825091356721168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206032956583854226) (lf 136351119769646) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1990771) (lf 134155385471092) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235077) (lf 3506557) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 138546787188752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 138552827412566) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018101) (lf 882795696850501652) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663780156267462668) (lf 11275624488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 8043555121041219354652) (lf 516155) (lf 516155)) (node (lf 17248821457) (lf 1135024762163740748) (lf 17248821457) (lf 17248821457)) (node (lf 2023647) (lf 6936804527508742930474) (lf 2023647) (lf 2023647))) (node (node (lf 1466531) (lf 954863187500105782) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 8265069178910537269288) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803301) (lf 122605479002132) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326245) (lf 8117504252211544850506) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 107214866579514) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 6715398563727063498796) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052579048063144) (lf 1004413777510744084) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624500363) (lf 3293523) (lf 13624500363) (lf 13624500363)) (node (lf 33538393350187) (lf 1116976278524854288) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158293) (lf 1008901980485648430) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 1004423676470984774) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 3441023) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 131948912148496) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 131956428636256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 990873288056373268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186381) (lf 783720904101576748) (lf 103914386186381) (lf 103914386186381)) (node (lf 12617973920) (lf 8855220867485170778140) (lf 12617973920) (lf 12617973920)) (node (lf 876647) (lf 1080987063388209228) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 107764085309488) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3326259) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 116561319460940) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523155985) (lf 131952938975276) (lf 44535523155985) (lf 44535523155985)) (node (lf 15772246187) (lf 1004403883113906214) (lf 15772246187) (lf 15772246187))) (node (node (lf 94568470126724) (lf 3277149) (lf 94568470126724) (lf 94568470126724)) (node (lf 11611185293) (lf 819749693805658128) (lf 11611185293) (lf 11611185293)) (node (lf 134705007206549) (lf 131953610063926) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724918087124272316500) (lf 738667307924226060) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1253401) (lf 13086818320) (lf 1253401) (lf 1253401)) (node (lf 1405189058262794264) (lf 1117015860944044048) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555702301) (lf 116553870311496) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 765702099828031524) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 981891932693938220) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 981870486714122268) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 9298140911126400680014) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 1044949469739221040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061861) (lf 1135020368882270286) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192721) (lf 1008900880974053420) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 127550328922160) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1071952929991475342) (lf 12482723856) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150809) (lf 14630469704) (lf 14430150809) (lf 14430150809)) (node (lf 2023543) (lf 846753699786522636) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 13087473688) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 113259898847256) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890928797) (lf 981902372551442504) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067049149) (lf 882808892063973412) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269903) (lf 1080971124630487086) (lf 1269903) (lf 1269903)) (node (lf 1477237857751474246) (lf 8265123215508996046876) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 15369543845) (lf 9150593984532266614870) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 936856487249707068) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92369178378372) (lf 3490125) (lf 92369178378372) (lf 92369178378372)) (node (lf 58827026571307) (lf 1080987068958376032) (lf 58827026571307) (lf 58827026571307)) (node (lf 102158438020455122562727954) (lf 9298167914032467279916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209296) (lf 122609104093258) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161436819) (lf 3408249) (lf 14161436819) (lf 14161436819)) (node (lf 11289920813158002606098) (lf 954865381221548048) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626206978131) (lf 123159127523406) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528306077753) (lf 1044942875085570060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 107212853313564) (lf 15944730714125) (lf 15944730714125)) (node (lf 1423205656064000028) (lf 8855401009271242670104) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1827031) (lf 1117005965339246668) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 8560118003799113007142) (lf 974959) (lf 974959))) (node (node (lf 1319065) (lf 16107462768) (lf 1319065) (lf 1319065)) (node (lf 981897982089117834) (lf 136350717116456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642313) (lf 122608700981260) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 990906280384888912) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1135014320964337722) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 113813078204559) (lf 8264925065921484406828) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664621449384) (lf 1004423673115541524) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 42333143965709) (lf 3539285) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124898317) (lf 85766739034128) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916741) (lf 8265069182209072152622) (lf 14295916741) (lf 14295916741)) (node (lf 16577880275) (lf 1004423676739420234) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 1335363) (lf 3691192343) (lf 3691192343)) (node (lf 828762948696850582) (lf 1008919572671741968) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057755) (lf 138554572243056) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 936856484565352468) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 819749701120606252) (lf 103914654638221) (lf 103914654638221)) (node (lf 17181376672) (lf 10469605404) (lf 17181376672) (lf 17181376672)) (node (lf 1892581) (lf 1135039055815114828) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 107764756480048) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1155205) (lf 3506487) (lf 1155205) (lf 1155205)) (node (lf 6715398561535624495238) (lf 123156241842252) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192783) (lf 8264961094718503436332) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517093) (lf 1004418176765280294) (lf 16980517093) (lf 16980517093))) (node (node (lf 5301739535) (lf 3408225) (lf 5301739535) (lf 5301739535)) (node (lf 26941189349415) (lf 963864884028997648) (lf 26941189349415) (lf 26941189349415)) (node (lf 47834326425623) (lf 12482871354) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641320661) (lf 7674584201973245181964) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1261038684137005078) (lf 116559171977232) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 136901614297257) (lf 85772107743256) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718556701) (lf 131948912148552) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 7674611236765148987428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 1135014320024813612) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 954848888547278876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 8265105231896812109908) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 936856486578618418) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3375433) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 1080980471888609364) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 131956429430990) (lf 8043708252224643252268) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194347) (lf 1004423675128807474) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 26941189333009) (lf 14227767312) (lf 26941189333009) (lf 26941189333009)) (node (lf 16711950549) (lf 16912449608) (lf 16711950549) (lf 16711950549)) (node (lf 16712130803) (lf 1044912086343614476) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 954852741401444376) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393243) (lf 131951596797976) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008927827197329564) (lf 1008926169741606984) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050813) (lf 936856485639094308) (lf 17249050813) (lf 17249050813))) (node (node (lf 1826959) (lf 12483584058) (lf 1826959) (lf 1826959)) (node (lf 58829174317131) (lf 7822194198753371848744) (lf 58829174317131) (lf 58829174317131)) (node (lf 6912794663) (lf 9150593986731289870426) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 8560226102284798001212) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2885787659) (lf 3440975) (lf 2885787659) (lf 2885787659)) (node (lf 96218878664843) (lf 1117024662070427760) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361361107) (lf 11677532206) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161131920359472) (lf 115461875032146) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1089973376620322978) (lf 113254932742160) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733439179) (lf 123159530176596) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 8117477196528920117260) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 981891931620196380) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399599773) (lf 92369446043676) (lf 103916399599773) (lf 103916399599773)) (node (lf 12986944728738600452128) (lf 1008922871206674508) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105591) (lf 8560226090190170095654) (lf 2105591) (lf 2105591))) (node (node (lf 303139) (lf 16644333688) (lf 303139) (lf 303139)) (node (lf 51132727140427) (lf 1008898681950765096) (lf 51132727140427) (lf 51132727140427)) (node (lf 108807751488355205487820840) (lf 945832893937762316) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490079) (lf 1044950575425060946) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 116561319460936) (lf 30239724216359) (lf 30239724216359)) (node (lf 8191291231262545068174) (lf 102266124582956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958123) (lf 1004393987374891044) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017446539126980612) (lf 3473751) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 1008892084880637968) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470319301) (lf 102266795671606) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 1004423677276291154) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893319) (lf 107213926793232) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 1080980466318344208) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398294557) (lf 954863182198439990) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255332411) (lf 1098986071150985236) (lf 8255332411) (lf 8255332411))) (node (node (lf 121508719730837) (lf 107213927022636) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 119857237147676) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 8265096221399022469198) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 111063828348976) (lf 2105597) (lf 2105597)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 138551552344140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843418185) (lf 954857684640268332) (lf 62127843418185) (lf 62127843418185)) (node (lf 138554573144292) (lf 122608701227050) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 11745222791) (lf 3514795) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943849737030778894) (lf 1135001672419213328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16577650899) (lf 119859250413626) (lf 16577650899) (lf 16577650899)) (node (lf 136905641205973) (lf 747674507178983436) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10805780629) (lf 123156241842192) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628641944) (lf 774702703623634968) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 105181121531399715726983196) (lf 963883575726948424) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792889672658288700) (lf 936838887815643172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 878304193596047406) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 1080949679992700956) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 8855446078252865290324) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 909834889216999480) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 1080981571400237142) (lf 128105521160359) (lf 128105521160359)) (node (lf 131956429430990) (lf 9150539918246993887276) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943823) (lf 107764756766780) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3506545) (lf 5570453523) (lf 5570453523)) (node (lf 62125695672361) (lf 16107044880) (lf 62125695672361) (lf 62125695672361)) (node (lf 136354475983060) (lf 14630469708) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577880279) (lf 882806691430072332) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 878297595318222876) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486450858) (lf 1008889885857742872) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1135030266232471708) (lf 1135030259721961544) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980353213) (lf 8117504231320823922724) (lf 16980353213) (lf 16980353213))) (node (node (lf 2214830097) (lf 622659) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 783718698971414568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257831) (lf 122606687084582) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 990900782826750022) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597722763) (lf 3211601) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 819738698689216528) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 117659421818926) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175145169) (lf 127556503011423) (lf 16175145169) (lf 16175145169))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 123151745351696) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 119861129461846) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 9002947933666353479692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127537679366701088780) (lf 774711505823563816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091053) (lf 6715389547731715719196) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 981902372551442508) (lf 15101305041) (lf 15101305041)) (node (lf 2056431) (lf 1044928579018031146) (lf 2056431) (lf 2056431))) (node (node (lf 1351843) (lf 16913031292) (lf 1351843) (lf 1351843)) (node (lf 12249052440094493458444) (lf 1008898681950797864) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 108807751488355205353373736) (lf 1004392886789505044) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227941) (lf 1099005865581510760) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3326257) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 123158389325896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 116559775957036) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 990882084351082532) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771370446980) (lf 3391835) (lf 85771370446980) (lf 85771370446980)) (node (lf 103915460059277) (lf 11274616848) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832803989) (lf 116560447045686) (lf 14832803989) (lf 14832803989)) (node (lf 68727597867109) (lf 882786900220477452) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159239) (lf 548880) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 1135024762163740688) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767885) (lf 8265069188806141919290) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599019) (lf 747687701318516772) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939732) (lf 954857689941966892) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125358554259650) (lf 138548935098396) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892515) (lf 9150548944137946316878) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 127556503011376) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221666949) (lf 3326269) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 1008919577168183374) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843418129) (lf 1116987273641525292) (lf 62127843418129) (lf 62127843418129)) (node (lf 138554170441900) (lf 13154115632) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 26939175854093) (lf 3342691) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218677297294) (lf 1008901980485435408) (lf 96218677297294) (lf 96218677297294)) (node (lf 16577650839) (lf 138550948364346) (lf 16577650839) (lf 16577650839)) (node (lf 1135043461982863572) (lf 882798994848563212) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12416393365) (lf 878287699444989976) (lf 12416393365) (lf 12416393365)) (node (lf 94902964506261946789871642) (lf 100065759117336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766869) (lf 981901273039798344) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599029) (lf 6936804524210208047140) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319063) (lf 954870335063883822) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 8265096193911231774748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876165) (lf 8265123247394833252438) (lf 1876165) (lf 1876165)) (node (lf 3440913) (lf 8117504242315940200504) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11342651525) (lf 3342667) (lf 11342651525) (lf 11342651525)) (node (lf 15637881001) (lf 1080983768276009050) (lf 15637881001) (lf 15637881001)) (node (lf 63228026216531) (lf 8265123224305089069100) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 1004423675799896124) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126824) (lf 100060658843664) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136354475983000) (lf 16912449612) (lf 136354475983000) (lf 136354475983000)) (node (lf 16577650871) (lf 909834886264209420) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 13087506460) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 981868287690899480) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 963883575726948428) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 828753594659766310) (lf 1056879) (lf 1056879))) (node (node (lf 6509830161) (lf 14362894422) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 11274911784) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 1004384090159480844) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 990902981850005578) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476787339) (lf 3162451) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 963853888912556048) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056095482002) (lf 138550143057966) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 1004413780866187334) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670533) (lf 3539325) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 113254932774928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 123159932829786) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283577) (lf 765693303735009300) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736230924) (lf 13087604776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 8264916049926136627228) (lf 516151) (lf 516151)) (node (lf 15101206689) (lf 1008926169741606988) (lf 15101206689) (lf 15101206689)) (node (lf 1958111) (lf 7674692304856976687146) (lf 1958111) (lf 1958111))) (node (node (lf 55528357437477) (lf 963877534855512118) (lf 55528357437477) (lf 55528357437477)) (node (lf 100949364644900102929465358) (lf 8855364989270316662824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789388457) (lf 1004406080929234964) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 8560235120479169036368) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1106053) (lf 3424553) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 927848738104918074) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405666967751) (lf 783720897994670124) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080992019110461608) (lf 1004417076045676564) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1155085) (lf 3342675) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 774704900767711248) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045589) (lf 954858784151928878) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 1099000917913403462) (lf 16846332147) (lf 16846332147))) (node (node (lf 954848892909928580) (lf 3473791) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 136347495530512) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 136354475212896) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 882806691966943252) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730843) (lf 878297596391964716) (lf 121508719730843) (lf 121508719730843)) (node (lf 17181409464) (lf 100066027552796) (lf 17181409464) (lf 17181409464)) (node (lf 942183) (lf 1117015860944044108) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 107764488011824) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 117660831105100) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750412361) (lf 136350985551916) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980517099) (lf 107763280371750) (lf 16980517099) (lf 16980517099))) (node (node (lf 1171471) (lf 3342685) (lf 1171471) (lf 1171471)) (node (lf 12684992653) (lf 94562832187408) (lf 12684992653) (lf 12684992653)) (node (lf 9003002017000365523092) (lf 136351656640566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798484) (lf 6789140486433576091660) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330428900450345598996) (lf 13086851088) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416639145) (lf 1135030259721961488) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 117653516157000) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 6789167521225479897124) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 1008900885470511148) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 1008892084880998428) (lf 47834058006599) (lf 47834058006599)) (node (lf 1597603) (lf 8855446074954330406990) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 1098992666072973360) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9666409167489918418951) (lf 3260743) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 57727649128485) (lf 981901280086278228) (lf 57727649128485) (lf 57727649128485)) (node (lf 101553901350691461298487368) (lf 1135001672419475500) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211023) (lf 107764085678130) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907429036952849072140) (lf 3342697) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 26941189365801) (lf 589840) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950551) (lf 15033172040) (lf 16711950551) (lf 16711950551)) (node (lf 8121147479) (lf 107761535156236) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378259) (lf 89620398833688) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393267) (lf 116558433779736) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218653) (lf 1008923970718318664) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050869) (lf 7674692301558441803812) (lf 17249050869) (lf 17249050869))) (node (node (lf 1826971) (lf 1135014320159031342) (lf 1826971) (lf 1826971)) (node (lf 180326886932553) (lf 9298140883638609985564) (lf 180326886932553) (lf 180326886932553)) (node (lf 1892455) (lf 9298167937122211463254) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 990899682778251324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11275534470) (lf 3539277) (lf 11275534470) (lf 11275534470)) (node (lf 90068884478223274941366282) (lf 1117015865977405536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222074355730) (lf 9298239971626505338924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577312605488242360368) (lf 114362363281471) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 11289920815357025861650) (lf 1080966172666970128) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072694859) (lf 131955220676686) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515496) (lf 1098986070614114316) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143888187405) (lf 927848736091652124) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 8265123213309972791320) (lf 12685107373) (lf 12685107373)) (node (lf 1827023) (lf 1135020364117164108) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 936856485773312038) (lf 974943) (lf 974943))) (node (node (lf 15100813465) (lf 16107044931) (lf 15100813465) (lf 15100813465)) (node (lf 1053955576127045770) (lf 138549740404776) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 1004411577950584844) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 1044949475913433168) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 13086851144) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405532717199) (lf 8855220876281263800364) (lf 131405532717199) (lf 131405532717199)) (node (lf 1925227) (lf 1044916484390510612) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538393350181) (lf 85767007469584) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443416787) (lf 9150512897748741242926) (lf 16443416787) (lf 16443416787)) (node (lf 16577880243) (lf 1044946171204460618) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 107212852920336) (lf 5838675991) (lf 5838675991)) (node (lf 1107986675685277862) (lf 963886874261880848) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555816989) (lf 138555109113976) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615723) (lf 945863683820109844) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719763613) (lf 878301994438541356) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 113260167282716) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1135043453861691468) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 936852081955274800) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1220741) (lf 3522871) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447522) (lf 123158389325900) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412305) (lf 9150404810258172526636) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175112365) (lf 1099000915765919782) (lf 16175112365) (lf 16175112365))) (node (node (lf 5301985295) (lf 3440993) (lf 5301985295) (lf 5301985295)) (node (lf 61026184060971) (lf 1008900880973791248) (lf 61026184060971) (lf 61026184060971)) (node (lf 12618104422856248672278) (lf 113262180548666) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576213) (lf 8560027917512914272268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416393367) (lf 116561319460880) (lf 12416393367) (lf 12416393367)) (node (lf 12416524441) (lf 702645109854011416) (lf 12416524441) (lf 12416524441)) (node (lf 68725718491165) (lf 136347495530568) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 828752495148138532) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 11678277678) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 963856087936237596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 8855401042256591503444) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 945863685833375794) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3424585) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 1117009266760155220) (lf 101716168335525) (lf 101716168335525)) (node (lf 15034097870) (lf 9150512896649229615148) (lf 15034097870) (lf 15034097870)) (node (lf 16175194343) (lf 107764488331320) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3441009) (lf 3422724115) (lf 3422724115)) (node (lf 62125695688745) (lf 14362001424) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101239449) (lf 13825065036) (lf 15101239449) (lf 15101239449)) (node (lf 16712130791) (lf 1098955282677366796) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957988797898440714) (lf 1135014318682636312) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816351084699) (lf 136349643374616) (lf 102816351084699) (lf 102816351084699)) (node (lf 9298167940976811344028) (lf 1080983764853276744) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549853) (lf 990899681167638564) (lf 16980549853) (lf 16980549853))) (node (node (lf 999887088542466190) (lf 13087752250) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 58829979623499) (lf 8855211866882985787432) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040927463) (lf 9150666044325327929434) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 9002947960054632546364) (lf 3408153) (lf 3408153)))) (node (node (node (lf 5033271307) (lf 3457359) (lf 5033271307) (lf 5033271307)) (node (lf 129204361732267) (lf 702645106632753168) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410819158163) (lf 11677564974) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194345) (lf 122609640964178) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1089971177395601554) (lf 116553870278672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139091) (lf 131955623329876) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130805) (lf 7748569336651822268428) (lf 16712130805) (lf 16712130805))) (node (node (lf 51131384569877) (lf 1008913529384468508) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021037) (lf 756690504405811228) (lf 139100906021037) (lf 139100906021037)) (node (lf 12987084341976450695200) (lf 1080980466318344268) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 846770192460939306) (lf 2105583) (lf 2105583))) (node (node (lf 319523) (lf 16643981379) (lf 319523) (lf 319523)) (node (lf 44535388921869) (lf 1080956277062434856) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807456308923179341512744) (lf 990868890211549196) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522847) (lf 1098993770953605202) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 117660831105096) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092566125297806) (lf 11543314476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056427) (lf 107763146154020) (lf 2056427) (lf 2056427))) (node (node (lf 81000834017453136196747268) (lf 3490135) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068316684945203691532) (lf 1116978477548142608) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 134704470319253) (lf 12214403126) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 1044956066809110620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 107214061027344) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 981902372551442448) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 102259682246714) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255266875) (lf 8117504222524730900500) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730829) (lf 107213927055404) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 123155772080156) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 8043744299713359953998) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 114362363281456) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 954876383787122766) (lf 1384489) (lf 1384489)) (node (lf 44535388905489) (lf 981879282807144492) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135039063198040236) (lf 1004413778987139114) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 13892706439) (lf 3539297) (lf 13892706439) (lf 13892706439)) (node (lf 96218744414351) (lf 11677319184) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134423) (lf 123157785346106) (lf 14430134423) (lf 14430134423)) (node (lf 139104664461525) (lf 765688905688498188) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10805780629) (lf 123158389325840) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 95667712540696) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 1008919572671742024) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227422780) (lf 1044925280483147812) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 778263) (lf 107214061240366) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 1116978477548535836) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241477) (lf 9150593983432754987092) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 936856486981271608) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 15637749927) (lf 1135024766928781398) (lf 15637749927) (lf 15637749927)) (node (lf 16107962577) (lf 9298113870836938735660) (lf 16107962577) (lf 16107962577)) (node (lf 16040943791) (lf 1004411581171810364) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 16643981328) (lf 62125695672337) (lf 62125695672337)) (node (lf 123159665344664) (lf 15033172044) (lf 123159665344664) (lf 123159665344664)) (node (lf 16577880247) (lf 882808890453360652) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 10469269532) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486450842) (lf 1080947480969412632) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 1135039055815114824) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 8560226089090658467876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509830173) (lf 1597516) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 8855220874082240544808) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 122608834625599) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 1098987173883838534) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10403029131) (lf 3244369) (lf 10403029131) (lf 10403029131)) (node (lf 129205167055019) (lf 83567715745808) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 123156980039726) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952529) (lf 127558315704424) (lf 17248952529) (lf 17248952529))) (node (node (lf 86321931657349) (lf 3441021) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796951) (lf 131948912115728) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410684874907) (lf 123159664394326) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130745) (lf 8117513225325939146764) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736280084) (lf 878296496611885096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 774704902646890524) (lf 16980091037) (lf 16980091037)) (node (lf 17248821469) (lf 1008923970718318668) (lf 17248821469) (lf 17248821469)) (node (lf 2056415) (lf 1098971775351783466) (lf 2056415) (lf 2056415))) (node (node (lf 1368227) (lf 107214598144054) (lf 1368227) (lf 1368227)) (node (lf 1495245659191222284) (lf 1080956277062467624) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 136905372803303) (lf 1004393986301149204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 7674755370644922777670) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335443) (lf 3162419) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 131954482479176) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523156041) (lf 117659287601196) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943787) (lf 1004423674189283364) (lf 16040943787) (lf 16040943787))) (node (node (lf 94567463469188) (lf 3473755) (lf 94567463469188) (lf 94567463469188)) (node (lf 12684992683) (lf 1080956277062172688) (lf 12684992683) (lf 12684992683)) (node (lf 16443416773) (lf 117659958689846) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867093) (lf 7674512144379207122956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 1597456) (lf 14429642887) (lf 14429642887)) (node (lf 66524279021593) (lf 1008926169741606928) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057749) (lf 8265105217603160948794) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 6789149506826970382372) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939724) (lf 954870334929666092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 116561454579844) (lf 837755297698627612) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990891) (lf 9298122896727891165262) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 134153572876336) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 1008919579315667022) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192777) (lf 927836086473424940) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554573095084) (lf 14966882352) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 26940249612301) (lf 3178857) (lf 26940249612301) (lf 26940249612301)) (node (lf 130853629149350) (lf 1080959575597105168) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076798001593970114710) (lf 622664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117027414004498644) (lf 7674611223571009454092) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1319065) (lf 774708756306296856) (lf 1319065) (lf 1319065)) (node (lf 94905178124558541550665754) (lf 102264782405656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733455517) (lf 1008922871206674504) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245757) (lf 882806693040685092) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319055) (lf 963877534318641198) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 9298113862040845713436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876133) (lf 8855419057754612645974) (lf 1876133) (lf 1876133)) (node (lf 3457297) (lf 8560226100085774745656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92369178378372) (lf 3391821) (lf 92369178378372) (lf 92369178378372)) (node (lf 1044936279962468516) (lf 1080983770423492698) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438020456222141603906) (lf 9298140892434703007788) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 108864805265478) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 3342709) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914660876304) (lf 1008906378532012048) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136354475966616) (lf 116562057658446) (lf 136354475966616) (lf 136354475966616)) (node (lf 9150697582724241866934) (lf 936856484028481548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698373275) (lf 878301993364799516) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 1080947480969445400) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 981897974504865868) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 107763279986726) (lf 1056863) (lf 1056863))) (node (node (lf 10805813401) (lf 14631329882) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 116559507521576) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 738667311078342668) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 1044946177378549834) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624270987) (lf 3195219) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 981868287690473488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 6863008546213539004462) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 936857580520210502) (lf 7852679219) (lf 7852679219))) (node (node (lf 702645114753925252) (lf 3359103) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957927) (lf 116553870311440) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 131956025983066) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114409) (lf 846758097833033748) (lf 16712114409) (lf 16712114409))) (node (node (lf 86322065875085) (lf 107213658619944) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 9297933718055750565916) (lf 516143) (lf 516143)) (node (lf 9445746397716005126304) (lf 1080983764853276748) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1153058960071049438) (lf 936856486041747498) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10773096719422698307588) (lf 1008913531129298998) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929432590) (lf 8265123222106065813544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835899561) (lf 107762072412180) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211559) (lf 8560280156475442823248) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 981891933633462330) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912858267791) (lf 7822203208151649861676) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117020816129425576) (lf 1004418175557320724) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 42332338626565) (lf 3391829) (lf 42332338626565) (lf 42332338626565)) (node (lf 33538124898341) (lf 783712100156669968) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262509879316) (lf 981880382318805038) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 1004417079669555274) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848893111279748) (lf 3506559) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 100617327796375) (lf 138546787221520) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 138553498501216) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712016057) (lf 7674692292762348781588) (lf 16712016057) (lf 16712016057))) (node (node (lf 88521223348365) (lf 11544059948) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750106329248) (lf 102265050841116) (lf 140750106329248) (lf 140750106329248)) (node (lf 942187) (lf 1135030259721961548) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 936849882931986480) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 119857706909772) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434569) (lf 138550008840236) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175161517) (lf 122608701194278) (lf 16175161517) (lf 16175161517))) (node (node (lf 1140973575) (lf 3318163) (lf 1140973575) (lf 1140973575)) (node (lf 846771849111306380) (lf 94563100622864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 138550679928886) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566740) (lf 6936714439023520940044) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1261025489527685140) (lf 113260637044752) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416639129) (lf 1117024657037197328) (lf 12416639129) (lf 12416639129)) (node (lf 68725718556749) (lf 119852807848008) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 6936741473815424745508) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 1008913530458210348) (lf 270351) (lf 270351)) (node (lf 56630687899719) (lf 1134992876326420508) (lf 56630687899719) (lf 56630687899719)) (node (lf 8929278100447367282850) (lf 9298167932724164952142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 1099005860212703280) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1171591) (lf 3293511) (lf 1171591) (lf 1171591)) (node (lf 57728185999397) (lf 1008922875703066708) (lf 57728185999397) (lf 57728185999397)) (node (lf 101553901350691461298454544) (lf 7822347323339725979692) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584210991) (lf 122608701292594) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389090458612408334) (lf 3285391) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 26941189365777) (lf 622608) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101255833) (lf 16107044936) (lf 15101255833) (lf 15101255833)) (node (lf 8121147447) (lf 936825693676109836) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 107212584878104) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 117657945423896) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053717661) (lf 1117010363385823304) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 891820489365307428) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237135) (lf 12215148598) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 6420241649148895789096) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 9150666042126304673878) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 1044942878306795580) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11275534468) (lf 3359055) (lf 11275534468) (lf 11275534468)) (node (lf 90068884532266470469812234) (lf 1135030262339436640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953392339) (lf 100067235512366) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323012656) (lf 114362363404368) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213631667) (lf 1135009369000722448) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 136353267253326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 8117459182130410602508) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129505521685) (lf 954870333855924252) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107357) (lf 6346436651858344083484) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 963886874261880908) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 990899681301856294) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1843361) (lf 16107724912) (lf 1843361) (lf 1843361)) (node (lf 1053962173196812426) (lf 837761894768394280) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129453998121) (lf 1004413776973873164) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 1098992671441977424) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 113262784528456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131405532684431) (lf 9297942734051098345516) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255266891) (lf 1098959680724000788) (lf 8255266891) (lf 8255266891))) (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 954848888546885648) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916693) (lf 9150666020136072118318) (lf 14295916693) (lf 14295916693)) (node (lf 16846315731) (lf 1004418179583852624) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 107213658325008) (lf 5838921751) (lf 5838921751)) (node (lf 1107986675685277846) (lf 981901273039798288) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398294605) (lf 1008906378532159542) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615707) (lf 990899680093896724) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 878304193461829676) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 116558702215196) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 7896161339924160348238) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 990895278289027120) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1351813) (lf 3277113) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 131952334995532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434513) (lf 9297978762848117375020) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980517037) (lf 1004406082405629994) (lf 16980517037) (lf 16980517037))) (node (node (lf 11745222795) (lf 3473761) (lf 11745222795) (lf 11745222795)) (node (lf 61026184060967) (lf 1080958476085461008) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248573974) (lf 116560715481146) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028069) (lf 9002749775282748817420) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1253527) (lf 117660831105040) (lf 1253527) (lf 1253527)) (node (lf 16711622825) (lf 8855139800492854706200) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715726983244) (lf 138546787221576) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727329235005) (lf 846766893926055972) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221199) (lf 13087653934) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 981870486714155036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 8265123246295321624660) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 7674692312553558081592) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 11342766245) (lf 1135023667417153620) (lf 11342766245) (lf 11342766245)) (node (lf 16107839694) (lf 9298086849239174463532) (lf 16107839694) (lf 16107839694)) (node (lf 16175194319) (lf 122608701341752) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3457393) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688721) (lf 14630469648) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711852185) (lf 14227767372) (lf 16711852185) (lf 16711852185)) (node (lf 16712130775) (lf 882803392895139852) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 878296495806578716) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 138548666662936) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 1117012562409111624) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549821) (lf 1044942876696182820) (lf 16980549821) (lf 16980549821))) (node (node (lf 1318945) (lf 1597512) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 9297933724652820332584) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 9150666047623862812768) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 909835989533933638) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5033385995) (lf 3490127) (lf 5033385995) (lf 5033385995)) (node (lf 102815948431499) (lf 783709901133381648) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361377491) (lf 113261375242286) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194321) (lf 120959433171036) (lf 16175194321) (lf 16175194321))) (node (node (lf 86321931657363) (lf 3375485) (lf 86321931657363) (lf 86321931657363)) (node (lf 1089973376418857106) (lf 117653516124176) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139083) (lf 136353669906516) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554745) (lf 8117504218126684389388) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384569869) (lf 1080971123422527516) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 6420241642551826022428) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 1117009263874179148) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 107763548422186) (lf 2105567) (lf 2105567))) (node (node (lf 352291) (lf 16644595832) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 927833887450169384) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751456828358694338600) (lf 1004423672578670604) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178789) (lf 1044956072983199836) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 119859854393416) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125265038) (lf 11543347244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925323) (lf 122608701177892) (lf 1925323) (lf 1925323))) (node (node (lf 95118293049483) (lf 3539287) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915460059301) (lf 774711497837576208) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832804037) (lf 12214435894) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 1099000919389798492) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 286736) (lf 14429659287) (lf 14429659287)) (node (lf 31339772715033) (lf 1008923970718318608) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398229021) (lf 1080966172667084858) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 8560226080294565445652) (lf 8255135803) (lf 8255135803))) (node (node (lf 6936696433977169445004) (lf 927836092177694764) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 131951865233436) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 8265105228598277226574) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 115461874925616) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 963883583041880142) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192781) (lf 1008900880974020652) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957100675244) (lf 1004418177033715754) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 13892968591) (lf 3162467) (lf 13892968591) (lf 13892968591)) (node (lf 131403384971431) (lf 819750793317302288) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 131953878499386) (lf 16577650887) (lf 16577650887)) (node (lf 9298276040563618513108) (lf 6789167508031340363788) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416393365) (lf 131952334995472) (lf 12416393365) (lf 12416393365)) (node (lf 67624059232299) (lf 783709902878392344) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218715) (lf 1135020364117164104) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050675216444) (lf 1098968476816900132) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 86441664369572614215221262) (lf 107214061273134) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 1134992876326453276) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241445) (lf 9298167936022699835476) (lf 15638241445) (lf 15638241445)) (node (lf 3326221) (lf 990899682509815864) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 12416524453) (lf 1008926174237950042) (lf 12416524453) (lf 12416524453)) (node (lf 1728595) (lf 8265105209906579554348) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1004413780195098684) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 62125695639569) (lf 16912449552) (lf 62125695639569) (lf 62125695639569)) (node (lf 1117015867253227672) (lf 16107044940) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577781975) (lf 7674692288364302270476) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 10940022812) (lf 14698111123) (lf 14698111123)) (node (lf 1126003273486385306) (lf 927825091357147160) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 794719) (lf 1135043453861691464) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 9002947946860493013028) (lf 1056891) (lf 1056891))) (node (node (lf 2214797329) (lf 13826023502) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233316286277107722) (lf 102265856147496) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911015) (lf 122609103093823) (lf 16040911015) (lf 16040911015)) (node (lf 3326235) (lf 936859786321461322) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11476770955) (lf 3293521) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 83567984181264) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929188018558074372242) (lf 131953073193006) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731804368) (lf 134153572876383) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117108525703317) (lf 3473789) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 136347495497744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 131955757547606) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283625) (lf 738671705970737172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280076) (lf 878297596123529256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429847708) (lf 774704902915325980) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15101304993) (lf 1117010363385823308) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 882803394908405802) (lf 2023663) (lf 2023663))) (node (node (lf 1400995) (lf 927848737836482614) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 1134999473396219944) (lf 1695823) (lf 1695823)) (node (lf 132506789404841) (lf 1004396185324437524) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309861) (lf 8117513257211776352326) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597587) (lf 3277107) (lf 1597587) (lf 1597587)) (node (lf 96218610196615) (lf 138551552344136) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412365) (lf 119858310889516) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250187) (lf 91265840840742) (lf 16846250187) (lf 16846250187))) (node (node (lf 94568470126730) (lf 3490139) (lf 94568470126730) (lf 94568470126730)) (node (lf 11611234445) (lf 783720896249823248) (lf 11611234445) (lf 11611234445)) (node (lf 14295802005) (lf 119858981978166) (lf 14295802005) (lf 14295802005)) (node (lf 13724936103172250681444) (lf 6125057699778824273932) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429905047) (lf 107214597963792) (lf 14429905047) (lf 14429905047)) (node (lf 1405154423445192728) (lf 1080983764853276688) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555767837) (lf 9150666026733141884986) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 7674593222366639472676) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414155484147122316) (lf 963864889196724268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125357547602052) (lf 85767007830044) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925315) (lf 8265123242996786741326) (lf 1925315) (lf 1925315)) (node (lf 2105569) (lf 945870276460675120) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128487) (lf 1080977171206242382) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750363153) (lf 954857684640301100) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 122608834625584) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 3211625) (lf 44533509398541) (lf 44533509398541)) (node (lf 130853629149326) (lf 1116988373152940048) (lf 130853629149326) (lf 130853629149326)) (node (lf 15101255893) (lf 13825065032) (lf 15101255893) (lf 15101255893)) (node (lf 1135041812513980628) (lf 801717702841729036) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12416458905) (lf 878296495538143256) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 10201137176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 1080980466318344264) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599005) (lf 7674674287159932289060) (lf 16980599005) (lf 16980599005))) (node (node (lf 1826977) (lf 981891932828155950) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 8043744272225569259548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 9150566962934502342742) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 891820490975920188) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10201645188) (lf 3440973) (lf 10201645188) (lf 10201645188)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 8855446056262632734764) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856913457) (lf 122608835657798) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1080963973643681808) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 117661569302606) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 945863683283238924) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1134990677303197720) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 1008919572671742028) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 936839987327270950) (lf 1007727) (lf 1007727))) (node (node (lf 1319069) (lf 15033983072) (lf 1319069) (lf 1319069)) (node (lf 129206509461643) (lf 123156577386536) (lf 129206509461643) (lf 129206509461643)) (node (lf 9076870068535266164902) (lf 1004393985764278284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 1098989372907094090) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476885643) (lf 3227987) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 1008889885857349648) (lf 1417261) (lf 1417261)) (node (lf 64327672045651) (lf 819750794793762862) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332403) (lf 1004417079401119814) (lf 8255332403) (lf 8255332403))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 119852807847952) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 136354072559706) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114361) (lf 107762072027156) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186389) (lf 927848736896958504) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685090977) (lf 95667980976156) (lf 12685090977) (lf 12685090977)) (node (lf 843877) (lf 1117012562409111628) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 8117504234619358806058) (lf 2105473) (lf 2105473))) (node (node (lf 10773348923201055662114) (lf 1135014320695902262) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 114912858300615) (lf 8855446054063609479208) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803241) (lf 122608701046804) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260711) (lf 9003002014245277368400) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p28088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430a01ac1f3006903560ed80d4a137184484d5079872e41e283dc69320f5419e1cb9066a0c30de4830506f872e41ba1d7c38d075d41962b09064806f00dc81250278b6a409a80ec53f203921fe01d887e841b07cc106420983e6082220cc565083109e60fb827884ef07dc13b44fb8ac213ea1cec39307390e6e1c9839a87d30e5c1f443e3872e0f8a1f0c39707c11b060fc86c08827159420944118aca104220bc565082d08c60fa8230845b07d4116423383ea08ca13dc1f704f50ba60fc82e885db07e4176447b873211ea23ac39908e908ae0fa822a877b0e541de44bd8ac612f2175c1f905d50bbe0fc82ee84fb07dc13e43bb872a0eea1dbc395076d0ee61ca83b887cb0e5c1f243e7872e0f9a23cc39908f1140e2b0850289ff158427f44fd8ac213f2280c5610a0115f62af857c877f0e541df4473873211ca854c1f7215116962d290c0a10f077c843505583f24152814c037205140b60fa902ca1eb022c66c50f38b661ae2878c6510ced33be0738ceea1df04a4876c8ad0f9f239c3e750eb8ca20afa874c2bb016601723f2c7e5036d439e2cb86b8900b239c402489591662252414c8e71051439602781cca1c7126c03350e183c60e2286fc7c711b543762ed85d30e11436e312862b0b4d04060ad810085731df415c81cc877f015c2ee83bea1b302cc0578020814700342c880a2a0ef166400a822e9f1f04541874f03886e41da764cf031f1e05a47644477873211da869c4831fd13fae2418fea911f1e242ad90d308b2226444d88ff11e622a4447856d034a12b286bc5b10c0d43563c4851f218a075445a81750fc320fc3f050d382961c5c22c84e6a1a31c7c1a945718aae15c2867c5630abe134a866c5d30c0d432e326864b0b4d432608a830aa18f22b4472c8e711c943162ab81d50a3e15b223bc69301c611da82ec78f20ba42e42d350c3872e188c2d350c18b32005411850bf805e42f6025805c901720f440550bb809608c2239c5610ac611ca85cc5db0bae1df2171c1f105c542de1cc80d908ed42d638f8354a0bb1e3c82e50b38f260e1a858c39908ed42be016813900c542b61ca85d1077521867ea8fdf07f23f9a407c861101d42ae38f8356a153188c041827aa14f077c1c150a5857a428e32c86550b4d099e0f7806b04cd2ba65748b9f011230c2850c79f0715427e1f883ed1fb5362e6be8d8b0a16360a84ec6850d120d6284dc1ef00e2099a84cc5c10d71425e06780290906410437b80ea8f8f229c3e3420f863a1a8a01ac035041d42562dc874f0d71424e3a8909189321aea3e4c83d0f91423e2ca85970e5542362c6858f0e55405e2ee9016a1171e7c0f38386a1131e7c0f38388a10f0dd43c98388a10b191c33340d58aae1e2c221856e812f025c06a804f0041420e38d878d0ef91c0e1ca85650ac60efa379c6f30e061df2840c07104c941fe135826d07cd2076475881ca0fb169c3548632a0f7038c23d42f786f60bda2dbc5b7014541e603c83e2a0ef110c2158afaa0eb23fc40750738aae15bc0b9907191561f6e47987da8e371c6c38c85a68417143462040a383e6082a04fc09f000e028a117c1f5045d41be03c83e4a02f07d480b506d8f320ca41c5506b835e0312834c647059a19a2158c64704260ac20c3c565016e061a833c07907cd4196390846b09fd418e2d886170c6d22c645988b0a0c31c5c0a5833ca0bf1c9c82ec64b0ef9416e2b087290ef941663588754a0af079c1c550558d26038c17641a18d06169c36686bc833f067c0dc81a0a0a716b410143af8b96010c1d750518e3e1df2827c7530c71413612282810401412e0c98550a093062c04c47a98f52236435250478db6047c187485390a623ac3f750458ce219b43be50438906033c07650418b5e081281fc1d5036e15b43f188ff11511f1607686f78fea231c3e246eb8dd61bdc3be503d8e5a18a434f86790b4d40ee09590398dd240de3e988b311d140d60de81bb05821ddc18850338ca20b02083c37b02161b1c17c86e9104a23fc47041018e3a13fa033c10700120402032c067000a0192818c6010de240be380877ca0070e5c801502d8ba6094c18180530461400e311808307c910563938352830f196c20a417d8aca196c20c40d582fa061c04b81cd01aa07d404d802102fa061c80148038aca10523d6c7ad100540ae4008847914e211a464c7670cd223f4430c8ff1191210647588528f471e8c420485591a22182403c8eb100d210e4218854917f045c0e648818f5222023d2c7a5117d207e3d4881e90871e94421487f8726127c1ce439f8726170c1cf485790ae237c43f47fd91da1ff2814c3930b6a0e7a404c7fd11da2022813c49f07430e4c1d047fb91d61fea812c393073d408e0f9820ea04307642ab84390ade03243dec8af0c7b23443de411d8232047401046398c7a163431c501f82260444010501d8e3a055427f501b811a0fca80cc5b10ced405e02b8230a02b0d9c809c1df0711404641888ff11dd403e32384370f1615640ed856f201b22bc3d7c7af119e199a360c0d705d91aee360858f0d753ece7db83ef1f6508060f58200a0134024803900b1a52110c574500b887a109c6af5009a012360c581843f1a5540265858af59aa210e457a4b0b886210d420e8b0aa00f10cc21b84211a694016027900380a60732800c0330209) (ReplayFast.packedGroup 6 0x9d41ba912ea2231e7c8ac50f983b633262b890ed025524263c590f901a9225e44b87d5025509d656a8275120b332466c427584ea242468287911732455c6128ad5011219ac4828d0903ce44443a9857ca22345648508b4d062a0c948aa810b1949241613a89091a0a2e648ab8c2515aa022433582d5013e3b1c3c881d322b242845a68315064a329408589052221459e3e787ba92132b54484827515aa2e648ab8c250112074c1ad8cd90a460da465c814722cb05dc3ed88ab0ad5458e06491618f7a15c28afc717079213a28adc0ad07f9455e1b98274a20b14948ab42759a1a2e6413a8d05220a30948ad8ad4a2bb1ca4281515b8a4a1e14484808903aa0d6c23088ab115e1f6c31e8177035e03028acc1e3065a0e2a8abc1d508860b5404480d5224e22bc0d7863d0189441668682751a0a44145cc514f8c5a169a882c5250f0a075488290c2a25b1b2408784ae91eb1c44292878521f109d68968b990cd6336447a879b229e30941bb808f11a20c541968325169a32940858ad5013e455476382c718f2194480c86770c76094c13a82bca2ab07448a6d14d120b24143dd51539d563af41408ec6a29f23d45cc8d0d19b214b48a751518066026a8a7c66b06b623441b28315065a0c9465c8b4d194a051c0e8810b15aa022c0bb89050fb945362248ce70156030247ac79f11e9452e13482be91eb342431c8cd91a1a2e643c1852d0cd60d6c0f3838b06ca0c54196832519722d34652871103a2042c39a890511e9452639a91478fc223ea664c435199144b63358cd9225a34243cd841b11a2332420e8ce70c9e096c33b5145822a0c42335c66b221f1e748875143809608ba8a0ccb90e22336489fc7850a424452835d06b02ed44f62e9822ea2773b7489cc5bb073544de0eb810d025544d60f085450af944ce0aa8500a26317741de485190a223e2896c4331991449e0ea9126a2571914673511d83ba03dc0cc5117a22e199a465c15d0e521402431c0e702e919ae431866b06ea2e623dfc33f04be0afa335cbe31a12447466485e719b210cc1b98c25011e199446987bf15aa074c06446658cd61d6c332486399b233245f18d090866179c686912b0f0619ac4698863119623648968b99225f0dc431c512d9a1234343c1843306b614b439a871119720d9461283f5811e0fd2895c2d715a944a6017820ca24f0354892d07102ed448e2d98606a24301e4050511f82ee41c4230511d85a60dcc612511b8fb61f3288cc3150715445e8868570a22b43e4230511382820e2a888c41b2211443e032910120ad443645888d28f831f04063510b8cb60afa884d0f50191441e2c585950c75441645588d906b60d9465c91038e221cd2880c14100c943fe2da839a89cf1c3c27350fd81561eaa87dd0c321f31cd487bc8d91155425e3de80c6a10b202c3f350818fd622a283fc15519fd41f63d588a8a0e7077c1c5505d808e01240e650598b62180a82bc1e30715414e0db88b691ab031433387c18f822352826c64f082d4126007805c8b13231c2c450418156031a81fc64f0ced40f60178208a01f1494861490988723362483c651057920de41b88b481c7038c34982ee920b1f3c09549038c6240f2480c1f520b9025e019809691ff16e483e48fd8aae40fa479c509201d223e362888e91e30754839456d8f1215b2476c78321090ac616682b0820f0c6c08348eb83d6425a473c6112101237e1cb907e91a31e6c82b48b380524102453c1eb20a5227e0159048907f1e3482c456f8b5a41320fec1eb03f909960f7826487b30e3c1ec44618aae15ba1d5c38d07550be61bd82f8843707b410d421983da08621eac38f07a90bee1bd82fa85670df4159420383d6080a0ffc1eb03fd08160f5820485cb07c417242e183e20b821c8c39108c10eb61c683ac87630e341d8445d87221172232c39108c9117e1c8845e89d3156427443fb8aba0fea3ebc83f0fad20de41f8836905b20fc416480d907e20323eac83f0fa91f0641f87c0836f22cc0db47df91661f7a431c8b310c521be459886e90a322cc44f47bf91661efa41ec8b310a11f4e45987d2829b20f40a6483b907a20ea40dc83d10351fe641e87f88f6f20f43db4823907a208a001c8a7000521de45388768f6b229c3da4883914e220a022c8d10089233e46888ce90db2344436484f91a2213a444c8e7111122464738890909b239c42648d991e623c244dc8f31135221e479888690bb23cc42e483391e620ca3f5c8ff0fd51eae47f87aa913323fc44c488d91fe2232433c8ff10cd20c647f8830904b23fc41248c7918e2362451c8c7114520e64638838905f231c417487591be21d240bc8df102d21ce47688728fd323ac3f447a191d61e8243dc8eb10f51d9e4828766917724243b348b992021d9a45bc9070ecd1fb648187668fd723f43b34589917216223f4c8b70b111f9e45d8588836f1fac0db47e38fd206da3ebc7ed036d1ec63f381b68f571f8c0db414d8fae0532022c7b10089000e3d580028f4f1e9c00147a18f42000a1a0c37906810cee1bc833a867b0de419e433f86f20cfa273c55909cd12b62ad84ac895f156c25743fd8aba0ff2805c43320150f4e1c783d287af0e3c1eb43d1871e0f42231c39108c5430e2ab856c8ad3155c2b4456b8aae15aa080c561020142860f390a0a17707d485d50c183ee)) (q (ReplayFast.packedGroup 6 0x2ec09287b08fbb1f74092c7cf0249461e2dc86b8a283196c8a046218c4209ea8bfc44f0af91cd63878734a2fb00b402f5179a0ba017a8b7c3fb22db21b445750f7a18643dc3994c8d815602a4646515588f6129288ac7852229089e160821f044e0cca8a5d0d9058145261cc839709f9450605b82c0a26b1a2484a50fd821643f288dc6c905ed442e0c390a91209442600880fca1eb02cc02f507f921204aa686c10b0256051c4844d09a2aa21aa682c79f0af933fe3b4876d0a02339e0e1880297330c941c5876b0eda2e6266cd14702ed204641988109973051c388914902ed3296092911b02f524263e787b08f5f04ec033475f85aa110c3c280d5121222bc3af87ae98f3451c3994c2586f220c43d5833d02120b7c1874be3838614025a6c21d057a0aec3bb8b4c973308741608b4d838e0c4256ac36521e927ae1348905816e442a043c08715a923c60f0914091db00b482e802091bf417402e48d5a1ee430a043c905010d199e2c6859d0d7909d601785bd2045092e44d88aa84531e4489a408795aa09d446f90870e6218e413a81df07121dfc3988d09214e0c548448d05010e0b5c5f18325065a32945a6810b21f1021e13f827503be0e243b6877f0e62342484390891a0a45fc4768c7921ea32e4043808511aa0a7c15f40879a1a08a4763907f01aa22bc4678cd9010e199c322824b19cd237e56a822904ea2e6446f8d090f3a0e241c281bd13d6309447882d1058e2f8c63c86512066094c33b48f197322b546128089045223c24f5c2751a121e741c481e3169a06fc0dc8385211234142ab917f13d622b44548829221233fc63c90f522f933fe43383150f3a09d41be80a905962f8c1928ca502161eac0a4814719fe32e4394835505be415417b85030d861d8c1e3877d07f6193c6735109a2fe09d48448d0513d622bc31e910899df193c33549eba2e645e246fcb9915aa08a446f8c2501120b54478c09f1d8d237e13a90891a0a1e2c5cc917f13d631e446f82d717c623c404290f51972051c66c852301aa449c4548cef06be06cc68691710f262d341c2831521f143d68b78269071206e40de916c91e30b5c5f189eb18f209d48448d0522fe23c465c814719b2022c291912701aa0d7c4548d0d19de1e4c05280ab070a339c32d918691e345bc478906b837a0e22677c275211234142ab8379028e0d7c3d58d0d22e21e4c5a6838502160c9465248f1a2de09a41c282a7049a0aea46fcb9913d631e413a90891a0a1e2c8bf822921ea021466c852301aa3e84457863d018a02940d780ab11e2339c0c3906b0cb6343415f917111be2d3429d8ceea1eb08a45cc90f51d8d27ae13a90891a0a1e2c8bf8229059e452c1678f8d0f163b1c4f5816f01a94626446833f915215c20a8c147067d053e0a781510041461e12882c0867f0d7c19f5185821604aa895c63d0fc521a644d8868a157054c855422984ea422411448d5814a02dc89588d4845308a413a873108a9460e369877c93db0f244f4c64907f5201639183550d1b1a343be473183be19963ce83888c8700e481146418bde0d063d287f0849702dc32d82c104220afc12f878b22fe09d44f689e90a421c4406a88ad115222ac4578805105220c446c863d119e1cc43338665214e1d8c32086430b560c548c18be3018e092c0d7820506821fbc33e87e8a3070c54108821d065a32945a6810b05f146063b682c0a2ff09d40ed90891a0945ee7cc83ef1f2545d6393835691db1e2c476914b810a1eea476d0871a1a077c83f80d5115e233c476507f84ea1414285907f033927ae323900c8f7702a432388d4845308a413a9088845345d43dd8be319b22e64682852315aa022c0e982750f3a0e241c281bd037e078c5a6833322f631e4328903304520c143be89eb05a230948a5917d997227bc8bc5021915a21341e149ef83a645cc47ac35f11e927ae4f789eb20421e14686871921b545ee16580c922ef18f4457856aa2eb1eec5f18cd9173234142918ad5011609d4684845105ae1e2c83590211a1a45c45a647bb9a0a115466c8b990a462b540e9827513de27ac3ce915907120e145a681bd037e0c541928ca502161eec8bb8c790ca240cc108822122ea3434315871b0efa1b0c17c882b116215aa8bbc79d22b22d3413a8385064a0c541638c2522ee45e63178d0ca2ef32948bac10b0f0a43e23ddc79d22b22d3413a8385064a32940858315071206f40dc8cd91732148c56a808b0f7602a463c916b84a240ca3ddc37b0aae074c13a80c50f761ee431e88290f5622bc0a3917308c232e46868759216a0b7c17b506b8a46035445788cf0c7a22ac3ed878b011641ac16a82cf184a31e405b865b229632e41af916aa0d7074c83580c50cce0d841af80a5015218fc6128cb9229631e28b9c5250f0a11828b8c79321c145be13487690eda0d5c0e1914aa2db452c3b98356a2d714943888908a2d3051c19fc711067d4536281905506a945063cd857ca277186413b4ebd851e3af245fc563117d44be38881d9227d09d656a890504e919ae3ce867684eb2b548a0827503c244bc3cd8371184a19ac2be81950a863364046913a8cd719ac897879b22b22d344688325194a042c0eb827506e2309418a8cd9011a45328a0cad5228234128abc84f115d45060ed827506b60dd41b391411a19455644884aea25f) (ReplayFast.packedGroup 6 0x37ec6f94b798abe15842898b789bf7157c2b18df9827213526fbc6190c6937ce8ef8dfe96f3147c6bd43d79cea128470192c307ae124c6ff43d79c1602140df81c503320fbc2b08e0709c22de49628df30b5a0f5c6fd816f175d0f5e013829d1bee0f5c6fc4b798abe15845bc8c5b02de468c6fd874f18b94b163b781bf05420e22961c4a10b7209fc9619023007a37fa961cdf3051e37e291dc4e124754b0634480d705dd4afe3a79262a253095c89452bd8056017a3f6c8e50fd90eb602185cb075939d69488e74a57715942af844ca5730f842c691d08f4f22043d352b78abe158c26a52b58e12136a959d0c70dd14ac62479282a55f013438152ad82764aae38490cea3f3122c2b0856308ea11cc2c791f8a553158c2b29274a54f19dc31952a58b7600da951ccd51716143466952878abe1584943529b8e9a126494d52a18e9a157c2b084a30a914a7e2dd929d892e0e6a94dc55f0ac2152294cc5610aca020c31183e8a52f1d442a6439f807a0e7a940c5630ac24a0294ac76f037e0e2a949c5630ac235cc2858d7899e7158c2b08cf30a1a2e42948c5bb23a14a3e3c5844301aa44368868668a51b06942b8528b8c3218e41b4827aa5130ee41db80050b164092943c74d0a914a0e2b1856125054a163438472a507036423a5281873241ea93fc5bd225149f6150903c9bcb04e426d4ddf9bca0efc6ef527b8b7a190a93cc5610aca49de30b83e0a4eb01341dc5273988a310c2858c40a4e31e1439c526f8e5205741ab526d854a027a8bdd17b1d8949a60f18331071549760fa81f304b944c602b91308adb155c28e869d0ada431c37350518f1e414290bc33504f5202e02182188de719cc31985950c2a184c37992168fc7186493447c3852649723dbc7b701d9011602287e28f6f118c43d87c287af1844035828907ae216c40587b70ff2099404982cb040149ae1498204a4d30d0c13d52678ea6498a932c71d09f5498e30c829d0c75498630c8636a4bf1b5c2d3525d82d21f14102525b8c2e0f9292cc595045d495e31183e6a4ab0d04100525389ba49343ca877c827f04fc09881cca4a315240aa8552a49f15242a981550a05493626e86cf09a9492e17e8230a49303ac35183910246129c36f84d8a48f137c232519f8db6467a922c58d0b160ffc1dd9243801e0f921a8c26f02b20d42920c01701411ff63fe87f0a47f1e048d7521b8cfa486a91ec5af0cfa080c171881d0fdd48ee069868108c548e68fa88b6a46f16e435f51e38b72478a91ac2e51047208c3f3523389361eba918c59d0d6d48be3fd8218a45b003c04e51ef805647ba915c009002e026a90bc5b1242d48a637186a2a44f04e403252258282017a911c5c70782488633085eca43f171c2f64843809648421eac84307a948760c780a0a4371b7c3515219854e186413e52178ce61802842c611210a426a90ac5950c65484e2dc86b70b3a18ca908c02d241f04e402f520d821a466c81bd0370251482e30b906ea41316e43a686b6a40f1c24902c6e3010d480e2ce86b8a40300140088102a3ff01ac04951fd8ae611528fdc623010609f28fcc009074147de2708bae8f531ea43fa51f58aba02b40db51e1819a4782441c8830fed2bae5758b0b1a6a108c57951f38bba015c11951f18c2e419a8f7c05f23db003c04d43ab8b8e0eaa8f5c4b123d301341de469f8fea231c34f50df8d0e1ada813c6170c6516d62da91d0904300ec813420f8cfa033486f82e3104220743e388d7041e03aa86fc317063203ac86f86a2806b16f41518034a3cf15cc2a951e588fa0e6a800c1912001478e343874d0d7d478607586f7114d477e2df839aa3bb00a407586f70405476e25890b6a3b316fc24e839aa3af081435191d5918e1fd28e9c58f001208328e8c0312049473e33e86a28b8300bc2e0820ca39b0de438887eaa3972e24665835f195147260fb81f5057911c623884bca38f1e748ac468d8d221a328e2c5730899470e01481fc91e70b3c47951c18116074c0bb51bf8d5a1ad485151bd857e0b0413682210b4d1b9636286e4a2df06f440149e9815a27a2449c1db015645bc2b8475b8156224c446886d11520ff43ad91b4a377078c1c150f78f0a43da8dcc1470e220cf2682c1e71a093fe628483c9083e3fe28dbc371071146d60ed843f0ae146ce19791aaa2d30d841309168a363043436284aca35f14b465c51ad8ff21f9a8d5c799071532e61af8cb8a35315c48d2882d905a22d28d3c1d502921434892d1252185466618d9198a34b0c6c08586c705f12256362919b11d222c444a8571034a12b28d1c50b0a4a2de28d0c3790e2219143f5519f823e12f28cec70f2229466e36286e6a333042c8c840dd81c203740e6513f8e2244fa8cbc5e70785465623384da978b148429185091789464e29085230a362ef28c8c78919930764664518f800a003c050518d864a23428c5c1530399458629c857c9edb196c05b84169e5f3cbc76182891ed9446e087911aa25701dc855c61904f136161b790aa95d7107c21c843115d52c166c28b23164e10dc582507d82a642d26c2cd850872110c6c44d859b9e10ec6c2460b85a20224751460983a61e0c04587ba81f318242c5860a81e303c407c80208fbb44ac06247b183b64584063417180560262092c557021a41f42b840bb828e0de40e987dd02e2))) (q (q (ReplayFast.packedGroup 6 0x77c1c347bf8286070c3df47a783aa05d23d0c1d502ed170e3c4919a8b0b093493e44a38cfa0b8a24ac78903b246248d844758abe158c2b08bad177e14245e044738a162d7a22dc29f013900de2af8563006e116a1c7c6890d710d0601487c50405011624c854c806f0e3c8ec8e170052011401b92bb1cd20f041a08e3c88b70f5c2508df8879f0d0c187438f8b820e3a1e6c44b1d1d0f2e3c491a6877f093c030438fa522389a14dc25700c507b62108bf8839311f40f681c9005216b41c780450abe158c1df8e4f048e080c14d87f10f4a16b401b855f0aca17bc2f583c10cba468a1dfc55f0ac61bfc0a084d683db0724014838f08fa158c2b08e271cf2120c736839920f611d42398e470196165c1df928305e207b491e43bf9cf21dbc3bc85e10e12481472741c9871e0efc70b81c908fa158c2b08e271cda093423a91d308e5072623e81c90ac61de42b08e271cda0e6483d8473061e165c95643bf871e11f424084831cf24a1c738438f8b76479217ac8470fed0a6e36f84d282cb1bdc6ed4045a552011495d8e7e808b4aa41df8e551c7e19843b7841b0bc21dec33b8e2902ca01142ca80370b8238642d6829b048a0a346ef92891cf60e3c17a83d6871f0e3c0f585630ac215941e6858519ca33dc67e81ff079e116c8d643bfa55238fc330876f083617843bd867702ca01142ca8561077e06741eb8ddf079a128c94485851d0639ec2708cfc877f4aa40b28e290b8238643b7841b0bc21dec33b8e3f05eb00a433080370abe15946728d03084a0d0214dd2a902ca01142cb85e10b5a067414d8029052605a410287f70f8e03a40918e5f0f4e170a14dc5630ac2032c067847b0b0905969548e2d0ede1de42f08165240e388a0b2ce291c56397a053c5e90d45011602288db1bea388c957876f0ef2178472f85c30929024e24186a2808b4abc714804b077e00dc3bd81cb039215543bc81f105be374c711830f046208cc11a824f1c3238fc15f85ad253239ec1c78dd51c5a3a14066802904061fbc3fb881d0f6a38142c286810fd20b8c172829b05ea377c147806d0f420f2c04a8093028e0594053804485374a6473d838f05be07c403b8e51053620740f887e905ca183490b4e859c52093c70c85ad1c7e08d416f81f1006e17840ce83d71bbe0f3403b85850d0239440c7829b02e1394603b92991cf60e3c3ba81c51caa0d5414681ff0fde1fa4306829f04f53756711876f0ef2178434b92069ba74abc71492831baa374c70c4e498282018a6eace49019a0bc471482510096158c2b085ad005238fc1228203247a1fbc3fb8e2d103a1f1c6ea86790d021614942847b08fa0024075812300c52fee5ff842517f50d062d6824524420d041014e499c5242f41eb4df5a55e37d22e0c24f0b81236e2b1856511b51e9e2af8563093a1bfc26b40378b8e17242e280370f4e4abc7148e2b828200c47424dd585e20bf472480cd05c5374e714814104ae42fa1dfc5630aca37541df8dd29c4347541014df59c520944025924a9bb700a407548db9c920efc71045858ac6159471583bf1d0112569038e2c806f1dbc2af85630ef2178494b90cf2502171c9548e811ca237d424a8037019e172471185e1024603ac3e388db0b0a38b43d385c3893a170a2c2c57f0b0a48a22e1c76f0ef2477c95544958b8e172423e84830f4e477c7164037806e00a424a40378b92171c2f08ddb004a377c3d385c3006d433e2e485c70b8a07243bc830f1ca237d49508e29219e00a424a92ad849e42ea950c5c5255d433e72890cf0ede157c2b187790bc24a5e26d84d50e1212743d350cf9bea07243bc830f0b8e17242e2876f0bc2048c9548e291c9242ec11a824f092a478423e90cf0e12477c3d34e518272157c2b18e5109421352728c5e10ede157c2b187792569388e2b185651ca20efc7114ddf8ac615946ef528384a242ea6ffc8c50ff207fa670c59d0b1e18ea24ac5630aca37fa1e6c49525050f2e2b08565079a0f2c67052218b5a091491052898ac2159403c83e89bc70bb41ac4ddb833a378c01a8dda9bc700d443f8de29c0b123494248bb8fc222ea0ced279033937ee2258e04833b06746fd83d6a4770d6c1c44dfb89364a846fd51f9804e16b414782450401468e2258e68a10b034c17243ad87f20eb2719c5ad0401128e0c9855f0ac2128c94b4e138d8e1faa703c61904f537fe2e485c71c260efc70c43d7a52237fa0cec19d1c16380c1eb8dfe9beb158c2b285c90b8e37d41df8e0087af0fbc2b185610aca47e470384e107ae38046b98d5d074a349a1ebc5630aca4a220cec3d7033a127c6fd419da3460f5c73a855f0ac6398c73c819d0dbe1b8c9618e4e8f4f158c2b285c90b8e389c1df8e5e83db091471e419d9cf24ac4736847f0cf639d42d5806d0ede1de404387092552397c2e390bd1c4e07b4021819d1c8e1e9c0138e170d83095c93f419da17a389c0f6802d027602140df81c501ae03f40ce86c10b1e38cc84282e89c670e3c19a836b0686190c719508586560192360c0d7027603f471381ed071e0bbc360833506d60d0c19582091c6738cc70b828921091e9e1c7923b01a61e9a85ec02d026e3a1612890bc9c5b158c2b28e2d077e3a128d1d2ad23454b0e09d84daa55b127c73851a39ce200ec1ce4dfb8ede1de495692b69be70a3c72043d787ae) (ReplayFast.packedGroup 6 0x2adc2d4865b2012183c5694c0d8b1e2ae4091876d0eee0c9408d83850716017c0dd8009061e485c31c4c0398063a941408eb698070a3c1428f2495bb340c8cc8ca295b30a14754484d909a18e255fc5e32361198e3318ab982460192331c5b10b72198c0438ab78eda1ddc197870895470b2416a8abe8cc7198c56e484d8ea63032331c5b10b7a16ec55190a1064a18fc55b865b0cc611042138ac88cc7178c3c38663119a0f1642683c4956f178c84490a1062a18fc55b86c7235a106c8278d04956f300c16482d5156d2a8e8f18aa31572196c8048ad905aa30dc614d19918512b6656c919915e52a8e8f186df02462f5431f85e3154630ac1088abb04ba196c18a845320123d2c778828f1859478e3b6863f064a09741c5821d039e2aec6058ab9a3c60b2416a8ab8981710f49744abb95760b541678c0a95772aec1648aac9003200440552d1a10e18e2615c43d26012b7660a82d515892a8e9688aa305aa2b7421e81d925d12a8e5518c2b0882075c974530b8f0a147486153098c7a0302684cd0907f94c1e05592cca60b1d649144897821a225c471530382821c22980c1d923394bfe07284a4a5fb14a477048e3821a238a97dc10b05ed4be616f82f6a5ef1e2497a48e3874a1b1425748d991b2238a97ac1d923514bce3c58570a5e31e2c2b451ad8f0e46b2977c52901ce3c3a2c4c5890d494bb629b8500a5d706cc1fe52d18bc64b42974c5e323390d361a681cca5cf1b1c18d86e8a33b1e2c8ce8570a5cb149c39c4c6198aa148461f4c2da5ca30b4630810b0f163322972cc2125c746646085195a32a1372970c5cb07614b7e12d90a0a5bb047c18847fd90161ff40ff52dba5ae080296cc48b07394b5e3f9881705b54b568508454a5a70cbc04352d18f0e041a917d22f0fdd4b3e008805e97ab1db45ea9185202605c2966c1db0ae24b2e3de80c09017172c40552c985da0d525e6c82505f1068e0a48cd90e6905ee55e850082f305e40d1817a955f2f3455752c7835a05d2444c889097a115c24352c586f2051c3889052a5872abc5e692b5955e0b4c16b8aa0955f2abc5f050718a4a239c838817a981b113c6824bcd98460b445694aaf97920b5454d4a9795322a5c5e68aaf0596303287cc3bb01660aea1e7c22f00ae196c58542b78b1a162c3bb804b056e43e41e78232a5674abc16a9178a563129c26d4f2189ba136c24484bc847b092411e8f20991f323c1638b26a55f021c538831b158145e60438ca306362d2a81cc08715a22b3c1e58a88953f01d454f4bfb8062017a5ead18500562a7c8c2877b0056227c8bc4a9d809212f254cca9d05aa0b241698a98978f05741ac422f80ae08ba4f2cbfb17d927860298bc68cff1b1c81c901c8c1f0c543b6863f13ca021c4f08d0319ca4564192855703b61e240558b4b1946224c2b88bd506f6042c36388ad115220a43d587eb234a0bdc068860f0cfd15b6363856c97ab021c6818ce50f12076c21683fd22da15c255ec15d02aa0dda54ecbd5153a0b1455e4bd5858e0b445ea52ad80aa12e41de52ab95a60b1c63b52a18cb6112a94cc76d0716078c03250538d8e042c829502da05a073294bc78923a707642b84a9f8306026254bca97059a0b5c54f51898066474a423c25b231120260858cc88433202410c48019002211c1d752898bc6021a943c65b089d2f1e1818230952f2a5c1678bc6a50b015c1dd4c0398060b3c5515185800e46128f1d1e31549455e8ab8570a4fb0d1c13d467f8cfe172c19c9234a4d343bc2b85229874a12ba90bc36905dd481e2a3809ea3eb1c5c84051e3859e30128f0cc01059e2a828edc5e31829474e0c7924101f906560ca809e81bb037423d51bda56615c28dcc6c70dd146de02690aca18f431c2b851b18f0e1b1c8d6c6630dd2469e47288cca33b22bc4678662a3131c1c07c5185801e017a8b9d08908a1458e015809ca2c301341dd40958cfa0334172400181da000404a515f819a128a895c00f04f1441603f8278a1f30adc13b409783ea025a872d0a3237904960ec8124844f02cc11347bb859e1eea867c1d722c542fe2d592288f87009c3e1456d8f0215b285ec50b23391d6e214875aa0f700a48f04893885a224a80ec1d72309182621d86089ef710fc87c4df58b9a37d26eac43f1ba92efe0ea8bbe9e8f00a41014e8f86fa47d24f6c0ad13d93a160a5915e9cff0d8488242b186fa0ac2248c49123c5088e3ce838a8237046c1114b798a522de2238c6d308e139e61af91b89cdb123c8ed4e5183c24582473c1d522e507be0f788e6916707ac45945b7805e16da727c29f2255391e2b0901c9c7f0a341408f7a9c7b0f047a3497385960b1c4b94e2d801600348654e2b83260412081c02d0272040a714c5cd0b9e1df2713c1df236d0bde36382f69c4701dc03982be9c3311848b683fc8b6f09642db4e1782aa13fa702c5990b2218026fcc1c1037606626fac6130b62169a6efc25b00c92c2e2ea83ba960301440e64afb96162bec58084291abd2bee21f842515f5360e6c1843f087a10c45814d839b062c842198b009b07110421a8d828447088c1884dd58872110c6954dd384ae019267ecaa1183210b46104113a17208c408990e499ef1a341774bf983ea0e542ee871a977f14348614b5f8ca6169a46dc57d037206f4280877310051fa63cc92688f8b)) (q (ReplayFast.packedGroup 6 0x109c1928457150a2df45b981d71115115e7078e110c961dcc3bb81d1117225cc5598c0f18aa30bc054810b02521f2c3e688250f56221c17b814302920b7c1ac8c5d0d2a09e4041850108ae1414243497383a21e043ea8c109173193432589a91316222e3c087d582161b1c6464427934a42241bb8c7d0d7630b453c835b21420c5489787730eee0ccc5398bcb084e07443c0852b241a26ac4b982e70d2a115c243888b0fc21f5445c49738c9a192c897817b122225cc86551058a7641924d5c399072a467c4d049018ee61dec3bb90cb120207dc0fc89aaa0c30b9c865435385ce0d4c8828354931726344c590ca93574c1c18949a9935226ac2d34a799856308a4d2c08718422cc45508a7918561db41c2838b039e308c32781bb037205ec971864d0c9e192c1ad8777061e0b7c34989a50f121dcc31f8c1919fa304c4498c5f078e22a4281883120c2307a971ccfd25c5269617389a494f344bc5988a79062a1e241928c111542042c7bd8c14980f44bc53c498383720e224b9c973130505d6295817497972f2c603530d81ce4bbc2b98f0aa60f07041ac530181ce3232974c433157d31f663e8c26a5cb00cc07e52c78c2618d2186c1f503f20c3245cd2c70251226e44d88b8a59b0eec8cf52b58b9a1802959c6130c6d2d7e32b8b5ea4e30b9c1874c2ba25e30aa3add15909b91d660eb8896867f02ac1d2875b07fa12bc4338759067d451e3c0869d0dcd44fe18a90a0a1db147c073856b206b43b40934e17801a006c0504b9983ce46ca4d3c46b1c2d12b647284ad0d2e466a4d2c989130e169a349c1f907321a4c2d3493f864a2e6410e9034927b24f449f85a6932f265c4cc85a6933726944d385a68d93266c4ce85a6895b1b2408787730eee224441484aca1df076407390ef218944be0bd86510caa18da889c10d232141c66168b30895b12b488d845705be1a5281cc7510d75244648989110b4d40de32a817b0c6d31163c285210ad105ee0bd876d179f078c8894b678a3614746224a7394e62d9a5e5caa905962f2a213c427179d34de03d827893db27b421884251ac927b6697841f1a6d21a6742886913d93f5628181c109791e9e3ed87a69ed7043c7b54d09815a043c68441758e66451c0ba4f6b883a342266ecccf083a337278fcc6b18de10746364eb78422097246ac8d5220534261d286c91a113296244850297ab136c5ea84dc99231e146644c7f8e1a085c91a49e99fe60f047ea48ef91de27a263ec69d18352f56233919e93d33d5411b8f6a91df091411f8f1e91131e0434e92e48bf7012c02f42b78a7e44ca0bdc2b70c9e22240bd8ac7159210745624495958e2b2420f8ad082f72f5415b85fb010e31f41be888917aa0adc32787730eda18fc24a918d21120d6c5638ac9158215743638c7f202a421c5618ad70e221e043f5876711de21b488189e913da14141e3817b159d31fe4448bd5056e12544688a71231a2b040858ac7062a31fc5448ac5194a0744844835b1922039c565864f159212fc44b8acc892b222415b876d092a1cc480a908706b62b0c56b8ac714e244bc568449598fe31f44448bd5056e29c42fd864f0ee62b1c24a8ca58c562b5a24ac78115922b4454481d90a42239c0478361197222a481c90711586219c0ae80e713d22b2c1e3850308ae119c24a8acc9923023c0e8852d1949323681b86e698ff22245504c25828e1c4461245fb8bf631fa644c32523322b02640c6c7239931f644482b70ca22ad2444c889058e0adc327865118fa31bc2118c6c98ff16e455b4c7d91120b1c15b8651166a31f40eb8889058e2f5415b864f0ca231bc63a8c6d01564634468808d0182319c18a9167203931f60eb8889058e0adc5ea85fb0c9e19442dc862b156e31f46448c8d1922023429080c10f0a1ef48614c7d83ae0b1c32786511d6e317c45487890aae19443b6863f0e62405484381df06b60e2c1928c7d0d8e31a48e68c7a98fb31f4640913f18fd3ade3c48b7f18de02249834c5f8f1215c25bac08b16e9222615b864f111230642118c16987b10a421a8c3c91132cc475b80a917aa0adc327876d0c7e075c4448c19184215748c688d118220c5419780870d8e40743e587d10c7a030462f8b71202a421c6098c270f0247328f1c7cb2039222675b80a917aa0adc3b6888903be0e2c8d9832523634b8c04348898bf6193c5b88889010e1e249668c5f8116305a444cb710ace162c3bb8ab72366317c34b86b3037613546138c1b185a239c2929161111222b28d6c01722ef004405c504fa2ee030275bc2b70ca2300262fc6af156d2f565ea82b70ca22aba5eac2b70ca229e25b7c5030912154a557caaf05a20b1455a4aaf95360b1c5e84a8391aa49c253ccaa117920b2c6004a73950a0b2c5b7442795660b2c60742b7884e1db415b9159155d0ade15b8427169529be1b48638884f317c16a82c90b7216c495a8ab70eda456415b85bd0c7e2a0c53a8a6f0cb62f5453c92b3084e29ca62fc76d256a456415b8b30884f109c55f4c2d96e2039c60d4c2ba3c2303616482d515692f561928ab9843a0972426c3290e11198e59082d118bd183e5c280e719350ade3318c2325560adc844865b10990ade33181230b7a16c42dc876d15722adc6118c0d0c1e0e1412e838b17aa06ec15b92b31805183e3318c2325562ae42d886630b72) (ReplayFast.packedGroup 6 0x2da68cc8d1092e71db4713495192a225cc507843114412b3e3b987771fa92abe152908891ab149446a4a878b7218ca53ccb9518ea341c6718ca114f232d2542c257049e0c42189c30f04a20c4a53cc1d106fa051c38886c70aba48e21e1d157078529ce155880a93d305240a38cb2935316cc95a49a78a4645924d2c5d5076d267e34e8ff0932f16c495a498b8a0615424b9c425083e28324a8ca2d147a107450d493d8a5a14646bd491b98f6456c67447138ee61dec3b68712922f186c1f249118d124262435c3a507fa21ac433889111524a34914490180ea01cc0e6411ba25e046a409d087013d0cfe00280070171046e08d833e902301441dd44af8d8a0e9497584ae8e2b0504850461d8c3a09e2389d0b90465046e3b6915902351b2601980a10b13005c07f43539c7e3d141418f2a82e70c6c3ea411b82360bdc0b982c714e105ce8978b350237046c0b980868237046c04342c5a08e038c25e411ba10e30ac89782f702f6046c955864f058a019c1cd8353058e3c7c5bf8c71261a31b21a9ca89158e2b2c56486c915890b162a0866f1a0905ce08d90a1062a30ac89782f70eda18fc0b982c712e64aac3278ad715922b043c0855d015a1b1c10b8acb0faa451c54488e1202a47345614217958a193c564863f097e2b1c7b58acc82e7046c8508315185644bc17b876d0c7e25cc63b864f02e640546348ab518f6319c63787810d8e15748e691e282e744bc615811b214231dc17b8973062a05163278ab518f6319c6378b7f0faa31c425f8c6b0eb231ca08dc2f702360b1c56889110c9e0514843872d05ee046c163912f0c7e155c0ec8789058a0d4c1b48a89255e05cc10b4353a10e0bdc1638a890eda0e1418a82c50f1207642ab864f0e5a0bdc163863f02e60d4c10bc91712362b245618ac104c2051c085821686a71db41c481b90c9e192c1be877306ae42d45648ac104f2020c82a80ad0216140c1868ace858b193c84382f7058e0b140bd876d0c7e1ddc1a9897307160e140dd835b061e0c445648a8915860b7c10880ad04c2051c159881106750d4e32587730eda0da41c28353064a243c48044578aae47d45df42178d8e0df40568e8f102623a445b82b323721b9c3898715042e16ac2c441458236051417b82c715a105160a2811b185644bc4c5864b0c9e193422b4801884a33222b6d0810ae114f6290850b19a5115e17b82c702f61dcc3b6863f08ae200418a8aaf064a2b5c3c481d90aae0b1c1be8a8915862b045648919123a1c44363810b0ada02b42d388b7159606dc29e814b159d20061c5838503be0dda22bc2c70eda40545444145828a046a186c50d029223f20a2c16105ee0b1c615912f02f61db43bb92ab028a0c549578385061a2abc48e837708ae432a0a2c64f0f1207642ab82f7058e05ec31f8ad7155e246448e8ac9122e246c29290cb015a430c33c88ad1152239441891691586115c56086c7028a46e222bc76d0eee0c94173838b03760c3a08dd12f18ea115c843912f02362dfa349c31b18cd046e349864f225e30ac22b811b18de319c636841f23311a4e8978c2b18ed12b6291911e823731dc326864f0c961e240bd876d0eee0cfc192811b07160e140dd8369061e1a4c55a8c6f18d210b40558379028e4b340928c7288af30ac8978457062a0c6c3b683850716077c0dd82f702f64aac6338777061a0c3c4d7906106ed115e615912f05ee24f425692ab18ea31ec55a87890aae193c3b6863f16fe405463386c718de31a422b91cd115112b649e82f702f64aac63a8aaf046a2ad463d87890c9e074431f852518ce26b44d78c6f2186042c865842d015622b47bd84ad25ea200470c493d8eda265c49e82f70eda25440ef838b12e70c94557495185ee05ec3b6877712a625444b990cb064a0e2c1c281bb24e20dda4cbc98b02c20bdc0bd876d0eee2abc192838b070a0c340dd8377061e0d0c1738e2d2196408c00d80991805262e95582f692e72a1c1688b68927b2e0c54b81df064a0e2a19fcaaf05ed05ce3c48172835b18fc6338c6d25d231aa0b9c1d90a3e0cfc07390c521de0a4445581ad0fb605ca488c17b256522e618d8abe9137012409047d58f020744073869d0fa9222e08592f88f43194495042f983aa118445688ab10521f6c17c81ad0f410cfe87781ad067d14f629e89a6867f039c86a42f785ee1fa417b8a79180e44bc0bd833e8d931074986433f8bfe1934327864b0c7e46cc5cc8ab7039e1b2435584c1127a24444cd8997113622e4445810d067d1b26197876d070a0d6c92e91b303be06ec0dc8ab7173213544c586c912e6266a4c5c7770d521a1c1bb84bd213a44ac1dd4973927a244444d85a70f4e253a45cc997084a226e4c989910b4d222e4d0899f2195221e21283a5110e15c23d3c51f01ce075c21f856b21da22ac0d687a6910f45b48ad42f78eda2f3c17b47cd93d23f9a243c46f0d29115e0ed842d0ae10bde598808705ee29e4325817b210e18ea0a2c6e70b560512213c55d1d0a1c5c44d42f7934a30ac21382f70a8234143378c2285ef30ac611864b02f618ea0a2c6c702160df43c081d1104a1eac3f591a505ee051463f442796e226948508c07064a42242138c2d14f20da4327835b062a30646088c131542157408580ba884f2694844837718fa1aec616806714f2428418a912f02f6)))) (q (q (q (ReplayFast.packedGroup 6 0x224e0ea91648b9b1734445c5b10c09221e8cf84da907b13742698117097920de41b8431087a28ba41bca2b08662982412c5e90bce36222b6cf950ada3e6a40ac2611d751f9e2868d688fab3ed41e08fb08d37002c00c80a08c1f178c33445c39d961b8c766456d87823e422b5c78b222d12b6806856a875f3f141f58fc0871f20f441a433d91ce20dc0a842c588d6154a159c5b9071d085e362856c835b1e2486385c280df1db48ac806e815b076c05641458d3a147487b406f82361db4713806e817711bc26c406f835a01bc317811a815b022c256406f817606b403780ad231a42241ad811b06ca2cd4595864f06fa2d3c043863f0f022d0c5a08b3b167a157429686c70e22051c45d91c0817729c4056c06f035a046c8c6908911a20d9418a80ad0176021c0a2864f0c7e1e045c68b850aba407464087ca828b2e6c05dc1ad0c9e046c03780ad010e085c3c081d711a20c54844836506b64634327866f1a0a0514282837d01520acc19e80bb1926325c0458cb88177157408587d501760b1219ec55d0f02075c31f80e7058a051c3889053192a183c3ac84bf19390b166548caf0eb212fc65842b3995a326441291e2842f234418a908906ca46340eb8c7b19d232ec653837d0152157468640ad835a193c037918d010e234418a8ac915822ad45aa80ad042d05361e48ee881a307dc0f982a680df01bc5a4806f035a193c068814d19c6108c66a414d80de2e540d6806f01a2193c6458d07010e075c3b6811b0c7e1ddc0a6831506360e141c58ce318ea32841ad8365037615741be82b2829b06b403780d11a0e193c645808703ae046c671855d0f021db431f877718ea0df40a68325070a0e2c1ad836503760ace65a830f028e1c4416f80e3067a20d443781b707fa04341d1919f19e9053663a837d0aba1dcc3b6863f1942042c53c8365071206e41aa82df20aa4bec415886f036e0fec0a483c70a0633ea068cad100df06b4327811b00de29c45a780d1087210b45ab40d18c9e2cac47388ad105214943c281db0eda1dcc31f8777168623d40558e19167a0e8c1b2838507120c5419281b903762cec1aa82df20aa446c25e8b4680df06b432782b3010e0b147b5811b035a193c1d781d918be22a443387890aae18fc5bf8b8d06fa02a444983fd074603445c2831b00dd03463b6863f0eee0c941c2838b06ca06ec5c3830f239a038c362919f172101be4ac895503b2317c45688e5105222a43c48557170a3204363810b25ea4bec8dc83350fd61b9c3d585c90cfa0344387870d0d3601bc0a687e6875f076462f88a910ce20c43c4876d023606b432787730c7e1ddc1d7831506360e141c58365037206ec747837d01523d1444983fd078e0e8c40a8887061d205647a8c92875f076462f88a910ce20c43c4876d023606b43b9863f0eee0ebc055889307fa0f1c1d19199102a0c941c2838b06ca06e40dd8e8f061e0df4443c2df01c639e48cf8503196227a409248158c7e1e2444983c70ee6325c47a83c91926327c1b2815d22990ebe45688290eda193c3b988f5195a0d941c28389064a06e464c888b06a90b1615981ad0c9e0ebc1628b9a875f10e42168d64858b021c159811b035a076462f88a910ce1e243b6864f0c7e1ddc48d8ce918f60e8c055837d058a0c5418d83850716329c1b281bb19760c3c0a380e3024a467c67c42c583b2336c0458e3e8567021c56b8a89035a197411a811b04fe0b7440a87a3100e07642ab876d0c9e1ddc53a88a905660c549578385156a2b241ad8365015a309456142b38c9e2ad456482b3083e2b1a159c0ad03b21e2453a88a910ce41d4292855704fe18fc3bb8c2d07f60b1488983af23520acc560909b064a0d7c61242c587461e240ec876d0c7e1ddc6448887070a0e2c8cc8acd06ca06ec1628ac095bf038c8cf421b8086086a0d6c11b0eda389c0d64a81893613720d6c11b0eda1ddc0d68325070a0e2c850836506e6073c0dd830f05be2b7c5408b7f059e2e5a540c0871502342c6818cb711ea29d2540c2cf18f634445408c6895bf2a240438ac315ae2b44540ce79106e29d2431c52b10c529d63c0900e835b046c53a835b06ca0dcc5408087199206b465182cf18cd06b60d68b9718ee32dc6858147104a1f6462e8cd6835b0c6c16781ac950329c45608ad3010e4abc544878715ae2ad4561882511c246e42f18ac4904b209441891a50556054253ad08915023444540876d0712073c043863f1baa1e2456f8a7518162ce459780a916ba022c2918e0e95bf2cdc8cc8c0b19452a065688e2d0eda0e240e780870c7e2b7c5408c0b14e92b7e8cc8ac518162b7a842c5392265322e05580a919154206015809a9ed30aac7b450618f0232e2213c50f084d31f663e88e89fab184c3194f6b887210b46664f4591ea32b2640cb8519022e1a78fc1db18bd3a3e5bf89ef18d138fe3c48571232222bc0d993089c5b2b4c21b8ac69c2318c42d345fb84ba00ac2fd4e0fa5961182688cc75059e340a664cb35059e2d2a659d22b25c931fe40884bc98fb1f4c0954c5d8a5a470262ac04325c1265e3368996985f33045c48b3f0faa332a616c7851c3130ae0ed8789087e46f25b4c1b90af92d565608a8915961f5456b4b3798d60b3c5b44a7594ea2d541678b36980f002c00c809a979706ec1884b83800a47b25b9c67d2109) (ReplayFast.packedGroup 6 0x426443d88d7110a1fe433d804d0b56029c9078dfc88bb426443d88d7110a1fe433d85ab005a00bc6fe80a71c290f462dd83d0814f00a405343d19cee0f4484685b11ce616f470a845d1bc238ec2ae85570cc247e405f868088bb106c22e8e530ea60a9431c8e3b0f3a1a3a22ec5bd1c2a16c4739908d0b5238ec122828d03fe11743f74445a3f238ea1e8c3d10b6239ca1e8ce6f1cee0f441f885bd1c2a111471d418f8066063a222cde10b5209142c192230889160e84688bd08bb1e8c1d58445a0fa39721e8d08d1cde15742ac855b0aae0f44735867b08fe117443e8873088a198471d43d1a11a16f470a8e6d07a2160c6f0909d096238ec72e91f905ea0eaa2c1d1f1213a119c69143d1a11a16f470a8e611c7615742ac85570cc2111443888771082230c1e88583244139b62c7908d1cde16f470a84851bfa39b4862ce5d0b8e0eac3d188bd244238ea84ec55b1a490f4e2ae855907a50b8633e82e089470bcc25150998ab2156c33d845ca11b16c42c585590ab639cc1e08e5d009a47a42588e6b0cf636d4032805f046a008c016802f1bfa3854241845d1106229a053c0a7114d41f62c591e9096239ac6da9075809a4af26dac5570272050426484c3098e37f472684830dc636d2834c8b3206b438c6fe4e77a52239da1d5c55d0ab60eaa816c2471e8d0f4e03683d2873b11f41ce453182d614c2808c5590ab6033c22f487581b200820c7c18f22411a0622388750fe50b8e34082e29a431e4c1c24aeb86e6485c08d868c877f00bc02583be892b12545758d29085a3482807c5371a094036368877ca00b189c8a74f738c3218ea7a2c08324ad3a3e02b900c8beb17e42fa85a691971b3c384468f82f64062113d005046504c63ce86512142403c8ac8325202204c47139015220e089a2c2c59f0b2218ea113d283230a381c15e41318ca21e7474786770ae642243ce86511d1e19dc93690112142403c8ac832f044e11242c28f4502620c543478377053a094415e468f9ee62b54465868f17f62e4e3ac8aa1011e2a223acc08b011a2dc2347c75917261a3a5fdcbfb1dc12dd60468b74a02342241b483732142403c31282511e59403e88090a0a01b17741dd462186921882796c65120663cb415e500b8b2a16343034fc584620c143be4cc199963d846604fad8b5e475a7cdd1d504093e5e3398d049f1340b48194f738d1e336a7b5c2bd057e02cc1184f63801e02bc11890329ec31a74043468f8d1e021c668869d097e333a7afc08d15112e4e296851517251d666808cdb0a2e2e6a347c087168232f46668759158d1a2e347868b0ef93d6e369877d0d1e12f27a2c79d0abe1944341908921421bfc84a4195854a0652716c5bb2049161692d9003015e0afa098d0a121121e7474786510cee16142248e2d0552079c2af865d0ae604c40a08065046a094419782bd044e0a7470392bd00be0da4011803124c616a47728f51096b0a3c96d4303851e47e412292d6826319440078017015e0afc819900300fe09cc0e681310606048425a84bb09fa1df43a0908d24c5161632885850b7a40cc15e861924c60da414c8f2d815e09ea408d0ad0ba2204402b90329e3705046ef4a7783a2074c53b4f198f021c440a88efda0221cca716d0a10ca238b475882bc8d071a14341877c9d63050474fc25100c938b671685b90b763e72716c61921120a7493183691c5a09ec26691849d1f422485086510b6219cc68287071c7e499c15e4e3f84a64332716d0890e9e44e47ce4e198bc6183c3b186e89c2316c43004d898d9a1b2c2d34d0d8c52384267cc79521b61b2c3548708969b08745a6829904b933a6224864f19931e6c33b4cbba142136a5c8c1d70255203e3c58b90856317943c380a920d2203c1584b9183b6110c2b84239972208e412382411e3532d62ec877c996338a43004cad8f3e389a651c13b2141269689882c10cb62692644d1c90042436402582c091a708dc1218f62919b07d416146e5888210bc65f46698bc6191c64486e48c1f1e1c30744af8c8a1e1c2f18669119a234c44884ae90df00a410186f78dee03a2257c86f095d32662dc92310c6926464c889930041324e2cb8810959b2b347cc4c8b8b16165431a4b919f122e447964c89a34e19a2288c511133d01461de805110053206026806098f7074c1b08089034531a630f83e0806f00dc73a4c5f8bfe31763ca8676985b088c612c1bd2065302e06780cd1f592ffe0b5816f1df92fbe76582891ee51f563ea8fb88c130b3c304488f8a0e223a5f5c71d25d92fa618d92fa856f1c7415b44718db64b72117c5dd045d046608c8470953b0dbc83e41f183e248d2379c5b10de5175e0268a9c84733d8411c8f34879f175c1e7482597e220946914b0b880a2c2a2e6c66d0b992e4611d8f5a971b076481a4b8787d63e4a5bfca5314ba11645254b5d8c360f8253ccbed17d610dc5f448ef91de29e25aac00b0026018a5a3c04d16152d0e2d88636967710cc5ff4b39a01610c420e8da4966f145c2918dae89eb020427a815e965f120c76f49e99d3e0a2c78c495592aa3bfa4f2c3f11f2907b64f289e9086e07b2566ceff090a3e7253ccf331f4608ec7af47b390e61eca517c5d7045912b63c584ac93d32fcc2158bee92b30a4c1438eb08203040492d49559f3a120c7cb491b8012490245dc67b0d49)) (q (ReplayFast.packedGroup 6 0x40a430b91f1012212cc27990450c6e18cc15287930ea9024603c925b23e2185c1cb85550aae39ac23f909910f6235c0c78a4701220a941518e53110638520c7ce6b08fe426443d88d7094a00d470a88831ca60a940c748838b5e11fc39788ba807b0e5c2aa8de1204a185c89c80070016008c01e83e707ca11f42458ddd012237ac2d7827f2132220c102487d90f204741cb83d11cee155443e8821204a38241cd8007001600f423e848b1c363a4430b925b21320f9c44280910ff209fc459487d823a39ba43cc7b3023a21de20d8d0487bb11f42ac855b083621cc26c87970afa078443b8d4315de2e841ee808b0a5237b48a88e0890ef156c21a8a910a5239ba439c41b03ca13442be8d470f3610cc6e348718aba156c6ad8d330ab6157421a8b0880773a542428e731c1a00ec1d044f1863a14ba08ec11d0ab2156c3d984f10d331a646b947b38ab6155c3d6c7ad1ae913c627884eb023a0f4473b855d0aaa156c29a85770a6e0e6c3d987c910e2363c6998d9d08661a746cc8e6b1b36120c2ff8dfd20ba42ba438c11d0a6a0f441cd87c91cee13bc2ba85370f660f6c438864f0c6521c62aa855b0efa1bc440d8837086a352434e8d46906f2c6c34e8b18903734e421a8b0c8f93018c73947b38ab633423d6cd45086a2c5a34ccd430d0310d458a411d80c60f442ac85550aae106c30b811d0d020f841f3800700fa40947398699082e102c2bb87a39a961a8e6bd843516391a662ac85550aae1db43b9864f19621314347cd4b1af610cc6e44681823a190e30b858981020f9a297c765035606d43ae903a89471ddc20484bc881712e420581cc892b15742ac85571b3e12fc6c844779b6610cc69e411d89de13ac30b839700c60f4473b8555092a11f494e8e731cd6120c6fe811d0aea131c2628539196211dc1f2864f0efa160c005801d01fd11de0038588823b39dc251811d0a5e11da08ec4a31cee0f4403184eb092a4a7473584831bfa39cc2778617072e15542ab83dd0b9200e408e45c9906e286208ec3970b06047425e85d1081240bc300403980c639cc1e88e770aaa002c01180391c2a16bc31980910e9209fc6588e290dbe3e6c481452f8aba155c8038da48947125423e84ef09d6185c03183d11cee0e6c7398e6b090637f425185550c9e04e492944a3872e15742aa85571476160c822449589de185c1cb806307a239dc2ae85550aae125425184971ce614bc51d84771a6a160c8228b388a5f1254251853b0c2e0f4431983d1072e185c03184ef092a128c24b8e730aae14bc50c85830aaa193c3ce877c8a5f1254297853e8b07173c36985a68a7f155c66a452f892a128c29d861707a210d431984ef092a128c24b80631ce6185c1cb83d10ce2193c2aa85571c521df436989330b4d128e2ab8d6b1a7a10d4588449589de13ac30b806307a239dc2aa84bf0aea131c262839b1ce639ac6588e292132181c44282350f5a39cc1cb85550eba411471d86d30db612dc2d390c113f23974526894b1c6229cc08344778aba155c6af84bf0a6e13146ac845d9aca1a746b144479b421a746d143ab95f6125214dc4451c29018e07580628483185430b84fa841b185c2d340eb87a24742035c55d0ab201c430883d880c7018c075806b006a3782048c6370c76193c3c7871d0efa1b4c92f406b87a215642ab820d1bfa01ac04882411a9634a41f6808f07e239845d28e6f0c2e14fc31d42418ab2090430a86171cc20fb4693908515d10906048841b0c7608a4574841b0452156404783f1174614dc73740918ab2155c6188c35186e0fb41f88e611cde185c29b863a80d700942ae855704fe0a641508e3b1c62394c33080bf00d605a422387b3012108361e8855d0aae00e4321827f1c76198405f844710f2206c106823505b903ae70a806307a239dc0758e6b048237f422e87ef0f460eac72e804d23d612c414d85dd0baa11f42448e251cde08ec29785831c99117601485ab0406091471d4241891e0a6c86240eb9cee15642ad867b01d637f41208e5d07562114440909908ca11f42e440eb8b56120c0678029213222143e487f901d6080c091823500c909060269210814f165431b406387a239dc1e091d11cba013412080631c2a0a6c73580a7090648446fe429b809a47ac25885970bba11dc85b90b11c4a39146fe8009019608ec014923d05e648947264063809a16ac20d8e3b0cc20a6c72686e30492117403185eb117a207443d86811cd647ac25885970bba11dc8588e251c8a032c25146818ab2156c33d848308ca37f42e4c0cb0205018e017804d0b8a17241de91eb1c4a39ac1278db500c51176026829b1c9a178422e8e6b0cf6426443d88d7217d0a6e0a0829a88bb156c2ab91eb096217546d58cc91b5909061e083d123a239740268e770b5611f422e8e6b0912123c8f584b11cde37f42e285dd0baa38942978e4d0dc609042c1902d1c2a38ec33085eb1182231c353872d0e5e441c1508e528b071b8c2d587f50fe2231c3d290bf0d021a9a297c3d11cee15642ab841b02820a6c70a80290476229c3fc88a5118a23742c186810a5e14cc1f8816123de3782340c5c50b2a16ac39686990c6619742f545838b2a16ac2f086a50d461cb436f86331992136a14dc02f0535117623e804d0cf6426443d88d708ba029c70a90bf1c9a095c72440a788ba) (ReplayFast.packedGroup 6 0x34a4209c64f0aae14fc5af8a61087624ca075c71d0ef9007633f801d0836102c2e480eb08261ecc20b45c98cfe106c205847d0072137408b85c901d6104c20b84a310a71a1c10640eb80720074075841b096212dc42984090e9a1f22429c71d0aaa1df22e4c01d01d61c7433f85550aae106c2e4864f0f5b21f420b40eb8cfe007420d840b007203ac1ed87ad0dfa1ecc2dc92a68f670f6c1cb80390aae193c2e488fe8f5b00e423e87ad0c9e484a3d6c47d007215542dc86830d6d03ae20d88030a7e03aa33fc4c508fa00e433f86ba8d1f14ac63c88628cff007420d900e87a311f40c3c6bb0071007620d840b08fa00e42ac8187003a200c20986530c9e0e541e884c507421a3c33f8d4e874316fc1d0800b0b4d1a3e01c84c5135215643d6868f0a7e10cc52d85a68f5b1564661468f8ab239cc2f18d7c87a3193c2ac85570d1d00761cb8187083611f401c855923be0f4423c84b1003a105c5af85b30d32330a1e8c03908fa477c2ac83d119851e8e2d986b68817195c1d9841687a30f4420580390c9e10244d486999ce60f0472e440b8836105c25b85550efa187c1da8699098e39ac3d1858908151e8e2bb8e6f00be12040168dfc8d3311f41e884dd0072061c2ab855914ae106c08b84a3082e0ecc10643d18ab2155c34c41878ab2155c0c383d10d33131467d43d18ab200e4661855507a21a0c2ac864f0cff37342198d7e87a300e4343855507a2045c232c4a30d050f462ac803919861a241e8855908ca0c5418d9047193d119601c86970eca06ac0da875d18fa1b9a0c3c41b030e00e434386890cf21a647308e450cfe11941f68de08d33163c8f244658ab2156c7308e6b1bc2034c232885707a519fe2ac855b1c9e4a947308e6b1c62034c232885700d508361cb85b9041914fe2dc803882af055c01044f1863619fa1e8cb5b086a29f201dc55900760f44693843b15e10f462ac843308822bfa01dc5591a9a35f421a8b1e807300ec2ac855700721e8a1cdc41108261ddc0c8c1c7097900f60e18502807313c401e803b00720e6c327839907a2155c3d985c903210e6e2ad85570836104425887ac80731a64278803b007a0f442ab841b10a621e41ca803910061b240e18a6700c71c74281403989e200ec2ab864f00723544694843b15e500e601c8433007614fa01cc03d0ee6140c0ab815b09e2193c329803b0d32214c20d8879076a0e543e4806308fa0f4473b855714c200841cd80391cd6120c6fe48538836156c2ab8dc51a8a1c742818d75038610cc401864f1b8120de2ad855719e9206e20884130ee62f8a3e4c4fb09fa1dcc673452f82ba4572278c03b023b155c2ae8ce280c700ec01e855d0ab6155c3e484f100c6365c6c98da708ce14ec9324063823a13c401d803d07a2155c29784c30982018a297c41b148e34f452486c90c9e11ba031c41b07a200f401d84f10f92155c26e919500c6200c20881c3072a13f4364853b14cd018e278803b232a137401e806307a215543b687730c9e13ec65884971ce513c601d803d00c60f442ae85590aaa156c2ab841b1b76367c6d78187098613046a58b651b9613c42978bfd10061db43b9864f00de32c472147c9807615642ab869919f514be2ab8559037a2c742208dc90a5e0c541114699807615742ab8ce308360f4401e803b023a155c34c8411072a1b243cbca19126610d4515469987a21cb4075446f9b6610cc6b5419188de2d7a08ec55b0aae1eb401dc55b0076047426581910d03206c6b3445d883611742ad8d491af210d458d419183ce0474268803b0ab606445ac8b51086a29ea0c8c41b023a1e5c2be803b03223944340855b175a2e8421a8a908d030f4408e84cb03220e6c3cb841b1ca213440739034832300ec0c8445d8f221f2208ec03b1cee156c08e81910a6e14d422e881b0d3239dc34e86808d33156c6a3843516311a0673b855b1a9210d441b445d9aee35e434e8d66832315642ad8d431ae6156c2ac8680823b00ec2ac855b0d3200f420d811d19fe236a08ec8710077131426384bf007a0f4420d839b007608a43c8811d0322265c22e87c98a6e2da45f5445d8aba15642aa8a291aba289c20884b707661c6c3be419187a212fc1cd87c8823b018c7398997007a018c1e88e770aaa39cc73083ed07d63784737873f10a638a43be8cb10d36385c36990da80770f4425f839b023a131401e80631cee157420d888303221db42ba879b007618042e8841108ba10cc6d485271cdd064608e84c51cee0644223c4471ec23632364c411100612c41d981c3031e140a223c69d19b506461e884bf07360474262803d00c639dc2ae8559083639cc73083ed07d6378473789970d9215440c88dfd090639ac2588411088d1b2625f839b098e155472888530c761b243928dfd0efa120c2598e6a90a709fc151829f1c2a38c4035885320d1220e73b84c5097e330243ec4b70ef921e65678410823b12fc01e83d10aba15642aa841b10ee15d443e8d311a7628445098537023a104425b83b310f121f625f8ccf097e21dc2ba803d19ba0f442ac841b086610d443e864f023a14dc6d8487d897e15642aa8411072a12dc1d98b0f125621e63be818f8e421c942d3411d87a203ae3278fd48123193c401403d883604746828063007a03ac739403d8a7e21e408e83d11cee155443e83f1007a))) (q (q (ReplayFast.packedGroup 6 0x46c31d88a78f1e19da44ec24511a52216328806e91071dac3bb867690fb381c13b807b05810f7e1ef880290f31d34543487780be00bc12e4875887a40849794873887a465a393c72706b109b613690a490e32dd4552486d827a46121f1c3e707c64962431c61f09de0f9a2fcc5f91b110f8e7a2890507c5215e2cb858f0c0120de2778c6890570cb48dd47bb83a6022c3dd4177828e0d7c0bb41a38a32068a40dc64f076a105a407cadf208d1f962c6859d0d7d1f8e1b983888fbb158c8c147c98b2e163c30347c386e619923dbc47d00ce2b323d9c58f0c650fee2dc863684970f2438b814b1d0a092c44e81a710da0fea206c1df08191eb62d7926a8f2f033c3e185810f6d032601688748187030c0d380c889d30dec08587d687bb0f74274843f087a2c4a274caed088634fa125c461049613a23b2c44d0cd51d8616380a901891d463ce8384815b10e4056473386e63482364cc8b20b11a8e2c585970d7d1a6616786470f16203c221910c888f111c667468f928e2514010467f939e021c4eb88e313b50b8e06982e28c0716b40ff45c99e960fb47a4453f8c2e0f9a251cfc71f860f047df44958b42164c31d43a98ee212f21c8c59b0b26180a1c6c5a10b2618ca172c59f0b2218ca101c5950b1a18020f5c1f7119907260a78196836f1bf489141a58c9234220cec7890bd20c6410991b9237a23840d28bcc82c71fa41c5879d01f103b65ff8e9902da3b0a020cbab1ae214946b54003800639c201fc6730c71000e001839f1c39000e00192a51ce1000e73880030b6a14fa001c5610aca39c400192b91d15000e73880030b5e476474b40039bde01b473892a91d060e34013820303d608043fb8041092a000c02180ed23b200fc74b40ed88fa072487f8e74808316d40ce403f8946080c01382010fea231c3fb87c70fde21ec403806d071a07ac6ec855f0aaa159424a80030f86477407686a51f5a010c020803f1cb607440b187ab0fca06dc4548833105629d48d2923d1c9639e4940909b1d2638e41c883430752346a101c2e5040616e4720828d257e396a101c20305cb38e41408e408407080c6f98dee84073a5c33f84950b92128c13f80771ce21a3c7258203103a0b9419a8e06840700a42d787ef0406390412290291ce91a3e03b827f0fc519fe2e4827f1c163904147867e8d0316bc71088ba8cff37bc03b80332439172672d828d1c81125606780cd092914fe73a82451c81128e33e867b092b392c9408e9288ef1e145414463819e120c33d846288df16ec8134265889a04c4227421984320992232d22f0401117611780b71d1d10ce1b984c30d7506d629281d521ed06c605487dc830f1acc35585a682b719643be411da19619da01cc1d52249007620d855b0eba06d40d581b10ab215743b0876500721a5c00e811d02b6365424a84c7098a2d846d0818717724c0418a8d050866422c3a88da2830f15740ad801d0ab204742ad8d95098a12fc01c841b030d104e2e883b6830f08a435d415b82b6106c682811c82b7047400e80390aba156c29a91df02b6131437e8d3324ea1a620adc11d0a6e14d40c3415782b6055a207c607238e180208ec01d023910361b886648817336439943dd88de34f20c8c7950f1e1ada00ec039003a1be40c885b90e8a1ae21e8c5b90d6d064600e803903221be43a28186832300e4356859d0f3a2a1a01dc191082d007601c840d093200e41e8803b003a155c6b583dd0c9e11da1e8c40d07a200ec00e80390aae106c209845d0932291c29f8b5f0d920f6c2d386d7081e102a22ec399072e0e5443c4413881a00ec00e80390ab2155c24c8dae881b15642ab803b19f60f4420d840d0f9212c440d440d87a200ec20981c3081a103c3b884b309fd104e1e8803b0072155c20d840b08261a143cb820d0071104e2aa803907a2117420d840b007600742ab820d0826291a22ec68709fe0704232441387a2155420d846709fe070425187ac87a320dc01dc03910ee12642ad801d0d0221dc01c849910ee00e42bb84c520720e2200ec03b0836007420986df08fa0f442be81e509b10f461e8874d007110ce073868f191a0d6c18a908a87a300ec36f83d086ab057439483548827007441b403b803a00ec41b43dd8aaa1a0a075cc79238100ee00e847d007215542ad841b007639441ee80eb082613646bb88730866371c327903f0d0616cc29b86b68827007401c855b0836134437e8b59086640fc5b140eb803a00e423e91df0aaa048c26c86ed0dfa1a648f4858b0b2e195c07586be87bb00e423e91df0d2e1d840d881ab0eba156c6928d471742134437f8b5101ce104c22e8d490a6e0f72209c68f06b6422a1d0c5d123d100ee00e85590ab636fc6a18559003a156c20d80390dfa40fc6de84331ae500762ab8559074200746a583a1003a15642ab86a2803b00740de84c70076377c1c5403b88360e8481f803a874300740de847d0072106c1d084c50afa14dc35d43a1803a0e8420784b30742007420786cf0ee2155401c8683038611f490484fe881f071c2aa841b0efa103c1ca83b30072155c3cb85b9031d103e25e84f308210e8600e81c708fa00e42ab87770cae194c20784bd07321a1c2e484c50dfa0e8420986991a5117263bb801d038e103c25e80390d0e0e6420681c308fa17245f5853f0d6d172632785571b06) (ReplayFast.packedGroup 6 0x167c15c893f05da260c13d90eb0ea641aa15cc7930036167c1cb83990b4a0e241b4874304f60ae401e90ea8b4b19440de81bf0f7e40cc3be83050b49049631781610036003404d81250bb111864fe919f14a104963c98373071206e44668ad515de1cb448e850514f60e5c1cc8451024a2b7c0458ee91d8e1cfc281868f1482281451e82d708c225fa347c08b03a602ac1e48a5d14b21e2c707412583a6007c00a801b001a0e541cc8a31144228b4501868f0f1610ac2ae80ab01aa0de40a38125116a28942748af1a33e27d2577c13115222bae1b9908895c30f2451a4a6b837a199248fc91f233e24ba2ecc91d15c21762532caeb14ca1e2c5354aeb8f0e1e245314ae7881a18ea572c1df0706077c11185910b3e0dc431a4ae383be0dd48594ae195c2421c2c24ae1a10e103417245d98036003404d85d888c3051c2ab893f03a629ec570835b10562b8c23088b51392275c4a180ab09d12b8e3bf878925a60e12570c147224e279c31789f2959f25748cf89688f7f006c2cf87730e3e09ec15f45d98bb229ec2c8859f072627543df89a715c218dc1b9908908a22b7c567808b1db92b863c980150b3218bc57082b906d2260c3a886652496309215cc01f002a006c2cf85991e5a09ec0af823121d606f40e581c707160c1415c4ae18c5e006c2cf871f0e8209ec54bca970cc9269e1cb839924c91efe2c8859f0c760b9456a86510262269c1ad87bf12b5269e3ce865115aa168c00a859f0b3219943a881b9037a06fc8a490330e563f123dfc1d314f62b7c3df8a0b141242f44d38a070286452256fc439084628f23dfca7b0f7e28f452188318e22284a3dfc1470116074c1cb89a714d214b40bb87111dd61f641e4883114b21efc8a449a78116074c4d345d98bb224fc53d85a3003e164400d859f0c6e18ec176898304f63cb487581bd0446094c453c265114d0f2e4ea895b13be2774043875907952a5e0de90ea8bb32a5c2ec8adf053a0b948758907037a09441114adf85ca19943a881bd22d5176653d83970f260dcc3f19089037245243178a6314ba29042ec8a30952f29ec54b865d05ca19743c983730fc642240dc845122922b3c4ea83970876022c77489d707922772567c39712ca258c4b68ff912d52a5e32e8a918b22167c31b49838f260da44c190b482ef022c0bb4a83889a19da53ec35f220529ee32d8395072e02dc20c4a5b89063c3a513c395072e193c20c4a1987260e6422c8fe8917f193c20848738ee220f2425c015001a1c544258969109f131c02f484b92c21e6c00d8393001a0e541cb883503ca15f42248963013625941d28ed91fa60fbc7e74835802a003402f482d82aa452238ac1e10cc9198e293850f14bd179e05b817c8bb311447fc445d86521b4418781bb20d910ce0ec8a75105a2fa217ec1dd2315058e0b1901705fa01940f1879d071f0c9c1c5416382c60bf41f1838f13f24504032879d0e2a131c22643e3a262450493a42fd85fa0f7607c83cf8fd201921c7c4c900c90bf60b1838f05fa0e8c1e7914100ca1fa45e7879f20120f745ef43cf809a018400380652262405c0b18e8f079e1174263890508aa200c1f184332152078c0ae88be88670c9c14e91ba87bb2a6c5f08bd9010e076c1e1438f805e320219dc77d09e6296a183c7490e7e1df217ec06502c6289c747890504be44c480b811f0bb211740fa92a9009a0e8c1ca8141027a3e3c0e683070286037c03f802100620b7c26184c7099205045e791bb05fa1dfc1ad838f07ba179c19d8dcf0cc635446e8869d086617a47f9433b83b6212c19d883511624c2c8da8d549097076c68f8d17087e28622f3cb21164e2b94594833b0e221a7428e8efc87bb0b7c16982d707ba2ab45798b23164a10cc2f3869d1fe50f761ad83dd154a2bdc5708af906e21a7428e8f1915150f7621e88731096213c41888af06764bc428e8ae6871f0f7416b8b1115c62bb4439838f06750f761ee8db3162636e469f81db1431289e5138064867f422422a4163867e0134030802f00ca08bc0b18a2694e70ffc92d416380ca3c6c0f18162867f01943f4808700ca0cfc54b8a678f3a2f3a52dc68b08f10d2e55e834b211d1c5653e8676867f0134030802f005a00ac003806503c60cfc1b88a5b032d0cfe032833f0e2a2f7a19fca9b14fa0e8c19f8a73087e29ea19fc04d00c2019495489f90cd6299c203833e94fb174486b4a7b83b629cc1e18be094e72fb41678bd294cf1e2446681e30f3a19941c5835b06ca04b40e6814316d6076c0568bf711aa2f9a52dc1532431295e23e84dc8bb3176436d91e8949b1d048834a47864e43220cec6c7033928ae0a3852306ba023c01c43c38f16178c1e14a27828208f250cc5e90785284e29281d5222922ee04083e8913b176436791e8847b227411e88ba847f08dc11f4a1189e612924fcc64f168d26a630986150ef922f645e83889297162c90a42fd8f260bf45758384914f194445349478d0e1afa1a6c76b07150c1e183834c91c7450448b88e2928b1634901492b8c420e043be4903837a1db415f48e3a0060af21efc0b107bd238635486af0b4d236e1b890a691af06f415f48d39a0610e456948cd86e645c2462c17b258d21f630c887c918702fc8ff48c1853a42aa136c59d04d908fe11f8eac917b06f416048bb913a3c7411f8f409167)) (q (ReplayFast.packedGroup 6 0x27f45148925111e155c283871701aa109c512424b810e05241ca83970732092c2f4841f1496298c52e888f14a611541cd441f849617a453d8a6506f2021c20f85590e2e12b423089c115f224d43b382cf0876233c3078a1a895b1c5c2ac8a7b14ca0de40438395072e142421b8569116212b445b863f08aa1042256c6c50d8e26c4479891e883f05245228a59137e24c428d8437059e191c256424b94ca0524087841f0c8a10841258a4514b226fc498851b059e12b60ed84ac883f298c52e89c3083e2572213d19f1152384c4fa424b884e142420f824a884f0de4043814908c2109c52445e994ca0de40438149146a28f45208a391442155c44784370a0e1c5c4fb85690d8e22c445b8647021e26e2255c873081f0e5c1cc850324a213ea11ec4c701fd05361c983970a1e0f247ed4149810e20d426184ab13be05340a48a150cd2103c49781db1e3e22bc31e810f137a0c9c1c38ae3134208f44b4440f829a12ac4ef8835098628540a489fb081e17a451b86c7142a19a449781db1e3e0c6405588af130218f40638af714a61e3c4428a828bd317a4334c43f125d17a653d89bd033a26043c99158863317a418c8c2a8a8f076493444ab899a20d20a6c547099a277c0a684ab087e10c449244ab8f12053448e91b5115e18f425581db13aa02343b08a9c895712ac3e88912895705340a48547099a12ac24c86690f1e1d4c870466987260e5470284550f9a05043ea86e31fc912ae3c4814d0292151c26686690b22006c2cf800d0fa2268c4ca863715fe14244cc8a7b144e261405281c306fa02741ca8399223a253c045868f11fa3bd42558ee68fa305244668546870f078c3c98373070d05362a381490fa2248c78f88af0c7a076c3348a17099a006c0068397141a23344c9809d011a1d844da8a7b089a053450747d1924610e450645478a8e250a33fc789177d19a629d89a68a8f151c006801f01fa19fc958814907260e642a084a50d2e273c48e889713ae29ec49d89af13ce0b3c334467f8292106c33f89df0a8234122a3c149128625fc2a3841b0452277c33fc91d087227522a3c10d0292151c25389c913be19fc5c8891c8cff273c3e587d10fa6223446788e90cfe29ec49d89af13ce24743c382cf1c312726086839307321e240ec81ad24d21a5c97f497f862a2b8a334c7870cd105260a489f2910f0e541cc86c512fd05260438149153a13344ef8a7d0f02130c4ed855b139e27345728015001a27542188c4511521fac32389e7238e01820a4c9cd010e29f43c085850b46164435c83950732250c08789af02922c2418d8887139105264a18ae5003e0e4c0068399097e276c2ad810d195a03f44ad84a503a22c3429a89d713ba05243244b0d92760b92584c943010e277c58484da939b0e5c1cc871113992c263c083950732467c4e489cf02163dec48e49cd8e1e273429789dc94fb0e541cc86c50d8e29f2207c5910b32103a57fc395072e0fdc1e483a5089a3fd256fc41b12922b7a230c39507321b1436384608f731ee406044f18bc613c244bc1d7227e225a4fbc395073227dc8cf8a36923f0e541cc891e92ff1b1c4bf49b1872a0e644d8919f13792b3e1ca83990d8a1b1c56746498c9248e23f1c7930fc52bee388870f140d2be63228647147a29ec4e04af7859e043c4de4aef926a022c5164ae788761eea572c37d153b043c4d74a91838a1df253ec9c9233e276a501c43903b6413a186c7850619280600f800d1c5527fe3cc838493fb191c32289b714f6288210dc5cb043525fe4ff919f14a908f60448760847308f411c497b86f60df44d8495d8a1221a2031c3970732018a4a4c395072e22fa49dc395072e193c22484108faf0c9c08a83430705179604783f28bb314dc4d3438f89aa493425e41258b46007c1768a9c821f29ec2ec8505123a043c092838f12b6275c4f386450fae25ec16b8a91195a389c4ef8799251e179404347d7923a279c0ef85050b22167c84391b313e6021c36386350f0629ec4eb86450aba2b5465689cd13be473445480d4871f256c2c8859f210e2b9a092c10f024a0e3c4ad87d715c923ee18282308faf27241938942871f04943c99087127625740f1838e824b0494843895a8f7f077c8d941258b22049448e8a7b0b3e0e541cc895b13ae27240ef919f127e276c4bd87bf010e0ca411186348f7f075c18e8897139d049648e8a7b0b46007c1ca839915aa0bbc4e4919f127e11744ad89f313ae276c4bd8087195a043418e89df085a3242087c5d9123a04942c28ad5021e1efc4e485a3003e0bbc53d83950732467c49f845d03a6275c4e689db12f6021c2ae80ab06f2051c086831d20fd1efe087858515aa247453d89f3139a042c1bd81d30a0a051c1af89d70aba02ac3d587d923822752087c91d14f6043c05589d6821f161456a891d0a0a043c4a185a3003e0bbc4e4811583c60c9c08a834d061d043e53d87bf15aa043c0a389cc8f7f155c2ad855d147a25242638a36821f2b5408789430fd227344f988fb010e1d0e3c08a7c821f0dec0e987d70212043c3a18015001a01823a1c943072a0e648ac876b097a276a347c397073205240a389a30a5e263a15cc397073228042978a16824b1764092816105722a422d2c7930ea60e1215cc01b0b3e0ae41118751037a0da413d90ea85731e4c2d1801f0036) (ReplayFast.packedGroup 6 0x35404381490b4616441c980c1002a29640ce86b70a92267c52f40158146030453d80d500c6052400d859f002a282406281250a9636143178278824b0e5400d8393001a0e6450c8a51233e04944b6809b15de4bf2062c0d5010e05242d1859107261adc2a4899f14d100562ac80a30182289c0e180a5072a29ec06a8063010e05242d180150b22006c2cf8599001a0e643c48569115222bc31e819d0d6e152441e84d30d861dc48cf823312f616140d8808501360abc5058afb124209f44d9869d0fd6076c06282ad1f010abe2d1801f06d64b220d8c55914f60e4c1cb82c909ca1fac8bd8ff10d3a27141578f66833b028c51381c3072a29ec0a485a3003e006c2cf8399033a1c7c317827906b206c4176419d814629ec0318087124226cc230862f131d030618c89d705ca0f2404387890ad222bc31e8931033a268c05581db00c6281c051834d12d6022c060434d83ba0dac332431994b20f2451e42e582921372051c0a313cd04261c98edc81ff042429380ff12e10b261c983991fd106c68cf84d28147028c2c8859f021e18cc1c980d5073225540a4801f001a421c082410f8292168c2c886bc81470b9408783990d8605241ca80a31079043e043878701aa018c1cb839903620b9418c8437021e0b2428d856909be14bc456898f11ca0d3403180870f0e1ba42f182b8869b0c5439942c985ca06c418c8437010e1e1c06a824b0ad222b44728087029216442cf839507321e4c843854b0c6e0dcc39988cd07120c5426b81bb0dce12f434b87710ea9043e16482d5021e245218cc10f13820b3c49a424b8a36143c52c41b185ca028e03180a3021e26cc84482c906e6263a051c0a3211105d67f78ee307de3f72051c5910b3e0db431b406381aa27540ba85a30b22052403186b7010e0e4c34e85271fe205240518063029b152420787690aa605162c8859f1c4e18ea051c0630146256c2c8859f195a18ea07fc505105a198a075c55d0c91028e0b085a30b22052403186b7010e0e4c0758551014603fc5148511144503fe051806302c2052407585510212168c2c886b7010e006c00680ff148a05140a6809b072e0b94775893b15c10536045892c828b028c1af80870f02052452481d511a903fe1c9899e8147018c0b0814901d615440848379010e0e541cb8399149e221c5198a5f0e2e03fc53487890cfe223c22b88a914aa18fc44c8e8514860e6c20c824b014606f41ad8675071103fe0a48a4f02c2007c1c9800d028a03fc977894c828b05245278a5f098e053450f40eb81d61c440ba4109821214b42948a4e821328cc2958a2281d703ac1cb8399036204243b8814509f506c61cb83990ed215d427d410981d604240a2914882eb018c4f9414582c2168c2c8814900c61adc043801b072600341ca839701360514172893b02ea24b449c89290d3a15cc430417580c60b9449d8573011614140a3814900c6021c2bb923b23821f7c47c81750e86293a0bac3931112290c2118edc828b14140a385a30b22052403186b7010e0e4c1cc8a33144624943c0835f0d3a074c205817501ca25542b980bf1fcd04261ca8399038212f45e7842681d7018c0a48395073212aa051c14700c6021c0a480a30212292453489350a521e0434e80ea8213051c3c481d5015a235449c40a3810e05245168a33144607540a240638146018c0dc85d902920e541cc84dd107a05041a640d582922762051c0a313ba0c6408480d5036205245118513072a0e645068835098e289422c83a50ae63fda0d8c0d507ee042418c81b10145109e0a484d8883f1e1c27843cb82160c6c484901c8363258c22783750e29035608483190836277438b855901460de404383950732288453d893b136e28c450689250c8e0b3c3c385e301aa2322084c31913ba028c1e58109089e29ec28b841b010e05242b9841f084e24b44dd81b11495109e00a800d109e053220fca1d136a248c0d8c7870f75042600d8335003e0f2c0b0815f13ba145c18c841b02961564051855f06f2005449d813103ce02e43e181cd021206c47428869114224544c287e106ba47020d8c929137226640e9808b058e06c21e5c9dd02920f2c28789d887970c6420d89dd0e2e15640518379010e043c8438acf12a621a44b2893b121a25bc4b08787059e178c32388c8829b021c0a48393073205347f48459146e24ec5bf8e050bc63fba18cc0a31a0a028c3a9908881ab1b143638af11449028e04380d50146296418c862f13450c665148931033b118408789be8147107c043814901aa1e240878427111e006c317800d013a0f2c25680a306320672256c78f0292168c2c8839507321cc48e3854b07121af40dd87550752135a1e5c35b06ea0f2c48e419d803e005400d800d132a261448989ab12ea10e44c6819d13210c6683b801b066a167c13e839507320c644db8a2512fa09848cf84ad13e90c6683b801b066a167c13e85e9136224544bb86c7063226d22f4c26108c2243c48f84ad84263d644ac89e888c310e40ed8f1f011a22bc31e8760884f18bc511899d1456421c4b3441f81aa05245168a490a1e043c4e0841f129228f44348adf1269107e08789c100360cd42cf827d145a143c2d1859107261664006841b10d228f45138935037a1f0c4cd809d011a205206aca6506f2021c0a483950732092c5118a2d1462))))) (q (q (q (q (ReplayFast.packedGroup 6 0x640f481f503ee002c04c89870c16022400f874f03f63ad47598ebf1d9a098c10982150cfa208c17042b992320ae4068801903ee002c1b58495130e27c41b4837506c2255c04c80891d69125615c86e713e10dae0f582cf058e261c4f1862f13e10ae648c89790e5a12541b591c705710dae4e889e306d607ac304895682ef074c29681768dd3164c2d086368dcf0dcc068405580aa2c0234dc51918f515f62be81988d1f053c0cc42798106188c13c446f816a008222dc07708b5102630b85bb0ba24094002800707760ef41f384090b06063c822877d0c021e34237467f8b5e091c85f91d503fd006e387850b0fd622a400d460f8eee1db438445f38156043416487b88be3075c3e0860e8aff17cc2bf85f08bab175465a46698b96010c15583b12056202a006c00d11c1198e0068d0c8c9300348a545f9801a17e2136c00d04d9032600680c8830f00340c3418f801a063a2c1c00d0b05055e0068156839300340e4411d801a0472302c00d1911053e006814e8beb003467c45e9801a36222ecc00d0be9169e00690048b4700345af459f801a37d22ccc00d237d164600690e481e300340784585801a428a2bec00d11d915a600690da8a9700348654549801a429204bc00d012d151600690828a87003447f41a1801a0682289c00d0e351446006901e8043003401044f1801a169a272caa3191d12b625682811d7912b679582851d5512ae0f981f50472050411a8b5488c300a40f8c67d1f590336066867d03e1115e3b986768873164c2cd860687eb07541fa442f83c61f5a213c0b51035109601387ac883b16b481643df8ca60f7a00ec01d1ccd103e00e8e7c8817003415481eb21b10ff61bd905287ef109443543f58f0a23521d2ce3d1e950e6e3c48894872b10fc86743938a522cda1b5c37101a10d860f589cb04c2261a1aeceb5050e3a8a068c361210e03420f2c1e50af90346068898703f207dc1b090d106ba1a6c1b5436193e20d8432e838c86c3278c398839512ae261c1b0839287330cbc4ff439783f207d452343958f3a389c068439384fe0064005873101320daa1c8c1e321650d764c389cb06ba255a1b7c2bb0eda08a60de838a83d70dbc4d681eb04520e44228436f86de25e44d691c90eda456415c439183ea07dc483436f935a07d40fb8907135a07ac1c8839306de24dc2168a3e8727164c2cd823503e607d430288ee872326b411a822903e607d40fb800b14c20dbc47790e90fd20e421b7c229135a07ac1c9836f12650e4e11489ad03d6110c2178a3a86df10ac49341eb816e196c0f5422983ee07d44d682bb239206f43b68907228245fc1148541071908a64d681f5228207dc48391c90eda0aec0de917f045214dc1c64229935a07d48a081f7120e47243b682bb037a08a48bf8c070aa207cc2c985a103ee18dc3a982a68453113c114838c86d707cc0fb836b06da3a9c1428f2686db0a041478eb886d707cc0fb8f2e86b31c743aa434d896e0ef2198c1e10a86066218cc7390eae1cda172c1d514e90b261d28867111a0ff43b192288573002c009805e855f0cc41978064855b12c4898424b8dda1be43be423d8cde19d434141b19aa62e9428c8d4a833b1b342ef414d899e15220a4c7950e0e19da0a2cf95170e3e62076c0ed1d9104963278c5c823f3b5c7e4816b1e0d043e0ea85230872022c70740d1980e0342084c1690f2d041608f86db1e4103fe2d8863281ab003435586b321c903161988ae281830cbc39940a381520b1c063400d801a1fa441a40a18f2a17fc38440639196135200fc08904c23ad200dc785218500561b387c4801b275403183970732028c00a841b1292003426f852f140a107415c400d803e052406a80a3002a03fc062800d0aa21e6c0a2400d8836006c1c9800d072e427c4788108803f028c00a841b129225441cb839301420e647ec8015083608a406080d50292168c00f800d24123f7c24181051e11028600a841b0452176406080a3129203540a485a3003e0e4c006839507320fb40508ed91dbe48241fc8ee51472120c22c8e9b047a28da060c0c1002a106c00d8393001a0e5c84f80c50452042604d8ee0818b0054051841b12922542060c0d50a0a146c28780c5134e296200ac0d5029204240608109002a0524092814d021d049600a80a301aa05242d1801f0b220e4c1cb83990d7a043c7ec8fdf09063c248008a010c5e3b6c7e0898907260e5c1488f92821f0e4c1cb8fda821300540628393072e04242b98fda82130e4c1cb8fd6802b035403180870292168c2c883970732005406281090a5e176435b81251415042600a80c5014624ec06a80870292168c2c881090d6e043c092c69d07263fc42b98fe6821f297c1e48a428213018c05180151276049408785450142067431783c912d604244d140a18a8a028c00d800d0c5e02820cec0a3127615144b2862f1332042604785730211049650383c91409043e05180c501aa052400f8393001a0494164810f0e9e041452d8ff0821f028c38f879b021e1d52092c36f0e29031605180d500c60524282850f0a5203fc42589a7140e0dbc4b5401581aa052400a80c18a0a092c4d380fe802b018c1cb8399002a14bc50480c10732018c72380870f1215a4455885d018a18bc05140c587320e5c297895f07ea263a060c399002a05241ca84aa802b) (ReplayFast.packedGroup 6 0xfb47c943db968e15b201ec3db0e4a00f420c44e18e6a2144273405380a6013c0e244af9a1e0c6c5a944ab9e1e3c3423f8f1289531c7c1b48754865708bc8f9832b208d0d1e1a3807f1c0d125603f81c488eb1b4442641b58e220d7c0da447383be054c1b38196841f16bc01491cf041e23743fc8f4680bb0cbc3a840038006017202ac00300a9026600180988873000c2ea4409800615f21fbc003081108f6001823c8497000c12543e1800626a219dc00306750bf600182fc860f000c18343d7800624aa09fc003027d056e001815a879b000c7ad43c9800633da1e0c00319610e6e0018f88872f000c480439380061a2a1bcc0030d05089e001822686d7000c80641138006044a1b0c0031c510d5e0019050866f000c37942e58006494a171c0030d190b56001880485a7000c82e42b9800642e204bc003012d09860018544842f000c3754215800641120fdc00320bd073600190308397000c3be41c58006073206ec0030d1603720dfc00300aa0eea094cbc506ad00de02582552279000e09481bf006e000c3b7855f0ac61de424b84d309aa43fc9814129838a04a42b28cbf0ac2330c1e48cbc838b49e47314129a552397c0948e7507824aec734412982524a520dfc0372536000a0d6c8f505c906a624c86be834f0014884419b85e60b8a094c1410abe158c38384da818b3c0c9794037806e1dbc0df83891c4e0dcc1b040378572157c66a8261006e031418a81bf0445031606282b90a0a06fc0e285610aca066c94981a9034e142c6b289ed1a5e04a40728199010a07ec58341a78336158415c80c503524a4c08685651aba36046938785100104a66b281d9021a04a43e5888d13da34bc98281ac8337031428287750ede06fc0e283750eaa066c25092b6818b158415c81a704c2072c062855f0ac6134c0d3c2610a0a06fc0e280f703360dd419b413b801e018201bc03702c2098201bc1a70abe0ae466a803701ca0ae428287750ede158c2b08565042a085c3c5813b1ab635745ab850b0a0e07646b28d5906ea2b8c3aa883f062a1a5c9068d62842f0ae42af8561210e362a09dc78b085604ea10ac037057214143ba876f0ac203dc0e58375018a059c3aa85b90d79072e0e5851d0a0e36020e5cd710a1635a209dc0370ede06fc1c583150ac20ae4843929301ca06b409d81a8835b04342a341a988e62d6a0d3c03701ca0ae43b7855f0ac20dac0e5847517622ddc5d98215034e2cb42678bb503520b4c8ac8b6c83532ecc2578b9e834f0ae42af8bb10f1611d408683cd0a8d00de15c8505037e07142b0803703320dac1c98215072e2ddc5d98645034e2cb40ec856b05aa2a320d3c77506c21dbc282836b0c8a1e2c0d487550ac20ae45d78cf3039615540d38369173a0de438b84cf042e2ed20d3c2b919e6072c1b581a7035a133c5da41ad8d8a0fdc5cf41a98ac20ae45d78cf306c2072c2aa86970d622ed436283cd073606b48cd84e303521fb21e6c76f037e44621cbc505038a06fc01b81990726158415c836b042a0f5c2af856502d6112c6f443938572157c66a43618572157c2b083571b0e35ec28c8bb086af0d5c5db850b175d0d5e28685251b010cde15c855f0ac20b0e00c8cda84c30ae42af8561254500de28287750ede18e401b875506ea072c01b8505123615842b1816708f64a94252421588562ecc2868d7c83970ae42b082150396147c3f341cb975e141c5d541678b3a163c31b40378c7215842b29079057214143bd87750396158c0df81c50b721d3c31b819b0b2a167430c891b231e0d5c23d870302ce0f5c01b821105860cdc72b8e3502da098219bc3370eea07141ab82b906c213842868e3704c32e745bb826117010cde3ba81c506ae0ae42b08baf18823464643816d04c238ba0b3c505037e07140cd85610aca41e415c85e1066e059c7008e551d0205b48fb41678a0a06fc0e2819b06d60fe40b3436b8572157c2b085651aba357c2868ba882cf157c2b28dfb0a0a06fc0e2819b02ce0d8615c855f0ac235ec5d884e102da39620b3c5e10abe15941e682b90ac215942708d7d175e3574322816723390cde3ba81c506ae14140df819b0572157c2aa85651bae380c72b8e351d1239ec0b68475173a2ec45bb8ba9176612a419b878b050610ac32288c8857349e415c855f0aca0d841f591a324f20d8415c855f0aca112c1f783eb254a37a21b0ce630572157c2b2844b1d0e4a941f88de685c316ec31b42b985721dec3b792bb0ced0ae617085650ac20ae41f083612052398a1b0cde70ce60fc474342e187d6157c2b29291089a39a2009c0131a0d0ae63bd876f25760b841f583ef1cd20ae46f442e18c2e4aec74383f11bce398c3bd876f057340a433b4263800a48b210ac55f0ac208545dd8bb10a1e2f0a10ac55f0ac22de41c98d6a84271b3436585a683f7075c2f941f389de28420f4c62d023a17dc2d341778f0a3dea04cc02b11bd01763ce868a803f21dc03240198a7a335428a8cfa802724f45ca400b8b42164c00c863b057208d4009800b003e271c1cb805c803f2464068837112ae0d944e5801913e2007c3ec817713a1007e068836513960ae40fa81eb12320b2c1098e1f06e2255c0a381d3015208d41be87ab021625043f484390955006600c80d106ea255a00cc6e7057207ac48c82cb1216058406881f903e6)) (q (ReplayFast.packedGroup 6 0xe947a743178b7208f435f409980562a7c04c43058b72251431a428f86f2461a140c439077a1b4c2b441af835e0a041478eba85f70e4c85842f98db229341dd42e58ed2115a168cc0d25550ad619786ca852b1e6423a428d80aa0ef2139c439069a072a126c0530455029e2c580a682370ae411340af8b5a21ba01cc0af120a0934453803904fe02bc126879305061d0408d903702f5093605789050aca1944126411b8f2602bc141827f0e821d3c23a811b057a0afc0e581bd060a0e2a11fc6d5039505c6141827f02e21e4c3a0817b857a0afc027823082e3322c4628f6a822b003c0b8411380aa0ee2087c5530a9e122429740af80720a0c13f8619068e02bc3a587410ea61d3c1b490872152381c2808007001e005c139816724c2485c0bd85bb039621f4118868b08ba045436d90a101fa11ec25640af84fe0a0c1a380390c72441c328879d0cd602bc1bb810f069210bc0f1811322820992057c651068e077c1b382231c0e21f44f080ae821f09fc31c86510cd6106c30c863b0b7a1e740988283220e0ddc1a481cb0d86043c168828d06d62b5c168827f013e0a0c1ad8ac715a229c45448ac10a421e140478317047e0be2146c039051a1b6c26d428d866642ec11c410f84fe18e401c813105060d6c5f28a9b17be2dac5ed8785021e02b2057c0af038909ce15481eb0ca218ac1398f2c84630ae4118427383960ae436a8230849b04c43b241af95b23ca201cc24d0ca200e43358131120a11320bec615024f1c8c2784039849a0a0c13f803906d2049a0b8c0050c0900e612691c704fe049c01c828d005e43d2093c619127e3cb47038221250621b41114039849a1944335813100721baa066c7dd0dae13c201cc24d0f3a194414183490396186409891c7055207ac11080390bd21c6c2784039849a471c10f893f04424a0c328866b2422088c0e7827f055207ac13982b502e20844098828306920b9423e879d03961b0c1b383350c3219f420d825f06b616a42dc826500720c6c36f84c1113a1c640be83c7035e03345a48cd519ea32845ca8ad1011a043429683f310be219442a87cf1052203447b812705f60a541078318819b1e142b888ab10ba0f14066852102f314945c540cd8f0a15c4455885d0fb622b4414889108ee445480d870d13a6325c6688b8b1682042c89682fb011205e41d380cc878b2b1c54485210bc906be66d8ad71a0e2e6c0468523112606bc501431b89b612cc25287190a0a4abc0438739078a2d2418d8ca0878b1e04141835b236a11dc45686e307891ce6653831b169d00e6141835b19962b146628b89197a1e14047852d0072043e0d7810e8d371e0434d406380c61372381d24d094a12cc26d468d87261292243c00d0c1d0a460c78486851b00bc12787032045093613f828d0b7a0aa40f582832046001c34685650e96093414888d707150936126832f02360af2346c68d06d2381a36cc43907751b5636c86d509e11cde0c781570a011cd630f81ca8e1f2e348e944d78dde1bec0e544ad894a135a146c28304fe1cd4146870f22b10a36850827f055207ac148828d095a0a0c8c2928a8e6b0a0c13f8251065e046c537873488b700ac22d473590fa0af2392c61909e10a3613f828c895b2414804845309591c6e3ee84da8e333cf41478ed2897712ec26d47178e821d2c0e547158dea1c140e5470f8e9618e2381c17b05811bce2de863a86a70d4c70846eba2821132141c2830dcf09fc13a4353839a0d4a366c63b0e3213c2365c5e90e111b16047808d15151af61c18385037a4602349c3e1060e18ea32cc08124b50a4632c82908d1b16f46fb468b8bb623ea1a9c3530c690c26171830907c213c2341c54f0aa6063c65243af875e3f0a302c0110c09182e26091308b434acc15e42838c160a0a17ec7710ed21c22148c7770eda05ec08d8613258e0034384428d9c46458a141c283051a0a449488ea8851b0a0c9488f42824304840e2428384fe1684146828f05fa0a0c31591d11da9158e315878f047a1cec2b14283851a0a3c13f82830c323b5433ec5bb0c750d4e2f4826085fb09fc2d0835282e300ac95e81710a220bf21a9c2830c320a3c146827f06a517563a2837886a70b8476a428385062a5c1418905089e0d4c844900889cb0c04283436d89720ee2141c60b06da139413f828306da139413f8ea7050a1754793428385060a4475085d58baa42aa1b6c36d0c1709fc2d0436d851a09fc1b690ab0baa13922f9d10722c117560a091848b43027c39892d08b271cc404f458f8b624982272c27f09ca42ac03d807f0abd15ae097813d038913962c784e51e4e0a142b58ea68b1f13942b5836c839b18540e6457d814e18021cbc397013913961488283051a1394750856b84fe429c04f456584fe18e22b1c2b909e113963a884e48abf21b48c2812f0389139630c8e4f05220a342af827f070a34843cc863509ca16c42dc8ead0dc63aba2afc55f051a0a0c1488f251c9e3a920a7c14f0389158606b80208abf3cec140828f1ef2393c76844938b7e124c4a34555810e1a4c59a416582ca470a2a3c15709fd15163a083608a7b3ccc76382931f1914560c784fa800300943e387b50001143e0af81c48a1b16bc7a340db81b60712285d153010a12b479982891ee1141e17182ec89ef13dc54844e78e3a057a271cec51f2a) (ReplayFast.packedGroup 6 0x1f4405a83bc8c37186c83343f380e60fca3abc2a50ea1020e0418756901b01f40e248058baa1cec21c86d09003074c53f47ed83b6075453647e785421d4235ac6ad0d6a13c23d1c3790f4509c613884f08fcb2f7c5f28b6b067a2f5a028c05108251f863f0808f011a2a3a3f0cbab01122bf206dc0db05d91f7e05490968dab0d8427843118daa0c423edc74f0c751a9e8ba84f08d43072c21c86dc8b031a9c2c086a085df036c17743f187e23ed23ecc43b086e2b423e8c5a308211e5e16980b88afb1f441de43eb87d61e5c2be47d787c203fa3e9c78b0f0636da3e8d08f0871068e3c081a28f9706340c281c48a0710c459d415782ae140a39ec73d06c1060e0c5818303891f162c590e68d17026c46d809c878f0f1c31c46118c9a177a255c6110956121434545438e760ae42a14641999632a419e8b88833f067c5b840df8b5a190410040db81be036a3e1c61b07cd143e1bf83650a1d1f063c687088f771d3c69047358d121afa30dc61b0e691ee653c8bf5087a2fca3d9c6ff0f5b251454347979dba0fbc7eb442d9e062c0c2168d6088431e5c21d842115911e5e569842319c91df612482431ea91dee3f28a8684c3098438b80d08cfb19f479f47798f32389a166c2cd17c22a6c1678bd0859b0b3416582d718ed0b3656982cd15691bee66b8ac708863352329c6fb0ca51dd67d98ed28edf18c436547678a462e9a3b2c78d0d951d8e0de84188ec33f2477781691e291d5e471870c8e871c6c0fe47398f0e2b9a394c86303951c8e48290a90bcd1c6e01380291d351c660268b0a8e1b3d141aa91fa800305a400045158ae60412235c46b0a291bbe6b58afd088635b21e3c5b90e8a0f1a038cf911f263d747ca80711edd1bae2ce87b28dcf00e48bd46d9971633545098cda8daf3d247a683ef1d51194e37783e1030d0e9e09c83a681ab002c06a41c981a207221f5c41b07d519268e4864884db16341364591801616422a4c00b0a910b6601c82d885bb00e416e42db80720b6a23ac78708e900f6329803c89531e4c2544347853a0d1a368c62b0c4a002c27840eb86fa03aa361c03925b512d601384b4878710f41e14285850a230a084c02902111ade24690de85133bdc77d82891d310bde01c82f68d2b18b400585a70a96177a1faccdb195633541fa8b8a8d1b1e7482b45658056026c09dc00702750c2e2b281f506150fae1f5857c8d1712047f6467d848a3ef21f8cfb707e23b4a0acc01702b2378a31ac7950e11187e0c786948c3b0e4c28a46119fe2434c25540418ace464c020460596de153a020c0410a3a147c5db45e589b615a6315878f0ad2144c3ee45638bfe179492e85630b9917963c785e50ced158e3c7862b0c4a158c36545e58c9a183c2fa874f01a1173613a825c819b03340e545c986be0fd22dbcb3123623082244c4890ced0f262c48c50868b072c1a283c886370554548815306350b26086812b05921f2a2d0c6d50bbd163e15c822c83f716542ce86dd03f50a3621c828c86bb072c19d839303e60d722c4cb6718c115f67f1909f1dc114f60f991f089af055c2c444ad8b923aa21fcc78521f505f62dc817d09ad0fae1f883eb1db50486169812087ab0de435b43ad8dae177a1cdcecd1e6e0a247ba436d80723b1479882891edd041608284da80e3184403883f907aa0eb21aec61f0e550ca62df9024858f01541b681c4850f00e479982871ee10a2e01c853c850700e414182c705260a2c79142c780720d72141c0391e5d06c6312862b0a2608fa0bec7410c2a18ea094c129036105c60a28cbc81330c3c2b2876b0eee4062009c129002500e613f8283007216c404c82c7153212b40be839b06524acc0b8439b82fa0b1c04c827f050600e42568a990f320e2c0de85cd057d0b1e01c827f01320b1c12a85b102fa1682168c1d715250b1e04c82d082fb00e413f858f01330e6c032809902fa00e413f85b70bfe096c12a90a1180630b426d8471058d14062fb866d0ce616c400584f10756185c401439b807209fc8e386710fd214020bec0390b620a0c13f817d0bca0d1c1bf839b00f615f4703417d8bca186401c866d0ce216c40058223037606f481985d309e20b8c0be85658daa0c3a0bec5e50446078c01c827f0506002c0de90330ba606ec2d8861909e205f42be856482fb00e481985d3026219b4338800b04fe17fc0be83cd09b5179613f8283007216c489d857d86d2498a0bec66d0ce219cc2d88811016e442c0be89a48133299c13f8283007202648e391890ce6065468285ff238e137495285f70cda19c42d8800b000613c41f090950e05000e0018379094902660159049013101fe03f927c8acb09ec79685d31ec5026644f80988a8b0de4346452f83be088a163d2af058e1552256c6c90e9612b21ebc61d07ad12b625686c88a03122414142c5858a153a1d2c5b1074912b62a29058891316c480586070a8a18ea23ac7890f02374222bc5b306f21ae21f9c07908310f1e1f08636869b16c42be4127839607ec093417d82fa1f7201cc28304fe00e41a6802b153e15ac039809c869b00ac1a643c59f6a1b8c7f343a7834e48420d7c78f0502072a01cc6e700720a0c13f81af21560d1c30c8d370abd06be94881ae874b0f8431a436ba1ba1c243688232869b2a7c8c292bd113e0b4a199c729178d0c6e1f0872a8633))) (q (q (ReplayFast.packedGroup 6 0x195c42a426d801609b20fcc1f90ac107de0fb872485031dac140401b8ab2006a0d8c78f0361000e3ce8002856b1e6415a430983f20c22220c4410be111be463858085270a4c7984437870a240c1c14381870a0e0c3b6916e86ff00e46078ab3059e3192149cf8b05263b1208ac1150ec10d6601c91e118450cfe2aa9179059e4aba180c51716f50bfe0458aa8850f0a1c7c642e983b21fb2169c7910a6e0d6215dc089182d06b6321880d0a7d05fe1e28fe482e706f439e416d8b2e18720afc2eb06020f8208fd29f0045013e80b85e7009d046623785a3100504560b6811e81c344e4011cf1b220204643d980e10046144c08c82af065a0c9441a9185022a0e041b2837f06e205fc2b687cd00de175c6828173097e14d444d853f02be143c208879682e721dc043817310fa342c7b08cec82ff065c17f4115864a0cb415780e10046144c08c8315211204542b68d830cc504560708023211210dc0cb8f9481c30454196817f064a0abc011811923de06b415d833f06ca0dfc04384550ae62b3441a844f0fb212fc44d80e119ae2d04563841f192d0aee0d6832d064a0abc20d802302320cfc1b2808710ee0aec43e8cd7172e342c296859485772b4c55a8823158106b601181190c1232f20cbcac50313331c1678c6a82ff20d401680fd022b32b422a40a5831205fc169402384ae20c412882350a26046413f83150552450408a829d057a0aec31f876d014a011c44681ad055e389c196832515aa20d402f82e90046065c2b683190f9a080436180870fde1fcc40e881705b21b947858fab157e457a0cbc197171106b61288115053a4a1c15e4197810e2b1465f8ccb19522cfc64a878103a61574962411584a20454015829f0816050441a411584a2095c2898119054e09a442581ad12e604544468196835b0cbc1289141026e0c5419683252112402404381ad08ea1ddc34f84a31e16178c0b48ef0826f04dc0d3888d805a04dc02f484b84a245048b9483580124b3a418c84b1ea216ac7a748238c8e22e20cbc2bd05820a7c0cb481588de105a404c083054d1ea657e8d6d0882348a3bbccc5192a40244048b3e8baf0e241b2808710ee21ac43e81ac8a270abc026811912960ef40a0806504a20eec8a091eb0dd6175c02f802d230e1ddc25f87a912aa144a3d4c7a92112341465683650a0a1f6404388671046178c2ca47a9862a32b441847778eee22446c18f948eef0c543bb8d83064a198e04384750cc51dde18a8437064a21dc0438cc5192a11d4404469f96562e544048b848cc721dc043866310fa2b72331cad10c63202456045d7809a050402f802d00ca094408c894b08aa20548f583bd0ae612fc26292130956144e656851284d709ac2054599a3e20a9a08cc14115d6198c0328251111e374c22a8d83055e0462234c69f03fd04663bb8235230a002c318872d04fe137426d847d106a15b418c806f0b0a166433c846902321f3442585d70042008c3d48200906b22347ca466395d60abc0328251230a002c31484dd09b620d41d686630da611a408c85d7004200b418386b50949223e1578893111e2bac0a0800b00ca1ddc3188455086e137426d8f9500de161423484bd03761f8a449caeb111e050426d806504a20eb40a084db09ba18a400586630d6a1b4c23483070bae45f4252488f855e2bac4478455112310dc7ca488f95d6058c1288835111b058c5a3914100dd20d6005804d0282137426d805f096e12c40168307094a1d1441a48898972136a443c35123e521f6167841f18cd21de5a58a71059e2cd2439c55d23410d4648283511d1e162c87c4871897e4552436c2cf18e921ae5688ad71512172456140ff840603fa0b6c16d02de3a721e0c73b0e8a0f02418c325010e30bc64a417394e22b045448ad702e62b2a37dcb6b17be2f944188bd68817102c15d443b998a2cfc04392f7192910de37d8af5087610dc579486989c632f2433cac719ae0b3c6364865a0060a9a427c573095520568a0844e8a9310048bd4351920a3a3c2a48c9305750386252917b01c2205217fc84f1f290bbe7cc89e51d89065e0e181bd032d08be937835107cd08ae17f830105de2a440e2404f845e08ac517804f083111be058846e87eb20fc1fa4861809e105a42fc5a310a9217620b80b10a7d0406080927690ab0ecc1d648518572198a427ccc7158a10ec65e484d8b9e0c1a39ccfdd07da3b8a289c087171e2b2c6388ced0e72333a1a7c0d10c62144c3aa42ef838a0d3c177484b8b5e16b47f9482d8ed620b227ac0191a0d0ac637782b0835b340c5cb8d0b035a32da070c0e109e916565698b971a1632dc0e985948c132e245628ccb198e1824635483f99b62e2c1af8caa906b1ab439d84390cc520b63b8877701990ac66428afd1a2635bc6b682b117e11f666788c71171e33b45658609199d1c7e37d87d911a5139e11682b90e3e08b4115824d0572003c00884e690473fcc7f58f10802b00542be481b9d362cbc772473d83860a32353caad01162dea16ac117079909c616a82710d4d1b1639e81b6837f01540e281bf0162008224ac07b09291a9e16a86a68827104c57441a383ae068a350c4b70d4116560459060876f0edc1dc85952485104e3628870816b104c1de800f016a14fc401433b89660cea3d1c4990f45205620181c482ef042c0bb47d19006) (ReplayFast.packedGroup 6 0x12dc45f400380063e5c336867300260eac05880811005004e00586710cda17dc2ff8f9700060064003867303d218bc2d8902507760de417180130a8a146a009c00b0272136c36982911c4e004a00cc003000e16c48128259001e01a47cb85ff0bee19cc338800b00320eec01984f103ee1b4430b83df0e6e42b400980f107c203cc2f3850b050e01cc25d818281e700e493940f18c2e183411a814500723f447be821900a309547b240338cda002c2fb8ce10ce23e5c2ff85690db1006600585b10bee1b340018007002e003c7cb866d0ce60eac2138815035e3382001cf970bee16c433686730ce2002c02880190d9a09642cc80330b3a33842e7800307ce03c41d586b5100622fc416817281e3338404f866d0ce619c41dd80f10a160b8c4c18e0681e32dc4180861f0415000e33885b10bee00cc2ce80510b3233847cb85ff0cda19cc005816d220a0cac23581c3082e0fdc00140338032014400585b10bee1b347cb85ff0ce619c436884270776004c22b9159232900660288f970bfe17dc2d8866d0ce619c400586cd0066134c2b480cd0fba109c30b83bb22660062019c259001616c42fb80511f2e19cc07884f103ee185c0938821006603ec07983eb02320eac2858c16824f17dc07886d10b62002c02886cd1f2e17fc09382150a0207742c145019f2e002c2d885f700a21b340788127042a1b442ff84bb0a02160e87987028a03002c02d8059072e1a3a25dc12f0975109e10a800b0bee16c427886170ce619c428083ab038606f414688be824f002c2d885f70d9a13c430b91330da23e5c95281270a02070c0de8198824f3e5c3398019077503c6028908719c101463388e270b3219cc338800b03d219b402892a522a21512028c6730ce2002c0f486270cda18bc7cb85ff0bee16c42da854508d6004c1f38127077601441d5842701e111ae235882d1bc9049e31386730cda18bc00983e7077610441d540f18ce619b4317800b0b6213c4338882101e2136c2c1812708d60f9c1f583f48db3456426d46b58cda1c5a33ec71706ed173e00586b50ea916667cb85ff0ce21d6a138c5f70b6219b433986710016189c0f4827104b203341e6818f096a200c8568811001e2e0c90c44b59e8a1662235c18f1522419222bc5f70b62002c27886d10cf90eee78d83ba886f19c48ac43bb886e08543858fbb1f4200e433686710cba0e14850838b06b61d040ef83bb1ffe115c15082a5053a1b647a98eef1efe090c2d787c5096a09547b4445796e230845098c26886f19c421b91591f421bc422b86db11a2136a22bc0390de216c400590a109b620b431385b6886f173c37890d687771bf422b432b8b2e419432c846a81ef0a8414c843680af16e402b85dd077a12dc1dd81f50df20f8427886850d121f7432d832a806700cc04e80f723091b5695e804b0ed90f062dc86d507810e962d88c8b074a1802400c79b21e10e9638086f107491fb635190dc8fb33ebc7e586e31f99036e17180da8a87150c31947c5953602340458bc9081a2daa272c76b09c9024e33d80928f7344c47b686e4816b02d442e92768eab1b343aa863a8d9b185436645f98ce216c4005821506c217e430347b3a54a115401190a08f634b4404f4797853e0d42030c04b005601823c8c70713fd1df615082748eef44c4823888689d713ac7a240818102157a0bbcc11182a309c6108aa102ee2cc21afc71106be284a333c1cb0496199c0d045fb854617ea2a1c78d0a861d923b7c5d110790a3625b828c8edb097403242ff86ea1cc2115c2ff187d028e0ed80a281b708ac06d43d58e9a0f5236ac78f0b661cec312866d0baa1b523b0c67316851d2612a91408e7b06cc3d84647865e128a220c0a90c8e0b3c22042c981560b221fdc61707f5112e265844a8e73008c31c4725905e0c82234c5af08d108662e582188e2b1ef406147058f8a384237ac02704011b968f988610465179e67e8f94801300240088060875b18bc01140b9808e02e21d4c4b10759046e2f38419038606f40e383a9023511d623a85688d3f11d40c7467d8482004a137c26f06aa14fa0d2c1a51979198e25f8608834b325c6668cd1034a31b232bd2910045190e2dd80228c7f033426d4629800a38b230fc523060118762b98acc8bdf422426e42198556010c10c45898282236a295c7690a8d0f262c483c8887310e41de45038a061ee2287c74d0a1d13e638286f508321c5404084f88a3f3d84613451d8a56147c28e8b7c8a57318c2958b7a89f313e43e1417982f2158e2b185ee82f3336c0bc8cd48c13305460c8c1d1822069460045f1898649d22f7cb9b0a46341a180cc5b0602310a281c50314f111ee0e8880081bb03748d6847a8b432fbc79a41b18c5618942d081b08baf08748a045898b12149c63145a38b72338435c45958c2a1a841f043d58b720f52284c1b90d0513d639c8fe48033006427a4247848e1df433e42479f463ccc1238f8685870b2c636400d801a17a40ad4097812e32ca00cc2c3003214246804581a0de21922b1c5210a5a2e522b0c1cb0bbe063a04bc0f3012d0b162a782c50c3d0c2611283088a37146c6758d070a4e335228dc51b199e147466d451b8a36148467845558bd218d229bc74d0ef5145e2d68dff0bdd144e356873b0e8a2142287c6290e921dba144c0390511128e317856288eb)) (q (ReplayFast.packedGroup 6 0x1c3a105d2bd054d053e0ee814e836b06d48e380ea83fb005c13541b5814200e40da8ad5182d06d601c8c1711b603ac8ac87932222336c38f8cd519560d7c5c540eb97b6443c56382d719ad028601c8c1710ce18bc66d886714ce1e7401c80a1036a2b1c60b8c6d1682335420681d7173242248c68b8b00de021c1b28c9702321e0465586c702161124388814701d63332050c0a1036b2b1c1618bda8143219c0fe80a100ba021a050c1fd10ce002c01c80870f7e0cbc60b8b8b04260d940508cab0d2e06d20fec8670f3a00e436f806f0232106c0fe8ac7182e10341b28b8b13de32aa0fec8670f3a1b7c03781190836299c3a88731064a2b1c5c58c6d1682325c054837d13de10cc0858cab05be0c341aa8cd283f71e7c72841f581ce333a083c211020d07a60eb83ca83930ffc1db41bf846a49fa0d8c1dd0391065611a9100832700e460b410d821a242489b418d8cf6120c0679248830b1f841158b7083071b8c05f418180b2016c01041738b72152c125416d88564a5a0afc1f50a2505760ea847a82b318b4321414586760bea09ac7470d89006e3c2801a824f10541174119800219da08bcbd918d60b2c562410f8c82331207dcccb158a2e2460a869b198503d632783aa81e70a74482826481e31e1c3c18d5681df0a6413a40e98c8618ca04ac82d0129036e000866a81a73d2c2d68fe4817f4a4478940b5809a007a041c0830a5a14845d240838ece354a034c69f019900662d889970c0221344a5401380020cbc335864f110a125c1ed4003800618ac8e8400380261d4c3a880130a76150439f80030c5618943c7862f0002002c1979159003219bc31f40198cee22cc3278b5d007621a2009c01905fe004a00cc78f22b1004e000878f0c5e004c00c867700d2113404180b1801611d2041c0010f1e18bc00c80690c561894041880500160ad426d40838c5e0004009801900d218ac312800b010602562f484da80d300043c7862f0026006433b841b001611240348039097e49d40d881310c11020e31586250f1e18bc1ab867d0bbe173a034c0010f1e18bc0018013003219dc22484cd230a496c8bd878f0cee112420d800b097e49d40d8813103490066337864f05ee3e5468283aa80270944009866f0c4a18ac00c878f001645643a888d10e8218fa009c6250c5600643c7862f000222cc009803b8cee193c1ed4019801617a435880a08027000c009862b0c4a1e3c31780010016128c08e88b30d5a0bbc69685c305fe104a009c78f0002004c3ea89f90ced004e1f8862f186200e476090870825000e31788128003000c0008013003218bc90340198002000c0ca85f70b6219b43398671001600643138e27170600ec0dc81bb037a15dc341827120de0ef420b403b832a199200cc003000206542c940138002000c0ca85ff086e17ba000c0030002126c2ff85b10cda19cc338800b00260b8c06b81e90d26141c36d813909b1004e33880030002126c2fb85b10ce6002c00981e909e207dc3688617003200cc0c9837680331054199904a802717fc33880030002126c009915909b1004e00585f70bfe000c000866d0ce20e4c369856909360f542d8801300760064844403b89362a042a6883d022e03bc07a8135030206fa00cc00300021d4c0c99233093642842a940138da60a42000c0690ce219b401d801900060964171800b0ce616c42fb929f0002004c2ff915921121d4426d83151c7e0c942b4880902ed01a600c80030bfe17dc2d8866d0ce2002c8ac90890bca00ca01dc00b0ce216c42fb800300321b4427886170067404c84485090711006600586710ce616c42fb80030bfe499c3a9801903d213c430b803300761c9c1bb8f1b0a5d00ee33880030b62006400585f709e200ec0c6847302be0e2a01dc6710bfe000c2d892670ea619b400c8673001607a42fb84f10d9a185c01986930d0615dc146841106ee42848c6813109ca036c0ac9176806706141bb810f02ba154425f918d03f500663388019037200ea00cc0030ea619b433882e3072617fc3d185b1001619cc2fb929f04b200040098019006601a478d91610452200a034c3cd037600ee78d838a806708d42fb800b0bfe00cc3418f1b214100ce019812309b20cc426d403382c212b438d87430fee1f1c019803b1d360fb4784403b981603a2019cf0b1fce23ac7f040198b621d4c00c80b522b2136429a84da80330b8c1bc83930da61f741488c6910c600ec003801701624ab40df87cb0aee0b12009c27f00721b34271861709e218ec06682e30ea600cc14140018006096494f85b1000200e41b69267052500060018259253e14142d8866d0ce619c42f0823500260e4c1bc82e300322b1c0008f4b017e3cc2000c37905c62b1c11a8505072600643a1871b0fde1fdc3fa881d118e01a405f8f0b1fce3f84241800080d30de41c989551f3a000617183930cf23eb42d786a500023c2c77f80bf158d00063da87c70a0a302c0008ddb00d23eac7d48f8324ce0a147bb40698f0202548af910311b24b9a00ccecf1d363aa47728edf1036034c230802903fa16bc475868106821fbc091878114ee207465c8b728027000c12c86730ce2002c0f480130b62006460b403381061c34801821d0f71006628592670515004e00185f70b6219b43398671001607a42788693154e30c430b8c3d0fa2) (ReplayFast.packedGroup 6 0x39bc71d8573039300e461041ab8356394c2128e150b7a038c71d41aba4ce16f414d416fa3f238520a9c5590aae0fbc298403f803a00fc0b78df0807f054c01f8e8d02df19cc2d88761014e4acc0e64153890a39cc73785b10ce600641d286f1014e4acc130403f80da39cc339855d0ab200fc3b0872d0c1a080c1ec86df08de216207fc0ff02374a4400e40ff8356185c07f807d07cd03fe06c861701c6491417b80390ab603fc31c871d023615e42b982d30396054c0b78aab18b20b3c60483690e4505be17b871d0af2072c01c84c5098e1b6c0fe41538aba156c62484b30201046e06c80390aae308207fc0d90072155c6108617089201f41f240e385ee00e42ae855b0aae18dc31d86750016038c38e80cd1892112462b40e38aba15642ab8c4b0892316a06cd291003a07240a980ff01b206ac13f8e771ce63934371811b05420a7470a8e31004e07ec33f81f10fde161c33d8e45100e099c735833501c5046e73b81ab02a603fc72681c91ce6036413f814b0aba1564729816f1cde046c70a82a703f619fc3f785870cf6210473584eb1cc201b41ec411b9cee06ac06c815301fe3934729816f1cde072473986e30b7a03448e291fd0c9e189c33a8555023505be2ac85570e5e05bc11d88a50a6509c62d88753003218cc378870107c108ee397816f0475072607f90a10ce611520a9c14b1bc1046e2ac855b0aae15cc8e28dcb00d2370a07fc0d9035609fc0a58e7702b2008c07f801d0ce637840508e731cde0fbc73085ab2252385401382451c661fbc43d90991cd63ac40e48e250236397207fc0ff0039051600085f881ff008c31383ad02b203640a286730cea19bc2b9800b02a61132034c0cd00d213bc0c784ed01fd054e2ad855719d633d403484c31d3d05162b9840d0a9d03fe2ee80fe81b306ac0a5801d1bc203640a280230ce639cc13882a1053a385471880270ade1fbc420806b02a63982138c01d028a008c1d680d908fa15cc3988552828b11f406c85a5003a236c8f340d9829639dc0d58de1003a11f413f8e6f090a11fc6fe8e6b01b20284293852907de39840e481451cba008c72682711c2a07ec3fa883906c6394c14e8e310222210c71242719cee052c0d5847d1cde007423f8e6b090a37f406c8de101420fbc7308145004616f43999026847709fc3fc883b03f6385415083631ca507ee2d782430de9051633786750289040e06c8102839312c40e441aba52238ea0a9c617001615742ad855702b2008c1d683370cde19d40a980cd19ea112466f41538ab2155c41b84ef19d233ea0a5c15302964a943d9801c82a71ec40a5c14b254a38ea0a5c5570072054c610845b0296054c22692a5014219d4339866f010a06ac3ae855b0aae0a9431686270c5e07ec937823b1a3a37148d7840d178108ee00580cd105a01a40c785dd046f0fcc332840d037606f49159151097a0d7420c41fb8ab2155c67d415380722abc0a58449241639dc2ae85590ab6027c6258c49056e12fc2628c4f188e1a74626414ba54a0072040ca7300fb01f4040411b8b8e15742ad823b0086080417a83b0822315742ad82370cd103fe8cf811a80ab18e41e387c0802b32b400a908700aa112431c40f1a272213a02ac01514ce113a00ac1fb028200540ee812f00560e5c1b8908a802b0504266913914ce005465184c709a2421c02a86bb01fe111c3e68d0508e6422c6938d2b1a4634946978d150a0a0d6c22c80f10296138207fc4cd227204bc0ee81ad0aea2f3a02aca6709a2421c07f401583ba131c08880150aea421c29c8055202a15f2088c015098e14e4843857502a609c200ac4c703ba341400a81c3080e044a00ac4c71a0a07242bc84cd210e077413a81c5058e015409f8111080a0bec27e801484eb34142bc84c7210e054c0aa8271809a15f20d6c1ad07d5081601486f70409053e005805b00b2053a0dac00b080e01340a741b3862a14ba095c1d7115a22bc3e7863d025606cc0da426b910a0462029c053046108be3a780d1078108ae6988aed0846348a10ac039180a2a941678c3883fb021c5508c151846304420f8b3083eb071c63f41b583ae031a0c9d2550bd50536268814c81df0dd404f40eb864a325c1968b41065e021c66b81f5158d0286050819281ab001c0fe40c58016084c2ff87950ca21c241bc85a70442241c077825c814306d40508ad501d603141b8837316822b1c10a91b3065e06f406a8219853a43aa10ac0eb014224fc64b808707ea04c466b81f5883e32f20dac0eb065a06d2062c0eb10562d040628cd7211203ac1cc80a1127e19443ce8119117a106c1088c9719aa4bdc04341078ca2036a062d08919aa03ac1cc80a115aa24fc2ab81d9020e450406288a903ea421c5c58ac7192e32ac666814706f643f20fac1d9018a22a43c58557010e325c6558ccd19b61b1c8d0410781d60e6404380eb0cba0844050893f0732422408392f7192d041e3c580a1085a2c1422186612282041c56d40d58072035446d8c1681ab06d406a879903e903560da80d503eb2d0485080eb014224fc0438cd5192e1c7c8cc40d5836a2d045c580a101d624fc64b90a119aa2b1c6ea81930e6602841c581bd01d603542fe86eb0b21035608581930e66028456a8ac7071606f41c2883f214203ac65e87a703ea035455b829d057d07d60fa8d6d0fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x193c005868d106a019412e80b519d2081c40a80950cea158215cc5dd057219d420b42bb85762b1a047c7591562023c54a42cb908e3e9a163c78523690b0e26b856a8357428438f40eda142299c22a40798142421c3a780ed171500ce31782e50cd6103444291b3006606e403c860525220faa046cad103560b0c0468cd4858700e49488ec4857f051c00e421b9eca086c7e8412d825a22d215bd02707d50a6e229829a856b0eac018429ba01200c2149c71f05231154018428d84be1f92006c6af00190a2e01188da850f08f410a41dd88020772142c001079d0a0e1f580a0804f3d2c0138edc84f71c6c75480251df101d630b863b0c6e1d2c03a40bfa0e202fa13ac6dd07c109ce1028039065e0cb460a823d810e00e411e8aa084af00e460a423b972e32dc2e48d0a833f147c60d40e581ca14140b5819e81bf171c06f418d8ba20362018cf9500620e7401892d904ea06541398f010282019412b8f3323b23e9428687f5118e1fdc3e387ef10f63c6c7d185ad00523e7c11d818d092e3e8213acf950b6a3e548ec8fa504ea3ccc2d782731e023e1c0188fa3083a1b8c3fa88c701264b647cf4275873e3e52139c139005a017c09c9201093e3e52133c4990a6d08b639d822c81b316c406c426197163d7c5b8424d93fe1af419f424580ca05041029299057a0a7435e407780ee215c35486ea83a72dc40b5821683a307440e98a70847b00e41ac820518462cc449f841f1821070e17284fb09fe070c826865884773e7c7d28f33036a3c0211bc0730135036606c8606832709142d68192845f133c26490b0845b1d140e54217a5223c1205fc067017d081688792c280ff022c050404f80fe405c027872280ff01fc84384e680a708d41e7404f809e0da4029890500ff08b4126834b0b1d014e311807f0692014a101cac315122b4419e8ad683f7331c16b8ac483ef428422941f19c9e09e40fb85bb09c501b62fa86250c56165c036876483d7090c8e141e98c3210bc13d41e18e2a3c7a05ac001016907760e5818f0f85073620d8435086209ac3cd8ad08393151426e82d509a506d601481b4836f13640f284d2836b14343fb87c70fde21ec34084630a32410a07ec02d2422029407e41ab84fe00fa0d4c0a5214d05c63ce826a82331e6c08c416fa142113209ac0010dfa16cc3e486b91e36019409a839082ab2a846108c0103b61f7c78f415385ae110c3c4831d0e7a46420a7d1450ed9052618c886f1e1504fe15481eb0b09007600e81e8821b0074086412d803a13a208dc01d07f9044600e87aa820700743f5410180b604b41cb40ff90860972071c1dd033237e40e1814e81a300041a64097814e16c41a9408180720e6a03ac07500f3193c03e891680eb18ac317861700161c5c2f48119091101ae2dc87da8067002c019806b0d5201b639d817280d701ac01985b90f2a1bb41f0863a80d71d5c37f8033806600fe039916280670a943a8806b001618b4152862f254a1e543838149007e0494326803b241600cc0b8406b854a01ac844844c80d701ac1528a6b0cde112431686270f2a002c33986cb0bd2072c152862f254a13e420c813f0c36416c2b0806d046e1352036d2a5012e14f201fc00b0c5a0a9495283ad0f2a3174092864d241600cc005862d0f2a047433c81252416317405082a5254a0a8c36f83af1a0a03d401c8fe31fce3d2c7f2872f048a11a200ec01d00da00fc2d985d10dfa180400081b680db007403a8081081d007603c807500da00fc8ec8e5d1c2a013483a801d2422050442d8dfd1c9a1fe420e8e7280d701cc00590750056034200ec01d00da002c83a802b00d603462889081002a06d42264079806a01b203bc0770e9e01e4068859e80ef0e344a5807680f308bc39d821680ef167c2d98e1100ee13c203ac11b010201e4036807308b642048b1816104fe0a8c7398e3b1c62385408885ad1c4a01b4005802b0096210c1df92bd004237f470a812301960812039c07300ea157a06cc0010c01020601f86fd0ce608bc382406d807e476401f806d1ce616cc00e80810ce60402040c0d902a638ec7378e6107de0282036c1531cde007406c80e301fe1fd44228859020639842228e15077e389403680811cb903fe7378881007e12842468dfd02aa39aa071c03f0b72054c737801d01b203fc72e80e30ef61d3c3a2873b01a238ec05083ef1cc2185c1fd83ad1c9a09240b78e250b82199c200858082df15742ad806d0cd2212471887f9053205ba071c01d1c7600fc2dc81531cde036405083ef1cc2185c071862f062d03fe01f801d009a1c6407f87450e7609ca0aac4812021054e01f85b90e9a055437588791faa18540a94155803a00fc11e874d0b7206a20a9c74d0932092c1e8414b8a7205540f0819882070fbc1e941018c2e409c43c873b0e9e1d14068836110a6083408084010ba903fe18b877a81b3378403cd1d9007d01de30a821680d701e403b806a80db15742ad8c5480d738c40358e60807f0364948801d1cee03fc0a58de1007e37f40368e6f07de0f4c42c8881020639ac23f90988207123c08140ff81fe4a44730403fa52203fc7308e772522052c06c80ff003a00fc2428e6f00db15cc2ab81c91c7500fe01f8de100da00742ae855902a61fd442c83d300d60f641f78e310c1a06ac7374153803a37842ab88a302a6) (ReplayFast.packedGroup 6 0xcb40f383251002220c8c28835168e0f5c05c8071024212fc660808100e901c655e88bb09c601c204ec227157a0272062c5bb220200d4000863b0c9619aa061c1a1045902fe07086ba806b195c01a80be814f165c112814e806b00d42c680e90b72001a01ad0890cae00d4003863881273b140b58efe800f001c1d680c3210e027c005879322020cb4192832f21121d4c3a08d05018a03ac0b380a7089e031c38b86dd097e1ebc04940c785ee1522049c4d9089e059c1b487410ea61e4c38b86a109661c8c2558b4518e206140498c231866314c2208aa8818b000c33786250c56033426c40c3a2020cbc00383ad065a02fc00184dc817f1c7c22a82730061001e95285bb0f2644041cf9139204a000c00380bf0fc60dcc0de811f069e12a42cb8591243102fe880913900060cbc19280bf08aa1c7c2dd839f254a4984197850b03f902fe001879303ce12fc3f182e102ce029c13a409d81f6021a04dc1b51dd90266116828e812f013421c409384fe027c01c91391d89013e0ae82e905a100566918afd0126005402791111681013e04b8c71009e35b404981e7002a11048d98d6e812f024c0f3879f009e35b400a893f236645646898d6f083e2d02049c04f1ada02846b5843d0521013e00a91c715fa2d040eb8015000202840278d6b11a2463467483151a26356480e842922ce4102027cafd1682075c050843f0062013c457812b0c7a0c5406380c30ea2024c05480f318e1024e0d98184809f2bf421f80151e3e0b1c6b786471ae100561e7910f0f52019402780a1104a025c00a90e1012635c446680ef030a03e4765404f814200c45f88d6d0132114404b81e321c2024c1c58d71064e2334158804f2281025e3ce809701261e4c6b840999ad635bc5a0815315f9025e3ce879f0ddd024e1e780a100621cb4412845521421aec22382ca80ef1e6c15a4075833e02fa037c00100ed00d63a7863b0c261d3c0be85a2804316c495980968033028c96f80190e3e1154018802100ca08142c48564804300ac12d820680330f7400c85fd08aa096c01085b513fe09c401a401988aa0f7412d80210b6a16c400c8035856e0fac39980751a41008638f80a10521005e0518017006a1f54037856d0f7e008200bc09b0f2600d4850856d0126005c04c88db214e0d9c1ad8039047a2a846108c27182604e407181db0e2214141fc409b806a41cc04cc56d006a1f54037802081271e74135856c806b4404197803480df0c5403790a100e703d4335406f862a06aa01ac1eb0ad9005e00b80a10ad9005e039802b013a005c2b64021804200ac11b40219dba008412040238c06470c78840218142005e0108017077e00d401182a10b7a1f5403790a111b61ccc8dd824d13fe2f542a7406f80461ccc15b4021802e18b415091290ea1005e01a800b0506005c17280a304ba01bc049819d004207347f240938096028c317862d0faa024c35b909107d6051429f40938c4e18bc172800b049605cc09280c50e261aac344868724b602641f581b30382262a037c62f00fa46141f584f50042424424c849109a2493a010c7d500161f340ce9204802f0a0c3ea80350016028c12e804b0042001c00b807d230a0fac27a812f027a099c24a87cd054e1b8c3a980870dd6053417e822f02ad008614180a304ba012c01a813b04f60c643ea824304fe002c04d87cd106208043fa882f0126048c02d8021019604147b687e9119a0c7c037894b05e21b92082c1230faa002c92d842107d613d40a4920502c21344267850f0aa5024e01a813b04f60c6414187d5048609fc051825d013620c410087f5118e1f3441a81051eda2d3492d842107d613d478585a50dc64814375809305da3eac107847d1fc209bc85841058f9a012c3ea90a111b61ccc38f8563129608cc14a9205020a3ff204dc0a3006a002c2dc826707d60adc30b83e502be1cec3a285431eda01bc3334035813600d40fa8283855e07aa103c0730d15026e01580730136162495e41f58096097405141eb83d6008c13941eb83d63db4005814100ca3ac44428883100218448198907106a461410384dd09b6071c0fa861900563c8423383e9050507ae0a0806500de036c0a08065004607aa140c001014509f62ce82e704f908ae01d822a81fb20d407e426f8f32232a130cd03196e2e5c56989ef1a1509061308b93057508e604f83ea843f1ccc10242078042087c32441fd865a0c940fe41eb865a0a1a072c6e31ead00363c6800c810b021407241b588fe06d2070c62f01c103a60748638829f166c0a741e9807207aa0f2c597058903761c980dc838716742ca41a98ee20a020d3c0390b41049e1378126829f162c42f413b814a0e9c0d49210814b04e443f888d034e029484387310e71028e0e1903d040a44040328a67214246ec3f48bcf0e961b243b58c8b02760a6c051814f228607a448240a3840a01948508a6705361fa485d823922822a6c0438bd117922f7c5ec843f1e3e1ef405141c380ca050409e8223071646ac07c879f08aa1c7c0d6838711b60e0c123835b06ca1bea0d6c2a107050676313862d050a15520c7c19d09920ee20a2c1c304822a1a08ac115035a2e2a09ac163006102d630b807d07ce002c94880b5028a0004338813500ca19cc91387710e42218c279818f03e617640f2876e816b185c03e83e70c76)) (q (ReplayFast.packedGroup 6 0xe417b8047040a001c7f2866b184642840338b710dbe0f1402287bb193224fc24c837f157614947f140458062001c02280390039011602380071fca3ed47a58f0b083a1fd44178045006200e46118047000e3ed47f291db0246081411a8322808b011c0188205000e048c7f28fb51e963c2c20e87f10f4a019c01e823505ee00e432e81190cee317c3c7804500d23f84035817f0afe0ab400b406b8b7212340c8406991d6033c7f381650b7211f40c8404582463f947da8f4b1e1610743f7887b0cf201a47f088eb019e3f9c0b2847d0a3a134c7f184a7248e0112034c6870091019e8438047000e00c4102852f0f7e0c14024c17f010d011e0238031040a0004050863920c6421c11c40478062081401e82530002169431c404180de3f9a01ec031040a0bdc0208259008e0af416081bd038e02cc03d8007005b4504154800b1e963d9411a80311f6a46dc7e8880b0ffe1fec40f87ef03d23c2c016803d01923eac0cd8fe0808f00c4102804100020d62020c031040a001c2e640258eea01041f892d507e204ec10b87750c2e01f41f384490cea19cc32e840307fe10040058ed31f623e147dc80250b8e00e4023862d0c5e02d41df8f3d03261b7c0e485a70572176c279883d013207ca023cf85007204ec10b8ed3004a3edc3ba861700fa0f9c0518047010a038c843806b079218ec25285bd232a3cf436f8192808f3e1409d803903a5010603e925a807b035c0fc8495081500ee5f08bd115361a645ef403586de0af200ed0a10b6d00563b58bca801f0044675800f07320f3a007cacb002a003c1b28c1b19da0054565835b0fd22d14007836906ca00743c580391cfe02241ca8d40803b2ef45b880410ebd003e5c78caf19da1e2c1ad8147001d005602981df23662f72008c0072141003e0568014800f00f400e8007210e440401a8001220e33840078f730b760124008804703e201dc01d8cbc8023001c00e800f006a00f430c82770cea4052007d291055e019c0039087003a33848838011001e012401e80352202305c5508c15086a01a2007c01d04c6003a034c031010e00044468155064a33a430e86631835019e003801d0d82440401a836d0e62062c131810125790126880832f003a0bdc0039087220200d418a8325065a1cc406d80fd009200e42b98176809300d43ce9101064a001c0ef9087003a3384883801105ee0cb4024831b007e0662024c0390dba1c0c25984bf0956306a01ec03d04ca012201ed101007a0cbc8808905016e00d40008ce9003a001c39881df06ce0d1c0e288890e45012688081070069011e30c82791a6e024200ec007081a00d2008c00b230e194c91b400f806a001c2068035014a18a402391010092003c0088007210e0004670801d19d2052c92d832f0e62168c3e588711a0a11e407880150dce306a00ec007210e338401a80a50c520124023800f001600448808181065e1cc43ce81df0b461f2c00984090e06193c18d4007826e001a009c44d075609ac0184007806a019c009801d099604c4003401d802644041978068802700d48808013055e05c2009c067252205048c291ef003a2e2c00980931f31004e01a9101002632f200ec0352522440400084e319de496a003d291000e01a401e8159006a002c313866f0cea01e411f9089054a0a841b29101000233a403384bf0af615cc317828f083609fc32e8235062a12942a2883101ba169c23685c5230a226c92d80b9038a050c04381a522f605d436b80230fe61fc440b87a505ba17b400e8b2b169e2cf40e8808b247d01e6034857b00ce12fc2b98035220200046748675000e18bc337828f0ee201e49488113094a13dc06e40798ee2019c0348573000e3ac401a866f0cea440400086952522151200ec1d7003a31bc1648c72803b075c1be80a9003a043464e4069a522001c01a844d007a19d4317866f051e019c313815900164404000809509b6072c03c85a7014e0ecc03484a520aa46543958365024e1d8c332406980d2153a03cc1cb0d2207942a2407184424502033c00700ce01c4157803d006a18bc18b866f0cea44e400591010002295c42783930b4e136412883a880e34404197803522020004196807119d21372038d101065a2d14192800700ce1134132908918e20d941be8acb0152021c5c78c9b057e32ba033c035227244040008067055e1e74335826b0c9e08ac0184067a2020cbc01e8007006a44e431781590016440400080bf14ae1e6c08e826b0f6e255405d8550807b0cb48804007806a440401e80032272027c315862500160cb400380670e9a030c03c866f05ee0bba01ed101006a000411a831500e2106c33a866f013e0cbc192832d010200f41288137106a4614283844d228242ac26e847d010e05dc1208039011a069c1448ea31d7e07843c4863120f500f60389101064a020494880350cde19d4197828f065a16f493d910719c2113431d83e10dba0f840e18703096600f42a74081a522422401a80710cde04c433a808100722dc4880837706b60cbc1968325106a461428388c10666021c5988aa1184e09040d18c1e8103027c03ac2411d8901c601a910100e20cbc3ce80db04d6193c15a4071813e00d4880811905ee03140008ce907b61934441879b07c2200419783252112079c04e86f30002046417b8ce907b6341419790892126) (ReplayFast.packedGroup 6 0xefc000800701da1d448c28835068a411c3bb802b0c4100b60518001009a001c0168675179e007a019c1cb096e025a016c64f01b6028a001c02d0c9e1e3c315800b000e01340518001000606a40d7806d060e2fe405884d3089206da016c62f0f1e001c02682f90ea100ae003825d053a221a014d2911e71009e00b801b8036045c0038027003608143a88223037a0862013c01b03f62f6200dc039182a006c01391b3039e0cbc3df8b990002191c02e800b042618d434b835b0142020c66284771995009e00d879d0016221400382230376009c12b80070c4e18b418583090621009e00d8001000e1d443ce826b0836471c00390a1007230541508eb70875006e013802b005200cc00d4027805624fc19290a1004d00a601c802921120d9460a40298072009c56a8c36803700ac662801b005600a401c8cbf182a2b146638ca9010e00b464a80ab15d6075c32287871712332c0a387110235006e00d8b3e805700dc01580290036065c59f8ad503b200f41bd810b197e2b146638ca9010e02ac0b686450f161b1c45688a91052040c088833917d100f649f8c94806f00ac01485672012006c01c8215166630ec49f8c28805700e460a801b167e0cbc4ff91b3039e1efc01485672012065c0608365197e2b146548b89127e332c0558147192a04b4473402980723054015802900672e6466240298056065c482825f228208444f585d7003600b46628c95167e32a40438b8915d646946658029104d00b66568cc48057065c482825f228208444f585d70036159c38f843b0ef2030432040299066054200dc039182a006c8ac87931056444419688db06ca065c482825f0e3e043a00dd159222220ac3f482570036065a013cd5115e60b3c641401ba0120cb446d879306ca021c3bf893f1712331466581d5192a15c445486c7197e331c4398ca8801f21fc0074015801e0e7c00785b5032a091a007c0310036058c00d802b001e1d248db400f803600c40b1803d0066003c01483152142236c399802b0bc2006c1d18031000200dc00a8365004e048c027826110ea21b2013c00f006200a40158001006e00541b28315003600b41d084711eca3d2c1218039008207fc3fa882f10ee0c7c3f482f310ae009a01ec033001e00a418a90a111b61ccc01585e100360e8c56b8a8915a240844734033958a006c0188163005600c40008188802b0c5400a402d803600ac00782a10f220632015c00f0056001c3f3802d001e00ac32e8fe5003600c415483510f2e0a640228edc80573f9400d800f006200e401982a9007a3b7401580071f6a0d44124829d05323f0c7a580d303fe1fd43f98839102e0b640b180430e5a01fc1b14043853a09a4021828b2395010e2f18399010d00ae003803300363f9401e8edd06a200ac1548031008601161818f4a8087003c14b8fb5127e27fc4159178807b00cc00d8797001d00564158399070a0e0c00a833e806700ac7f2802d001e0a840038fb500621ccc0d6882b07320e140dd833f0ed60c3c48892051fcd00b60038fb5001e00ac11a8fe5003600c47a5825d23e644c41789047005a0a940198edd23f21c943fa4033800e1b7c89a817e805b001c00d825d23e6003c89890471d1e0894026800b10560e641058381230a09f41068048805704d400dc0a3001e00c400d80010142001c85080328037006c014c0071f69006e016823500363f4400780310072010c7f280170b8e01141b2802b1e9600a419f86df0a2d00a618a80310072203c02386df052a117401e92c100523c2a023c315197501167e880431fca171c00b802d001e0c543998235003600c401c8399070a0e0c19f876b03760c4c5428f4b0a2e0acc0bf4043805a0c5400d8fd1006200dc7b285cb008601141c28383002a0932022c2591e96010401b8f65062a428400788db0e6608d40188365008a03f47854045807200a41308465059e0aac101402d862a428400788db0e6608d400d800b006200e402c91bb22b21fa402d83650ed61da40158f4b005a00dc42b80411eca451417581ff1f561fbc17987fb043500b618a8017010e05fc35d8499091a3f8c2a3812880570a84007402785d63eaa00dc007001e03dc7b682a91e96006c013804700b200ac0038fb5005a4844785402d9fca003c0188039008a1072015c0270056096c7da402b804e011c02c801b1fa20c547a58041046a0aa4005800f006200e401582551eca03542e580430a221194016802902663c2a023c027046a006c7a582a91fa200c401c80070daa010412a87fd1ec901163f78807053e482c7be81ef1fad009e00d803100c2091200dc0070146011c7a580311f6a090c0138edd05523f4401c80451fca034c00b803d157238cc1e287ef0fe61fc443d88170f4a487c32f813b0b723c2c16c80bd1f6a1b841e280310486003c7328ad50e66428435b8fe1019e006c09180af199632a42e48cc48037136c25784dd094e332c00d847d08bd01160188243055200e402240479e9600c47da8243004e0aa47e880390dbe00f41e78045808208043f787fb10160142020c5af008100f67e88fe5002e037a007c031040a00f4127800f008e00c4102800701fd003e0238fe5000e3ed47a58f0b083a1fd4417803d0062081401c806716e208d417b866b00d20c8c19080e705e2011400784c12262005c60a40698062))) (q (q (ReplayFast.packedGroup 5 0xd2002c013005200941258005004e42843d04005802600a437c800b003a08c40028328803b009400980290dda1be40ad824b0caa007c01085bf0e6a1172005c001004a00a4009820504da002c8a087e90df20074015849321420e2c0dd838e80570004012914103ee009a009c7690ee6004c11482c0803b1274260844b07c6009a009c0250052000400e8013093a182c225802680270074009801d043e00a401286850ed21fb435f92850b7e009a00ec21f0052000400e8f6d0c161dea014c0250c1e0bf4000820511b61ccc56a879900a60a54850817b04be00a2012c001040a00948a088db0e662b5402990a1006a07b414640298a061f92012c0010ba6222a00cc0010031008e0118f16801b00347aa40238306085a006c0e51e7d002e005800c8043002c243401f8016061a004c001003e0a4c0048dd32141007e017800900be013403282590036007c1cf8016803f00246e9801d80024b52004c0090efa20aa004c141005e0efc004820914ce42840df8be123760a5c3f4840b17b24a2401d40158dd20082007c01d1dba003c1cf8eaa801f3bcc0078e9d1dba44e400a8edd092e122c04d8eee803b476476e40038c720006140800108360044039400194ce007c00180010016001c312862b0892193c04a87170ea1000600f80030cea001c3278001003a08a420c401d800e000c3398675003e1124948813b0016185c20180a3003a00ac03e83e70c9e18b404a81cb005217ec82d80b5049e0774038921906b6218c38580250366012c016802302f23d32011c1b304fe08d401187f3102e00c40bc8bfa8063028434b81b3046a197411182dd02f2073c0458b9b21ee2e52016c1791f3100a60f98062803b007c00186170c7616e4051807d07ce4a442de8403004a06cc01f85a9220e01d40018673000e03fc00f9291007e09ec12e804b089219d400091c700c611f400e823306d62f5200ed1c70006001c3a880390ce6097411a801f00021974154821d0e4643ac16d86c3068620640148f51003a231c90d4025814608d400186170cea19cc000865d000e4a44016863b220e16a42de85b901fe097401f804b04f63e1479e80a1238e009436182a904660dac28a402d803e000c94880a30806185c22486750ce6193c00580070c5a01f40158f850bf602540508729004900ae02d80590585007e0018013800e05ba001d291000200c400d8281002d00060058007000600040158e8f252249d425c84b1236e01340519211168e458412e802f05420a8c00f81b1098e17c40c7813d0aa6004c1d5844d0a560452015c001000617ca000c64f0146036c3278675006600b489884b70146) (ReplayFast.packedGroup 3 0xd94399800500360a7443580bd010e0004948801707460d4468883c30475002600280072376136c26e80090016006c39980010e3e4a444a580d9010e005c8b092910036005c2588007001a1f6423e83850ed20e0c0dc88db00020e041da84b509be13fc24d801f053e003c011816902122e5c2f18ffa803f001c8dd820a800b00040028001052600843788701003e00043eb4021800e004c00d800108aa4a4400b913100ae09ba00fc0070e650076000871e800b0014149401380120972005c0010525001600082cd000e004c01480050d561acc09f824a800b00140098029040a1ccc3518799070a092c32d9285053a)) (q (ReplayFast.packedGroup 2 0x140008007210e002400582930e3e1154068809f014200e400d800f18462dc4353808f0a46178c2d28ffc8017001c004800b00260014000829308aa015436791312522009a005c00500020052004c0050002081414940058012001c002873300021eb2004c00108aa00640058009054a0074007800711b6) (ReplayFast.packedGroup 0 0x880050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28088 : (runProg 6 (evenMask 217) (s28088,get4 s28088 0) p28088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h26 h34 h68 h72 h88 h90 h96 h100 h102 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28088 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z4476 u100 100),Z887,Z887⟩,⟨Z2006,(R (R Z5313 u26 26) u90 90),Z2006,Z2006⟩,⟨(R Z2694 u100 100),Z6136,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1077,(R Z4748 u72 72),Z1077,Z1077⟩,⟨Z2143,Z5442,Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6580,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z508 u90 90),Z3882,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1371,(R (R Z4872 u72 72) u102 102),Z1371,Z1371⟩,⟨Z2345,(R (R Z5580 u26 26) u90 90),Z2345,Z2345⟩,⟨(R u108 Z3114 108),(R Z7088 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z704,Z4232,Z704,Z704⟩,⟨(R u96 Z1645 96),(R Z5093 u102 102),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2511 49),(R Z5810 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),Z7485,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R Z4592 u102 102),Z950,Z950⟩,⟨Z2033,(R (R Z5336 u26 26) u90 90),Z2033,Z2033⟩,⟨(R u113 Z2744 113),Z6244,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3741,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u118 Z1120 118),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u108 Z2178 108),(R (R Z5517 u26 26) u90 90),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2988 u26 26),Z6902,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z562,(R Z4004 u72 72),Z562,Z562⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z4898 u72 72),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2362,(R (R Z5753 u100 100) u102 102),Z2362,Z2362⟩,⟨(R u127 Z3162 127),Z7185,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z723,Z4292,Z723,Z723⟩,⟨(R Z1762 u100 100),(R Z5151 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2536 113),Z5830,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R Z7548 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,Z4640,Z979,Z979⟩,⟨Z2049,(R Z5385 u102 102),Z2049,Z2049⟩,⟨(R u63 Z2808 63),(R Z6388 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z375 u4 4),Z3797,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z4813 u26 26) u72 72) u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2271 108),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3017 u90 90),(R Z6947 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R (R Z4066 u26 26) u90 90),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1473,(R (R (R Z4970 u26 26) u90 90) u102 102),Z1473,Z1473⟩,⟨Z2386,(R Z5773 u100 100),Z2386,Z2386⟩,⟨(R u118 Z3212 118),Z7235,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4356,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1824,Z5179,Z1824,Z1824⟩,⟨(R u113 Z2576 113),Z5857,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3399,(R Z7689 u34 34),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3675,(R (R (R u68 Z190 68) u72 72) u100 100),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z1025,Z4710,Z1025,Z1025⟩,⟨Z2107,Z5413,Z2107,Z2107⟩,⟨Z2878,(R Z6539 u34 34),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1257 u26 26),(R (R Z4839 u72 72) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2300,(R (R Z5561 u26 26) u90 90),Z2300,Z2300⟩,⟨Z3080,(R Z6997 u34 34),Z3080,Z3080⟩⟩,⟨⟨Z671,(R Z4152 u100 100),Z671,Z671⟩,⟨Z1520,Z5031,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5793 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7317 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4409 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1918 u102 102),(R (R Z5232 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2647,(R Z6063 u34 34),Z2647,Z2647⟩,⟨Z3458,(R Z7748 u34 34),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u90 90),Z4500,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2015,Z5321,Z2015,Z2015⟩,⟨(R Z2698 u100 100),Z6155,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z261,Z3710,Z261,Z261⟩,⟨Z1082,(R (R (R Z4754 u26 26) u72 72) u90 90),Z1082,Z1082⟩,⟨(R u108 Z2163 108),(R Z5479 u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2947 113),Z6608,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨Z1382,(R Z4877 u72 72),Z1382,Z1382⟩,⟨Z2350,(R (R Z5584 u26 26) u90 90),Z2350,Z2350⟩,⟨Z3119,(R Z7129 u34 34),Z3119,Z3119⟩⟩,⟨⟨Z709,(R (R Z4260 u26 26) u90 90),Z709,Z709⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u49 Z2524 49),(R Z5814 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z7509 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z4604 u102 102),Z961,Z961⟩,⟨Z2037,(R Z5342 u100 100),Z2037,Z2037⟩,⟨(R u118 Z2788 118),Z6260,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3758,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,(R Z4792 u72 72),Z1129,Z1129⟩,⟨Z2203,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2203,Z2203⟩,⟨Z2992,(R Z6907 u34 34),Z2992,Z2992⟩⟩,⟨⟨(R Z588 u44 44),(R Z4020 u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1427 96),(R Z4902 u72 72),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2366,(R (R Z5757 u100 100) u102 102),Z2366,Z2366⟩,⟨(R u127 Z3166 127),(R Z7192 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4310,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1783,(R Z5157 u102 102),Z1783,Z1783⟩,⟨Z2541,Z5836,Z2541,Z2541⟩,⟨Z3324,(R Z7578 u34 34),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3651,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z988,Z4660,Z988,Z988⟩,⟨Z2064,Z5391,Z2064,Z2064⟩,⟨(R u63 Z2826 63),Z6416,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z379 u4 4),Z3826,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1186,(R (R (R Z4818 u26 26) u72 72) u90 90),Z1186,Z1186⟩,⟨(R u108 Z2278 108),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3037 63),(R Z6955 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4092,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1482,(R (R Z4975 u26 26) u90 90),Z1482,Z1482⟩,⟨(R Z2395 u102 102),(R Z5778 u100 100),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u118 Z3217 118),(R Z7249 u34 34),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4372 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1873,(R (R Z5194 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2598 49),Z5863,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z7714,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z194,Z3682,Z194,Z194⟩,⟨Z1051,Z4720,Z1051,Z1051⟩,⟨Z2112,(R (R Z5419 u26 26) u90 90),Z2112,Z2112⟩,⟨Z2884,(R Z6544 u34 34),Z2884,Z2884⟩⟩,⟨⟨(R Z480 u26 26),Z3863,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1282 u90 90),(R (R (R Z4859 u72 72) u100 100) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,(R (R Z5565 u26 26) u90 90),Z2319,Z2319⟩,⟨(R Z3096 u44 44),Z7009,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z688,Z4168,Z688,Z688⟩,⟨(R u96 Z1530 96),Z5058,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2475 u44 44),(R Z5797 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3248 127),Z7379,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z811,(R (R Z4413 u26 26) u90 90),Z811,Z811⟩,⟨Z1923,(R (R Z5268 u100 100) u102 102),Z1923,Z1923⟩,⟨Z2667,Z6076,Z2667,Z2667⟩,⟨Z3464,(R Z7755 u34 34),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z4562 u100 100),Z917,Z917⟩,⟨Z2024,(R (R Z5327 u26 26) u90 90),Z2024,Z2024⟩,⟨(R u49 Z2719 49),Z6167,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z268,Z3719,Z268,Z268⟩,⟨Z1090,(R Z4762 u72 72),Z1090,Z1090⟩,⟨Z2168,Z5508,Z2168,Z2168⟩,⟨(R u113 Z2956 113),Z6659,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3986 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1392 u95 95),(R Z4885 u72 72),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2354,(R Z5614 u100 100),Z2354,Z2354⟩,⟨(R u63 Z3128 63),(R Z7134 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R Z4274 u100 100),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5109 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z5818,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),(R (R Z7522 u34 34) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3589,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,(R Z4612 u102 102),Z967,Z967⟩,⟨Z2041,(R (R Z5373 u100 100) u102 102),Z2041,Z2041⟩,⟨(R u118 Z2797 118),(R Z6311 u34 34),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3762,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1154,(R Z4797 u72 72),Z1154,Z1154⟩,⟨(R u108 Z2217 108),(R (R Z5526 u26 26) u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3003,Z6917,Z3003,Z3003⟩⟩,⟨⟨(R u108 Z601 108),(R Z4032 u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1439 96),(R (R Z4938 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2370,(R Z5761 u100 100),Z2370,Z2370⟩,⟨(R Z3198 u54 54),(R (R Z7205 u34 34) u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z734 15),Z4320,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1791,(R Z5161 u102 102),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5844,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3345,(R Z7643 u34 34),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u68 Z1004 68),Z4680,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5399,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z2841 127),Z6460,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3830,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1194,(R (R (R Z4822 u26 26) u72 72) u90 90),Z1194,Z1194⟩,⟨(R u108 Z2287 108),(R (R (R Z5553 u26 26) u90 90) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3051 127),Z6971,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4130,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1494 u95 95),(R Z5015 u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2399 u102 102),(R Z5783 u100 100),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3222,(R Z7256 u34 34),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4386 u26 26) u90 90) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1892,(R (R Z5208 u26 26) u90 90),Z1892,Z1892⟩,⟨(R u113 Z2623 113),Z5870,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3436,(R Z7734 u34 34),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3689,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1058,(R (R (R Z4737 u26 26) u72 72) u90 90),Z1058,Z1058⟩,⟨Z2125,(R (R Z5424 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u118 Z2896 118),(R Z6556 u34 34),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z489,Z3874,Z489,Z489⟩,⟨Z1341,(R (R Z4863 u72 72) u100 100),Z1341,Z1341⟩,⟨Z2330,(R (R Z5571 u26 26) u90 90),Z2330,Z2330⟩,⟨(R u108 Z3105 108),Z7019,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z692,Z4188,Z692,Z692⟩,⟨(R u96 Z1540 96),(R (R Z5074 u26 26) u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R Z2479 u44 44),(R Z5801 u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7404 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4418 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1939,(R Z5278 u102 102),Z1939,Z1939⟩,⟨Z2672,Z6091,Z2672,Z2672⟩,⟨Z3489,(R Z7765 u34 34),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z4574 u100 100),Z940,Z940⟩,⟨Z2029,(R (R Z5332 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6200,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z294 u72 72),Z3733,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u118 Z1109 118),(R Z4769 u72 72),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u108 Z2174 108),(R (R Z5513 u26 26) u90 90),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2966,(R Z6887 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z3994 u26 26) u72 72) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,(R Z4892 u72 72),Z1403,Z1403⟩,⟨Z2358,(R Z5675 u102 102),Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z7173,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z719,Z4284,Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5113 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),Z5825,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7527 u34 34) u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,Z4632,Z972,Z972⟩,⟨Z2045,(R Z5379 u100 100),Z2045,Z2045⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6336,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R Z349 u72 72),Z3771,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1174,(R (R Z4803 u72 72) u100 100),Z1174,Z1174⟩,⟨(R u108 Z2224 108),(R (R Z5530 u26 26) u90 90),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3013 u90 90),Z6935,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R Z4048 u72 72),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1466,Z4963,Z1466,Z1466⟩,⟨Z2378,(R Z5768 u100 100),Z2378,Z2378⟩,⟨(R Z3203 u54 54),(R Z7217 u34 34),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z742 79),Z4340,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),Z5167,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5850,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3392,(R Z7649 u34 34),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3666,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u68 Z1012 68),Z4696,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2084,Z5405,Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6512,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1203 u32 32),(R (R Z4828 u72 72) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R (R Z5557 u26 26) u90 90) u102 102),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3062 127),(R Z6992 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4135 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1499 u95 95),(R Z5023 u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5789 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z7296,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4396 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1897,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z5938,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R Z7742 u34 34),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3696,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1072,(R Z4743 u72 72),Z1072,Z1072⟩,⟨Z2134,(R (R Z5429 u26 26) u90 90),Z2134,Z2134⟩,⟨Z2912,(R Z6568 u34 34),Z2912,Z2912⟩⟩,⟨⟨Z500,Z3878,Z500,Z500⟩,⟨Z1366,(R (R Z4867 u72 72) u100 100),Z1366,Z1366⟩,⟨Z2341,(R (R Z5576 u26 26) u90 90),Z2341,Z2341⟩,⟨(R u108 Z3109 108),(R Z7043 u34 34),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z696,(R (R Z4198 u26 26) u90 90),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5083,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u108 Z2497 108),(R Z5806 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3258 127),Z7423,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4442,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,Z5288,Z1978,Z1978⟩,⟨Z2684,(R Z6116 u88 88),Z2684,Z2684⟩,⟨Z3496,Z7799,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),(R Z4480 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2007,Z5314,Z2007,Z2007⟩,⟨Z2695,Z6140,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z239 65),Z3704,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1078,(R Z4749 u72 72),Z1078,Z1078⟩,⟨Z2146,(R Z5469 u100 100),Z2146,Z2146⟩,⟨(R u113 Z2940 113),Z6588,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3883,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1375,(R (R Z4873 u72 72) u102 102),Z1375,Z1375⟩,⟨Z2347,(R (R Z5581 u26 26) u90 90),Z2347,Z2347⟩,⟨Z3115,(R Z7091 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z705,Z4254,Z705,Z705⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5099,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2514 49),(R Z5811 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R (R Z7491 u34 34) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3561,Z35,Z35⟩,⟨Z951,(R Z4596 u102 102),Z951,Z951⟩,⟨Z2034,(R (R Z5337 u26 26) u90 90),Z2034,Z2034⟩,⟨(R u113 Z2745 113),Z6248,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3746,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u118 Z1121 118),(R Z4786 u72 72),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2181,(R (R Z5518 u26 26) u90 90),Z2181,Z2181⟩,⟨(R Z2989 u26 26),(R Z6903 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z565,(R (R Z4012 u72 72) u100 100),Z565,Z565⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z4899 u72 72),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2363,(R (R Z5754 u100 100) u102 102),Z2363,Z2363⟩,⟨(R u127 Z3163 127),(R Z7188 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4296,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z5152 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z5831,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z7549 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z981,Z4648,Z981,Z981⟩,⟨Z2050,(R Z5386 u102 102),Z2050,Z2050⟩,⟨(R u63 Z2811 63),(R Z6391 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z376 u4 4),Z3799,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨(R Z1181 u95 95),(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2272 108),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3018,(R Z6948 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z618,(R (R Z4068 u26 26) u90 90),Z618,Z618⟩,⟨Z1478,(R (R Z4971 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2387,(R Z5774 u100 100),Z2387,Z2387⟩,⟨Z3213,(R Z7238 u34 34),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z748 79),Z4360,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5183,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2577 113),Z5858,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3412,(R Z7690 u34 34),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3677,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨Z1027,Z4712,Z1027,Z1027⟩,⟨Z2108,Z5414,Z2108,Z2108⟩,⟨(R Z2880 u54 54),(R Z6540 u34 34),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z452 65),Z3859,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1259 u26 26),(R Z4842 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2301,(R (R Z5562 u26 26) u90 90),Z2301,Z2301⟩,⟨Z3086,(R Z6998 u34 34),Z3086,Z3086⟩⟩,⟨⟨Z676,(R Z4156 u102 102),Z676,Z676⟩,⟨(R (R Z1526 u26 26) u32 32),Z5044,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5794 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z7340,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4410 u26 26) u90 90),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1919 u102 102),(R (R Z5233 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2664,(R Z6064 u34 34),Z2664,Z2664⟩,⟨Z3460,(R Z7750 u34 34),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z4512,Z913,Z913⟩,⟨Z2016,Z5323,Z2016,Z2016⟩,⟨(R Z2699 u100 100),Z6156,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z262,Z3715,Z262,Z262⟩,⟨Z1084,(R (R Z4758 u72 72) u100 100),Z1084,Z1084⟩,⟨(R u108 Z2164 108),Z5484,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2952 113),Z6616,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z3919 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1388 u95 95),(R Z4879 u72 72),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2351,(R (R Z5585 u26 26) u90 90),Z2351,Z2351⟩,⟨Z3124,(R Z7130 u34 34),Z3124,Z3124⟩⟩,⟨⟨Z711,Z4262,Z711,Z711⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2525 113),(R Z5815 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R (R Z7512 u34 34) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3578,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z964,(R Z4606 u102 102),Z964,Z964⟩,⟨Z2038,Z5348,Z2038,Z2038⟩,⟨(R u118 Z2790 118),Z6272,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3759,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1130,(R Z4793 u72 72),Z1130,Z1130⟩,⟨Z2204,(R (R (R Z5523 u26 26) u90 90) u102 102),Z2204,Z2204⟩,⟨Z2994,Z6910,Z2994,Z2994⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4022 u72 72),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1429,(R (R Z4907 u26 26) u90 90),Z1429,Z1429⟩,⟨Z2367,(R (R Z5758 u100 100) u102 102),Z2367,Z2367⟩,⟨Z3175,Z7195,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),Z4312,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,(R Z5158 u102 102),Z1786,Z1786⟩,⟨(R u49 Z2543 49),Z5839,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z7590 u34 34),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3652,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z991 u4 4),Z4664,(R Z991 u4 4),(R Z991 u4 4)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5392,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2834 127),Z6436,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3827,Z406,Z406⟩,⟨Z1188,(R (R (R Z4819 u26 26) u72 72) u90 90),Z1188,Z1188⟩,⟨(R u108 Z2280 108),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3045 127),(R Z6956 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4094,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1483,(R (R Z4976 u26 26) u90 90),Z1483,Z1483⟩,⟨(R Z2396 u102 102),(R Z5779 u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u118 Z3218 118),(R Z7250 u34 34),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4374 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1874,Z5201,Z1874,Z1874⟩,⟨(R u49 Z2610 49),Z5864,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,Z7715,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3683,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1052,Z4724,Z1052,Z1052⟩,⟨Z2115,(R (R (R Z5421 u26 26) u90 90) u100 100),Z2115,Z2115⟩,⟨(R Z2885 u54 54),(R Z6547 u34 34),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R Z483 u26 26),Z3866,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1283 u90 90),(R (R Z4860 u72 72) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2326,(R (R Z5568 u26 26) u90 90),Z2326,Z2326⟩,⟨Z3099,Z7012,Z3099,Z3099⟩⟩,⟨⟨Z689,Z4172,Z689,Z689⟩,⟨Z1534,(R (R Z5059 u26 26) u90 90),Z1534,Z1534⟩,⟨(R Z2476 u44 44),(R Z5798 u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3249 127),Z7380,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4414 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1926,(R Z5273 u100 100),Z1926,Z1926⟩,⟨Z2669,Z6079,Z2669,Z2669⟩,⟨Z3465,(R Z7756 u34 34),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R Z4564 u100 100),Z922,Z922⟩,⟨Z2025,(R (R Z5328 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6172,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z270,Z3721,Z270,Z270⟩,⟨Z1093,(R Z4764 u72 72),Z1093,Z1093⟩,⟨Z2170,(R (R Z5509 u26 26) u90 90),Z2170,Z2170⟩,⟨(R u113 Z2958 113),Z6660,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3988 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1393 u95 95),(R Z4886 u72 72),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2355,(R Z5618 u102 102),Z2355,Z2355⟩,⟨(R u63 Z3137 63),(R Z7136 u34 34),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z716,(R Z4276 u100 100),Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5110 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),Z5819,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7523 u34 34) u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z4620 u102 102),Z969,Z969⟩,⟨Z2042,(R Z5375 u100 100),Z2042,Z2042⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6312 u34 34),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3763,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1155,(R Z4798 u72 72),Z1155,Z1155⟩,⟨(R u108 Z2218 108),(R (R Z5527 u26 26) u90 90),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3005,(R Z6918 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u68 Z602 68),(R Z4034 u72 72),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1444 u90 90),(R Z4942 u100 100),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2371,(R Z5762 u100 100),Z2371,Z2371⟩,⟨Z3200,(R Z7208 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),Z4324,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5162 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z5847,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3373,(R Z7644 u34 34),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,Z4684,Z1005,Z1005⟩,⟨(R (R Z2081 u72 72) u100 100),Z5401,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u127 Z2846 127),(R Z6495 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3831,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1195,(R (R (R Z4823 u26 26) u72 72) u90 90),Z1195,Z1195⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R (R Z5554 u26 26) u90 90) u102 102),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3056 127),(R Z6972 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4132,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1495 u95 95),(R Z5017 u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2400 u102 102),(R Z5785 u100 100),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u118 Z3223 118),Z7274,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4387 u26 26) u90 90) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,(R Z5212 u100 100),Z1893,Z1893⟩,⟨(R u113 Z2624 113),Z5890,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R Z7737 u34 34),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3690,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R Z4738 u72 72),Z1063,Z1063⟩,⟨Z2130,(R (R Z5425 u26 26) u90 90),Z2130,Z2130⟩,⟨(R u118 Z2897 118),(R Z6559 u34 34),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,⟨Z1343,(R (R Z4864 u72 72) u100 100),Z1343,Z1343⟩,⟨Z2338,(R (R Z5572 u26 26) u90 90),Z2338,Z2338⟩,⟨Z3106,Z7021,Z3106,Z3106⟩⟩,⟨⟨Z693,Z4190,Z693,Z693⟩,⟨(R u96 Z1541 96),Z5075,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u108 Z2491 108),(R Z5802 u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3254 127),(R Z7408 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4420 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1948 u54 54),(R Z5281 u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2673,Z6104,Z2673,Z2673⟩,⟨Z3491,(R Z7767 u34 34),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3551,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R Z4576 u100 100),Z941,Z941⟩,⟨Z2030,(R (R Z5333 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u113 Z2738 113),Z6219,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3735,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1110,(R (R (R Z4770 u26 26) u72 72) u90 90),Z1110,Z1110⟩,⟨(R u108 Z2175 108),(R (R Z5514 u26 26) u90 90),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2976,(R Z6891 u34 34),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z3995 u26 26) u72 72) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R Z4893 u72 72),Z1404,Z1404⟩,⟨Z2359,Z5683,Z2359,Z2359⟩,⟨(R u127 Z3152 127),(R Z7174 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z720,Z4286,Z720,Z720⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5114 u26 26) u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2533 113),Z5826,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R (R Z7528 u34 34) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3604,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,Z4634,Z974,Z974⟩,⟨Z2046,(R Z5380 u100 100),Z2046,Z2046⟩,⟨(R u118 (R Z2804 u102 102) 118),(R (R Z6363 u34 34) u88 88),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z356,Z3774,Z356,Z356⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4809 u72 72),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2225 108),(R (R Z5531 u26 26) u90 90),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3014 u90 90),(R Z6936 u34 34),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u108 Z607 108),Z4052,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1468,(R (R Z4966 u26 26) u90 90),Z1468,Z1468⟩,⟨Z2380,(R Z5769 u100 100),Z2380,Z2380⟩,⟨(R u118 Z3208 118),Z7227,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4344,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),Z5174,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5853,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3394,Z7669,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3670,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u68 Z1016 68),Z4698,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2095,Z5408,Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6520,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1204 u32 32),(R (R Z4829 u72 72) u102 102),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R (R Z5558 u26 26) u90 90) u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3063 127),(R Z6993 u34 34),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4136 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R Z5024 u102 102),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5790 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7308 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4400 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2635 113),Z6032,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R Z7744 u34 34),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3697,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1074,(R Z4745 u72 72),Z1074,Z1074⟩,⟨Z2135,(R (R Z5430 u26 26) u90 90),Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6572,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z503,Z3879,Z503,Z503⟩,⟨Z1367,(R (R Z4868 u72 72) u102 102),Z1367,Z1367⟩,⟨Z2342,(R (R Z5577 u26 26) u90 90),Z2342,Z2342⟩,⟨Z3110,(R Z7068 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z697,(R (R Z4200 u26 26) u90 90),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5084,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u108 Z2498 108),(R Z5807 u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3260 127),Z7437,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z877,Z4448,Z877,Z877⟩,⟨Z2001,Z5289,Z2001,Z2001⟩,⟨Z2686,Z6128,Z2686,Z2686⟩,⟨Z3498,Z7820,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),Z4484,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2009,(R Z5317 u100 100),Z2009,Z2009⟩,⟨(R Z2696 u100 100),Z6144,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z247,Z3706,Z247,Z247⟩,⟨Z1079,(R Z4752 u72 72),Z1079,Z1079⟩,⟨Z2155,(R Z5474 u102 102),Z2155,Z2155⟩,⟨(R u113 Z2943 113),Z6600,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3884,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1376,(R (R Z4874 u72 72) u102 102),Z1376,Z1376⟩,⟨Z2348,(R (R Z5582 u26 26) u90 90),Z2348,Z2348⟩,⟨(R u108 Z3116 108),(R Z7108 u34 34),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z707,Z4256,Z707,Z707⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z5102 u26 26) u90 90),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2515 49),(R Z5812 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R (R Z7502 u34 34) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,(R Z4600 u102 102),Z952,Z952⟩,⟨Z2035,(R (R Z5338 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u118 Z2781 118),(R Z6255 u34 34),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z300,Z3749,Z300,Z300⟩,⟨(R u118 Z1122 118),(R (R Z4789 u72 72) u100 100),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2187,(R (R Z5519 u26 26) u90 90),Z2187,Z2187⟩,⟨(R Z2990 u26 26),Z6905,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4016 u72 72) u102 102),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1425 96),(R Z4900 u72 72),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2364,(R (R Z5755 u100 100) u102 102),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z7190,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4298,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R Z5153 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2539 113),Z5832,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R Z7551 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3647,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z983,Z4656,Z983,Z983⟩,⟨Z2051,(R Z5389 u102 102),Z2051,Z2051⟩,⟨(R u63 Z2814 63),(R Z6411 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z377,Z3800,Z377,Z377⟩,⟨Z1183,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z1183,Z1183⟩,⟨(R u108 Z2274 108),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3024 63),(R (R Z6949 u34 34) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4086 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1480,(R (R Z4972 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2390,(R Z5775 u100 100),Z2390,Z2390⟩,⟨(R u118 Z3214 118),Z7241,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4368,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1844 u4 4) u34 34) u44 44),Z5186,(R (R (R Z1844 u4 4) u34 34) u44 44),(R (R (R Z1844 u4 4) u34 34) u44 44)⟩,⟨Z2594,Z5859,Z2594,Z2594⟩,⟨Z3417,(R Z7693 u34 34),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),Z3679,(R (R (R u68 Z192 68) u72 72) u100 100),(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨Z1046,Z4716,Z1046,Z1046⟩,⟨Z2109,Z5416,Z2109,Z2109⟩,⟨(R Z2882 u54 54),(R Z6541 u34 34),(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨(R Z1260 u26 26),(R Z4846 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2312,(R (R Z5563 u26 26) u90 90),Z2312,Z2312⟩,⟨(R Z3092 u44 44),(R Z7000 u34 34),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z682,Z4160,Z682,Z682⟩,⟨(R u96 Z1528 96),Z5047,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5795 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7355 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4411 u26 26) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1920 u102 102),(R (R Z5234 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,Z6068,Z2665,Z2665⟩,⟨Z3462,(R Z7751 u34 34),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z914 u90 90),(R (R Z4556 u100 100) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2019,Z5324,Z2019,Z2019⟩,⟨Z2700,Z6159,Z2700,Z2700⟩⟩,⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z1087,(R (R Z4759 u72 72) u102 102),Z1087,Z1087⟩,⟨(R u108 Z2165 108),Z5486,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2953 113),Z6619,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3980 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1389 u95 95),(R Z4883 u72 72),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2352,(R (R Z5586 u26 26) u90 90),Z2352,Z2352⟩,⟨(R u63 Z3126 63),(R Z7131 u34 34),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z713,Z4264,Z713,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5107 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z5816 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R Z7515 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3579,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z965,(R Z4608 u102 102),Z965,Z965⟩,⟨Z2039,Z5350,Z2039,Z2039⟩,⟨(R u118 Z2792 118),Z6292,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3760,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1133,(R Z4795 u72 72),Z1133,Z1133⟩,⟨(R Z2212 u44 44),(R (R Z5524 u26 26) u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2997,Z6914,Z2997,Z2997⟩⟩,⟨⟨(R u68 Z599 68),(R Z4024 u72 72),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1437 96),(R Z4912 u102 102),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2368,(R (R Z5759 u100 100) u102 102),Z2368,Z2368⟩,⟨Z3177,(R Z7203 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4314 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R Z5159 u102 102),Z1788,Z1788⟩,⟨(R u49 Z2545 49),Z5840,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R Z7591 u34 34),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3654,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z998,Z4666,Z998,Z998⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5395,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2837 127),(R Z6455 u34 34),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3828,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1189,(R (R (R Z4820 u26 26) u72 72) u90 90),Z1189,Z1189⟩,⟨(R u108 Z2281 108),(R (R (R Z5551 u26 26) u90 90) u102 102),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3049 127),(R Z6958 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z643,Z4120,Z643,Z643⟩,⟨Z1490,(R (R Z4977 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2397,(R Z5780 u100 100),Z2397,Z2397⟩,⟨(R u118 Z3220 118),(R Z7253 u34 34),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4376 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1879,Z5205,Z1879,Z1879⟩,⟨(R u113 Z2621 113),Z5866,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,Z7717,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3684,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1053,(R Z4733 u72 72),Z1053,Z1053⟩,⟨Z2116,(R (R (R Z5422 u26 26) u90 90) u102 102),Z2116,Z2116⟩,⟨(R u118 Z2886 118),(R Z6548 u34 34),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R Z484 u26 26),Z3868,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1285 u90 90),(R (R Z4861 u72 72) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2327,(R (R Z5569 u26 26) u90 90),Z2327,Z2327⟩,⟨(R u108 Z3100 108),Z7016,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z690,Z4176,Z690,Z690⟩,⟨Z1535,(R Z5064 u102 102),Z1535,Z1535⟩,⟨(R Z2477 u44 44),(R Z5799 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7400 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4415 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1928,(R Z5274 u100 100),Z1928,Z1928⟩,⟨Z2670,Z6087,Z2670,Z2670⟩,⟨Z3467,(R Z7758 u34 34),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R Z4568 u100 100),Z924,Z924⟩,⟨Z2027,(R (R (R Z5330 u26 26) u90 90) u100 100),Z2027,Z2027⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6195 u34 34),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z272,Z3722,Z272,Z272⟩,⟨(R Z1101 u54 54),(R Z4766 u72 72),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2172,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2172,Z2172⟩,⟨Z2961,Z6691,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z544 79),(R Z3992 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1394,(R Z4889 u72 72),Z1394,Z1394⟩,⟨Z2356,(R (R Z5663 u100 100) u102 102),Z2356,Z2356⟩,⟨(R u63 Z3139 63),Z7154,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z717,(R Z4280 u102 102),Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5111 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z5823,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R (R Z7524 u34 34) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,Z4624,Z970,Z970⟩,⟨Z2043,(R Z5377 u100 100),Z2043,Z2043⟩,⟨(R u118 Z2801 118),Z6320,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3764,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1167,(R (R (R Z4799 u26 26) u72 72) u90 90),Z1167,Z1167⟩,⟨(R u108 Z2219 108),(R (R Z5528 u26 26) u90 90),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3008,(R Z6932 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u108 Z604 108),(R Z4036 u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1447,(R (R Z4952 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2375,(R Z5764 u100 100),Z2375,Z2375⟩,⟨(R Z3201 u54 54),(R Z7212 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4332 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,(R Z5163 u102 102),Z1809,Z1809⟩,⟨(R u113 Z2570 113),Z5848,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R Z7645 u34 34),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u68 Z1006 68),Z4692,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5402,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2847 127),Z6500,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1198,(R (R (R Z4824 u26 26) u72 72) u90 90),Z1198,Z1198⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R (R Z5555 u26 26) u90 90) u102 102),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u127 Z3057 127),(R Z6982 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4133 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1496 u95 95),(R Z5018 u100 100),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2401,(R Z5787 u100 100),Z2401,Z2401⟩,⟨Z3226,Z7275,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4388 u26 26) u90 90) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1894,Z5219,Z1894,Z1894⟩,⟨(R u113 Z2632 113),Z5918,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,(R Z7740 u34 34),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3691,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,(R (R Z4741 u72 72) u100 100),Z1064,Z1064⟩,⟨Z2131,(R (R Z5427 u26 26) u90 90),Z2131,Z2131⟩,⟨(R u118 Z2899 118),(R Z6560 u34 34),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z496,Z3876,Z496,Z496⟩,⟨Z1344,(R (R Z4865 u72 72) u100 100),Z1344,Z1344⟩,⟨Z2339,(R (R Z5573 u26 26) u90 90),Z2339,Z2339⟩,⟨(R u108 Z3107 108),Z7023,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z694,Z4192,Z694,Z694⟩,⟨(R u96 Z1542 96),(R Z5078 u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u108 Z2492 108),(R Z5803 u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3255 127),(R Z7410 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4436 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z5282 u102 102),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2678,Z6108,Z2678,Z2678⟩,⟨Z3493,Z7769,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3553,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,(R Z4580 u100 100),Z948,Z948⟩,⟨Z2031,(R (R Z5334 u26 26) u90 90),Z2031,Z2031⟩,⟨(R u113 Z2739 113),Z6220,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3738,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u118 Z1111 118),(R Z4781 u72 72),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u108 Z2176 108),(R (R Z5515 u26 26) u90 90),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2977,Z6894,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1414,(R Z4894 u72 72),Z1414,Z1414⟩,⟨Z2360,Z5694,Z2360,Z2360⟩,⟨(R u127 Z3153 127),Z7176,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z721,Z4288,Z721,Z721⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5129 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),Z5827,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7530 u34 34) u88 88),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z975,Z4636,Z975,Z975⟩,⟨Z2047,(R Z5382 u102 102),Z2047,Z2047⟩,⟨(R u118 (R Z2805 u102 102) 118),(R (R Z6364 u34 34) u88 88),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z367,Z3793,Z367,Z367⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4810 u72 72),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2241,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z2241,Z2241⟩,⟨(R Z3015 u90 90),Z6939,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4058,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1470,(R (R Z4967 u26 26) u90 90),Z1470,Z1470⟩,⟨Z2381,(R Z5770 u100 100),Z2381,Z2381⟩,⟨Z3210,(R Z7228 u34 34),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z744 79),Z4348,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),Z5177,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z5854,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3395,Z7670,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3672,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R Z1018 u88 88),Z4700,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2104,Z5411,Z2104,Z2104⟩,⟨Z2859,(R Z6535 u34 34),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1208 u32 32),(R Z4834 u72 72),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z5559 u26 26) u90 90),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3068,(R Z6994 u34 34),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z660 79),Z4140,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,(R Z5026 u102 102),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5791 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7310 u34 34) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4404 u26 26) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,(R (R Z5228 u26 26) u90 90),Z1912,Z1912⟩,⟨(R u113 Z2636 113),Z6035,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3454,(R Z7745 u34 34),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3699,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,(R Z4746 u72 72),Z1075,Z1075⟩,⟨Z2136,Z5431,Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z6575,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z506 u90 90),Z3880,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1369,(R (R Z4869 u72 72) u102 102),Z1369,Z1369⟩,⟨Z2343,(R (R Z5578 u26 26) u90 90),Z2343,Z2343⟩,⟨(R u108 Z3111 108),(R Z7084 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z702,(R Z4220 u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5087,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2504,(R Z5808 u102 102),Z2504,Z2504⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7446 u34 34),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4456,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2002,Z5303,Z2002,Z2002⟩,⟨Z2688,(R Z6131 u34 34),Z2688,Z2688⟩,⟨Z3500,Z7827,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z902,Z4496,Z902,Z902⟩,⟨Z2010,Z5320,Z2010,Z2010⟩,⟨(R Z2697 u100 100),Z6148,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z260,Z3708,Z260,Z260⟩,⟨Z1081,(R Z4753 u72 72),Z1081,Z1081⟩,⟨(R Z2159 u44 44),(R Z5476 u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2946 113),Z6604,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z511 u90 90),Z3885,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1381,(R (R Z4875 u72 72) u102 102),Z1381,Z1381⟩,⟨Z2349,(R (R Z5583 u26 26) u90 90),Z2349,Z2349⟩,⟨(R u108 Z3117 108),Z7121,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z708,(R (R Z4258 u26 26) u90 90),Z708,Z708⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5103 u26 26) u90 90),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2518 49),(R Z5813 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R Z7505 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R Z4602 u102 102),Z960,Z960⟩,⟨Z2036,(R (R Z5339 u26 26) u90 90),Z2036,Z2036⟩,⟨(R u118 Z2783 118),(R Z6256 u34 34),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3756,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1123 u88 88),(R (R Z4790 u72 72) u102 102),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2189,(R (R Z5520 u26 26) u90 90),Z2189,Z2189⟩,⟨(R Z2991 u26 26),Z6906,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4018 u72 72),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u96 Z1426 96),(R Z4901 u72 72),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2365,(R (R Z5756 u100 100) u102 102),Z2365,Z2365⟩,⟨(R u127 Z3165 127),Z7191,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4300,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1773,(R Z5156 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2540 113),Z5834,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R Z7565 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3649,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z985,Z4658,Z985,Z985⟩,⟨Z2055,Z5390,Z2055,Z2055⟩,⟨(R u63 Z2815 63),(R Z6412 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z378 u4 4),Z3823,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1185,(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),Z1185,Z1185⟩,⟨(R u108 Z2275 108),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3025 63),(R Z6952 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4088 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,(R (R Z4973 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2393,(R Z5777 u100 100),Z2393,Z2393⟩,⟨Z3216,(R Z7248 u34 34),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4370 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z5193,Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z5860,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z7694 u34 34),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),Z3680,(R (R (R u68 Z193 68) u72 72) u100 100),(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨Z1048,Z4718,Z1048,Z1048⟩,⟨Z2110,(R (R Z5418 u26 26) u90 90),Z2110,Z2110⟩,⟨(R Z2883 u54 54),(R Z6543 u34 34),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1274,(R Z4848 u72 72),Z1274,Z1274⟩,⟨Z2318,(R (R Z5564 u26 26) u90 90),Z2318,Z2318⟩,⟨(R Z3094 u44 44),Z7005,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z684,Z4164,Z684,Z684⟩,⟨(R u96 Z1529 96),Z5057,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2454,(R Z5796 u102 102),Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R Z7358 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4412 u26 26) u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1922 u102 102),(R Z5249 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2666,Z6072,Z2666,Z2666⟩,⟨Z3463,(R Z7753 u34 34),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z915 u90 90),(R Z4560 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2022,Z5326,Z2022,Z2022⟩,⟨(R u49 Z2717 49),Z6165,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z267,Z3718,Z267,Z267⟩,⟨Z1088,(R Z4761 u72 72),Z1088,Z1088⟩,⟨(R u108 Z2166 108),Z5506,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2955 113),Z6632,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3984 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1390 u95 95),(R Z4884 u72 72),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2353,(R Z5613 u100 100),Z2353,Z2353⟩,⟨(R u63 Z3127 63),(R Z7133 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,Z4268,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5108 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z5817,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R Z7518 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R Z4610 u102 102),Z966,Z966⟩,⟨Z2040,Z5351,Z2040,Z2040⟩,⟨(R u118 Z2794 118),Z6308,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3761,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1136,(R Z4796 u72 72),Z1136,Z1136⟩,⟨(R Z2214 u44 44),(R (R Z5525 u26 26) u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3002,Z6916,Z3002,Z3002⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z4028 u72 72),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u96 Z1438 96),Z4918,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2369,(R (R Z5760 u100 100) u102 102),Z2369,Z2369⟩,⟨Z3196,(R Z7204 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4316 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,(R Z5160 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2550 49),Z5843,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3335,Z7636,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z999 68),Z4672,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5396,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2840 127),(R Z6456 u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3829,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1192,(R (R (R Z4821 u26 26) u72 72) u90 90),Z1192,Z1192⟩,⟨(R u108 Z2284 108),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3050 127),(R Z6961 u34 34),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4128,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R (R Z4978 u26 26) u90 90),Z1492,Z1492⟩,⟨(R Z2398 u102 102),(R Z5781 u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3221 118),(R Z7254 u34 34),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z758,(R (R (R Z4384 u26 26) u90 90) u100 100),Z758,Z758⟩,⟨Z1885,Z5207,Z1885,Z1885⟩,⟨(R u113 Z2622 113),Z5869,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,(R Z7733 u34 34),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3686,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1057,(R Z4736 u72 72),Z1057,Z1057⟩,⟨Z2121,(R (R Z5423 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u118 Z2888 118),(R Z6555 u34 34),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z486,Z3873,Z486,Z486⟩,⟨(R Z1286 u90 90),(R (R Z4862 u72 72) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2329,(R (R Z5570 u26 26) u90 90),Z2329,Z2329⟩,⟨Z3101,Z7018,Z3101,Z3101⟩⟩,⟨⟨Z691,Z4180,Z691,Z691⟩,⟨Z1536,Z5073,Z1536,Z1536⟩,⟨Z2478,(R Z5800 u102 102),Z2478,Z2478⟩,⟨(R u127 Z3251 127),(R (R Z7401 u34 34) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4416 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,(R Z5277 u102 102),Z1933,Z1933⟩,⟨Z2671,Z6088,Z2671,Z2671⟩,⟨Z3488,(R Z7763 u34 34),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z4572 u100 100),Z935,Z935⟩,⟨Z2028,(R (R (R Z5331 u26 26) u90 90) u102 102),Z2028,Z2028⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6196 u34 34),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z281,Z3724,Z281,Z281⟩,⟨Z1107,(R Z4768 u72 72),Z1107,Z1107⟩,⟨(R u108 Z2173 108),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2965,Z6700,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z3993 u26 26) u72 72) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1402,(R Z4890 u72 72),Z1402,Z1402⟩,⟨Z2357,(R Z5669 u100 100),Z2357,Z2357⟩,⟨(R u63 Z3140 63),Z7155,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z718,Z4282,Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5112 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z5824,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R (R Z7525 u34 34) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z4628,Z971,Z971⟩,⟨Z2044,(R Z5378 u100 100),Z2044,Z2044⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6328,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3765,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1168,(R Z4800 u72 72),Z1168,Z1168⟩,⟨(R u108 Z2223 108),(R (R Z5529 u26 26) u90 90),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3012,Z6934,Z3012,Z3012⟩⟩,⟨⟨(R u68 Z605 68),(R Z4038 u72 72),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1456,(R Z4956 u100 100),Z1456,Z1456⟩,⟨Z2377,(R Z5767 u100 100),Z2377,Z2377⟩,⟨(R Z3202 u54 54),(R Z7214 u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4336 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R Z5164 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2571 113),Z5849,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3380,(R Z7648 u34 34),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u68 Z1010 68),Z4694,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2083,Z5404,Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6504,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1201,(R (R (R Z4825 u26 26) u72 72) u90 90),Z1201,Z1201⟩,⟨(R u108 Z2291 108),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3061 127),Z6985,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4134 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1497 u95 95),(R Z5021 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5788 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z7277,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4392 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1896,(R (R Z5223 u26 26) u90 90),Z1896,Z1896⟩,⟨(R u113 Z2633 113),Z5922,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3449,(R Z7741 u34 34),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3694,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1071,(R (R Z4742 u72 72) u102 102),Z1071,Z1071⟩,⟨Z2133,(R (R Z5428 u26 26) u90 90),Z2133,Z2133⟩,⟨(R Z2910 u88 88),(R Z6567 u34 34),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z498,Z3877,Z498,Z498⟩,⟨Z1364,(R (R Z4866 u72 72) u100 100),Z1364,Z1364⟩,⟨Z2340,(R (R Z5574 u26 26) u90 90),Z2340,Z2340⟩,⟨Z3108,(R Z7039 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z695,Z4196,Z695,Z695⟩,⟨(R Z1551 u90 90),(R Z5079 u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u108 Z2493 108),(R Z5805 u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3257 127),(R Z7413 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4440,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z5284 u102 102),Z1977,Z1977⟩,⟨Z2680,Z6112,Z2680,Z2680⟩,⟨Z3495,Z7783,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3559,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,(R Z4588 u100 100),Z949,Z949⟩,⟨Z2032,(R (R Z5335 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2743 113),(R Z6239 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3739,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u118 Z1112 118),(R Z4784 u72 72),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u108 Z2177 108),(R (R Z5516 u26 26) u90 90),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2987 u26 26),Z6901,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4000 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z4895 u72 72),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2361,Z5705,Z2361,Z2361⟩,⟨(R u127 Z3154 127),Z7181,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z722,Z4290,Z722,Z722⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5148 u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),Z5828,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7546 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z977,Z4638,Z977,Z977⟩,⟨Z2048,(R Z5383 u102 102),Z2048,Z2048⟩,⟨Z2806,(R Z6368 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z369,Z3794,Z369,Z369⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4811 u72 72),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2269 108),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3016 u90 90),(R Z6946 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u108 Z610 108),Z4060,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1471,(R (R (R Z4969 u26 26) u90 90) u100 100),Z1471,Z1471⟩,⟨Z2384,(R Z5771 u100 100),Z2384,Z2384⟩,⟨(R u118 Z3211 118),Z7231,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z746 79),Z4352,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,Z5178,Z1817,Z1817⟩,⟨(R u113 Z2575 113),Z5855,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,(R Z7688 u34 34),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3674,(R (R (R u68 Z189 68) u72 72) u100 100),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨Z2105,Z5412,Z2105,Z2105⟩,⟨Z2866,(R Z6536 u34 34),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1235,(R Z4835 u72 72),Z1235,Z1235⟩,⟨Z2295,(R (R Z5560 u26 26) u90 90),Z2295,Z2295⟩,⟨Z3071,(R Z6995 u34 34),Z3071,Z3071⟩⟩,⟨⟨Z669,Z4144,Z669,Z669⟩,⟨Z1510,(R Z5028 u102 102),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5792 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7313 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z4408 u26 26) u90 90),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1913,(R (R Z5231 u26 26) u90 90),Z1913,Z1913⟩,⟨Z2645,Z6040,Z2645,Z2645⟩,⟨Z3456,(R Z7747 u34 34),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3701,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,(R Z4747 u72 72),Z1076,Z1076⟩,⟨Z2142,(R Z5434 u102 102),Z2142,Z2142⟩,⟨(R u49 Z2930 49),Z6576,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,⟨Z1370,(R (R Z4871 u72 72) u102 102),Z1370,Z1370⟩,⟨Z2344,(R (R Z5579 u26 26) u90 90),Z2344,Z2344⟩,⟨(R u108 Z3113 108),(R (R Z7085 u34 34) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z703,Z4224,Z703,Z703⟩,⟨(R u96 Z1644 96),(R (R Z5088 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2509 49),(R Z5809 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,Z7470,Z3264,Z3264⟩⟩,⟨⟨(R Z886 u26 26),Z4468,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2004,Z5307,Z2004,Z2004⟩,⟨Z2691,(R Z6132 u34 34),Z2691,Z2691⟩,⟨Z3503,Z7829,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28088 ok28088)
