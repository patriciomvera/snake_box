import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s23667 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 30239321546759) (lf 14362001448) (lf 30239321546759) (lf 30239321546759)) (node (lf 51132727140421) (lf 1004418175557320724) (lf 51132727140421) (lf 51132727140421)) (node (lf 1657395039200723024) (lf 8117315080136474017828) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13490069641) (lf 11678277678) (lf 13490069641) (lf 13490069641)) (node (lf 133603213615283) (lf 6863008549512073887796) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571270) (lf 990896932522786854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 8560181066288524214332) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 9664004112) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 927853686846767180) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 1004418178778546244) (lf 778327) (lf 778327)) (lf 3178761)) (node (node (lf 12684861589) (lf 105563585773596) (lf 12684861589) (lf 12684861589)) (node (lf 1459221259950268482) (lf 105014367084580) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16040927463) (lf 6936642379230459625480) (lf 16040927463) (lf 16040927463)) (lf 3227975))) (node (node (node (lf 1335435) (lf 1597475) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 1008905279020367916) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 860290893927120932) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 882795692287361060) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279621) (lf 12483584058) (lf 10537279621) (lf 10537279621)) (node (lf 64325524299797) (lf 117659824472116) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711885015) (lf 972870984376451114) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025498824769596) (lf 909834882237677636) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5838921751) (lf 8265006115321614434320) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 16644636792) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564909216) (lf 990900776048754758) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359007)) (node (node (lf 1319055) (lf 136349911810076) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 1004393985495842824) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044840) (lf 8117315064743311228936) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3195219))) (node (node (node (lf 1613957) (lf 13087506460) (lf 1613957) (lf 1613957)) (node (lf 8633913991695749628042) (lf 1638444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418129) (lf 972882533879054372) (lf 62127843418129) (lf 62127843418129)) (node (lf 134706416615604) (lf 8117414160427787976742) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956875) (lf 117661166649379) (lf 9731956875) (lf 9731956875)) (node (lf 103915996881045) (lf 864793391358541882) (lf 103915996881045) (lf 103915996881045)) (node (lf 138003407855819) (lf 1004421476105519154) (lf 138003407855819) (lf 138003407855819)) (lf 2023663)) (node (node (lf 1220745) (lf 131951059927056) (lf 1220745) (lf 1220745)) (node (lf 106115557187741) (lf 117661569302606) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 1044957722653294666) (lf 1990887) (lf 1990887)) (lf 3408175)) (node (node (lf 4362346513) (lf 810743593928343592) (lf 4362346513) (lf 4362346513)) (node (lf 128107668906181) (lf 122604673957896) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925323) (lf 8560280116893024223240) (lf 1925323) (lf 1925323)) (lf 3244381))) (node (node (node (lf 11208351879) (lf 136350381572136) (lf 11208351879) (lf 11208351879)) (node (lf 12953444497) (lf 1015852) (lf 12953444497) (lf 12953444497)) (node (lf 1089988771729391762) (lf 860290894061338662) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440295513) (lf 846774591849726002) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187983) (lf 14362894422) (lf 1187983) (lf 1187983)) (node (lf 12953510069) (lf 981894682815184960) (lf 12953510069) (lf 12953510069)) (node (lf 53332555702301) (lf 1004421476776607804) (lf 53332555702301) (lf 53332555702301)) (lf 8657838145)) (node (node (lf 12550627467) (lf 927827290380140572) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253865320508) (lf 123159932829786) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1908965) (lf 1098993770618060882) (lf 1908965) (lf 1908965)) (lf 3350935)) (node (node (lf 1368227) (lf 109964048203816) (lf 1368227) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 860280997248581652) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 9002812830075578630164) (lf 7584211023) (lf 7584211023)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1015848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679563) (lf 1044940126843371540) (lf 1679563) (lf 1679563)) (node (lf 16175194345) (lf 801730898994544676) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171595) (lf 837768497676632116) (lf 1171595) (lf 1171595)) (node (lf 8929043885775664726162) (lf 105565196386356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1098983323579875366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 9002920938456868274236) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 7084360451406527102992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1008918480139583564) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 1004423676336767044) (lf 1827031) (lf 1827031)) (lf 3375377)) (node (node (lf 270363) (lf 981894680399265820) (lf 270363) (lf 270363)) (node (lf 11953940561512599404548) (lf 105015306608690) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 6936714436824497684488) (lf 16040911047) (lf 16040911047)) (lf 3244363))) (node (node (node (lf 1089541) (lf 864780748316999696) (lf 1089541) (lf 1089541)) (node (lf 58827026571307) (lf 12214255660) (lf 58827026571307) (lf 58827026571307)) (node (lf 999912930287337614) (lf 1004410480049553444) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 972867685371740196) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771571773572) (lf 102265521143866) (lf 85771571773572) (lf 85771571773572)) (node (lf 12148170901) (lf 136351522422836) (lf 12148170901) (lf 12148170901)) (node (lf 16711885001) (lf 1098983323848310826) (lf 16711885001) (lf 16711885001)) (node (lf 974943) (lf 1098987168514834502) (lf 974943) (lf 974943))) (node (node (lf 1499287) (lf 981894679593959440) (lf 1499287) (lf 1499287)) (node (lf 68723570860077) (lf 1080987069293920352) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 1098987173548294214) (lf 876647) (lf 876647)) (lf 3195173)) (node (node (lf 1269903) (lf 95660598984744) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 1004400582565707784) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835899593) (lf 9002812823478508863496) (lf 136904835899593) (lf 136904835899593)) (lf 3342675))) (node (node (node (lf 1105927) (lf 89620667662364) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 13422788652) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 990882084351082532) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 882796791798988838) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 123158725681248) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 918836586887086138) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 1098983324385181746) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1958079)) (node (node (lf 1777801) (lf 9150593946049359642640) (lf 1777801) (lf 1777801)) (node (lf 105565801365684) (lf 136353267253326) (lf 105565801365684) (lf 105565801365684)) (node (lf 1925315) (lf 122609640030288) (lf 1925315) (lf 1925315)) (lf 3227955)) (node (node (lf 10805813393) (lf 864790088797028392) (lf 10805813393) (lf 10805813393)) (node (lf 1044953874296258756) (lf 1004423672310235144) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16846250187) (lf 738671708118220820) (lf 16846250187) (lf 16846250187)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 100066497314860) (lf 13356032135) (lf 13356032135)) (node (lf 12886327440) (lf 136347764326444) (lf 12886327440) (lf 12886327440)) (node (lf 48934106587207) (lf 1004410480183771174) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259515480) (lf 9002857882564526833714) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1319057) (lf 15033983072) (lf 1319057) (lf 1319057)) (node (lf 2039991) (lf 109964048695360) (lf 2039991) (lf 2039991)) (node (lf 12839492374438441861148) (lf 1098981670956818492) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17248952545)) (node (node (lf 1286173) (lf 85770228826140) (lf 1286173) (lf 1286173)) (node (lf 1581245) (lf 131956428636256) (lf 1581245) (lf 1581245)) (node (lf 2007269) (lf 1004423677678944344) (lf 2007269) (lf 2007269)) (lf 3473729)) (node (node (lf 29140078370853) (lf 105561438289960) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410282221707) (lf 1004400583371014164) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 8560136008302017871892) (lf 7449731119) (lf 7449731119)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 837765192095219756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810637) (lf 1099000914557960212) (lf 1810637) (lf 1810637)) (node (lf 1990771) (lf 7305757420083579682852) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 98966986260532) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 963880283500363828) (lf 33538661834789) (lf 33538661834789)) (node (lf 189122443157590) (lf 882810541734133802) (lf 189122443157590) (lf 189122443157590)) (node (lf 16846250171) (lf 8560235109484052758588) (lf 16846250171) (lf 16846250171))) (node (node (lf 1243022085866012676) (lf 8264952072126085890064) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9224227824150620029098) (lf 981897981886939214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 1098986074036666436) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3178773)) (node (node (lf 221207) (lf 112160655638556) (lf 221207) (lf 221207)) (node (lf 1026932878448541828) (lf 122608834625599) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 9002749773083725561864) (lf 15503777959) (lf 15503777959)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 1080971122617221136) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 12482723884) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412365) (lf 909832139095752740) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867109) (lf 9002983975657512042532) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 112160656146564) (lf 13087801408) (lf 112160656146564) (lf 112160656146564)) (node (lf 134702322573477) (lf 102266795671606) (lf 134702322573477) (lf 134702322573477)) (node (lf 67626206978123) (lf 882803389875388466) (lf 67626206978123) (lf 67626206978123)) (lf 2105591)) (node (node (lf 14429642887) (lf 109960827469840) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 9150512914241415659596) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 945866978798223434) (lf 942187) (lf 942187)) (lf 3162407)) (node (node (lf 1564823) (lf 13422133288) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 882780300131205128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 846751502105542664) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211609))) (node (node (node (lf 4764803079) (lf 102265520603176) (lf 4764803079) (lf 4764803079)) (node (lf 11745452199) (lf 1008918473160097836) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668972421186) (lf 1044957720103157796) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130775) (lf 1044926379995037734) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 981896882039767116) (lf 13892968591) (lf 13892968591)) (node (lf 11437512784544503480342) (lf 123157785346106) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810525) (lf 1004410481660166204) (lf 1810525) (lf 1810525)) (lf 8658067569)) (node (node (lf 6107144219) (lf 109961632088092) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 8265123242996786741326) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 127550328922192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 1843361) (lf 12080021544) (lf 1843361) (lf 1843361)) (node (lf 1044953874296242312) (lf 1098983321566609416) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175112397) (lf 6936723450620822208532) (lf 16175112397) (lf 16175112397)) (lf 3490145))) (node (node (node (lf 1188959098322862084) (lf 13423108140) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131954281660560) (lf 98967723868206) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215052822) (lf 1004413778718703654) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130777) (lf 1098976173398556722) (lf 16712130777) (lf 16712130777))) (node (node (lf 5570207763) (lf 981902379597906006) (lf 5570207763) (lf 5570207763)) (node (lf 2040001) (lf 119859653066816) (lf 2040001) (lf 2040001)) (node (lf 123709890863261) (lf 1004411581708681284) (lf 123709890863261) (lf 123709890863261)) (lf 3162371)) (node (node (lf 10478164998020239958042) (lf 98966515908636) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 565315) (lf 16107143280) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1044957723861254236) (lf 16443547813) (lf 16443547813)) (lf 3178821)) (node (node (lf 88255274414891845003001860) (lf 119860189937704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8043708269824413548682) (lf 882786897200971796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 1098959680724140052) (lf 16175194287) (lf 16175194287)) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 819754091852234796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 765702102982148132) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 8117414159328276348964) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 109963243388980) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930391) (lf 1004411579963850794) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329235005) (lf 8560280145480326545468) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12147925139) (lf 900822189719633936) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 14362935382) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 1004413780866187334) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227927)) (node (node (lf 778255) (lf 117658213859356) (lf 778255) (lf 778255)) (node (lf 12027664488512300269574) (lf 860277697908342792) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642281) (lf 7453232278088559411208) (lf 66528037642281) (lf 66528037642281)) (lf 3244369))) (node (node (node (lf 11074084997) (lf 864780749122306076) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 12885426220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412305) (lf 122606553006116) (lf 53331750412305) (lf 53331750412305)) (node (lf 136355885498596) (lf 6936777503711955402790) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301739535) (lf 105564056027200) (lf 5301739535) (lf 5301739535)) (node (lf 16443220149) (lf 119858981978166) (lf 16443220149) (lf 16443220149)) (node (lf 104576584825608357357895706) (lf 909824987639660594) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056439)) (node (node (lf 1237129) (lf 9150512881256066826256) (lf 1237129) (lf 1237129)) (node (lf 33538661785629) (lf 13691224140) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990885) (lf 990902975072010314) (lf 1990885) (lf 1990885)) (lf 3309867)) (node (node (lf 8191210140627507527822) (lf 119852807585832) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 110514274869385) (lf 909832137216704520) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 7453367386077380771848) (lf 1925227) (lf 1925227)) (lf 3342681))) (node (node (node (lf 9597689991) (lf 1597480) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 14362001452) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222074355730) (lf 860280998456541222) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 9002812842170206535722) (lf 16577781943) (lf 16577781943))) (node (node (lf 44532435656713) (lf 13826023502) (lf 44532435656713) (lf 44532435656713)) (node (lf 12282290327) (lf 8265123232001670463546) (lf 12282290327) (lf 12282290327)) (node (lf 68725718605901) (lf 909830485197799484) (lf 68725718605901) (lf 68725718605901)) (lf 8658034785)) (node (node (lf 12550643867) (lf 810733698323677212) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 123159664394326) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 990907373118521426) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 319523) (lf 98964368425000) (lf 319523) (lf 319523)) (node (lf 58829979607051) (lf 738671709124853780) (lf 58829979607051) (lf 58829979607051)) (node (lf 16108044492) (lf 6936777493816350752788) (lf 16108044492) (lf 16108044492)) (lf 3195235))) (node (node (node (lf 9731907719) (lf 123156241842220) (lf 9731907719) (lf 9731907719)) (node (lf 63225878470707) (lf 927851486078681134) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748119) (lf 945847187588923430) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018089) (lf 882808886426894396) (lf 17249018089) (lf 17249018089))) (node (node (lf 10403094675) (lf 900805697044971536) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 12885917760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135041180) (lf 107764957970500) (lf 123160135041180) (lf 123160135041180)) (lf 3293443)) (node (node (lf 14832345243) (lf 900822190524940316) (lf 14832345243) (lf 14832345243)) (node (lf 1614019) (lf 981902374833176662) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1099005860212703327) (lf 7986815079) (lf 7986815079)) (lf 3293509)) (node (node (lf 1026919682161262724) (lf 13422788648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 909808494965243924) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 6567788577942053109796) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 14630469672) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980293) (lf 990896931314827284) (lf 13758980293) (lf 13758980293)) (node (lf 13577380161132323209296) (lf 9002758795676143108132) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 900799099506311300) (lf 11677491246) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816619585683) (lf 900819993112264756) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 1004423674323501094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 909830484191166524) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 109960826814480) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 13691846732) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 972885278027612228) (lf 778319) (lf 778319)) (lf 3211529)) (node (node (lf 14832345237) (lf 864776898684125212) (lf 14832345237) (lf 14832345237)) (node (lf 1459208065340948484) (lf 122606687084582) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16577798375) (lf 9002677715489687502856) (lf 16577798375) (lf 16577798375)) (lf 3342663))) (node (node (node (lf 1597579) (lf 734172510832263184) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 98964368425004) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 1004406082002976804) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 7969876235535350530084) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758505093) (lf 13087752250) (lf 13758505093) (lf 13758505093)) (node (lf 64324987297813) (lf 119858847760436) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930377) (lf 1004421475568648234) (lf 136904298930377) (lf 136904298930377)) (node (lf 1056863) (lf 1044942872669454404) (lf 1056863) (lf 1056863))) (node (node (lf 10256777044238822162438) (lf 918844284810657808) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33539064504365) (lf 1638524) (lf 33539064504365) (lf 33539064504365)) (node (lf 843877) (lf 1004423676470984774) (lf 843877) (lf 843877)) (lf 3440927)) (node (node (lf 1564833) (lf 10469998620) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 860280996443275272) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860028456) (lf 9002758780282980319240) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227987))) (node (node (node (lf 11074183301) (lf 981874339434151964) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 123158724870188) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192721) (lf 972867685841567780) (lf 62128917192721) (lf 62128917192721)) (node (lf 136355885383860) (lf 8560136018197622521894) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 9731956871) (lf 117661167542358) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460773) (lf 927851486883987514) (lf 134702859460773) (lf 134702859460773)) (node (lf 138003407855771) (lf 1004423675128807474) (lf 138003407855771) (lf 138003407855771)) (lf 2023647)) (node (node (lf 1777813) (lf 136349106503696) (lf 1777813) (lf 1777813)) (node (lf 103916399665309) (lf 119860592590926) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892547) (lf 1098989372571549770) (lf 1892547) (lf 1892547)) (lf 3440943)) (node (node (lf 6509830161) (lf 109962840096808) (lf 6509830161) (lf 6509830161)) (node (lf 119310502109321) (lf 1004418174752014344) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925291) (lf 6125057704176870785044) (lf 1925291) (lf 1925291)) (lf 3277149))) (node (node (node (lf 13355835527) (lf 136347495456808) (lf 13355835527) (lf 13355835527)) (node (lf 16174817455) (lf 1008923970718318636) (lf 16174817455) (lf 16174817455)) (node (lf 1089990970752647314) (lf 1004406082137194534) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 7969840214434912895026) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956873) (lf 14631067738) (lf 9731956873) (lf 9731956873)) (node (lf 1499317) (lf 1008916280579457088) (lf 1499317) (lf 1499317)) (node (lf 68725987057693) (lf 1004423675799896124) (lf 68725987057693) (lf 68725987057693)) (lf 17249018097)) (node (node (lf 14698111115) (lf 10469343260) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 131956025983066) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 1098993765584724050) (lf 16443580645) (lf 16443580645)) (lf 3375425)) (node (node (lf 1400995) (lf 12885426216) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 765693306889125908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 846758099175309332) (lf 7584210991) (lf 7584210991)) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1117010363385823272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832738501) (lf 1044957719029415956) (lf 14832738501) (lf 14832738501)) (node (lf 17248952553) (lf 7969795170742057713700) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269899) (lf 109964250480692) (lf 1269899) (lf 1269899)) (node (lf 8929061900174174208146) (lf 864790092823658548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 1098969576328912934) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 990895278289190972) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 900818891184701456) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 1080976074177642572) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 1044942878508122180) (lf 1827023) (lf 1827023)) (lf 3457297)) (node (node (lf 270359) (lf 1008916278163537948) (lf 270359) (lf 270359)) (node (lf 1026932878649893058) (lf 105015977697340) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 738665111048454152) (lf 16040911015) (lf 16040911015)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 109964250185744) (lf 1409359877) (lf 1409359877)) (node (lf 32438613270539) (lf 1008906378532012076) (lf 32438613270539) (lf 32438613270539)) (node (lf 1071978770998050958) (lf 891817740586237988) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 1044925280483409956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918820095555354756) (lf 109964049014848) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 16443154611) (lf 12080611380) (lf 16443154611) (lf 16443154611)) (node (lf 1117015867454570696) (lf 1099000916034355242) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 909407) (lf 1098989367538090058) (lf 909407) (lf 909407))) (node (node (lf 1761431) (lf 1008916277358231568) (lf 1761431) (lf 1761431)) (node (lf 68723570860061) (lf 1117015866312949856) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1098987168514957382) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 1564827) (lf 98959536521256) (lf 1564827) (lf 1564827)) (node (lf 8486466157489772093634) (lf 860290892048072712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803273) (lf 7231970428395444469768) (lf 136905372803273) (lf 136905372803273)) (lf 3424599))) (node (node (node (lf 1006706695) (lf 10939105320) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 927853678659469356) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078771728) (lf 1004423674189283364) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986667575) (lf 7969876236634862157862) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 131954818703472) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 8265069188806141919290) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 1099000916571226162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445859000902036996286)) (node (node (lf 972865490509791368) (lf 85764860084252) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105565801365660) (lf 13825441870) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925283) (lf 122610042732624) (lf 1925283) (lf 1925283)) (lf 3309875)) (node (node (lf 15100813469) (lf 109963242799144) (lf 15100813469) (lf 15100813469)) (node (lf 972888033719779464) (lf 1044940126038065160) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846250155) (lf 7969732111551181389844) (lf 16846250155) (lf 16846250155)) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 102265520603180) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107700398) (lf 6715425586424339398702) (lf 16107700398) (lf 16107700398)) (node (lf 48934106587159) (lf 891803992060379174) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710259417176) (lf 9002893911361545863218) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10805715081) (lf 16107724912) (lf 10805715081) (lf 10805715081)) (node (lf 1581237) (lf 918839885421969472) (lf 1581237) (lf 1581237)) (node (lf 123709890977997) (lf 1099000917242314812) (lf 123709890977997) (lf 123709890977997)) (lf 17248952513)) (node (node (lf 51131384569877) (lf 95667980976156) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581217) (lf 136354475212896) (lf 1581217) (lf 1581217)) (node (lf 1876165) (lf 1098997064119607384) (lf 1876165) (lf 1876165)) (lf 3506497)) (node (node (lf 55528357437477) (lf 112163608428584) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 860290892853379092) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 9002857866071852417044) (lf 16175194347) (lf 16175194347)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 109962840096812) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 860278799299035172) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 7453331372673524531236) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 837769597188259894) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 981894682009878580) (lf 33538661834773) (lf 33538661834773)) (node (lf 189124053770326) (lf 882798991828877354) (lf 189124053770326) (lf 189124053770326)) (node (lf 16846119099) (lf 9002956967253887303740) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931262867980292) (lf 8855247882485865283600) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 1008919579651211342) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 1098986069003329604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277077)) (node (node (lf 221199) (lf 8265060165114212745244) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 134153237332063) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 6567788562548890320904) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408207))) (node (node (node (lf 4630683653) (lf 89619862355984) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1008908577555300396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434573) (lf 909817291058266148) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867061) (lf 8560280132286187012132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112160656195716) (lf 981890282822516800) (lf 112160656195716) (lf 112160656195716)) (node (lf 134702322573461) (lf 105565330604086) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398212635) (lf 1004410480989077554) (lf 51133398212635) (lf 51133398212635)) (lf 2105583)) (node (node (lf 14429905047) (lf 7896125277042280857616) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 117661435084876) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 1004418179181199434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247)) (node (node (lf 1826967) (lf 112155286667304) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 1004410478170505224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 8117414143935113560072) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227993))) (node (node (node (lf 2617434119) (lf 13423108136) (lf 2617434119) (lf 2617434119)) (node (lf 11745452175) (lf 112158508154924) (lf 11745452175) (lf 11745452175)) (node (lf 12470404365078690807826) (lf 1098983323445657636) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 8560262118987189125158) (lf 16577880279) (lf 16577880279))) (node (node (lf 7600842263877932630150) (lf 1008918477656555596) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282388647) (lf 12483264570) (lf 12282388647) (lf 12282388647)) (node (lf 53332555817037) (lf 891817742196850748) (lf 53332555817037) (lf 53332555817037)) (lf 8658067553)) (node (node (lf 6107389979) (lf 10469310492) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 9150593980134220103758) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 127558314950736) (lf 1876069) (lf 1876069)) (lf 3473719)) (node (node (lf 15100813457) (lf 963869282075574312) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1098953083654496264) (lf 1663051) (lf 1663051)) (node (lf 131957100675276) (lf 747678907372978196) (lf 131957100675276) (lf 131957100675276)) (lf 3514795))) (node (node (node (lf 9740061023700435124228) (lf 13423370284) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16107700368) (lf 100067235512366) (lf 16107700368) (lf 16107700368)) (node (lf 103367511432038389123694614) (lf 105014501179430) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249018101) (lf 9003001997752602951730) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570224147) (lf 1008926174237950042) (lf 5570224147) (lf 5570224147)) (node (lf 136352328237236) (lf 123158187999296) (lf 136352328237236) (lf 136352328237236)) (node (lf 123160135155916) (lf 909834889686761540) (lf 123160135155916) (lf 123160135155916)) (lf 3187075)) (node (node (lf 10537361557) (lf 810733703155580956) (lf 10537361557) (lf 10537361557)) (node (lf 581699) (lf 16644014200) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1098999263142862940) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 88255274414894044026257412) (lf 123158724870184) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634004080183119200394) (lf 1004410478975811604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 8560262109091584475156) (lf 16040943823) (lf 16040943823)) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 864790088797028396) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 1004396186398179364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 8560136017098110894116) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537279627) (lf 1008906383028650038) (lf 10537279627) (lf 10537279627)) (node (lf 64324987412501) (lf 113261777895476) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272279) (lf 909820589593149482) (lf 15101272279) (lf 15101272279)) (node (lf 14020102025499227619388) (lf 9003002003250161090620) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537312389) (lf 102264245534736) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026805) (lf 14631370842) (lf 35738222026805) (lf 35738222026805)) (node (lf 1013431976714764448) (lf 122608834707526) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391773)) (node (node (lf 86441664369572614215221262) (lf 119857237147676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 738665112055087112) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 747672310303211528) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260753))) (node (node (node (lf 13221568645) (lf 109962102800412) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064422562) (lf 105561438289964) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 945860936114782244) (lf 62127843434513) (lf 62127843434513)) (node (lf 1117027414004498612) (lf 9002812839971183280166) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301723147) (lf 112163609141324) (lf 5301723147) (lf 5301723147)) (node (lf 12148056213) (lf 900825491073138746) (lf 12148056213) (lf 12148056213)) (node (lf 121510733439179) (lf 1004413779524010034) (lf 121510733439179) (lf 121510733439179)) (lf 2056431)) (node (node (lf 1777815) (lf 117657408552976) (lf 1777815) (lf 1777815)) (node (lf 68723570810925) (lf 8265105227498765598796) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876163) (lf 1004423676739420234) (lf 1876163) (lf 1876163)) (lf 3391789)) (node (node (lf 2214830097) (lf 123151745122344) (lf 2214830097) (lf 2214830097)) (node (lf 128107668906183) (lf 909801897895477256) (lf 128107668906183) (lf 128107668906183)) (node (lf 7181262891) (lf 972852292208951304) (lf 7181262891) (lf 7181262891)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 119857706909736) (lf 10134560903) (lf 10134560903)) (node (lf 16040452239) (lf 14630469676) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 1004396186532397094) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 8117414162626811232298) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784712) (lf 963883583041880142) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16577388711) (lf 918844288031883328) (lf 16577388711) (lf 16577388711)) (node (lf 51133398229021) (lf 1004413780195098684) (lf 51133398229021) (lf 51133398229021)) (lf 8658034753)) (node (node (lf 14698127515) (lf 864776894657429532) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 131955757547606) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1004423677276291154) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 352291) (lf 109963645501480) (lf 352291) (lf 352291)) (node (lf 99740291233317385855918146) (lf 1004392886789505044) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15705342156) (lf 801722102901522452) (lf 15705342156) (lf 15705342156)) (lf 3260771))) (node (node (node (lf 13490004103) (lf 136350381572140) (lf 13490004103) (lf 13490004103)) (node (lf 92487031301390908245950482) (lf 13423198254) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415303) (lf 1004418176765280294) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018073) (lf 8117450201319434911804) (lf 17249018073) (lf 17249018073))) (node (node (lf 12013707411) (lf 85771570872336) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 8043744292016778559552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 122608700489796) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 10805813397) (lf 102265050841116) (lf 10805813397) (lf 10805813397)) (node (lf 1630403) (lf 1008923972597448790) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1099005867393450088) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 1026919682161262724) (lf 927853678659469352) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921925) (lf 1004413777510744084) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 6936723459416915230756) (lf 1974385) (lf 1974385)) (lf 3309941))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 30239724199943) (lf 15033172008) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832738507) (lf 990873288258060308) (lf 14832738507) (lf 14832738507)) (node (lf 16175194345) (lf 6936741473815424745508) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 13087653934) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 102266661453876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 1044940128051331110) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 8117477222917199183932) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 9664036880) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 963882483865796684) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 1004421477313478724) (lf 1843423) (lf 1843423)) (lf 3293449)) (node (node (lf 14832607389) (lf 927851484870721564) (lf 14832607389) (lf 14832607389)) (node (lf 11953940561512599404548) (lf 105014769737770) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863)) (lf 3162443))) (node (node (node (lf 1597587) (lf 89619861667856) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 837769590141796396) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 882810541331480612) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 8560172045895129923620) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758603409) (lf 981886984287633466) (lf 13758603409) (lf 13758603409)) (node (lf 12685058227) (lf 123157382692916) (lf 12685058227) (lf 12685058227)) (node (lf 15101272265) (lf 1004423674591936554) (lf 15101272265) (lf 15101272265)) (node (lf 1007711) (lf 8560262135479863541828) (lf 1007711) (lf 1007711))) (node (node (lf 1237139) (lf 927851484065415184) (lf 1237139) (lf 1237139)) (node (lf 68723570860085) (lf 981902379933450326) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 1044943978019749958) (lf 942181) (lf 942181)) (lf 3490079)) (node (node (lf 1826977) (lf 8043744272225569259548) (lf 1826977) (lf 1826977)) (node (lf 127007083520135) (lf 1004396184519131144) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803303) (lf 6936741458422261956616) (lf 136905372803303) (lf 136905372803303)) (lf 3277139))) (node (node (node (lf 13221666949) (lf 1008895937198424092) (lf 13221666949) (lf 13221666949)) (node (lf 164930771066922) (lf 131954818023468) (lf 164930771066922) (lf 164930771066922)) (node (lf 12396716473473078771788) (lf 1004421475165995044) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2023543) (lf 9002857875967457067046) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 119860190535770) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 13423296570) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003407790235) (lf 1044940128856637490) (lf 138003407790235) (lf 138003407790235)) (lf 2023615)) (node (node (lf 1319049) (lf 9664692240) (lf 1319049) (lf 1319049)) (node (lf 106115557138589) (lf 123159127523406) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892515) (lf 1098989367538212938) (lf 1892515) (lf 1892515)) (lf 3457327)) (node (node (lf 6510092321) (lf 819754091852234792) (lf 6510092321) (lf 6510092321)) (node (lf 128106595131529) (lf 1004421473286946824) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 6567779561946705330196) (lf 16040943819) (lf 16040943819)) (lf 3293533))) (node (node (node (lf 11208417415) (lf 10939760680) (lf 11208417415) (lf 11208417415)) (node (lf 16174669969) (lf 119855089664044) (lf 16174669969) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 882810541465698342) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 8117414167024857743410) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805715081) (lf 14631329882) (lf 10805715081) (lf 10805715081)) (node (lf 1581239) (lf 1080973874617516096) (lf 1581239) (lf 1581239)) (node (lf 12839492374438441861196) (lf 1044940129527726140) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 17249018081)) (node (node (lf 14698373275) (lf 981870486713892892) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 136354072559706) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 1099000918718709842) (lf 15638241477) (lf 15638241477)) (lf 3408193)) (node (node (lf 1466531) (lf 1008911876090232872) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 1004396185324437524) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 7969840197942238478356) (lf 7449960527) (lf 7449960527)) (lf 3260777)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 1117012562409111592) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832738501) (lf 1098983322371915796) (lf 14832738501) (lf 14832738501)) (node (lf 1974505) (lf 8560090981101837107236) (lf 1974505) (lf 1974505))) (node (node (lf 1400971) (lf 13087703092) (lf 1400971) (lf 1400971)) (node (lf 8929061901273685835922) (lf 927851486481334324) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 1099000915765919782) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 1044938474622943292) (lf 16846315707) (lf 16846315707))) (node (node (lf 1243008891726479364) (lf 7600869285471334072336) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138001260044443) (lf 13826064462) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555800657) (lf 1044942872669577284) (lf 53332555800657) (lf 53332555800657)) (lf 3490065)) (node (node (lf 270351) (lf 1080973872201596956) (lf 270351) (lf 270351)) (node (lf 8412634141899923931268) (lf 122608700391487) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 7969732104954111623176) (lf 16577781959) (lf 16577781959)) (lf 3293515))) (node (node (node (lf 2483101701) (lf 10939924496) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 109963645501484) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998018190) (lf 891802892548751396) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 1098968476817162276) (lf 2007157) (lf 2007157))) (node (node (lf 112159850840196) (lf 927847087293972544) (lf 112159850840196) (lf 112159850840196)) (node (lf 103915996995733) (lf 8265123228703135580212) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 860290894866645042) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 1044953867785797712) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 1080973871396290576) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977645) (lf 123158725099616) (lf 35738221977645) (lf 35738221977645)) (node (lf 843843) (lf 1099000917913403462) (lf 843843) (lf 843843)) (lf 3309861)) (node (node (lf 1826971) (lf 102258474057768) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 1004406080123928584) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 7305757404690416893960) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490135))) (node (node (node (lf 1543577607) (lf 98966985670696) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 13690830892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1044940127917113380) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 8560172046994641551398) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 13423108220) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544503578662) (lf 117660227125306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029609626) (lf 882810542942093372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105473)) (node (node (lf 1269787) (lf 810733698323644444) (lf 1269787) (lf 1269787)) (node (lf 105565801316508) (lf 8043744299713359953998) (lf 105565801316508) (lf 105565801316508)) (node (lf 1990851) (lf 122610311200848) (lf 1990851) (lf 1990851)) (lf 3326259)) (node (node (lf 1319057) (lf 918833285130780712) (lf 1319057) (lf 1319057)) (node (lf 1044945627757707400) (lf 1044909887320743944) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772246187) (lf 8560027921910960783380) (lf 15772246187) (lf 15772246187)) (lf 3440993))) (node (node (node (lf 1122313) (lf 102259078152236) (lf 1122313) (lf 1122313)) (node (lf 16107552912) (lf 6862999539014284247086) (lf 16107552912) (lf 16107552912)) (node (lf 65426780905495) (lf 1004411579695415334) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130805) (lf 9002902918560800620594) (lf 16712130805) (lf 16712130805))) (node (node (lf 1204243) (lf 16644595832) (lf 1204243) (lf 1204243)) (node (lf 16711688373) (lf 113262583201856) (lf 16711688373) (lf 16711688373)) (node (lf 123709890977949) (lf 891820491177246788) (lf 123709890977949) (lf 123709890977949)) (lf 17248821441)) (node (node (lf 10478020867438799962132) (lf 7084360458003596869660) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 2105537) (lf 15033401440) (lf 2105537) (lf 2105537)) (node (lf 1876133) (lf 1099000919121363032) (lf 1876133) (lf 1876133)) (lf 3522881)) (node (node (lf 88255274414894044227608610) (lf 113263120072744) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 120410416439435) (lf 1004406080929234964) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 7969876226739257507860) (lf 16175194343) (lf 16175194343)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 11677319212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523139655) (lf 1004393987374891044) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679219) (lf 846766895268331556) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 864791194952532022) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 1008916279774150708) (lf 64325524299827) (lf 64325524299827)) (node (lf 189124053827673) (lf 1004410480452206634) (lf 189124053827673) (lf 189124053827673)) (node (lf 1130536563082215610) (lf 8117540273311982485564) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1243022086335799300) (lf 810727106085814288) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9224227824150619963546) (lf 1080977173689270350) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471083827036192) (lf 1099000917779185732) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3293461)) (node (node (lf 778267) (lf 113260167282716) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 860268901815189512) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 6936723444023752441864) (lf 1908841) (lf 1908841)) (lf 3178833))) (node (node (node (lf 4630814725) (lf 89620666974236) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649227) (lf 102262903357484) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523155985) (lf 1004413778584485924) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724918087124272316468) (lf 9003056033251550101540) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1171471) (lf 1008911880586788928) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 13423263798) (lf 12685058213) (lf 12685058213)) (node (lf 104575551798932480008470554) (lf 891817741525762098) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2105567)) (node (node (lf 10134659209) (lf 113259361976336) (lf 10134659209) (lf 10134659209)) (node (lf 68723839311917) (lf 119860458373196) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 972888576562495562) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 1564815) (lf 113254932512808) (lf 1564815) (lf 1564815)) (node (lf 119310502125765) (lf 891817738707189768) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621465800) (lf 8560136001704948105224) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3277145))) (node (node (node (lf 4764917767) (lf 13423370280) (lf 4764917767) (lf 4764917767)) (node (lf 16040452267) (lf 13825065004) (lf 16040452267) (lf 16040452267)) (node (lf 12470512451469747699730) (lf 1098968476817285156) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 8560280133385698639910) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 13825064995) (lf 1187857) (lf 1187857)) (node (lf 12282388631) (lf 8043744288718243676218) (lf 12282388631) (lf 12282388631)) (node (lf 68725987057755) (lf 891816086688284732) (lf 68725987057755) (lf 68725987057755)) (lf 8658067521)) (node (node (lf 10537361555) (lf 1008892084880736284) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 1008919574550937678) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 134155384815696) (lf 7852597349) (lf 7852597349)) (lf 3506487)) (node (node (lf 15101075617) (lf 981883680853491752) (lf 15101075617) (lf 15101075617)) (node (lf 50033081294923) (lf 1099000913752653832) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108044516) (lf 7969741118750436147220) (lf 16108044516) (lf 16108044516)) (lf 3539297))) (node (node (node (lf 1188972292462395396) (lf 1335340) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466419) (lf 102266258800686) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 122606687223846) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114409) (lf 9003056040948131495986) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570453523) (lf 123156242071648) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 131954281152576) (lf 1531963) (lf 1531963)) (node (lf 123160135155868) (lf 909834883244310596) (lf 123160135155868) (lf 123160135155868)) (lf 3219847)) (node (node (lf 103914386186389) (lf 100066027552796) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 8265123247394833252438) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1099000919389798492) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 98967120789636) (lf 131954818023464) (lf 98967120789636) (lf 98967120789636)) (node (lf 8634058123378647646346) (lf 1004411578487455764) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 9002983966861419020308) (lf 16040911055) (lf 16040911055)) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 109963242799148) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644899552838074382) (lf 860285396368900132) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662547) (lf 9002857874867945439268) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758505099) (lf 864793393975787578) (lf 13758505099) (lf 13758505099)) (node (lf 33538661720085) (lf 8265069185507607035956) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043081) (lf 1004413778987139114) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658288700) (lf 9003056046445689634876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147990677) (lf 900825488254566416) (lf 12147990677) (lf 12147990677)) (node (lf 35738222026797) (lf 15034024032) (lf 35738222026797) (lf 35738222026797)) (node (lf 9445746397716005191840) (lf 1004418178912763974) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490077)) (node (node (lf 1319067) (lf 123155772080156) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 1004392885984198664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 7748380183268449107976) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342673))) (node (node (node (lf 1220741) (lf 927831143905607708) (lf 1220741) (lf 1220741)) (node (lf 1053937981793255562) (lf 112163608428588) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192781) (lf 945846088077295652) (lf 62128917192781) (lf 62128917192781)) (node (lf 136355885498548) (lf 7231970444888118886438) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 5301723143) (lf 113263121031246) (lf 5301723143) (lf 5301723143)) (node (lf 16443154597) (lf 7527136375461634375738) (lf 16443154597) (lf 16443154597)) (node (lf 138003542139091) (lf 122607492530226) (lf 138003542139091) (lf 138003542139091)) (lf 2056415)) (node (node (lf 10805747849) (lf 119856431841296) (lf 10805747849) (lf 10805747849)) (node (lf 68723570810909) (lf 8265123241897275113548) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 1044946177043005514) (lf 1876131) (lf 1876131)) (lf 3457325)) (node (node (lf 4362346525) (lf 136347495268392) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125705) (lf 1004413776705437704) (lf 119310502125705) (lf 119310502125705)) (node (lf 1958123) (lf 1044909887320621064) (lf 1958123) (lf 1958123)) (lf 3391835))) (node (node (node (lf 11208302727) (lf 123156241842216) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 15033172012) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970954113218) (lf 860285396503117862) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 8560136020396645777450) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1225023081257508878) (lf 1008919577168183374) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 16577388695) (lf 927851487286640704) (lf 16577388695) (lf 16577388695)) (node (lf 68725718605853) (lf 122608163618876) (lf 68725718605853) (lf 68725718605853)) (lf 8657969249)) (node (node (lf 12550627475) (lf 109961632120860) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 136353804124246) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1044950569250971730) (lf 7852564517) (lf 7852564517)) (lf 3473723)) (node (node (lf 417827) (lf 12482723880) (lf 417827) (lf 417827)) (node (lf 99739700883462732043010058) (lf 860278798225293332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16107995340) (lf 7969795161945964691476) (lf 16107995340) (lf 16107995340)) (lf 3309923))) (node (node (node (lf 9731907717) (lf 10939760684) (lf 9731907717) (lf 9731907717)) (node (lf 92487031319405306755432466) (lf 119858445107246) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 972868785353195558) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712016089) (lf 8560172059089269456956) (lf 16712016089) (lf 16712016089))) (node (node (lf 14161191059) (lf 79167790317584) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 8265123235300205346880) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 945863686705791044) (lf 794719) (lf 794719)) (lf 3326211)) (node (node (lf 12684894365) (lf 837755300919853084) (lf 12684894365) (lf 12684894365)) (node (lf 1663171) (lf 122605479125012) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 6051198663690790535176) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 1368103) (lf 13690830888) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 122605479264276) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323209296) (lf 747687703466000420) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 88859811120685952419553314) (lf 16643981352) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832738507) (lf 1004423673115541524) (lf 14832738507) (lf 14832738507)) (node (lf 1974511) (lf 6936777502612443775012) (lf 1974511) (lf 1974511))) (node (node (lf 5033517067) (lf 819754099167117364) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 900825490670485556) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061472918) (lf 1044957720237375526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255332443) (lf 8560199080687033729084) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 95667175669776) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393243) (lf 981896882375311436) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827035) (lf 990899676537126980) (lf 1827035) (lf 1827035)) (lf 3326217)) (node (node (lf 8117414157133615939732) (lf 13423050780) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 122607492390962) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257831) (lf 6567779555349635563528) (lf 15638257831) (lf 15638257831)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 837759150552727568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841543503883) (lf 109963377033260) (lf 25841543503883) (lf 25841543503883)) (node (lf 1071978770998051014) (lf 882795693293994020) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 9002893903664964468772) (lf 16846315699) (lf 16846315699))) (node (node (lf 13758603397) (lf 1008908582051905594) (lf 13758603397) (lf 13758603397)) (node (lf 12148170917) (lf 131953475846196) (lf 12148170917) (lf 12148170917)) (node (lf 16711950553) (lf 1044940128319766570) (lf 16711950553) (lf 16711950553)) (node (lf 974959) (lf 9003056050843736145988) (lf 974959) (lf 974959))) (node (node (lf 1237127) (lf 13422952464) (lf 1237127) (lf 1237127)) (node (lf 33539064438813) (lf 1008926176720978010) (lf 33539064438813) (lf 33539064438813)) (node (lf 827459) (lf 1044957722384859206) (lf 827459) (lf 827459)) (lf 3178789)) (node (node (lf 1269911) (lf 981870488995971100) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 860285394489851912) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 6936777487219280986120) (lf 136905372803301) (lf 136905372803301)) (lf 3293523))) (node (node (node (lf 13221798021) (lf 1080953531236483100) (lf 13221798021) (lf 13221798021)) (node (lf 164930771066916) (lf 136352864600108) (lf 164930771066916) (lf 164930771066916)) (node (lf 12396644407632502292496) (lf 990896932388569124) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 7453367402570055188518) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 123158725419104) (lf 13892722831) (lf 13892722831)) (node (lf 9002857884217955877012) (lf 109963646042170) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675210) (lf 1044957721042681906) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958111)) (node (node (lf 1777825) (lf 8265105194513416765456) (lf 1777825) (lf 1777825)) (node (lf 864795044787683484) (lf 131955220676686) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990891) (lf 1099000918181838922) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 1319069) (lf 837768490630152232) (lf 1319069) (lf 1319069)) (node (lf 128107668906121) (lf 990866691188293640) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 6936714443421567451156) (lf 16040943787) (lf 16040943787)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 98966985670700) (lf 13355901063) (lf 13355901063)) (node (lf 16174817425) (lf 123153624596524) (lf 16174817425) (lf 16174817425)) (node (lf 1761367) (lf 882796792805621798) (lf 1761367) (lf 1761367)) (node (lf 70926621024345) (lf 8560136024794692288562) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1187977) (lf 15033720928) (lf 1187977) (lf 1187977)) (node (lf 16711688375) (lf 1117002671636545600) (lf 16711688375) (lf 16711688375)) (node (lf 12839366271999406604316) (lf 1098983325056270396) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 17249018049)) (node (node (lf 8043618171440365453450) (lf 1008892084880769052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253865320480) (lf 14630748250) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638241445) (lf 990910671653404760) (lf 15638241445) (lf 15638241445)) (lf 3440961)) (node (node (lf 1351717) (lf 1116998268757737512) (lf 1351717) (lf 1351717)) (node (lf 113813212455051) (lf 860285395295158292) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449927759) (lf 8117414150532183326740) (lf 7449927759) (lf 7449927759)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1117015860944044072) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679557) (lf 1098959680724262932) (lf 1679557) (lf 1679557)) (node (lf 2105585) (lf 9002812838871671652388) (lf 2105585) (lf 2105585))) (node (node (lf 1663115) (lf 1008905283517022260) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 13423247412) (lf 1482805) (lf 1482805)) (node (lf 1549304248956297302) (lf 860285396771553322) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846250203) (lf 1098981670956695612) (lf 16846250203) (lf 16846250203))) (node (node (lf 1243022086335799314) (lf 98965710602256) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 7010609527555859234970) (lf 963883583377424462) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537232) (lf 1044957722250641476) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3522833)) (node (node (lf 778273) (lf 109961632776220) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 107764958093380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 8117306057544056471560) (lf 16577781927) (lf 16577781927)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 13087408144) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 918836583665713196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 1004411579561197604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 8560262117887677497380) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112160656195722) (lf 12886237248) (lf 112160656195722) (lf 112160656195722)) (node (lf 99517816152213) (lf 8855446060660679245876) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398278219) (lf 882810542271004722) (lf 51133398278219) (lf 51133398278219)) (lf 2105595)) (node (node (lf 12282159239) (lf 1117002668415320080) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977629) (lf 7896134317226884448332) (lf 35738221977629) (lf 35738221977629)) (node (lf 843811) (lf 122609103142986) (lf 843811) (lf 843811)) (lf 3326245)) (node (node (lf 1237135) (lf 105557411594280) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 882810539452432392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465828) (lf 7453331357280361742344) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178841))) (node (node (node (lf 2617319431) (lf 100066497314856) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 963882476215304236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 1044925280483532836) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130791) (lf 972868784883367974) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 13691805772) (lf 13892706439) (lf 13892706439)) (node (lf 11437512784544503578646) (lf 119859250413626) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 882808887433527356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067577)) (node (node (lf 3959660571) (lf 864776894657396764) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 8265105228598277226574) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 127556167467088) (lf 1990819) (lf 1990819)) (lf 3359031)) (node (node (lf 1581217) (lf 927840484519739432) (lf 1581217) (lf 1581217)) (node (lf 1044953874296258696) (lf 1044957718224109576) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175161549) (lf 9002749779680795328532) (lf 16175161549) (lf 16175161549)) (lf 3473761))) (node (node (node (lf 9740061023700435124228) (lf 105564055535660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131954281660560) (lf 900818893197967406) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151126) (lf 909832139229970470) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130793) (lf 9002920932959310135346) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 1597564) (lf 3422724115) (lf 3422724115)) (node (lf 2039989) (lf 117660629778496) (lf 2039989) (lf 2039989)) (node (lf 121510733389981) (lf 891820484734795844) (lf 121510733389981) (lf 121510733389981)) (lf 1157561459784024256)) (node (node (lf 85837127663781805736280084) (lf 900818891990007836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1044956066809110620) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 1638440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478226456770) (lf 882810540257738772) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194319) (lf 1044916484390387732) (lf 16175194319) (lf 16175194319)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 1008901980485435436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028331806791) (lf 860280998322323492) (lf 61028331806791) (lf 61028331806791)) (node (lf 7718199347) (lf 7969840206738331500580) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 109964250497078) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 1080973873812209716) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509769) (lf 891806191083634730) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727732084797) (lf 9002983988851651575868) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537312403) (lf 100065222246416) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 1117005970708299854) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474265) (lf 909835982755938374) (lf 141302345474265) (lf 141302345474265)) (lf 3326229)) (node (node (lf 778263) (lf 8043708243428550230044) (lf 778263) (lf 778263)) (node (lf 12027736550504854511682) (lf 1004384089891045384) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500754985) (lf 7231871349203642138632) (lf 66527500754985) (lf 66527500754985)) (lf 3211601))) (node (node (node (lf 1122437) (lf 837759151358033948) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 109964048203820) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192783) (lf 105014366961700) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798452) (lf 6936741474914936373286) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154255887) (lf 1080969474624847936) (lf 3154255887) (lf 3154255887)) (node (lf 12685058197) (lf 113261912113206) (lf 12685058197) (lf 12685058197)) (node (lf 104576584825608357357961242) (lf 1004411580500721714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105535)) (node (node (lf 1237141) (lf 7896134284241535614992) (lf 1237141) (lf 1237141)) (node (lf 68723839311901) (lf 123158993305676) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1004421477716131914) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 1826959) (lf 360488) (lf 1826959) (lf 1826959)) (node (lf 128106595147973) (lf 1004411577682149384) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449416) (lf 9002857859474782650376) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293529))) (node (node (node (lf 4765048839) (lf 1335336) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 1008919572671741996) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668770955282) (lf 1099000915631702052) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 6936777505910978658346) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361898505) (lf 13825761358) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577388723) (lf 8265105217603160948794) (lf 16577388723) (lf 16577388723)) (node (lf 53332555816989) (lf 1004411581171810364) (lf 53332555816989) (lf 53332555816989)) (lf 8658034801)) (node (node (lf 10537361547) (lf 85770228793372) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 119861129461846) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 1004421478253002834) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 303139) (lf 1008905279020367912) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 860277698713649172) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957100675276) (lf 8560036929110215540756) (lf 131957100675276) (lf 131957100675276)) (lf 3162467))) (node (node (node (lf 1188972292932182020) (lf 1597484) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 32439284441139) (lf 105564793733166) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415315) (lf 945860936248999974) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712114393) (lf 7453367414664683094076) (lf 16712114393) (lf 16712114393))) (node (node (lf 10134659219) (lf 6641530507245635469328) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 136352327729216) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510666272924) (lf 1004413780731969604) (lf 121510666272924) (lf 121510666272924)) (lf 3285391)) (node (node (lf 12684861595) (lf 7084387479601361141788) (lf 12684861595) (lf 12684861595)) (node (lf 680003) (lf 9150566962934502342742) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1099005865245966440) (lf 7449944167) (lf 7449944167)) (lf 3260741)) (node (node (lf 125355399856260) (lf 136352864600104) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 909832138022010900) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 9003056024455457079316) (lf 16040714415) (lf 16040714415)) (lf 3195253)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 12080021548) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 1004400584444756004) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 7453367401470543560740) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758603403) (lf 927843788759089210) (lf 13758603403) (lf 13758603403)) (node (lf 64325524299813) (lf 8855364995867386429492) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564384969) (lf 945849386612178986) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227422780) (lf 891820483728162884) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 810733704834072708) (lf 105562780467216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026781) (lf 16107765872) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 1004421477447696454) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522845)) (node (node (lf 1319063) (lf 131951865233436) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 860278797419986952) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004648) (lf 7969741112153366380552) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162451))) (node (node (node (lf 1351813) (lf 10940022812) (lf 1351813) (lf 1351813)) (node (lf 1053944578863022218) (lf 113263120072748) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750395921) (lf 1004418176631062564) (lf 53331750395921) (lf 53331750395921)) (node (lf 1117027414004498612) (lf 846767994779959334) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301985295) (lf 1638595) (lf 5301985295) (lf 5301985295)) (node (lf 16443154581) (lf 105565599039546) (lf 16443154581) (lf 16443154581)) (node (lf 121510733373595) (lf 1004418177570586674) (lf 121510733373595) (lf 121510733373595)) (lf 2056383)) (node (node (lf 1319061) (lf 123154966773776) (lf 1319061) (lf 1319061)) (node (lf 68723570745373) (lf 1008918475039309900) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 1044946171204460618) (lf 1925351) (lf 1925351)) (lf 3359023)) (node (node (lf 6509830173) (lf 8321859624) (lf 6509830173) (lf 6509830173)) (node (lf 128106595147913) (lf 105012487913480) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056427) (lf 8560262102494514708488) (lf 2056427) (lf 2056427)) (lf 3490139))) (node (node (node (lf 13355786375) (lf 131954482479144) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 16643981356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 1004400584578973734) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 1044928579018293290) (lf 2039929) (lf 2039929))) (node (node (lf 10035389081661512728584) (lf 1008919579315667022) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 13423345728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 1004418178241675324) (lf 68725987057741) (lf 68725987057741)) (lf 8657969217)) (node (node (lf 14698111123) (lf 918820090991181852) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047702560) (lf 14362312790) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6778560549) (lf 1044957723190165586) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 1351843) (lf 1008908577555300392) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 1004393986301149204) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 8560090972305744085012) (lf 1957999) (lf 1957999)) (lf 3342691))) (node (node (node (lf 13490004101) (lf 109964250431534) (lf 13490004101) (lf 13490004101)) (node (lf 102816619602099) (lf 11677958190) (lf 102816619602099) (lf 102816619602099)) (node (lf 118211661586583) (lf 1004421475300212774) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360920) (lf 9002893916859104002108) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013723795) (lf 109960826781712) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 1008911877969543232) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 945863680263340100) (lf 778331) (lf 778331)) (lf 3350935)) (node (node (lf 14832378013) (lf 900825489059872796) (lf 14832378013) (lf 14832378013)) (node (lf 1728707) (lf 122606552866852) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 6567707497755597504520) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 30239724216359) (lf 13825065000) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688581) (lf 945837291984273428) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723048) (lf 7969741127546529169444) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p23667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1076281841c87bb0dd41ee43e186ea0f821edc37507b5115e1bb84568a2313f4288450f89fa143a7bec1e31ef91f8e1bc87e29eef07147bb438f86f20e3a290c5050a413d9e0f08f669ed70de47b54f4f8a123d3a796c5911e5907d60ef81f49e2b1b8478a4f4b8b763d2a1f8c37d07e10e1631483849e4b0df4792460b86e2182a789c3511e253ca61be8f289dbb0d6476e4ed180863b4212fc35d04bd10be285842e8473078c11c423d83c608f211dc1e304750e361bc838c898f141c263438b86f20e2a1fbc37d07ed0fbe1be83ee8c87079432144298a1610a2213c50b084d10b6285842c85bf0d6c16f445d86fe117218bc359062d0c461ac8310861f0d64187421783c2085a109c1e1042508660f08218847f078c11f4ebb83c63aea142c1e505090a260f2828888cb0dfc232445f86fe117a108c1e104210ec61bd83b08913142424444878a12121a242c50909090a360f2828c850f0794143428b83ca0a2a120c1e304810ece1bd83b2875f0dec1d743ab86f60eaa1d6c37b07590fce1be83f287eb0df41fa446386fe118a240c5090901120e28484828a3b141428e4ec38bde3b0a267c507099d132e28384ca8993141c26444cd8a0e1332744c37d1d11146e282851a8a33141428c451f8a0a147a7bdc37b1ef50e8e24f83a29f0f15b478c4f6586fe3d927abc1e31ead0b162b882c483f3077c0fc4eef8a123bba787c1e51e1d3b2e0228eca9e873d0c1c34f8581e23dc238ac7c70e2a04423aac7550f5b1f4c3d6475190061d427c1c14102860f427c0c635070e1de43fd4f7f81de3dc27bec253012208f23f1c56b0fc53dee034859107653de606680c9004d0e1e1b883869eef13f4370851088c30dfc23043a382560e8a0b7c1bd063e053c0b74f7582c603040dc471f8ede1c7a7b7c1c51edd145627e8514871f00ec1c74801900620027b9c5870b5d3d062b98f409ee30dc401981111e860e1a230c62908c10e8e28486570746121a230c10708c13dbe27e86e10a223c7475e4f6d807a3b9a7b5c0410fc50c4e1ac83129ed33d8c7b3c05d042d3d96283850908b93d8e2c7858b0d9509ee0ee827a9ec30dfc07e84609ebf0dfc2304f5d8ada07da382c7c70e093d6e0f0858704253d6605b824e862b0d6418a4f578b9a026411f4f558d9e18cc34e4f538aae167a249c4690925148637485209ea3155c1c34f4f8256121237dc3750b761bec7a54f4d833a069c0a54f4b83b6021c11841fb83be07ea3bcc7c70ef107e62b9804703f13d2677481109e8f1f1c38a41f5807e07d20fdc03f03f53d162b4863a9e871dec38bc7610e2d3d0602381f69e7f14fc2a086949e7b14dc29c86949d8b1644762442b8a0a031c2154f3b8dda147a79ac5e306aa02dc12643658da60d3c0e2833506c90d8e36a8362858b077c1628f349e731854077811104f61d1c3884f3786f6142c28483b29e671bb479946798cde19e4365422f810e08ba3a3c8070e8d0aee0ef82bb1e6b010c0fc4f338a0a07542904385820e1192167c353059d01c6017838500e21c0e38187729e2b0d3c78a4f31805e0e12797c37b00c603441d94f2d85a63b121f8c08f07e13cae3b1873f902e1cfa38dc7cb0167203c38d40af815e003c059421583c20852794c08f07e53b160f08ec49e4f158c33a85ae9db7142c0688eda9e4b023c1fa4f238ac23c862e085d69e3f13f40e28f150a263c763b587d18fa61f4278dc5671e3300fc0fb4f1786a63c560e283669e271a240a982f88bd70d6434885eb0d953c4628383590d261b2a787c629020e0a22786c55903e13c2e394870390121c0a784c0fb1e0f00f40c0811e9e0b014403a4f038ee20e1a780c22103dd3bfe37987709dfb00dc07380ac9df7075c14f824303e53be618181b89def05f407280a88def1bdc3fc86368f0b1e1440387709deb005c0078082827b1e144038726826b04f409a81b88c17156c01983888c0b182c30286ca9de703c40894ef18aba0a8c0f94eef8cb604cc2424eed837e066c2888721102e1f22775c1131dd31cac389c7e90e251ffe335874f102e1ffa773c08d01513b9628285209dbf0df476f4ee3827e3b8609b81b89dbf173404c83f29dbb1a441884ed9811a094411e40f981f203dc0dc47319db21cc276dc5f708553b4e28585f7085d3a4e0f282b31d251cce285842a8dff1bfc399477d900e1e121c8c37907211bce379877c800b001400182951da53b6640387e09d970de47654735900e1cd276bc12b03711e9637b87a49dab15ec1cd47e388160e4237ac6f50fc53b4e17b861504f91dfe37a877e9da3077c15d81f49d9f1e243fe87a29d9b0de41c746fb87be1bec39c4ecb8ade0e423c6c1df03e91bee37d878c9d930da41a341f783be07da3a4c8070e611cde3a487fd0e6d1c2e0ef81fa8bbb1f3c2ecc7ef0e1504be2ee85370bb104b6097812d004d049e0938125004d3b1e05b80de9d8b01a410b4ec38a0e0f942154ec18d3e3afe3ab881710153af61a783649d77024412982408c870aa407d82888c7b190c29c863c9d730c8c55f4eb7928624fc246893a9d2703ec30f82889d13055c0ad83f483df075c0f74e7f8d6e1abc0ac831291a30dfc1be83791cfe3a247498e9b07fe12bc4684eb59612110c4914eb3965210fc4964433887a10cc5894eb180c201940dc4eaf807a047a1c1c3710705) (q (ReplayFast.packedGroup 6 0x3f4c0f746238c4e188a82bc6850d3d41563748f94a0a7074c2905051834e133a827c12b0295413603a904b9e1607c2824c04f005e01d438183828997059434984caa08f03040618026a08b01f403c8026a0873ea41b3480f829e1a1417c41d583aa203a7fbc65905bd3f8e0e98ee49003070c21c8ff685a3192c09082d08fdb0cfc1128fe28f9b138c0b8475b8ea21d6a353c4e3141117f63e687cf10021fb433586a70bf93e8626e8b6c931b10dc4c64b53837e054426b8a659f4214424b2c96514ca135c4b4496589aa138c4b249a782661222082c6470cd1040608281010371252626f84e109a6269a49ccb53129210c449c4b53887e10d45a950418daa1a0c26c8f38a07f0d640ac81b89fff033c2f78ffea07b056418a503b969210e44a14f9d8242192c7ce8766a00f08f42f99006a07317dc068842ca03b048480e4fc5863a08947e242af855e3fba81ac2fb206a3af281bc1c51f4f089418e868902a63e9c17d90358eb21d92819c08d206140468088388a063170c11e4b17838a3e9a497cb2b125e10e458b4fc9886210fc49245b787d205947e483148b6b16d429a85b6a05f02e40dd84390bbb3f942ee80dca05b00dc0545025a04a057c142502b809e082a812cf0f204a0a1a814c53903f5409e2e5823ea04b189c2654f1384ee3c4a811c0fb05094086095848689930dfc1be84c8a03f05640c3501d8c960b3a1f4c3e902c6133280bc3e5202d406e090864b1e3d40660af81b8a02f1abc35984cd03521cca7e3cfc702e1405601e80a8a0271bd43eb46f98df21ce2808c59f201f1bd43b9500d83963f7a805c0c70bde0e7c216500986663fea803c5cd0e6502ce0598170a00b10440575003894a3cca800c57103f53f2611e82390b9a3f227ffc3a1085936f61cf83c89b3710240974d8b9b7a362c10e8d9a9ffb072c2788fde9ff73af40b88ff98e3a1daa7fbc0b901b909c62fd82709feb3f4c1c347bd829e1ef27f0c15502ae009a3dec32b1fc11e4e3de87929fe71b5419a8fca8837194c36543d587aa17a420d46238c461b2a7f8c5e904993fbe021870a9fdb1bd43944feb8ed61f4428a4fe9866e0d8a7f3c6c104bd3f9627186d30a253f8e0a78fe18d0a0bea7efc6e90a3d3f762e1823a9fb715bc7664ed78a123b5a7ecc6d51e713f5e3fc87649f9707047e54f9d8f5611c27c7c1c51f3918067c786009fab07c47e9c72f0ef51c2639f87089fa31a241ea84b89f9f1a4c2674fcd88863e727e5cebd1f5203727e4c16509993f1e38f88129f8b054c34482fa9f8706840d7814a9f83017410a4fbf8dd23d6279ccebd1e721d927dec56b07153eee0ad84cc9f7316441d84fb78d0612e27dac4a50a3520463b088109f67074428f4fb187ca3b6a7d7c1650d2613327d6c1bd1f571b7c75e4fa98e1a1daa39ecebd048e1cf43b44fa78dc23af27d2cedb04d93e8e01c870a9f431c6c0b84f9f8216052a7cec6e11f373af478e85129f33031c76146038fda180a7cbc08f01611fce3b687f29f2b074c28f4f8f9f1e14527c9c6830d3d3e4602c80829f1f1f443f84f8d86d20d327c5c5e9049d3e262c38f668e1f1c3c3014f758f4a1dda7b9c7f90f953da62ee80de9eb312947a8c1d11dc93cee3ec87c89e731fe434f405b81220264399405980b2016c0dc47218df21c82798c5610b5d3c7e0cd87dc9e2f0374300870f8e1e1fca786c5ef08593c0e2ad8f808a671fa42994efb8ac23dca77bc39f090d3bc605c80de9ddb00e43c64ed98ab63c0a76ac4fd1dd93b1e0f08f68903f077479c407186e201c240ec02b0221206e1a78f1e9033141c7ba4817805e3d4237dc0870df520561aa8f58901f141479d4363869e0d8a406c3711e6108be2dd822e90130dcc76a480780623bc2401c55d1df51ff60eb8f0c8fdf1b8478b47d3806e3bda3e3c1e31db10d9e1a78366849b0d54126423183b608c2119c1db04650f8e1ba83e28f7f0704763451389fa144a1cbc373072d0e761b9839c85a30d4c168420b83b2082a103c1d9040d08260ec8208849f0d5412743df86ea0f7a166c353059907c60eb81f083db075c0f641f383ae07ca13ec1dd04f90d861a7836086bf0d3c1af476f80660e0a1c0c37107010e261b8838888ab0ddc22a439986e60e621cdc373073511461bb845088b30ddc22c445386ee114a25ac4ff096912e627f84b88837140c20d476d8ede1db2387c76f0e1d066e3e9819a8e3b1f4c38e47618fa61efa386c7d30e19002e3b0800a8e5f1d8439747078ec21c1a3a6c7610e991be63e386f88f8b1f1c3e247b78f8e1eda3d3c7c70f4d1fb63f787ec8e8b1fbc3a2473d8fde1cf23d5c8030f551fe6407880c8f7b203c3de4759901e1d6239dc80f0e751f6640b87d88dfb205c37e47bb902e1eea3c8c8170f211d5e40b87568e9f205c3a747e98fd21fe23e1c7e90f851ed63f487b48f831ff43e047998ffa1e623c4c7fd0f111ec640487b08f2f20243cb4725900e1c92378c8070de11e7e403879e8d5b207c35647df90321ab23eec81d0d591f6e40d86ac8fb3205435645338fb614ca3ebc7d90a651c963eb85328e471f7c29947218fba14ca0cdc72503351c66391819a8dfb1c840cd41238e32048a005c6fd00151be637c800a8de31bc400542f986a20be217dc35105f512de27f84b688df140423744738a0211ca238c50108e1) (ReplayFast.packedGroup 6 0x427c65a9085881e3092620cc61008631048428c4c9883310465ad085008531061ae804306b6084c2ba8557213e0fe41c487730dea0d5c85985fb0b36197c62082f317ae0a3c65a50b386ba0d5c1354c4186b60d5c32f82f302860afc620866518a542c60788110a10342040f850af806a00bc5cc50ad8a8e0902855c0ef01e230740838c3aa15300bc1c3870300e5429e3bd90a58e0e01d2842c35b06ba42141ad835d0422428e00681f697bb0d641ad835d04762f7411c50a1a14215642ab8c24a143342c2af8c4ca13f010c1ad835d0426427629a853f0bb5426e0168f04a13317ec09750979922090c66650958a6a150431c5093a0c2010a848c5350a7e175a846c35906b603ec1464cb586b60d741098541196942262e08f2899a71874662c5690c7132d61ac835b1ee203b4077828d183916a633b863c84330a3c10c85a92122331468845a9851e086465a8c1d19a6314c14d85a917ad334e1478cc58ad2422265ac28f212632d41488cc520d2334a844c35b06ba42343204cd3806a31946728cd320c22eac8448386998b0d6c1ae821320c214d42a086411aee08845e84cb5843231946648cb5198a42541109061174d425684b8035212a07ba84bc35906ae3f746478243069232b284ac7290dea286432f863ca1270a3c10c862d05320a8c5f385a986b60d5c2d45091984a0a64657508f9fea07c2846c541042541be3bc838684330d641ad835d050e0a142a08019043134a61ac835b1a2241bc6574cb586b20d6c65a906f1a51422e8308baea11300b42bd805106ba0d5c3bd87730e0e1bd4138c07304e21672843c35906ba173404c8240a10b14d41095083805a0a643fe5013a026167a7f6cfed0b3931866308042a0ff3d1c0894fc98b760f7a639c555053631ca7adcf0b00e93ba678581ee990303bc14b8ee898e7185483e4c6f9f922c4c21a892a98cb0d6c1ae859100d20862630c35b06ba3d6a62cc5ab0cfd2f7629f801704310e362e08f2480870e345ee804318ca31640228391008615ac6324c598086103c6324c1386ba0d5c134404398de3204021840118e5010e7c38c13006a157c1c68bdd00860a3c1c4877b0e5e07cc62c82b718c131be7c38c1300860a3c83f908518ca157c01a81f30e5a1de41c4908518ca420c639838d17ba0fec637803d03063e5a842c38d210a2f72841c38d17ba420c6329085808a1f8a841c3f920fe3e1c6098043051e157c01a81f321031cb43bc8388991315ec1cb4c8589763c9262ec475173f017c1d8438d98ba3e1c609803100860a3c5cf8c811e920e321e0c31f066e2b4a1c6d07f1f0e304c01881d700860a3c0f988070aa6157c2ac8c8918ca32141e0840b071941fe1ac835718b2318463bc18506952e7e7c38c130062010c147835d06ae41fc644855d18ee07c4134826b0c1a039c5cf8c8498ef3e1c6098c5d0062010c1478c770e5941fe62e8f87182600c4021828f13ba41fc6328f4907833e1c6098031021606c40d190810ab2321433a860d02960f042da50819f0e304c021828f210141fe7c38c130062010c147855f20fe1cb4840c1f318b20ae4630507f9f0e304c62e803100860a3c63bcf4718ee044a83ec6650c6941ee0b4834a9ed715bc7b54b9f84422e7a83cc40f072131de0b4835906ae05ac1a58c6098bb03c40778c77020e317283bc0310221041e1ac835b020e18a4146438d878a00ec1c6507580820e42839c35d06ae183413547378002000c118873704f931667c38c1304863162838c57103ed316662c8fdd86b20d747ee506f8c3e0a1a3aac75505a141a61ac83570691418e3328aa89dd3044477487fc9ec300c4535c1111dd207c250cc57b1ea50e3e23a8f6085770f0c1c740438086317483182ba8e2b07cc31a87e90e55010e0218c1306b20d5c15d829705222f7463082c583020d1a15dc35b06ba0aec5358359150228641128fdd18b1010e800906d18ba07e463282bb1912010c5ee82c5006641a430a827b0e2a1d2a836c35906b60a1c142853900221c2a834d06305363172833c48b0295159e1e28566a0cb15bc30e864085770aec4eec35d06ae039c13442c586b20d6c07680ef050a317215dc35713ba0aec1ae8b9f058a321413585ab151d0b161628c13005a0d5c4ee865f05760d742ac82210ffa1cb439487050dea01dc2d1827181aa09c22b3c565071d0b164ee8567058a15c438580390362068c836456793ba0aec35b86c50086159c33f84a9151d159e0d881a30cfa159c7d1814a93bb0d6c1ab82f280870d6c1ab80430e16159c2d4c2f30d6e1b1483842bba0ca41a48318c5d06b20d6c1ab82bb18260a5c5ee82f302822e7c83389dc8577418c62e86b706b61b141ab906f19120a6c5ee82bb05e616a4838c1430cfd41be0d881a306b60d5c16285710e1600e4179906d8cee052a834d06318ba41941ac835b06ae276c179906902822f7414b829b18263224835c0390ae21c2a831c35906b6418a834cb9f0362068c8338c1320d2052c5ee867705363222834c6b70d8a050c16282bb0ace19fa833c2210532321433a8c88a0cb0d641ad827718ba418e1438285204614e430f801117ba1c2c64482a3182541861ad835d20bf0174108505d86a21a143ec505b8dbe3f2a82cc76d0d5924b64969059162610ec4955059888610dc492492d925a2c5421c8b289fa7))) (q (ReplayFast.packedGroup 6 0x3f742af803500861be46478be1052e1ff44ee481786b20d5c40b872c93bb3f748398ca68df3157c01a804310da1be45f38cc9054627745d3821b211d1be6436803500862ac437c821d19011be64368ab114e61be48398d768df303bc2af803506e2010c0ec835906ba185437c880703e22844100820303fe29d4115822d0e412ac65398c0d0c2a2e8c6048a1115622fdc204860d1e452e8e2af8ba29563157c01a804306b20d5c2dd8ab107120ffc63b8c029563157c01a837103b21dc43bd87250e5e080c0f84a7385320a5c6064a6d844a287a508c35906b60d745588a73044a28a2436c35906ae0ae41a446f981de3d22293c0f50c2e115a102c1a3020e08146668beb006a157c65680ef052e3d245d742058346041c5368205020e32bc148804306b20d6c1ae8fdd0a4e3242102cbef195e0b1c0778031008607641ac835b06ba3f74648824305ee2f444368a25142233cc10280870df23d2a536c0350abe29b41478ff5175d2f462b48409177f17042ed4baf80860d741ab81f1043a2efc1344a6d86b22ebc5f38291150a0bdc5364baf86b20d5c14e8a8515120c7450f4a798ad21902536cfdd17c120163b688048a4f0bdc5368a791501068e0838527184230741ad835703462ebc13b831b15652ebe610835906ae2afc1968a3083470d642938c21020e307461281a31fba305c17b835b1502010c1ae8a6d14f307fc4e341a3983a29e45eb81a3057e314c610835905ee2b4c1ac83570d32311c0c1897b066e2afa53cc28f1842307408582c714f205a41778bae9797101c6424bb984fa1d343914baf806603bc7ee8569182e18e417b861104fa41fc3a54a799842010c1ac835b06ba3f7460b82f714f228945ccca1103fe26b253cc35906ae29e44be833512ed29e61ac835706660cfc5604527820e309460e9069051e0adc15c8bd718a603bc29348179e8e41ec08945278ab600cc1ac8357069605a40c28113188e1c4c3bb8389080230da292c5370483151c31c4107848214940838a7918a5119e1958abe83473f7460b41078482149461284670346149c8468bd700660d641ad828d01da0a3c08383f90c1612b63bd87170221041e12081070a4a30ec309846703460a3c6128527211a2f5c1ac835b051a0044076801f0066205c56184ad08ae1ea438b811302d202c240bcc31102e1ddc30583fb186d205e01987130221149e29381071876184c2a38817182e2ed41fc84110812311c61880870b7612bc22b8ecf07c1149e0838c3b0c260a3c00190ab17ae0ab46108bb90eee1fa431b8699188e10445da41a386b20d6c1ab9023050e187c1a48c5317ae068c0d58c2105422ed42088c47030e1a640b589728a4b0a9c83644678482119c2aa855b1a163c6c61244678482041c1ac835b175e155c292861f051a0a1c15882b301da30ec2338bd68a4b314c78d8d7688cf00cc2ab85250a4e010c0ec835906b6187c146828700320a3c1588c4d1fba305c08887110f3e115422b8467095a2b0c61880870de2013c02b8b99185616141df83b0975f09d46128d2905623442120c2750482157c2ae8bdc848309046094b958022007c056438d802e02b2120cbaf071a09045df8035172a31045e582a3211d2f2e53c80d500862f2c5e84c41810227ba5cac0d50086039c5ca8bcb809e42a253cc35906b629e25dfc04304360d741ab80e704d618345e54baf871a041c13a804319fa2fbc0188bbf182631040f8821b175d31060788f4897bb34a41558d10975f039c5d74bbf851e0a8c694438d86b20d6c1c64bb987120fe45dac5390a8e176a40bc35906ba08ea120c35906b609041c6c2a9204509c60278074848309c4120803506e2010c10e838d172a013c8538816871b00d4021857d043a0e1c3b986f5071909061388241174700d402187fd843a3fd43fe4a798c3e0aac143438d94f21672120c271006a0dc4021857d043a041c0ec835906b60d7414782a3050a0a1c076801f0c22151c30f8241195235841c681ef070e1dc43928229045a29d21c6c37100860764393872d0f3e1c943bc84570b760e242568d4307f20e32138c27506b20d6c138828f204634a41518bee84e3041c67e8377008615f410e81d906b20d6c1ae8271050a408c14380ed003e2fbc3088547006209043fe8c910e4e1e7c39284570b7612b46798ac388120e32138c043043a09c43fe81ed00622fbc7ee82ad212d09c613889dd175d29e62fd835d06ae039c13742718e521bd43968705008615f410e835d06ae013c0168270843301445614043a13e103c02190611a4a33b40218bdd188229e42ac909f07f231941c487710efa08645da8ba308122ee45df80870b7610541ef42198ef61cbc0218d25188229e42ac81e718c2088410c87fc99db010c5ee8c4114f215640f38c61213e0fe46328ced192241845d78409043208846798cf90ffa021c2dd841521661c9a692cc41008600d4016908b081e427a65ac3cf1d992b0e20a839a94f3010c8308c61008631946928c4103ce427c35f83590d9206d435b81a303560d741ab8bcb005a4214207841108120864685851f099a10bc69e8d4f079a32d420a8a7916222b745618b130ef607143978fa703e5421662081e718c2427c20790a0996b3104016909f07f20e22620ccb52126310484f90af210942d62bd859ca1671df41ef4c419882) (q (ReplayFast.packedGroup 6 0x15f4765c21d1aff09241034d4b8302404a68fc4af17da0e442ac8ab10a0a1424283850b1afe423c5938b251622347c7bd83ad182e01247658d051a962f1421c822121513b2e2868cfb18ea2f041ff821d2091347e2578d1f08d2143468d4d1f9a963b2c68f4c178a12142c60b508f82820f426bfcbe50a0e2c6c254828f0c792f961c8855917ca3c8c6bf508b9a760fec6a64d7f9afe2f94558839119fa15646348141176600b47a9c04f209934ce6ad83ff1a6535fe5f283910ab22ac45f68d7f1e4700d48474d7f8a0e2b0c15f8cf70a1614247bd8cf119f610544e74bed99fa2ac25f2cab1072208741108fa719fa141c56182bf17ca05045e04be58a1614247bd8be501ce2edc1e68bbd082a2a325f2c50b0a123dec2828be512162a3421c8a9497cb050c1e44ab19f0e0e44284850b17b615645f68d2517e600d4850877b0e5e2f9455881f1043a08845ef8b971ef6017401b80e7010605241e44be587223b3c7c38bdb0ab22fb46928bf3006a42843b986f517fa1414284850b0cbe166c6bf859f0bf62e5c10e80e717be24b433b8f7b07912ac62838ac317f634945f98559006a42843b8879f1562104460390a50c3a187c6008d4317d12ac62ac8d2517e600d485087730dea1dec39787710efa15a42838ac317f63b3c284850b211614c43088ab117ca021c5fe83fb07be10545fa8f7b17be3c8c7a981f12157197c852c28f1e8942862838ac317f60e241ff8d0b180d427e2b59092a117141c5618bfb06ea15640eb8ecf0ee21dcc39286f50b762ac45f24bed98220e447c38bdb17fa2fb46928bf29563156476785c3213e2ac25f6d08b0a0e2b0c5fd83750ab2075c767803507f60e243b8877b0e4a1cbc2dc85bb17ca023411f909f03e20a6414f8bed17d1427e10e87c717bd425e283850b011e0fda849c0411d994236283850b08060fc25f6c2fd17d9422e28485070c2618546008c4117d1421615a878ca0e300fc8384bb981ea185c5dc507f89ba138c5b0507b8e3e1ab215dc573057541e620a839aa0e715f4027821f04113c062ac8f00a0db155c1c4502b82822e72809c369056e0d32807c5c3047d3fee2dd87249feb15f42bd8fef982a3dec6174fb9887230e2159c61f056629e27d3c14117413d760e286e106ce3c747bb4f4b86d209ca79cc66520253c8e10e821f17b630c45cb4ecf8a12142c2be857b17be3dec5fa4ecb8a0e142c20a8b109b0f1424285857d0af631c47bd8d18967714242858b3a9aff155c110859e9afb105461c4d7b8a12142c2be857b18d23dec6784d778a12142c63f8f7b1a3d0b066318c5f05820a6460a4d718a12142c6468f7b1a593186284850718c135865b28b6b09aa2dca6afc5090a1615f42bd8d5399063dec6914b398a0e2cd459b84d51671353e5b084e316cd350e25785269a83187c07d82b3051534f666d829118e232ec1698e928457157c1154d29889e1c921cdc0570afe0e6a693c61708a93496020856b20f1265e283850b082a12bc4cb4d0f8a12141c22f8f650032150479b47198f561c6267cc537047d331e02f8f369817429439149378a12142c67c43918a12141c49b8d5f06fe0e14623845f1eca31346638c0b002203b429c8d7b05360e442078d0e87230e44687cd0f0ab63dc249bcd0b126e35c2685c5050a0e10442794937991e3504257893699fb103c7654937991e350428285070a162d845a18d5307fa10e459a8937127933e602f83b9075930762058c1c99e704340b484f499db15041444ca9849203541344ca7808e1c2a647c5071585321e282850713462d9c26b8b6c990b141c28580990b9a0fda640c7130eee0e0a05ec017015102ee05d80bd0de131de28485071881314630f8640979f02fc7f84b3b877a305a597c491128f1ec43b9493781aa0fe4284850b01ce103c7c38bcf1a1e31442af8071009e01446438f7b1a4d24ce28285090a162cbc4a38933086224da597c5090a162cec21c843f165d2cee28285090a162d3c21a8b3a8c07180c1b34c658dbe0d82301c6030ed1318607e846498a717ec2ea4c478a12141c6234c4d8c3a3d92623c0fd08bd31061bf838498770b2413d4c378ada0ad40fd4c3180723d72160c56d05823fba615c5070a160fc260ec5050a0e13ca60bc05f0759304e0408272981b268c604c4d51335300e349816506292fde36a8bef8d063ce24c6c0691f7126164c6898497d7403c2ce4be785ea08fa5f0cbe105320a6c6be4be19afe0a8c6c34baf8b862eba5eec585075d2f5e2a3823e8f4f1e9c3a54baf85fa08fa5d3c665091d2e8e1289030956316742fd85d694eb17341fa4a71828e04ec0dc4a6d89e6056c27c4a1182b6133a4d3c00900e9220e2bd8051073508662bd8218902f0b4c10b47218afa40aa37cc2d3051119a6095848284f3196c4d3422d87560ecc02f83d0845700d40f94205807a047c101c01f016108067ba838883b33af44028668834708141008bef0346041c65780ef052e1c840838caf04063f7464880ef052e0d641ae8a7114ea0ae413c8d110aba0d74441835914ea00c40218a150df208b411581d88e43080c7ee8c9100860d640ff86f91a220ae45368a848df300c42ae881703e1080e7ee8a111921080610281a3020e1be20ecc1d90402080c39045a9857216a2539c6771e8927760de8ffa8ffb06f436f8ffa8df3) (ReplayFast.packedGroup 6 0x1260fc86fe801315ec2be8595001235dc0a4852f058215ec2be8575001235dc0248d7b0cc631b4291852b0a12141c01585970dfe15dc393872d0e8e3d1c08890b10e6e09ec22f46638a12142c1da83aa83f3335c15a81f88b2f01243914577844207c2024ca0d0af615f429185090a1601247bd8f7f18be31dc7c287368093283401985230af615f40248d71070e1dc43a3852b0aea31b40888f7f196e187c15582cd851209ee00c821682230b241698cb701de09ea024ca0d0066044437f857b0afa00246bb85790aee148c29585751f020e1c33185970ef61c1c1668c6d1e6e2cec02480750a5d0b3601983870eee1fa431b8b830a1213ec2858f7b0d2e1f6c3a88f7f196e0b3415382d313891a5e28585091ef6141c341869713aa0ad466b4b838a12142c5c88f7b17050446291852b022128362bd857d001235dc390c5950583050c55841119f020e1c2cb8fd4801315ec2be80091ae20b046bd81111f0e1bfa160c57b0afa00246b8866509161b0c2ca86b50cfe0b047c38ab10dfe050450382210a5d0b062bd857d001235c424582c10aea042c0d981a502960b8c49b8720941731b4378c05d102d044633285230a56282a004c57b0afa0024626873680130444506856f176e002465386fe801315f42bd852f0ade122c29185750b2a00b411081f10e5a3d1c38280750de2002483b8ab1008a32d25dbc57b0afa14ac2ba8595126e31b47b3805d102e0b240fc8cb70dfe03d413d874b1e8e41dc5d2c14115610446506857b0afa148c2958575057a0afc15586ff1d9e00c407881110e221c4c3a3872b03e20884297893718da32dc61d8f66941b35ec291859509163e1455882bf211e2a3a505c0351f0126f665b8f7b18bd1cde284850b18f63dec68e42b18ae20ac47d147239e8235ea390cf6718d91bc679b804900e914be284850b176e3dec5d042c18c5a15ec2be86b50d86165433f90631aed082e2838ac3156200f410381ed05663e1c1c886bd036614240d686c30a1635c42aa820b0b86023411f831306320adc0c080b1081e14bc7bd8c1505be317c1608c690c2a0da401a82f30cbe3e02297c7c718d9082e1c88d7115623e1c29783911f0e35c4105855515621ad43618c1518e231b462f8c5b03ae0dd479b8615053216ec2a0872318c21cbc63d852d17722e8417b8b3b18c619fc6bb82b720c514be2aa85090a163dec6178d19196e32640eb83750c2a16ec391872f0a5a05045db452d8442420a105c5550a12142c2968f7b00ba30bc68c8cb719322edc0eb83750c2a16ec110820a8a5b155460a8c7118da317c62d81d706ea017c30a85bb10c62e84105c7230e5e420a103c1ed05662ac47c383910a0e15d4297852d0afa15ec37f8d711586361c1038c6d18be3cdc024801700be218c5d0802d21061c9c396870500e603541058c5b010e1bc407a8231988e31ea105c03d0d7a06b42e1823f1dce06041894207872214242858f7b17da15ec65b82990a0e2b0c6c3852b0a521af40d683171932021c1038cd705ee090c11887370e6a1c9c4014207856e060476441ed8722081c2be82b30af635c42ba820b15620aa407d87211e0e156415486bd035a0c5481182d318da316c6318f3704860a7c024805f10c62e840f6802d1eb51c861c8857d0af635c42ba85590b8626f40468c6d047e3cdc17e804900be318c4318ba1053e00b482642078722082c55882b3040e282c646821d0a0e2b0c6a38c771aca0ddc2ac81d702822f54016804f00ea1c043a482090e4209241648643206618447fd8caa9417141c5618d4718ee35941bb83910ab2075c0fe82d3137a35c43218cab0a8218442dd8f670e4a2f5438082212135081e1038ab105a60aa481180fb0d7a06b467e8ab1137b0b4c32185470f8d081e1058ab105520acc1c886b50d86050c0a0867f10c6081c2e19033011a092411f82fd183626f4016804f00ea08243a48700937b2f145f28bac90c708741108ba0840f141c5618143072215640eb8c77040e31ec6388c5b18fe0ddc30985bb1e71081e2838ac30282050c1c8855903ae31dc1038665194634dc6ab8bc506ea16ec309802d009e302a103c14118ee0e4428485070b3e1f843a48d1f05921c8410389bd141628344318ba5178608a46944d1f855203ec35e81ad204633f678383149837318c63f8be5853e418a105cab105663e1c1c88c570dfe082c2e1903304921f1c60a86ff0aaa050c0a08c45173a199410f804f0b3e1cc410446ff8a12142c7fa420b8a0e2b0c61a8c1b0b76076c2aa8c77187e184c1bb82a901f61c8c37f8f07055203ec35e81ad062a408c14582c905a6150460a8be50416087c8154be58092015c79b8c2e85672ac47c383910a0e311c5f28c3f158633f46858c351852312c2ab83ff07021dc43cf8d430566307a64ec08d04790ace1598ab097db170c3e34be595620e445f28bed19fa342c68480350ab20e1c3b887491a96342c6af86bd035a338c1488cc31a823a4c18a82c905a6170c046823d1d96320a5f6cbe507221564558850717da2b0c6998d1f1b0e33dc01a83870ee21dec3a4872f1a9634f466d821d052207bc65d82431d26327416485c3011a35fc11e4d338a0e2b0c26883910ab2311c6808d33006a0e243b887490722352c62386bd035a337c1488cbf1a823a4c18a82c905a6170c0468c7b047a)))) (q (q (ReplayFast.packedGroup 6 0x32fa1bbc149178508c62ca82b3006600e42ab83870ee21e7c3be80f120e208c41bb8d0b18950dde2838ac3186a12bc1ff84570a6235f41ed423186ee0f840198557070e1dec38b8221001e165411843e18066155c1c387730dea00242cf859d0cbe17ec1ecc5691e8a151c2ea43778b2a0acc14785571f090b3636c8b528583312c0b58c2284171af40d6861f05a60134144828706d200641054231829241c40a18ab101e219dc5ce9077051e0a7414b8bad17520da402641f3968e2da421c8940821b094411c400f83e631fc2ca82c103e631fc01c852f059a31a42ab852b070e1dec383800f191a04343088f71051e08c432f863f0ae230540a48ba110c63c12118c10d001e32341188c7b03e631fc28485070cee2d742278b64821b0b34634852b0aae0e1c3b8879f0a5e08c463d84570ef61c5c2828507021a05a41bb84f519050dde28284d706ee136c59b400f859a31a42ab852f1ee208c463d82cd18d2155c309852b070e1dc43cf852f08ae1dec38b85050a0e0a3c1518c15001e31c42578cf319050e162fd8f4a801f00e41668c690a56155c1c3877106e60024283850b190a316c0ed87250b7215b41fb800f0e150dde01c82cd18d214ac2ab83870ee21e7c3be823118f614bc1fc840918e212bc22b853107c20f6a166c23118f600e4283850b18ea42346388415168612bc60e8c82801701441b980090a12141c285841511aa2d045a18883089e1e0c3bf800b07b21f5a118c1f3007206cc28486c30a0e142c1bf844d070a0b7c63a8f6508be151c00f83f718e210545a08ab70c9604843aa846e83e700e40d981a50b2a122c166823118d20ddc08581f302950dde284850b1562311c8468c7b18e211a41f08b0e846300e400485950aae14ac1bb8ab1046211a41c387710de60e740288fa686ef14ac2ab82cd007214241c387770fd20ddc63d84691631144e08684930cce05440df819b0dfa1f743e484170a250dde284850706ed14be284850701e203bc63d8c4118bd14ae01a8f8718290dde1bf8385189a317c6398c8c859b0b3401c83930b2a122c1e442cd86ee31c401c8c1d059a320a1f0c41518e90dde2ca80390726122c84683c883e700ec24586b50d8616547ed867f03e62c82166c5050a1631d420a850d168907ce646866518fd01de35e81ad00ba0b4c40b82f304221504143836903e5012635a86c30b2a0a3c151829d052e01246468ceb19960b4c0a4867f06d20bca024c149052e0a7414780390a0e142c024807718d23344659805d05a6205c63b861f05120a1c108853f1a02007c17a82fd04920fdc64a8cf7010e16ec1b4823305e61ce432f87b7092501de01d87e30ade313401c8297051e314403b420b842207ce128831480ef330c65f846900ee423465d40778a12141c28584af169a105465e4049852e0a3c6828cc10c3e15bc320403980723e1c024404b836606940a540498a12142c7f74039807216541054039809600e4297802d044215640248a6a809703c407780770e6e18a40254049809235dc14782a3052e35c4025861f14e5013616982f2809300e408581a50366419a01cc049007207cc66b82b900720134164c5410a6a19020f9c049007201342a0853f0a6a165478c8c2f0ab231b415987c7006201dc14e8c9904863d240f941118a6a14fc2ea40778a12141c07680f108ca1cda024c5090a163dec0248c311829012601c8c4d182e02042ca804915621cdc28585091ef624dc634855700660e1c63a877b0e2e1dc402f804d0a8a150c29f8595156203c40eb877d0066155c1b88009212e31c41fd807718b616ec043872507c2113c25789330822320a03bc037036606b40468027047e40b4084816905fa044c14e8c62809300e42ca810b056500e602685430d6a1424361850b0b2a35c402480391ef62cec60b8d770cfe199463a85050a162dac040903a8093142428386130c2a1cdc1c2804a807300e461781d718da35c42aa804d0a8214fc0048595009201dc5588c61212e1cdc68c83770e4a16ec3e38c9880ef31b402e8d71007230bc0248747054604441088555009a14fc29a800904a2326403b8cf1081e176a03bc1d706e21c942dd90971a3101262aa87f500920a8c83e81491aed00e60268535007207da026c077009a012a13dc74703ba1c9413e85b917cd01de6638c6d1ece012403b8c2f059235c414d827a85930af4835427b82920b8c1748d7720d62aa43328d7080ef01dc636820780ba07e601b80e7010501de0248031052e0b2428285951a3605241718d770792207c6b88f6b1a46143455240498b2a2e92004c5950aea15f42bd80490a5e331c0048ba4809b331c50540098afa15ec024852f00120a3c2ba8c6d009a1bfc7d1906b0a7235c414d80770095013614b86f100950126024848b00da06cc0d28f9f009901de63682d3059901362ca8206809315ec2be85951aee0b042bd857d009235c4004828f0aea0a8c14d86ff00960134006878c809b3cdc40b8c6c8097142428589bc809315ec2be8d7702863b3c0248d7b005e00241478b830af2148c29584fb189a1cdc07883870ee21dec3cf87170e0e115422b810d02a2012c11090010dfd012e03b807503760134025871908e101262ca82c10aea198c004828f0af615f40fc8d710cee15bc31f861f196e0a4c14b804883f300242bd82a10546) (q (ReplayFast.packedGroup 6 0x30ee61d821f044237f261dce2b0436394261cc04f00df00b40374c2f985e25fc51b832715752cd626b8b34985f30bc199831f145930be4ae831d12f1308e0a789dc983f040422f4c1580260084058443388662ca2572cae3182a2b9260ec6df06cd306e2af8912982f10dc5804c15886e2b72300c6dd0c01303636f85fe98171b7c2ff87f31f552fae5f5840107fa39da5f5ce8507f639ea408c37b06f20f2a26cc4d9102124ce24d8ee48927162449941918926064417c48118daa0c84331881120ad1ef621c8adc8de31bc43de480589da3eea3a9c7450ea50416402810497cf0a746f84be5838a14524cbc6e1132d2f86637892297bb0ea40354bc59dd201d25e1c3a100d5282e35d86c114152f0636d8ebc977b39c41488e2c9773385473082991d1d2ede2c483b2975b031c21448078db6201a061c0c300d52ea654c8a9509aa2a4a5d2c4d716352e862c483aa87e717141f94b91811602240dc423b8d921b1c11d87931df12e1e2e3823c970713844fe4b7f879a0f4424f83b296bb05cc0584b53801a005c058475589b23e4a378cebf20ad18de27186370de108ee2e3823a85030d0c1408754845b08b41e44b25881e0f32439c4a720a521c643988710aa12ade0e184390a292abe0a683168bf315042a385f8953f067c2424a7389463f8a535c5bd0ba929362de85d6872f17d41cb4023802a008c0584a3586fe0dec2404a19854238c2506c6d31419034e06981b8932f07141978996941b137c2874793812208f21eac6630f260f52505c4cf034e12224b3c63313a1230619b89668e37125c290413382660b7a31bc71b0a2111362268637141638d2407c8c1101d282e14d82a31c19280627183371edd27160d382de937b1334263815f1ebd265e2708f9a8c6f11346e645338a6618da037d04b00dd24de53084df149908ce39a823292670e7c2fc4913806a244a3ffc7ff05a1244e7e9864a91ab05447e38f928b6b19f42da48c183ce2f846c182971b51220e27e907b0de1218e54f891308722aba40fc2f10b691fa604587e89037059418b481980d2085216cc06505b1205e02787028e6315f483987310b39203e5f08d90900f3af4335c8050cd502f600680bc8feb370c14d8df88fd305dc05442d985b2085a3eac1c50fa91f8e045817701611f6e181823e8faf061405747d58dc23fac58b47cd803e02a2232c10108c91c0e0178702877f0efc02f8bdc8e0701cc381880c8eab05641894739880e3ca218dc331063628d2102c18304091cde5f583888e4727a419f894e8e43005c11e437186e23b6238cc55720211bfe2ab8f228de306fc3e645b78d2616da34bd0611d8d0f8608183e08aef15642bb468781ce40b2333c4d71f410f5605f83d48cc7054c7e8466183863f32325c55f0af518fe1998fac8c5300b4780459b8656203a2cbc1bd1fd108be0df8fe483b7076c117458383ae201a2c0c0c71e1915ee01a83888af30d242b8c34d02b20c5a2b2c557101914be02084031f2d14ae2ad8386823f03e408f45138b02160c36544958aca0e2a249c649059d1246276900c88df2c9c4948439162111a62c483ae88af018c0dc445588aa37741488dca88ab0a741498e0a889f072406181b8841315f4104444d889a39d41518dde889b0a6414b8df687ef3d8c758821687c306b40d5862305150e7628580c703710e5e2f98550856713ac1f290170a3e06740d084cd0d761cca158c1bf0dc240220b5c6e1103502ee046823e80ef073440c904500ab141c80c404b8faa1db478a403985460a6c60f400b9a4a165400582b2801f0e2440680351739002e0b5800b0072003c1c98595009601dc1e480bb0c3e0ac402a80ed05a60aae155828880ab31dc2ab8033070e1dcc37a87770f6a1dec38b8771001e00e40048f71051e01542268a19092612542cd81e91a92142c105c437147d01563cf86f306e6002428484fb0a0e30e45bf8c3f08d2124c1cb839d09222c944608054817700e41c98595001601dc1e4804b02d6155c01983870eee1ed43bd87170ee2082c7b8828f017641ac1f040bb841600e40eb8297017632f2105c0ed04160dda05dcb870f3e1bcc1b980090a1213ec2838c4d197e11a42498397073a1244592805588aa198405d80550a1a1a1c28943e1807201dc0b5855700660e1c3b8879f183e03bc62683e080ef012c0b58557001601dc66080ef1ee20a3c14b906b188901de007804b00ba05ac00580390aae00cc1c387730dea1dc439a85070a1631dc30f82b11aae311407881d71ee20a3c14e8ce100ee0b4c40b865f04220a24143853f1432092400f82fd07ee07a4651822f1a6d113632f807687c30a5c61f84691a4d0dde07880ef197d0b06500848d1409082e28485070c3a1192025c10b0016012a0b5c16b189a34020b5c039001634142348509163200e41c985950791002e2ca800b056501260188eeb03e1002e10590711a4a30a40188c4d1a0203c42ac816b0072141c5618cf700162ecc0248a6a801733ec626800b1a0105ae838816a846330344ce416b8e4216a41058c4d007206940d6810b02d630a461f908d1ed630d461c8c4b030e0b044cb416b8216082c6268039034a06b4110837702922ecc5d6908d1ed62ef45e08bc9030e05ac4cb420b84621c840198557070e1dec397800f189a19dc1bb9071187e15dc14782970416) (ReplayFast.packedGroup 6 0x2e6c5ec8c2d1866017c0c1808f0e72009c07b80aa8bff08140b681950a6e154c28184ff0ada104461e8bcb18660fec2c18c430bfe30b430287810de61e243b883dd00020e222ffc50108ea2cca2c1c50109fa19941c08199928e123a0cac20503320fec1fc8553006a2e4c29b812f0bfe02bc0b481830b0600d41c3877b0e2e06522ffc5fb0aa600d428184fd01aa112c3cb8773070d066662a8c6e82db08140cc856102d9160e5fc8bcb17fd0656151800282db154c355850309fe06540c786a309fa2f346448d6f0802203458387710ef61ddc3b980d50efa1cbc3e1879709ca139c2228bd30bfe1a640b487f10fd602bc38e873b081205b469f858307ba021c1224c898aa600bc5c98d5d181e140c27e84bb1a7e0fec40687730f2e111462ac5fb189f1044097419983320812607c50309fe140427e8b1b16862d5c5b08b2f873e125c1e441998aa62f4c01a8b93165e322c637806d0d56063c0cc86a30bfe1fc438680da965f10045974bd38ac215b46274b2f87f62cba5c9c3871eea114a597c5370ac235bc69f8bcb1ab92c1e28184fd088e1dd63ba83808a270f6c072c5bb192502ae01b8f250842023c25f81b901ca02aa229c61309fe1404228439999623cb463342058732081460784ff0a022c1c689803308020fec6b98d450b822f2c6b180f108a61e943bb83870abe144a583c56b07320fe483a476f8112023c3994399873235fa302c5030a0232221ccc205181e140427e83990c0a35aa1ccc3990c96144e7c38c548733144c281850109fa1dc43bd87730de61cbc3cb8445088e1dbc6bc83bb078e0e623b7c5fb0a0614047c38c550ede2f4c1de8d2a8edf03541028c0f165e15da289c76f1ad6144c58385611af12c1e27e8503040a303c019876f1ad6144c2a983890ee61e5c22380d5088a17ec2b68c55160e3234597c29d1e9633a2583c22102922f4a3b7c205181e140427e8605965e1dba289c205181e00cc28184ff09fa144c6b983830ee21ddc3b9877d0f861e5c2738445088e05a42fd80d5015e10242ea8d450b720f6a289c205181e36846b1850309fa144c3b98797088a17ec5c984ff09f6140427e8411160e2c2458284bd0a2e11dc52686ca8a2708146078da11ac600cc5c983890aae35e420884ff09f6140427e8b0716122c1425e8517093211dc30285129b4300cc1c18f751b3f13fc28080f108a508161028d7f9a4a344a695cc891a551c0e20780ae87332f4c69580510731081628185011f0e31542af814117a60814695805107321bcc3b887031019317e0c08c5e9917140c27e8d7e840b0814381c3fb0e063512102cf8718aa05045e98205191601a41bd81e10a0613fc32587710efa1e7c01e8d9f004e021404783dd1a89367e27f850101da03f42298d628e0710046b9803d0e0535fe3258775088d31be28184fd1afd1c0e0c18406840b013c10d820501aa31bc1fc84010e0602ba637c55f005e2f8685383888e07060c6b942058abe086c0278c390e060a3c1fc8401040a35ca02dc5ef00b640c254ec44308762a72580cbe118de2c2421c8b0094eb026453a4d8f80d2363a28dc1d10a3536562d385a50aa1363e2c883ae9b1b195c2434d8b860a409a6c3c623050d360e5918a8f0c662c8238ac55d0e29189647788ed0c662232310c6250c421b2a329c6530d9618942444d7f8c961dd422242fb9d7e0bea3bac7990ee935f630d86190d9504160e086db020a0d9a6bdc1bb067e05c26bbc1c1066a3af26b8c31302121a4c346845c9abf02fc7c54d418c9e19342a84d3d8b8602ea06fc1c101bd34ce1cf8ef71a5306bc21640dfa086037a68fc6dd1a3d349e1cf90389a3f070c22185149a3b00841fa42c38586400268dc343207934661d58ba119fb163436545138a2616b2679c56b1d9915ce2b98ecc8a3b1b94253851c99d7078412f4ce19fce0b7a66bc063075933460e08ebc81bb410c06e42418ad209042ea4cc18a9214ec2ea4cbd8c3a117218dccbd19820c6c50f4cc1865a0c745424cbd94723ae45444cb7996e2a1c19a8a98996f0cb419d8ae8996b10ec82d4cb39ffa0294278875983aa09ca335c66b06cd1d060dd833f11a90fbe2e483ee849b16fc2ea418d863a089436f85e30e8209340c6819320691d063a0873f0eb21d8c17d81891f55002e0058390822b0744253810f8dca3b92001c1150006043a40fc81f04e532ae2b0853f0b7e19e42d74aff95fe137457e452b805e14aa2bbc02d0aed29ce3728a7285031a3414048198b222062653cb1d1642123458c4a29945207fc50a4407880e3e5a651c9f513e610f44f5446980be11a264cce291c9e08747564c95827206e2270caf31302135c57844db89b613845b04c8d8abe00d48404c7f90ee0ccc4584c619c42392410e8ea298bf023c20480b0948b318462f8221043639522c5c58b0425082e522820b148531ee51b816b148531d64f0816b13e531c66df8d9f043a3632636c9e113620ccc4a84c17982e2c2a634c0871f91318e51c896314630c7c5184c619b42363c10e8dc098bf38cc10f8e0098b7156c71a4c518b160852104c21d041111fe23f84ce9873086c61c42038022080a3c2c7851b6a362410e8d948f0b1e1470d821f1bf51e1610d82211c850f7e3c283de98470c7c611443388662c22622cdbb1c52086c7274c419876362a58ac4311629))) (q (ReplayFast.packedGroup 6 0x1ce0b48ee680df0f6c2dc85d4800b349400240238b821542002c023040a0004039840107f62efc69c85db0b860664037800519b101be28184fd00de1f5a0ccc5550f2a1e6c3cb86f30f3e1ed43b9860508a603dc1c3803301f500162aa8c9b000a34c4101820903320e1c69a87710de6118430284751a2d082601a803318660abc5fc42038632326c2aa8cb91dba185414a82f7040634d433280f70c6a1ec43fb42038a0213f45688ac5092e2b32002cb9308a600d401987a918662fe43a682af000a32e20c2c6070d9505b61de8c5c81f7151c2e08d311a2e34d41c78bf880e708142aa850309fa04bc2fd87750889008e011800101f601cc2ed413d8a0613fc04385bb07c501ce28184ff09fa16e42df85c10b8633d4649808707c61e1c3bf87970c0a33bc0398cf50a0613f409785fb088a112c1fe80d51a0e1f5c667903d027a0e7c52b8b5506522b2a09ec50109fa2b5c531832916f503ee2ca80010a0613fc2ed85b90b7e17042e18cf51926021c1f187870f2e03ec4028c0e81f7140c27e8073815e01be06a806e80473e1c5c7820509f6309c09e8bb100e615dc296829f054632c46678bf103ca03ec01e81810fc6008c7719047015d01ce6138221005a08142aa85010e4e1cb439486f30e0a1bd43028cef02da340c0c28cff08ea2c144c68c670afa013c2ce844100e5061639687050e4e1e7c27f85010c26269c22c416d8e5a1edc07b8204827b081461381491a0603940a08bf081cb155401882a301ee1ebc3dc87b10de61cbc3fb860503e231cc677821d073100062b5800081571e5c3c3408f8dc6194433f400789fe13f42734001840a00040558007040501be84c844a800f15b461385611a1a0fe428184fd000e333c0c287d7025e03542fd844b0f3a1cbc073826717620d341478576800f15b461383f9053e001c5d880e70a0613fc0578efd03060214047808d17e233d464980310b76200c09e83e2800f15b461385611a1a14dc2a9850309fe08842bb87270e521df43cf86f502da33d400384410b3a14a42be83e318ce021c3e38c92800f1584686856d184e15dc393877d044214dc2a9850309fe30e40378c67000e1f1c07283e2840702ac00082050406333c2b68c270ac2343429b855308220824121812f192617ec04690330f8e3bf41248c671762087439842098a06140427e8a4f147a29445978a4a8407140c27e820319ea101409785fb088a1e543cf816d8a6e2f2c0b642038a6e140c27f820307b60f742dd80850822324c11e87d704ca04ba101c50309fa1e1c3cb8447088a03541c2416d88a633fa07bc50109fa2e9a055c0010156158468640ab8002341c102855301560fe41fe8cf50ada023c61380f71a0605b467786050f061bcc38387e11dfa2ec40168051044201cc22090b482db05245d885390ada309c29b8f29084213fc27e816d0e4e1cb43cf8f470f8a0824667869908a613a467f8169040508262b68c2704120dc45f88d9f19fe080c228c1690005080e23a853904063d7a1b8c03d18bd0826151814317e105b65c784fb0aee14b4147829f054632c46678bf101f60a2c17f8ee281ef000410280ab0a0213f4332848f0f5e1ecc379879f0f3218142298cef19fe000468383fd19ea2b0c260853707f23ca420f8b8f0a72140c27d84fd025e17ec307844b0d96035423e85fe8157341c2a9850309fe140427e856d184e02ac6818665091e1ebc3d987b50efa1e643e087e5088a139c2fd8169025e140c27f840919ea0f741ed80850a521a1c2cf8221176102ae2ca85370a0613fc28084fd015633fc30984510f421e8c3cb8789088a17ec097840902da144c67a40ab815613f420480f71606125c59b40ab99ea15b461385950a6e140c27f84fd01562fc40b68c93010e03f41ee80d50f0e1e5c223416d81763ebc60740fd8062140c27f84fd010e0f743c787870e5e1e5c4018445070a333a055ccf50a7214dc28184ff01fa0e3c2318cef1f5e181405d878119261e2404383dc8053102404780ac800308140b68029000100be1f28b408003154c2b680010802312401a802f033202ac6b341998a0213f43328199070d02ae2a980351726356429c838f180a0a8c1c3877b0e5e15dc0a48bc6805f00d469086050de60dc2000c5370aa6140c27f84fd07021dc43b986f30e921df43cb8605088a00bc1e983dd07b600040038085010e14c405584e5192e08f43e38249041231aa272c5531726160c29b871709ca327c11e87c70492082463c4717994208f43e38249041231f2272c5390a6e0e3c23a845d1f5e08fc5f182a3191a166478140ab8a06154c2b683810ee21bcc30285830a6e13fc2808c43185a1fac60c8475047e08f47d78edb169900be2b684ff09fa00bc6168d210c96322c637877701aa17ec3e184e50d323d2c66a402f8aa6160c2b680ab0e7200bc3f584090e2d1fae61e84531eea0e0238bc4ff09fa00d43258c8b17261ddc06a87171ab11ce627f84fd1886359c3258c8b08121ddc06a87178f86139c0b480ae8bff2e547af4195854615da07bc501166502ae27f84fd186634e43258c8b18de1ddc06a85fb0f86139434c8f4b19b100be23a85390a6a140422e8f5f00320ecc1f28b32805306540b682050aa617fc5c98453005200bc01987a10f4a1dfc3bb860507020fe41fd856d0a7a14ec29b84fb1702) (q (ReplayFast.packedGroup 6 0x1d5c0c84085903203446c74005837e2992000c0850002126c2808503000a021400084a5161d00060008569000a140c28080fd1682000430c820481fb021400081d1021e18e2042c0850a0213f42818005169e03f424e86510002081407e82ef14f2000207ec00119a6021428084fd0a0600145a7849f00023d3c30c8cc481ef058c0af408589fa140c0028b1280e7071c0a5402f9f8e1a72002c02f000a000407e86730c7100be00280010c5a187c039802f0dca1bb4042848b09361aa427f818f0d4614045bc8afb16ee04f40ec4085800a00bc37686e500e6000430f862d0d4a13fc0c786a30a0202145bc8afb16ee146c26880f7027b13fc2808319066e0c844d28e7f15a903de34e8fd71781021600280010c3a1ac47a7402f89fa01cc27f80050d621acc000861d0a022dd4017839f164d01ce00286af0d66000430e807307ca151c307839880e7109c1ee8732805f09342164005800213f40028209010a187401782af073e2c72017c00509fe13f45b08001010a18741048005005e04ac039402f8c32187c27d84fd1afa00bc7889087170a2e2456882f70b522e2a042c209000a13f407b813d032a239c07e839702da0fac2a88657010a06c20cac209000a000427e81950ade158c6de8b1c832b082407b813d000a13ec27e88e7032904f61bf837d06f604f20cac397032a0fa407d855107d61ccc0da819f0d9503de00280f6874f14f42ed4209800a08221ccc5690ba5001600285011eb22c621c5c1650d260c4a1c3c76d1d79001600281a11265067e35c847d07b902160da81af09f61b2c042837b074e0e7c00084fd118e15a407d4085891213042134005800a127c0428387033e13f41cc838b0e650e6600085ef0ad229aa1c5c3e5161102161fc819f000202141f585690bb50e1e24d8004810b1ccc07e8084833f001424f800509fe13f40cf43858ac618e20d8c5f5074e10b20cfc49b164d00160008005033e1b040d882058c3a3d3a0d8c6c1146a00040d88569072d067e002800109f61ccc216802f074e067a0d8c4ff09fa3d44479419f86fa00040cf85190ad217042028386833f000427f84fd11e6008e1be85690045001600084fb09fa0014399842d06fa0fac1cf83a701fa00bc2a888c70a3212ec1cc8cc4805f35f430e861903621212002c0010ad20004017861d0d8228d42f985f5000a154207ec569000100be36083e307b500162f7800507f22932002c6bb09fa00140d3819f1dca234c1f2847f0851001636084fd1dee22ec15988c6800303f40178f5101fa00bc28d802f070a03f400086e91e6600143558503031e13b45768b4b168e265419b8c0a84071acc3588d32832b15042a283a707d1000600080fd0dd20e141598f21000200141c281950d6603f437286e90566109c1cf83a7071616b41028b02832b140c2808b41070a03f41598195005e00042808b331ea21ba45ad844112763c84215419581fa0e1401785010d6614647f184eb166606542f7820281fb03f420f850109fa111422580fd005e140427e8446889703f41c2802f0002140427e837f089603f420f850109fa1112225cb5908b6239c1f4444787b62d62222c39f16b1057e0af8026883f13f458e43e9872e109c21683eb035e36342a843e38d76107c828848487bb06a421084ce87b7120c24081af0d8210b21dec1d10a410e660878651153d0e3e7fc8ebc870f34742a843858a0213fc5ab802f01ee0e1c1c7839f07090e3e0e88ee50d621acc2438d2907090e1e27f8b1a870b140c27f8b4286e317041fa42af884e10a4360824d835e12220ccc1651f9d00be017819909fa2db2017c19909fe13f45b081990a0613f45a28001005e066412684fd055e109c1bd88e702d90abe35d86c1000200bc0cc824d0d4a1a8c27e88e711d20e5c22d84c71422133c31584d1133a059413a8ad10b360cac760424d8332082628084fd16b106662528198840b34fc1fd8d0c840724ec2208b5a8333126c2808b18832b140c2808b4082db109c3998475074e06a407d84ce827b282c21340fb8d161a3c2a840858bde2932037c5ef0e6500be03785030a0203ec017808481fb140c27e8b4481f7021424d84fd07ca140c5a24085810a126c07bc4ff09fa2d82072c0c70859021628084ff16ad01ce360841f091101be2e080010bb5001e1288818800b00141fc8199000e01bc2048411000208140428cf50a0613f41018c93027a01cc3c340858822341c2048cf507f2140c27f84fd0b72151c2df85c307b6324c3c587870f4a1f0c3bf879708a6139c302844719fe05a467780d508ea0e3c22e8bf101fa0fa4613803f015101be204841109160fe410285550002140c27f84fd07022c1c3b8877b0eee1dcc06a86f30f3e1cbc3e187970c0a114c22285fb00de34e468b8d3109ce11d40b485d5022209342a380fb02da11745dd83e9032a02a401f8c3280df140c27e82050aaa0e043b98797088a17ec3b8877d000213fc03740738f2e0822003c199000a08141fc8555082210240398583000e00fc01e8c2701ca2fc2039c5550b2a140c27f8d031a6a303c1c08faf0ee21df41ee813d010a403c65040078aaa140c27e858301ee33d468387af0f661df43cc87c1027a111c0038c9301aa01ca104cc530889080e28184ff0a0213f405d8c9d1f5e3b6c5a68b11092e2d420ccc40f0009) (ReplayFast.packedGroup 6 0xdec1be844684570934115446985b6085a231c37b06fe13f4280850311be236c24d866888b722c41318cc088b3178430044539082138c474444b8a7615242ed444586f60dfc095849f090510be0e8851c8857194424c8a34883f0cac82b410d821a0f2220dc5f706f60df4068842e87d3056c26441fb908207ec0ad88e502b2228c0d4837906fa106c474841f11620fa441780a5119e21dc269831d17d63a2a1f4c6e107d210ac46c843910ee0c747e5442b86f60df421785f7110a40dc43b441f883623a40fd815911460dec1be841f105e10ac1318877110a089422288d9088f17bc213444590021c245e7442b83f606a420f882f07d2106c47481c306f60df447586dd088610a446c85e11e2d107e29d854904ce107a20dc53b0a92106c82a841f814a175a20dc1fb02b2228c0d4882f03aa22c41f4837b06fa403421488ef11d623641908cb487d30dec1be80b701720fa21fdcffd198107ee0fd888d07e3071c08e818687d7226413c88e087d32364769888483f723bc0fd833b10ed07ee2a6828f0a76190426481fb11d2072c659851d0c4a23420fdc28f0a7623bc26488e509aa07ec43b8e1903d22162047c5ab093a023a1f1c1c7207d0f861f0829f04550f861f08dcf052a37121f0c2930542383a1efc43713d90f76190905687b716343288b9e83a717bc234410f83a6043a1e2c5bd0b7e1b2a069cb9101a50ee64cf8af516d228045b843b782b61a521d3c58d0ca20eca1ccc39917290e6e204908884fb1e9c13e43998822061a1cbc55f1e450e462f78bb686eb031c03742fd82561944250848485ef3d0c00141338cb604ca162c691062d09ee19282771e261d6c80e423d8132173411e42718c42118a126c299053e0a8c6ec422b84560a5c14e8e68845737ac1488de084130cf431986a0840b137446a41f18a6e151c32041ef9ed6061a0f6c0330959079e284841a83b3188c14641d78daa054426e89dc836b044479841b18da2415a0cfcbdb0072315a0cac213042214fc39040fd864a03f20c7c54b074d05b60b68a53064228ba0b6c335063a2b220afc55718b504f629f85370b5d04362a1853b0b5d03be2a4853b0ba501c60f18cea80af01c402b8f8706b20d5c08381a31fba32bc64882f7058a3332038c0571f0e041c65781a31fba324417b82b71999015e7c381a300e2010c1ac835d17320d641ab8057199a060415b834680e33e1c08381a3195e0d6c1ac8a2500ae333415b835b06b2289402b8ccd1f0e3094540829910da344202bcf87184a090c7ee8c90808f04a41ad86cb05be0b8c18583e0801300247c38c4a801f011c2b9400980123494684400b8c1a0e42004c00f0c1a003c2fd80571792157c01a800b072205b40048fed0c51003e00780ef1a99003e02b8bc9001e157c01a800b101a244c3bd816d04361cbc641822b0b0e3c9c6ba829f19c63d2c06a807081df141c28583f907f60fc469d40578abe00d400585070a16015c0b681ef0e5a1de41c483f907e2422a02bc50700ae2b0c69d40579a9a142c1df80ef1a45003e284850b009e01446a9400b80ae40cc0078d3b00162f246928d090abe00d41288c831a9a086c02783fb17c1015e0078d3b00162f246928d090abe00d4284850b194a090c04385bb19c635341fd8191101a10543bd8d230e0e3dec641810d04e1003e5e8800e8017015c6918cc70a7e002c84b8d3a8017003c28580571a460efc0058391043a353466385750a823494684803507f604f4855871880af34946848035001e057c1c8800b00ae2f4469d8d4d07f610548368eff1011057e6928d090a0e35345618d3b01df0fec20a864b0ee21bcc3be839b1906161c02e821518d20944652400f9aea03bc652824319c6003c14782a30532301c7848cc2801f32942838ac31a7616ec0438d4d1aea1424285815f19063dec6918415001e00dc073805d01060644684840f031d06461fd83df0c95003e6a68507158634ec20a855d03ce349468483fb07be003a0afcca50a0e2b0c69d85bb06ea35346ba815f0aba075c086813d1a12427c207818f179200b40f887270e4a15d40cf418f9aea1ad428286c30a16039c1dc83c50786348c1c88d690cfe10543328939166104f61fd8c8c821b087410d8391179218340738f4a81df35d40c882a301de04f46428d3b06ea057c2ae808d032a063c66181b10e8e09ec13e8575033e0bd40868c8283630a8c018855d0e4e07c40da81b10f8e320a0dac55d054600c439381f10e2203bc29f81b1190609447e0881d179106c610e821b0722159c5e4418f811a0a8c0188c851a760dd40af855d03ae31dc17e8d5b047e08e42dc853f04a2320c0cf87250e221c9c77981f102d2086c0c7419f8a12142c004857f0722348c1db83aa832b023409e8d09032a2ebc6614195832235d4077815f054600c42ae900f05ea09f4837874a832335d409e85c3032203c41c84191980e023401e818101620fe4046900f081e0bf46848cc305323234110818f8d0e2f2209ecd750d7a06b4671808d0b862e8c11f8c83062603c41c8821d03da0a7c0af855d01de00c40f880490e560cfc37b40f18ac218342ea40ef81e203bc09e416d8722088410e8bc9001635d40af816d05461c5433281491ad105b60a08c0682bf1854309813d998631dc6ad40fd84ee1a14367863301fa202c34d40fd8e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x9b41f58453064a212c1f98ffd031d114e038824908a609b21f5c01b00260faa229c53d0a8a3ccc33e8fbf0b650fce0eb86ed0a9603c40c781d51e660fcc27584d1064a216c41288350e82214c36784a310c1075e0108013015207940f1851305d6075a225c8f5089621e40f281e3067e0ca445385131089112e43c885d0042004c054807103ca077c0f081e30a26229c1128e371c0a07fc0f4889b05c2223a215c1e91c350c960ef81e109f9075e0eb886711120ca444841d783ae0c9419d886a83af21f419188a881bf1b742f0870f100101c642b81d7110201c420f82630856114c06f88dd10f222d40e0844b03be0784778860d1875037e440841f03c2078c13185f104be02d4215845303be07843068c3b01be22ba229c881083e0994416442b9102107c132882d110201c421581d711cd112e2ec876911ea1b546bb44459f52036a215c43911ad107e29e854b0ba9106e60687f318c91066473883f09ae238a0ebc8810a7a152c0c781d70ba9102e43788b9065222721fdcf3304e5075e038854f0a7a152c0f0854503c6098c13285f10dd23ff412f81a10a3e13ac1f983fb10e220ec46288ab119a0cfc0eb43fb8dd2147c00d85450e360ecc306840b07990fce00d80131eb2020a038c0d10bee01c21f5cfbf01050fa613385d4839705940e5438785e20bac31e40258b3200921c0c01501423f821bfc5f707e50df62af8c3886f70c4c18783798b963272012c1c5086e1784012436f843e08846ff435184a209aa17dcb2d1316137459342ed8d821acc33f42af8c9e164a06fc6e101bd09e600a868d0d2236520fdc1bf037a06ec49041cb83ca078c3498316832f138c34f410d821a0cc419789a2821b2aac19b897081df28144a989e314022822012c6df0c0500762b085d2802b14ec2a48c53003a07ec00e8015055e065c012810d06f6225c415858104ca22f443f80bf0bd207fc12787430e7e1d443b182d10fde230c21588c8804b22c4133882a803b232c00a81cb1061005606a801503f604341788272802b065c44b82af04f2065c00a801d01aa020c23f8543042e04342a680250a7619dc077845b116221fc17681ff05121c2c4458da31b0a0a646c940ef802a007406a808308fe043407784a711910abe42a885f03f707ec0864279821a01b423f84a9117d09363718c5880971b84025419785d20432077c82b038203bc28c86e10a2a065c3e788bd0bb2106c3df887e83f712a424141cb821a0204254847e832f02e421c8f69156d062e37386e304dd04360c588ed06fa0dfc1f588a311de066436788e509fe1a0c157819711b2093408688e8832f04341be827906f20bec75082fb04f203bc47688ef06fe0df40c588a30332239447484d503f61f2434184ff0d9e0fac15787d90bce179441081cb06de0d4413c854d0a7618e40cb42fb91d203bc476827911de0dfc1be818b1146066447284d503f613fc36787c90d060fac15787d90bce17942a6853b0c720dec20c82fb1d5223b40e5882106de0d46318862f0e4a1dc41c042fb86f20dec74f42af869e0d542564279831623b41be837f00020fac45188ef03321b3c4728683021a23a4157827911b10abe20d824d06aa221213cc37f06fa066447284d501de10e421b882f11d6139c43b410d917e129408641fb8db2143a0cbc37d1d55062e0e588cf03160fec0cb418b8316065e0cb88408313062417d418b91d2062c1f488ef032e23b407781fb11ca135413c889901fa0abc44683451161062e46784d109de062c22288be8317133c47688ef0d9e1a141a880ef031509e647688ef0d9e1a141a880ef06f60dfc13c84cf03170fac47488e511c2054c12688d903161f742f4888508b60abe1908f6e83171f443d687610a22143c7db818b082a11c2126c0ef083611f41268885105e23ac68f85e31e75065e477816906fa0dfc0cb84d108a6137447284c9098e0674357851e832f065c0df81bd11d222c43768f59117d065e0cb846311b20fac19588ed0d9e0abc442845b070e23b43678813083d0abe34283510bd21f7c3fc841e832f0fac19588ed0d9e1a14225814f06a2106c23e824d110a20bc47581bb016e178c15781970d5a1c7c0b842af81de0dec1be837f1daa23a415982af084e133c2ef8f1e87d723b41bd837f0c8e19241f543d588620f52273c4e70da60cd47bb8f731f2514760de8fd88097012c5f24459886e116228cc82b0872110c45e824d1195144e1a0849889fb0da43c244e98da635dc78e8ab689cf099c45844e58686407a267c50109fe23c20e5c3f9089503be24584cf01de122c28d88e911c2123447688bf1982122c0e5448386f20dec30683c881df139447084e701de134447784830a2613a2241c4fd0a2623b20e5c37906f6120a077c48b1082072c278852101dd13f617888b1066a21da273c8bf09fa139c32f848b021b0de41bd8fbf021913f627384fd0a27123447444fd89ca238227dc7631839139e273811511d9139e26884e709d3122c1bc837b11da23a445f82f111620f241e585ab010223ac330882e89cf23b41788c7e89cb122c26744d38daa0d82267c37b06fe19a2260c1ad0d95080601a855f07fe08046a144ad88b6221224cc159061d123e20880b0890f0a7c14e8df4890716ac1e444818da618da23fc811117d0f5626983d488fb0dec1be8bac849b) (q (ReplayFast.packedGroup 6 0x15742078c28836f1b1c0db85090a0e117422f85410a8e006410b80bb04be09a21bbc5090a0e03b422f83768a53184430986151eca32fa288c18105010b860f48a04831b141c1708a5a817f02fc2f4818c85c30b845304323891a2dca170c50509aa2972140c50705c20a0453084d514b50a060d684d1034a061c29882e119ba311c35e85050a120a0426a852915560cb41918af915a640f47688c850a26050c17881e90a220b045b94529835a0fc2140c6bd035a141c5b3833b066a0ca45518af105022b3a170c5310a520b8466e45298a0a2972170c53b0a5213440d281ad030e1af4282833b066a0ca417084af0a5a2a945688c851a350b8635e8505035a141c5568afd15b20a0617082810c860c4a29dc53109a206940d68187188e3522298c4d1034a06b40c38c4709fa029428285230a62337c52e8b6d06761a6455282bf1ac914c627e80a50a4614a428285070a162d84257839b0a5b14140d684d1034a29740c38cdb0d320cec6a382bf154914a62828b6c8a47142c29184d5169610e44a245238a0e142c49e84391685146666d8cbb03020a5c5fd4513986a12bc61f45119a6e12bc6ab419f8a12141c6238c77197a067a1c6c0e7006e0e3404144fd8a0a13f459c450f89fe2cfc59e84dd1325140e6b282a3187d00e601c8c1117b60a645f440398072332c14b8c5689ff2cd44c844fd985613f41fe83ff1a4a33ea27ecd2519ee100469744f1801a0e32277c2df05c60a2a273c0b91fe1106e2cc841a89af010c672821d1841134e33184310f761f2450641858c1e0612267c5cf0ba2077a264c095028a3252260c43908762da225cc1650d26300c189823d1e1e0662256c43f0947137c7c7448f8026212a241c127029512062b085d488af019c22b447f89ba1d0223ec1650d26132c230831288e3387414d8e0688db033c013446386663e3a04dc09b0142049a22dc6d5066a2fba229c8191db6363a20fc4030ad62efa20ec5450b0e161403580268817169c13c801502cd0fa60458b5c87c3168c29185a081f7162467e4015802a03ea07bc01501ed0f7600a8fe0864b00546a04077802a01da158c0152089080e00a9046825b00540964127802a049a013c015004d077e00a8550839707447da40f184063d62009c18906d203c4009419180e209240c4836904d1008626b82b0802701c4124826901ce09ac0c880210026123c3078f950312077c0f0834b039613d420c8a44861f181c30782cb83561302127c1bf0901092e19a84d284770c641f041b184aa06c20afc55f02bd08a620887d6844f02346c541e5800235420ebc015049201c47bc41b18b8e08ea0cbc0cf178503c62a580f0832302940c7418d962e3cac127418980e209240eb8269031213440c69055083d06360c68189032e116c43a81d700e206c40f282250322107a0f2c83709c6229a0d8c83909c622d20c8c45b031a06240f2818f032e102c43a80710daa0d843b1873f0eae2f3c7cc889f0fda20f20c6c18f014a10720c4c18f00e221d412582270452075c0cb818d113a0624205845b03be14f42a581b11c3217547fe840f0812029474588a71cf63a144138439032106c627881b08497075c0cb818d113a0624205845b0a7a152c0f18e5b0baa063c7fe81b189de229c45281c517ed0636205887500e2078c1128e5b0822063a0c4c1970816116c43a81d700e2063441c8837044a1a1436a83dd03123f620c6c18d032e102c22d887503ae01c4187889d044a053c3f6875f0eba1d5c38e8745101635ec0d88829116e092c165430f90ea01c422d85970ec61d5c3f681971141092e0638ec3031d06360eb887508b6102c0cb824b00e220e442188370d0608947e28153031a1d7c3ae8757108e1d843a2876309722f3c22983d306ea20f2125c1970816116c43a81d700e2092c45988a50daa0894378424b832e102c22d887503ae01c434181510496227411287ed0ebe1d743ab871d0ec21d144058d7b097206c441483d3116e0dd4165cbcf1159092e20583e908b5079619284e30595065e125845b0daa07940f1830f033a0c44357868102b2072c20581970d3e204c3b684d2832f1b54268851f06c21d943fc8197064b210c26a8844832f1a7c0cb82cb89ba23ca125c1e503c60c3c0ac8c1503ae20e422d81cb116613741928895033a053418886af0d02102c038835503c2104428f8e651cb6390445a82cb04961b4c441440b88b621d40eb81e503c60cd419f840b093220e222dc87503ae07940f188b908b60c7419988a90932212222dc86508b620cc0ef854b03c2039c078878488b701c40eb8ca888a71b5466885971045112e3c48c68883b075c038824904d10fce09482de87d7140c3c8905d0dfa11b420e43e9837a2fda0ebc53d0a960fa40eb432583ca07840f18311061e1ae44e241d783ae0fac42541d783ca00840f1801303ae0c9417582e50896114c1f9444b80e2077c0f081e3044a38dc70281ff03d20bac1728886864b0c94225882510ca070c369846310a2116c172884e88c707940f181cb0a26216c102883488b701c40f281e3044a395c13b82eb1099114e28980a887e701c40ef81e11112224c0f481ff1bf50fae038854f03ca077c29e81e110fa0bc4175887b0c76219c172863310d207fc71d8e450522380a192c07104920c941368fbf11990c960eb80710492) (ReplayFast.packedGroup 6 0x150a2a9c935086e24fa2a8c3770a9f04047af454d860605dc1a5454b8cb219540ef4549849201c41ae82350606049c0dc4545847e151c14645438a8e197229ec6d70db22ca229dc66d0ce607b2299c303012a403a298c6710cf607b2296c3c30bb508e6046837b0471022e04580a888d3163c23443ff97d60ffc73c452b842e0f7409681b88a5306a40d081868a1714a4285897e8a530cd4199898e8a4705fc0bc81b88a33146419a83331345146657c833f1301144e3918333066a255a1ffcbeb07fd0f86295866507c21dca260c4c11d1d0ffe74583ff1d05144609383be8a170cfc57445098aae1cda283c14502720e0a282c1450a0704e40dc44ff85b208541608b52815b0e0c05644fd81d203840dc402f82a21a0c01744cd835206bc08444c38986240a263c015098d130e2618a3e89931afc26644c38872290a0d6c1ad1551113e324844e89830a8c6f144b385463a5a205c2c30511006e00c801b002e169420544b189860b2a257c8ff087227b2238c7bd123909e61ac827903d91196511895914362804510445d952e2a3421b8a9488af138c26a898888a305841fac15d004d0f8637a83e0812f025c1fa42e185c22d4a227c1ff0ffd105e18e87d487ef0d6c09481b887d715c418843e3839a03140dc422b845611c46e343df82ca3d5a1ebc9f511fe27cc07283de80cb075c12f406180ca01840dc429999ce0a6465643cb8ad229e40f886190c3606142ea40038006115a07dc00301f50f1e00184c8830b000c0c243c58006361a069c00301a50f0e00183c484e3000c13843bf80060f8a1cac00314e1076600181d8808f000c023438f8006307a1c4c0030ca50e0e0018b9086ef000c3104373800635f21a2c0031a310c7e0018f9085f3000c655411f8006047a09ac00302690bde00183f685c3000c22742c38006188a160c003207d0406001810080b3000c02c42bb80063d8a15cc0030d2d0ad600186788537000c2f5428180063b8207cc00301f107b600186ca8373000c0dc416f837a0c7c1c7816e83d7000c310846483bb3b6c80341b78006115c1d741b3929213fa0d6ca95091a2a420d2c5390b5d067e016821b1ea50026004857682a7156c0a9418d8b0a0f2a004cf0b00e9000e0018d0b001101d6016804f043601d20a9c29b1efd044e3068f30806700cc17b40d98066320408940d783da182a015c4c11689002e1608a068007000c64380030a0a141c0058c091339002e282850720fd000e27e85050a160294001802b191e002c5528a9b121e10e4697400b8056035c6478d47001613f405382810546421461a40d785020b0c015800309fa029418c8505081229e46978c350c3e148c28c8aa4807310e4576402b807200ac00184fd014a029c28485070a16036422e80d70a722a6c487870b1f71036601c802b07a613f405285070a1603642898b431f7224f206cc00303e900e6015800b000614142838aa516c212bc01c80d703ea140a06bc5090a0e1174814819e807300ac1e98281189a0b0c289402b807200ac01c800b000613f4052818d05020c64282850b096212cc5b680d701b20d045558b4b128a2b4c14b82f90ebe1c3440040d9951207a44f140d786322c5c3b5870d169620044a2403980060634282803905c22a9201cc003031a141c26a8aa303d2280a015c50716cd002e288800b180213f405285050a0e142c6478bfb095e2d845a1893d08722ff2005c00309fa144405385050a12141c2858c77197a11746878be9182218442a3853917ea077484b870b06e62fec01c8bdb15422a945518a9b0aba13541ca83d70a65000e14082b90a0a142400181b70a22002c5be8ab100060a041a1834509fa029418c85050a12141c28583c707762e5c5fe8bf50a4624fc5798ad1168a2d845ac8b6d01ae036436a815319a1002e0018281035a002c019802b006206940d98bb2834b0f0c15a8b9c801706940b484fd03d6103c00541eb851e156c17b400b851e05a4284850700161c4c0898ef301da117c680400b83662ecc3958cfb05020d1414784fd014a063418c85050a16148c49f8af3168a2db426080d90daa1cf42bb800a83672e34001828106860d1427e80a50632141428485070a162cec67d8cf10a4624fc5798ad1168a2d845ac8b6d0daa070466880b902a7105420b815307d61d8a0d6c0030a0a14240db41a58006141428481ad0e261ddc0d981a5036f0bbc25541a589fa0fe40d283831a2906ce019802b006234545ea82bb18ad06b61478450834b13f405285050a16100c1da8d471aaa34b429184151689000e27e81a50a2202940c880a7013e0a3c14082b5054a0ddc24182e3031a05a428285070712000c3898777035a35b462b8d610a1214141fc82c103d615ec2078d14835b05a414780030e261ddc27e81ad034a14440528191014e027c241828106860d141fc81b30c1606dc084802700f60efc2078d04877f14142848ca68713144427e83f90a162f6c5588c110aba159c1df8f8917e62fd45ef857b0ee210243798bfd20f22fea1bbc4fd0a220fe432f837717b630442ae85290c6a1fec3bc857b081e2fca1bbc6b50d8619fc32f816909fa0fe41bb852d18ae00c408987130eee14c468a855f071114c620784fc8a5b0ddc0b485290a5a044c40e803300622e742b38c288a5b13f41fc87131e8e1ddc3fd860b0c6a))) (q (ReplayFast.packedGroup 6 0x39c30682650026099c819802301821e144fc89e1138627ac36a83610eca1cec3fc8245044a276c601875513e103062af8cb70bae09fc1bd402381c203a45da909d06b6183c13282db05b2085427f8185078613f41db8b52800b0994073860d079a20641e8848b176a002430786070026099c0c4903301d2038401180c11f7e0fdc7c182e314da011c53c86b905ae0fac002851304760e040ad83a107a900160a6800502b62b0c1ff89fc8183008c07080e904ca039c30683cd10320f44245909d00120d6c30786070026099c0c48a730ce214c424e83c30bb603041d9876f08d20284077402381c203a4132903301ce18341e688190012183c303801304ce1e1401183f7008e1ae416b83eb0635008e30682651032039c62080130f0a03840749033176a4274004835b0c1e181c1338189004606141e185db0ad2030416082df02660b1c1d9803d0ede04b2160c0e101d20d6c133818904fe0b0422b40238f0a2ed484e835b03121ae416e82d709fa0c441f4831d0bca0b1c0bc8023148a10041fe8e1f1c8e086c6dc42c181420c720ecc1d9058d00261668fbd04ca427410982cd01ce183400982670312038422d82f3051e0b043c289f713f2278436783610eca1cec12383971cfa36ac0048e3c8583073428585d701360b0222dc265213a084c16680e70c1a004c133887305de32dc3c289f913c227ac4f984df038a3f6422d868513e212e44ed42cd859a18346928f8303450b366928bb5213a039c30786070c1a004c133820107a20f347c182f302760b3427e85bf0bb615a416385038616040c14640c180ce0b845a982c10181138e18a815d08160c4224ac5190f09058e0b181610d2911a61ad812d004e06e408182de88af183c16a82d704fe06e41e1818501ee1a521c7c5690c29004e1338012831f138c4c34013831e004c17780a506990c3e3338a0116cd063e009818f05de41a41a68177044f026c27e420583561afc3194201810212a41e840c182b63cf2009c2670182004c052862a802703040e680e70c1a0c640098fbf0812103c052809d014610441e683d106963b14245849f06b23ebc102822703521254183830f071e19140778a4509c2158c0c081c50dc21cf44038221043a36646ce8d930402365a009c0c10ba2173c07383190812029404e80a308220dd41a5905506b23ebc102845703520c1c187815d04ca181c307801303ce009c1a2806b0b1e084a22bc0a5044f0d2c1ac84fc840b049c009c013040a21720c0cb6d0c3a2d82060c26703020304094835b213a073413286190aea16ba060c18102520d6c0e68265030a030417182d70af1060684e818f039a039c306822703021afc2dc856b079a188c5bf837515861314349839d01360d2a0c0c60d01ce42745da8227039a06043178457073a16041cf865d061d06060d58fdd030234940d144579a4a183c31242cd839a07b4317865d08f6052a113c4570d721abc35d86bf044e0b340bb8502859b03840c781cd09fa3b5c04d82cd0c264152166c3190c020b3222bcbb5213a0734073860d0c6214cc0bb830f16a6197423484568c63427c31886339fba06040d14631976a427427e862f825619740c2462b85c60d32002c005140a2e0c4a94005800a279450789df12aa1b6c61140059eba279c4a786d9000918961e681cd0c42188e00687e3000518861e680fb16fd187626a84dd1339186610a800d0fc6018200bc05b2062005c1d9461586e618e2309c34b1e2213da281c30706950f564e689c7139e275c4e083d513a903ae07180eb0a05077e1c48d8d03bd158e2b18af6817f07fc05f461186b206e2305cdd102a638e22c1cf411b6e36ac76882a71b02054c6d342ad807a047a0c0c181055a0d3222bc12b1a9618040a5848b0936127c27a80ef148a0bee17d8457174a263a284c06702560eca01ac0350afa0874284436586ca27b44e189e113e6090c05f455f8a1605642eb449582ee0bfc1a5436593da270c4f089f306ca27e2156c2ad0b051146228834a86cb2f3c79583648807100c24a44498abe086c40b40ab882a11240558c688c0b028c0134603814602740934601869a0d2c15285a08bb3004c429431d8bb20c744bb83291305172e2e581ec8bff27843ea89f28be7278402589f28bd72a547b78a86882f2b1c596841715d117a61d583ad0a6a428a2f3c20d004d0c7618e833512f917960b68abd06522baa2ecc333067e0c9c56045d78bae2ba41948aba8baf0cd418e8ac68ba70dcc16182c68b9b0cb419c833b130516e62df85da89a72b745748ae315b62aec2698ae08b672b6c0258b088b5f0b8c1a44045808a33ca2d6c0950fb516a61a685a9069508fe04a823e840b218441a886510b61b640df820487d300f41f4456d854a0adc084429b86b207b414d856c818340c42998fdd018206e2192c3250cfd16a615283168b4715a41e185d48b431a4c40d459f87861a522cdc383016116261b98f448b0b0ddc7af4583862e0d2a1f3c3e70e6515fe00183b08af7018410845758d720c0416f45738be20924038835d0dc60c940f6457183da0aec2a5821689b31364494456d8d1a077a0f3c1e70cae077a166c987194e2c8458e82cd163503f64a2890f1286245c07e891a8acf24f426a894489a7137c269456393422dac5008b728ab7104427c455786ba03ec79745438a7e) (q (ReplayFast.packedGroup 6 0x240450489e3095a281216eca751db50b460a884b4859b3b6c7bd417d8d8a1adc33f413382fa05dc0dc40ff81fe04ca160c1fd0bda164a025ca9500962a1a063c4b1018d040e08180ff0c220a1a15ecaa91396166454b42bb954a3d7454442b98b8a172429842b590c62a74486843712210a5614a829f1c110ac619f83331515077e0ef823c80af015c51b401d83920072155c309215a0a32153c53f0a6e16c20efd0391dbd02660c4809903be3d5a14cc6b90d5e19fa13fcc17161106962a081a484f326144c541df83be009a138c97b13460c844c042678a721752132ca5d120a10e452a424f86663f2a122c12909dd037e21b80de8037173400d40238d62008a113c61f055508961ae83e283fb07f426740f1892e03c210ac6270a0507f60028190814307f405042098b1e07b2102c00504d10806280901a83cf1b5c2fe41df82ba35c20ecc33313b9074e3678208839316f417c41c59db62062048c091078d06065028a09049e254a0b6caf9067a2602099c1030371047e4e5895113e6265c4f041078256408436281de820311546f28e17052e398a073c96f150e0cdc54c40c7820209c205fc331137d02ae0f381ec8087119400dc0430035019e0338a42813717c42c5402383c21ae42a582b88027056c05f400d897a13ca002c00504ce004c4d7800d137e123c19b8321129626b41ac8159044d004e0099053094a0014520401384ce00140098a388037256c19e8a3a802718340e9800d04ce00140c0801b023e010c2328057000a041c00681c506ce1d8c39f826704ca008c80582e30025006e0068005040207340068005091e099408e809b0156031c50b8a6700360c84519815909f9031e7ae84d103921394052816c8157001424781cd05c6026c0738265093e04cc0558a17018e3ffc00d838103710606006800503b2047c02b848b001a0c64002826501020f441e78f41103231042868a450082103429780b109ee0dd40468181180628c20ecc48b001a001424780e703b202040f5cd2507a1039e0e680e7023a026c0a541d38c1a003400281d303d508065308331143d07ae17781d994920cc450e41d39a4a08020e4c4df149106064b0843112bd04ce00281328047008c7ae40ab8302285c5318a2b14ae07fc05582d083033c543b1873f002504ce7ae80a5126d047e4608a66820f1b6c36a8a6881d331c41b78e53043638ba071c411213902fe0d582cb02b2167a02bca49066e2572021c331065e25a2011c4d10632259423e8c6280370d6c02181ff1455004e50a8a551452357a006c005136e1834011801b04ce0994002800d03fa20642c08056801b039c00687851e82004a011c60d0045027636d836080ef297c04e8a5c8047039c0118d250799008e132800d01ce03a440c83b50f0a004e0fa87851da20a9c15e80230b06004c10f860b1c89015e5238a37142628fc36d8d5f1e560d8200dc00d04ce099400282ef05d221cc00d867d0952052405f881903ea1e1200dc87305d20bbc0068005091e099c132807703ea038c30485ab020e02fc15a85a50b56073402b83ab075e06dc00d904e820f010c5d5821b1841006e0b9801a80af19d42d580d506ea100c08f8c2100ae041c14c411f8ede0dd406385a50b4e0bbc0e682b502660294051811f0905038e006826704ca00140748785103202fa03bc2e905de04e4776860d04ca02040718873039a0034002848f04ce135c03b81b9030202fe2c080be8303020437181d307b607b433f83c30c361a540b1815382ba0ac205fca371426289c52180bf147d015e0218c2117560df402b4133802a172479240e987a20f3c7a088190f0903061ee845081571d4c6af40a180860aea04ec48d14b1019e0258a36801b00140068a40802f1b8c304866f04f10036692826704ca1834307800d20d20d341a481c902b202041e883cd1032000c25482f302760e742ba8620801b30dc30786070c1a0014247826704ca02041e883cd0916206400685d1002e0e841d284cf040a0e6c052841106ee131c82a8066802f099c30683d1079a0994303860f093e30dc002848f002e163407480e120660814052809d014618040c2834b004e049c0f583070ad9019e0608a4501dd00363068081079a0f4461b8267213a127c00b800d00ce1f8c10282e0802f18341e68c370c0e0014247826704ca005c1d9837501d208143b78ac30c02056c0508127073900167c38004804739f46f48e6702a63a72009cdab043e38f2002c01304ce17ec06a82650c1a00141fc802308120294208903301ce0dd482a850b00aa07f440c8133030202ac11083648157381470a8e110156384a0c0ce811cba3a340558e86826736b46d88daf0156369202ac78513dd008e002860d04ca004c133840f014a104481980e720aa0f441e6848b1032008c289831d148a300c060402381aa004c00283f9081e104407382650c1a0f3440c81330f0a415407080e90146027405284090ba2173c0c48023030201542a58469030a0e9400a40558026099c132860d0c0e183c00285d10812103c052841101ce03a4070905501aa0fe41e6881902660f4424580c10b6e0604100813b1f061854179805503b106060d584c88267390473d8e19089236ca096ce191b66088474c40c1830213841878230804706043538952801317344b6833512e5001669280050012) (ReplayFast.packedGroup 6 0x9c0548155030d011e3068f82803f007c048806480370524004c60d01b60f341e8849f0276183c0048369069a0d24179823b077e095c2ba85568013036c1e68f8307a2122c24f81470276181c307826903ea3efc0b1805b05e608ec004801b05ae0b0c0c280470616061c0718f2e80370bcc09d8ff71e5e097c1df8d3c8013002400d80ef8f0a03ba004c35d00121e14082405b9f7e036c0fa83cd07a23e0c24f814704d2058c303860f05ca098c0e2805b078a102c0ac839880b707d411589d108f21e1450f890f15562a941948439150a2a6c02d8498838b07d40e283ef0815071611589d10456010c3c241638916206476282db05a6071412b8263030a08ac1ca84c503e60aea06dc60d05c60bac1478fbf079a0f447c18ec50916127c134823b0c1e181c0b185cf061e05a47c383cf06320d0c1f8825f054202d406d890113fe28144db8a0909d2278a06dc15f07a2122c1e68ec5072611e401c826507d207041af876b0eca1c3439d80db048e086c1108dd7006639321f4c93f122e0fa449d43f18a663aec1ca43cf8ba60b1c1cb821508220fc2187c48b1d8a0f3c61b80ef0696102411483ef1db60ffc1878a44888725d44c08999133a0fa67ce87ee879f3e1c1e1c0ef092a28e44b18a5d140229820b1d09d176a3cbc1e18397072a097c0b1830d201d0f0e2df83e907850f1e08e84f8874305140d1848c820b041455442098426162c79f820886bb23dc48889091402245219ec25f099a019215ac705134d0aae5a4894308762dba084c3dd0211097676f83ce8403025415541e78b8e09720cfc1e10a5500be26e802e81970d4c100406b893e1294245812f081e102413682731f0e3b6c0e781430276052417582e5059a01ac015817f033e2aa40f383c680d7102476d8f87081e10440c880a7030e032c0d483dd056a01ac1dd847913a10c3e23b82310cce2d0c5b3902f16c1032e1ae8191093a08ac01585f701a203fc06541f3861e2a92015c1f30056154a065c0cb07cd0b3677d82cc81970e84065402b888600aa158c339067a2982021ca1f12e20cfc555400980860ac4004449d83ea05fa158c2b1008504164ec89d31392259c082447988f20f3216ec2dd0739125e068826e83cf2a944b88aa7037e1b640f3446d8bee0344236425d84ba1e4a1b8c25b04dd024e04b809306e1123609c807f01590c8e3588322850b03fc1424487891a121c50c8dca891f07045fb42a39bce38641518e9a833f05fc70a8db11d1e067c71f448d9bca12cc70b447f8e6610a42fa83b088f33b1462040cf9db62064067419f8aba067a23bc567127d119623f82f282bf11940af8e270aaa38921d2c47908ee0e92065c0cb085912161ac828487cf009c06583e688e32c7c2cc8b2088070bbc757429d850a189c18a42978806009a148c297053a0a446ed443d88e23acc220843d1255083610682f2890708ac547416f8daa05ba166c2cd0799079e0f385148867050c163427f886609fc21e8b14823f328c08f89ea88ff152c1f9447d95322a1c54a8a0112dd033e2148427019e3142170c2e113f90b5616a82d708db0c2c16581b885270a4c6e440cb819611b2238ceb516150fce1f982f288d30c8c2424295852a2ee2025c22b08ba012a233c91f128a0cdc47d418d831a0f42185c1b9061608d2232c15f0aba1564753445b9646261c26e8b1a88af08846d8430f9556135455141b383660c3c28742fd85fa3bbc17941e78b32079a063c819042615ec2c5858f034e06a4063848888ab190c14481250295114660190248893364471a821f1c050d6e1ad82870bf20f121adc31509c606a42fc83b6852b0a545de43238d721b0436280aa812f170404b410382060a22150d0391d8a0e7214fcb5f06462db20bfc35b053e38b41508dc882f73e2476283c882f305ec05640d382fe05e40694327864e0cfc56341f78022007c67c81f68863075c11d40b994822b7c4938b2301722c320e1c1c30bb910364f089f913e623fc4d884e913d90e2609583888807049c03543ff86b216140cc43ef80221f3204fc0a7013e049a1f5c383202908f62d0823d03310fa623d839680af142c02b435786ae0f2a05fc32d135602fc4d7432f871613ca195c95d065628b2098c131065d0f8e21f89b2865f033c5ee40e7865e039a1edcfdd0b9602ea1eac47115c5024e04981b8878f26ac1e389d8866b0ddc0fe432d866a27a419689d8879f40f460183ee8537164c14d433586760cd44e443c7867e25321e0c927163a10e458643b781fe0a2205cc0b91fe50ece25789f2875f31b42ff43a5818e06e21cec5f701a2097a0cac25103290e5e0f680fb0cb90e0611d8273018a097a0c6c18d1e6107160e28f7a86fb1b4423f437b84ce29e21bac255170d0dbe002890a84d30d5c13442a7854e1202145c6e304e508d607f828a82db0c44189823507e90436086816d15110cbe1978ae9067a25fa1b0c361163909a61ae823b847609a21b2ce4b1c46087475243319eae3b6a190c159201d099e2a3826684e30c84138846715f10cbe198832f131d0d867ae8ade852f398414b8de2853f0a7c5f3435b89823852190c3c104e100e648f803915e50c762b183b90b3203ba187c4db13390c16182834a860f0014097426b9ba637bc10e8dc884770014135422b847608aa17cc51914c228e419b896285c3)))) (q (q (ReplayFast.packedGroup 6 0x16d401f82eb05ca0da40fa819500fe015201fc08d06ea03940f1800501aa0d440618533007e012e620804b0f09010664e82390a8e040a007c043011a0dd47ee80e1072a028c00782e504c202ec2a18c9c801f010c04680e11fba0e5409d800703c6001429983510186003c25285b5008200fe01f802702ba07da048c78513c225443fe89f48083015c02a400f808602341ba8007039a03847ee839501463494299800f05c6025400284ab079a3c6c0d283850865003e0e680e1008602341ba8fdd072a028c29980050212003c25281f507b2120a007c1cd00863f740708395021202341ba80a31a4a001c0f1800509560f3409e83510ac21192003c043000e128424d847b01c23f740e68ed7017600140468375018d001e021808d06ea3f7407083950146001c172826106da32741bc80b4800f010c046837501c23f741ca80a30276003c24581cd016212941dd854d000e0b8c04a82e3000a3e1c7ee82c70dde42542e9865d00820e5a003c1cd01c215340038fdd02120bcc16f8ff703ea08ec32a854f01820fe4086863d02a608ac04840c1811a2d4c5bf81dd07be0b72058c043011a03847ee8395000e00142da80570a9a08ec4f78785007e17a405881dd1f62101c22d80c0801f0ed400740c78dde010416540bb811a0dd4130836d06f20b2a051cfdd0ce219ec2988041861a0f6a007c043011a0dd47ee81e301c214bc007804121261ccc09385350a6e15bc1ca80bb193a1f1c2d6830d061205b41308531058e030c17983f30cb60eaa035c2eb0475010e021800504d204bc252849b01c2073400284110812099c28f81d5072a1b343578057029a26f456f898708b62772021c043000a19f40da40439f0e010a025c20b15ca0ccc13c40439a4a122c0a1813b009612a424f83cd0146010c17182eb1d8a0f0a021c48b028604ec02584a9093e028c69280e1000a010c172823b00d6366c166406b847603bc67040438916050c09d804b0952127c002824105e634941e68ec50146068c27e814d0ab601ac02180d6814734941e68393034613f40a6800506320da403d8f8d05c63b1415083810ab618042ef81810ac60ee423c8443148a106c0a38afe8097122c002804b05de0b8c175823b054204c4012cadf163a2c8458f80251619012e0888143000a012c17282e90482057a025c1110286038424581cd000a028c33b82f104760a8402582670205028e08881891a4a050c0d1813b09fa07341c1800509560bcc130836d018e04bc051805501b60fd406c411189160da4300811082a7001418e40ff93923dbc4eb40d78f0a0602035c3cd05ca3b141b68261039a09a41c180e10456035c035845101fe0ac40cb8153148a254a06bc1cd0706001411582a301ae114407f819702a5035600280d507ae0eba03fc07f13961174620415f89160bcc23e822b01df0b4c0774153883218140d9414795da10dc57a413192a227d44f689f3037e1162088c2fb06c1023e1248071011d025604a80ff06121512084c09506122f5c11a40ef821a03ba082c3230911035e07f80d681db3a3422b8e1481b704c403f82bd1506272c537845d03fe394203fc0db00fe3102071caa9057a2a0c54889cb14de06b429e844e81b726c419c8950810f021c2dd823280432a545438a93143a00844b740d981b20c9c4c7832912f103661958a4881af0edc2fc802a81833a646d9821f1c81023e04782f2816b151c1cb4099931a097c1ce8ba0812337a473e8e9d1cce3a4407a80d6811f0d1c181815d02c20bfc2f38ce080ff09e419c820a80f70da411d4077877e01dc0c381ab02aa08d4171828c80ef0a940bb83f7050d01ae0e6800505ca09841b6806b042a0d6a036c29d08a901ae0dc80ff0401016e1488e0905263852023c16102a500e64dc89bb09aa26fa01acf2f047500ce0c88027021202a2015c4850815002e057803d02f10026004800b0b5609cc178800880170024005856905de19040f8861b04ce15cc10282ef06ad002e00484a902fa0bb414c82e905e20bbc7c183d1079205ec0a2813900f601fc139823b0dc6023c126800b0aae097c32683a7076e1ccc2a48098803f26bc4df84a3137500260048241006a002403f807b027205140a48191022206d41e4801f0d9216f4019849304b600ac76b40338d920f240c8822d084a06e4015c3dd0115007e01a8009029206d41e482670222050403f807b0272051401981f5032209a4139826d06d20db41728f331d8a007c01380ed00720e7c0158047093a2742023c15f005612746308f7104d500e6116865d08da3b6c04c82a0806b00240c6827306d201aa019c00905d609ca004c607001209a4307838e803709a4055400b80be0e44134823b0122155c12f40098bf60644004801b008e016c0718fbf028a04e403d807f018209a430786070c1a08ec0dc81d704ae04142e785d101b6002c1a482f305061192005c07f00f605140c880c1027209a40dc823b01a20fe40eb80ed016a095c0648c3102be01b4147868702d201dc019800b1d6e0a7c01a803904960704222403584d603646304033828e00cc6ea8dcb006a37ca03bc26500ee32644db414786ca37b47b08e22820b00240238c3107410246048900e81c70da402dc0090036011c0c882690c1a0f2402f8145027201fc02d40db8ba2173c1d1833508d1016e24684110706) (q (ReplayFast.packedGroup 6 0xb2416c401f85e200340ac800705320c4c18c89b104e6001c47e82f11f7e09344dd864f0c9a07f41f1801e814b023c17782f1065a00340438fc3038e001c11d85f104be148411d82370dc6064405183250ba20b82051c3590795023e1788080810f045c08d82f1026e10c41df400d8286021c25084a709520d640e38007011e003405180a509e61a4c0cc823d07da0dfc29840a5800e023c05290390316021c25380a3038e023c279800709521284006819902b20d6405882e9015502c61618423072902ae1ac8087094e028c0e3808f014a13cc349800709521284006819903be346c08184230ce207b2052c0a3010e129c279808f094205640e38359095215fc2fa86930a61028e00381c70952129c2508087011e00340ac835909ca061c5ca84cb0682028c052857f05d233b2052c007094212a405282b91e490296278847f084e111c1b840a3899602940558a75014502ae2bc82c50d763c9421340a586b242742bf400d82b20d64230800d172a117c7af86930b423eec2a0857f03bd00362308359001a13cc25d83171db6028c2bf80030a7e1e4c23f40a3884e079c214408f810e128425384a9000e023c23080a501460cba052c461172a13c422f83ad0d2616840ef8fba8147023c05181af0942118404384a702b20d640e3800d062e06c429840a38942021c1ac81c7176a153a047c087094e001c2548b01011e0d0405c408f810e129c0ac81c7030e09740cc84f2810f021c0ac83590729021e003808f010e0344178826e811f021c17880d10409021e0a18159038e021c0c38341011e19f437184a10952001c0c88671047603342f88257075a174414d408f800e071c0a18159010e061c1a08272810f12a417884d1094e122c1b040838ad60f4203fc2c3011d01f636d866a801706bc00580ad006e3f0a03ac92716062c3421a80b880bb249c581843f1639014627880d3015d013e1de8ca68077143458e403185c63d9a016cf871c1e014473a80311c7608742be803b1b52013c003855900ea00b438087070e921f9c839859d049217ec819826f1cb20da41218e68806300c473a805199920126306807c806300ec6d4803104a2396412b82491f0e383c6648049048639a41b4805d1ce60144736859105b204cc1a6860106960a3c56182f50aee39bc043872680a339c47c38e0f1b5208842ca839320720e6c73783fd082a27b459289fa80933e1c707803b1b5201440248e6c80a33e1c707803b1b52088401882511cb2092431487270e6a076c73789b10b220b64664841f158610247358009136639c427e8401097e39ca024c55904420144016403180f6020c73a8f870146378411580a502d200c46d4807f20bd00c67c38e0f00621564110857700920ad439640a580f63e1c051822b000e020c73a8e0f199202bc1fc80ab1b5215dc39687790aca0292055c0070a0e40b2051c00700f639a40418e75199200f4051808b202a02bc7b6808907f2396405581351b5102ae7c38e0f0486088460d80a58e0639aa051c0a3007a078466481c702e6018401381370705028e003811707dd0256003826c8107161c109811305ce08ea02ec22908220c1a01dcc310076001c02e8e750c1a207a02ece0f028200ec0038cc900ba38ec10e909f012a39ac11586fe80bb017401b80828077001c004803b199204e40a2840f0159025601b87e91dea1f4c18f40438156010a048c19302e100fe0d48159007d023e16a81028103001c139407f85ca08ea03ec1c9090101e636a869e80e3109c21681af012500b60168bc480d72c3421d89268097004400c8082808f249448c891d12621364491401f803e26ca020c285020605643468041062900960ba8280803b083411d4007800e0294183400784d2001c0258024800f011c0e68025018a001c07c803d026e100c1c1841d0225001e0028025008e0734003824900e2052c301801c8097001404082a6808f0094002823b05e206d201fc23f04bd009600280250102012c17782e305d604e4035822500fa01e4124807101ee011c0078a41130e2c7c01f8b21156a2b7c58d8ac5161a18fc36f81e506a6192434485e120b101ae035804b804a012c03f80c5027208941248071008e0ba41788347039a0a1477681410102001424186730cda168a03fc0250272012c112824900e2011c03e80c51dda02040028261011e30bc4f78a41151e00fc215404b80960bc411d404b804a3bb40a08081039a012c0d4823b00f617641728047050a18f4241404b81d600960588189039a01fc17582e305de02540038005014604dc768803d02320aa41c1859b0406009c0dc814d004a3f8c28d84eb00ae1abc268816701220d4418840258476001c00289ef00960d44150802480970014061804b01d20ea465340a3800e02c40c481cd000a028c0a540b1839a01fc1758007000a0adc0a5823b049201c4051c603025d01fe7c68095000e073400281f501620b941788f3304c2028c03f40b1839a028c0fa8f8d0312025400381cd000a052c094860305e6043c08f805704761e140768351054209fa051c0e10559025600381ea811b203c2268221043e1fd4224407fa09e052c0718ca7024a121c1138100808703ec1d8403f88e227ba003c149000d003e19882a0800f050c021808d06ea3f74070848b039a001400380e5001e04ac24f849b1dae) (ReplayFast.packedGroup 6 0x126c2768cb3006a06a4037812e806b03bc1d580b102b23cfa00cc0f10276071c28f86b30d621b3480681d5093612944c680f5094e32cc00380350032000c031815902b605dc07c873305ba3a242a3852500ee091402980eb01fa29ec07b80b701ba110458f40f981e200d4031849b038e000c0bb813b0a3e1ac40ea84a5131a03d425383ab0a82425403b805307e500d607884a5093632cc1d683b10a7e00d407884a509360eb409d81c7201a07540038497013103de2528b0281eb050c07840dd83820372079c1d704dd03c600383bd07f503ae0758a8881df000c1d640eb95f22bbc5788abf04f62aca072c2690a090166134805881c709a4283405184d20142005c2690015010e134804280e309a4038407f84d201fa020c269008100961348024812709a404940e184d2082206dc26907490366134838881af09a429140ad84d202b206ac2690ba5034e134857e819709a42c440c784d215ea030c26900c10316134819e818709a41e540c184d206da001c269000502fe1348394817709a41c140b984d20dda05ac26906e502c61348344815709a418f40a584d23b5a051c2690585026613481b8812309a42a8408f84d215c202fc05f03f101f611886671a9d01e663a89f913d6137c4f9406b84fe001458040539f0e0b1a024d039047500be13480488003074408a80011fbe1344275802f00d601e457c8b7316ce1b6c029407983a200047ef84eb1f7e2c6c035802f03a200047ef84d11f7e32cc00382f900f22b7c0dd8bf680f31a0c28e891e80d700047df8cb3130d00be0008fbf1966261c00081d11fbe13ac7df8115000e2c8c4938b21163629040dd86cf067e00bc1758d82800332cc0009003130e075427580791646029458f400180f232cc000899f130210ec0e08987132a072c15984d11336268c341898105f23f62000c07900022be45b886df08762c8c5a581cb056613445b3805382a2076453040018002014c2cb8af480a701e4000859700a60df451c4053800201e4047843b00d60acc2cb8af0800301e40dd8053022a00043b3876b0ec61d943d587510e3a1fe403e808f087601ac81c82b307262c6c5788b650396349c1a7833709a22d5c048864703a62a8c1718ab902420b3c37e84730c2e149c07a814f04f901ae0038b4300d613ac0e5408f96c613ac0e58b1e80fb1d943fc876b0ec20454003815109ba3edc1e98edb05561b3c03e8af5066e3e4a03ec4dd037610ec0518aec80f332cc00388fb128a023c49e80992006247c233807900f90266003892680fb001c4a2807d11f5023e003894109d60acc0e5806a80fb001c047407989ba1a0c3b287f900f1014e659800700a623ec4a289410132104c03590030396247c23384d109d606f45fb893c80a70454659800107f202ac80181cb1eb2134427586cd0162014c4d0899f130225ac4d1899b087607042f18683132a03c44cc86470fb213ea029c0b11eb21b3408a80010376014c57c8b7114fe2dcc5b3843b06ce2d2c0788b5f0c8e05440ec85e3016e06ec3b587630ec2066c39f87d91e6a1a2437d82d1141211ac2cc807c80a706ec0588f590d5e1b3408a800100a62d8c5788a7d16ca10ec2cb80b70bc62d0c3b387630eca03c43a8873f0ff22d5c79a86470446074c82e8aa3159e0b8c55c8121059e1bf413a8aae80a706ec058805301462bd2058c34f06aa29da029c43b03763d6436681150002014c0518a7680a71a0c0a881bb016e178c029810d066e0b8c5768ab301e2032c57740538376014c5fb8af680a7178c05b868302a206ec02987631016165c7aa8aed151203c41718aef01962aca029c5e3016e1a0c39f87bb0dfa1f6479a88151f6e12dc323864918d2014c0798789024502ae65980071646261c58f806b0566029658d837d1481028e19b8bf68133001c49a8945056624f43418099127603c44934099800e250448385e306aa251408a89430d9e32cc47d80010c8e1f643b189272006023e2cb891e811b05240a28ee48013001c00440878b863df2041c26907d5020654a8a8d08ba10e41b7407b80f61b6436d8ae280f72cac3708ae680b31ba42964039882214a201ac1a91d1211fa019c98d073a335c04c401f9a4a002200bc273047617c412f400d801a001c0c88017011d00360068159003e04e41df803500660a6418b831304a601ea019c2ef003e00d400381c7010e04e41df815906b2016401b8089063e00cc8328008806b001c00682f1032200d42a385390c3e0c943718080806b003401a8301003e001c17482ef0512012c1788139077e0d6403d825b182614ec126864f03fa2e5201ac00d003e04e41df82f1006a0a6481e8253047500d60e3808702b2007c003800d05d20bbc144804b05e23c3c17e8139077e07bc16480350791007e00f82ef0145007e178800704e6003417682990072007c0438073024a0bc417781c705d205641ac86e300560bdc18b808d047608dc2b98083151d00e617781f4803f00340438fc305e20bbc0e38359000e00e4176801f051601fa00fc00d00720a641748159003e0c5c0ca80a4807300340438073024a0bc417782e902b20d64003862d044e02fc04780ab135e23f44df81c10daa0d8c3b187650e7e1fe401c83170a76088c2f885ef1352139c4da4039937e1a04349869d09a210bc01c40ab801a021c1778073014a))) (q (q (ReplayFast.packedGroup 6 0x2c00c8f4d035201bc00e801b0c1e181c05a800e803b183400a801902ca00140058f4d0916001c2068005000609c41a5800b002a00647a68f870f0a363c00e401b8c1a002c00a80191e9a122c7c38003000a006c177834d021a01f4151812d01fd006e00a8019035201bc0058f4d091605340018005000e005c03c82fb00f6006c1ea401d8c0e183c24581a9033a3e1c002801d05de19dc1a6805108f9007600280070352181c216801707aa01e4245814d00f6018c00dcf5d03b2262a00ac3bd0dd2000c00284a7002a00040a68fb309a2261c5908a4115be1b6c0ec4019800200560038003015d00063068f870006001400389ef00ae000411d8017002a122c05f808704ae03443c283d500ea0bec23780b7091e00ea00ac007000a000c30689ef0002005c30785d10b9e064400a82ef0089005e02b806300e231ec03b816b12fd005600586070c1e18344f78001000a000c2e885cf1f0e001c0c880150036006465380e8802b002c7e180050006015c7c38007002a005c1828784802b1a04002807b0c0e183c11d800300ae1744005800717da005403a862b05f60a841ea892f013a1d943fc869f1645005611d80571f0e001c0c880ed003a0bcc065804d041e08ac00a8020803b2fb411d800705c60a841e0401997da181c307823b0ba2173c7c3808f014215cc2d4801d01aa07f2000c0050dd23d4405f823b04ae000404a40119db608ea001c60d000a071c00c80030022009484e80271f0e08ec029825707ee0182013c04900d500960038011000600640ad8097004a002c7a6848b02b206a4002806f0b66019c02384d30bae105c3ea81c120822c9a008c0031f0e00640058005000e064401381a91e9a055c0aa815902b6122c05383dd052e00a41a4831b002200ac33b801c805708ac307860701461be2014c007038e06a40d385d10b9e00640c882e305de026c25581050c1e012a013c007038e0644013809f0131009e303860f000a08ec005808704ae009c05180b9014e0cf2013c003000a08ec12b802700163f0c06690390c1a181c00c81fd00b212aa013c60d0c0e183c2e885cf000e064419180d90581000e0e3800b000a001c0c880290b9e174411d860f0c0e00b40018043005606bc7e18087010a00e4064803308ea029c013833d0ada0c041a4402b838e029401580ee805b06a40ab803f014e01a2015c40900dd00a6002823b0c1e181c0e38bb5213a00a428483ab018201cc23d80128053071c76d85c11d12000c01a4011975217aa005c00d09a2050c1de860d00ca042c00280071da2002c15482b7078e13d41c58c2f018e1e1407680c30781002e768860d00ca0014073800b069a0152005c00d02860ef4306800700ca001405783f9080a114c0678065069a039c768800713de03b45f68091016100160028065039e001c09b8082800b0e1c01582eb00221e3400f826306d20b9417881cf000e00a4002838d015e13c4005904f0422010411581ad01a50016014802b05d600443c6801f04c60da417282f1039e001c01680c507de02f40458ee7209e0014108806d045606b44e58081188900b60038191013e01cc05581a902b20104016402980560bac008801f04c60da437582e5039e001c0a4813b017602b40548039000e02ec054878d03221444020822b139600a403780b301020252015c011000e0064054808b011202fc799401185ca004400f83690dd60bac7c3803d0c0e00ac1c3848281a7272c30680e8818f27e44ed895102de2782062c0e3205901ce032807281230ecc04081e9098501960c1800c800b17bc002400b800e0684005404f8916013a025c0db012100de77a804b006e40b4055832100c9030e1f280ce80b3016415740958c1a3e1c620407586d21802022c0c3064900ee5968f5d15d1009621e84471601003e33b8cc4801b001c00682eb04e6007c0068045023a3e1c17582bf056e050c28d81410bf6183403180570049003600680950286146c00f800e804b39ec74a8db31d363a6409683e0801f404c0fa860d0282018c4f780c70259003609f811b022e00341b48431004900360a180950c1a007c062860f000e00ec17882e90cfe003411d864d0c9e003c0fe80748077050c28d8d830076031e5478a4106762c8a01dce8f1d3600ec74b40958286146c003801f1da2099c1bd80c7012a24b413982e505e2190c14a8093952e242c54a8aa91396024c5464095812a04bc2048eda818f04fc003901306d2046c08b80f30049031615f80c2803f001c00f40b19c3638147088e130162362205bc9311256247450088f880a30a3c02840b3818e056c07040b184321054225878080d3164403480c48127166406f4021952600840a8896e800b00140c883e6805b360c55a8a8f158a09dc016406180c2085a03cc4c3000a082a03bc1fb08c62ba448e822f03861f2c0c980b280e32cb4495898b15c6290c36a824f03260762031cb1d031e2c8a02cc4a10759014e620807880a301fc1154035876210840524019803232cc09740198922403400c8cb3038e181c038803504c603c465980070276014201ac4910c0e071c659801900e203c42528cb3000e01d200cc0f1094a126c65981c700a6034c29a858d00b203c42528cb3038e126c00c851709da263401a82dd0129014e00c84ed1966071c0d38093038e03c425280190a2e) (ReplayFast.packedGroup 3 0x38ac74682431cbe095401b400f800e000413982eb06f500160028001025d0016004802f00163e1c62089ee8003007c3078607001e17442e78003000e05240c8800100be041a000c007001e001400585d10b9e000c0a48f87005e06440008013008a0042009c20700050006003800f000a002c00b8607047617442e7800302923e1c01782ef002200c401182570a82004c0004011809e32642f9400f871a000a004c40f0011002e00f800b0812003c0028011000e0f02000c0e50001003e003892d1f4a1024005c00700b9000e00a80190352000c007806f0016007427a400f803206a400180071586007476180ae8017)) (q (ReplayFast.packedGroup 2 0x7c374808d00050006000800900160014000800704da095c208900521220b6406b400b800a0004003826d04b2095c139836906d60db45f68f8700160bc417282eb001a0a8403f805b0125001600080050013002409740058002001c002800f04da09cc1b4836b1f0e00bc00582eb05e20504520817f057a) (ReplayFast.packedGroup 0 0x18001000e1d6462780038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23667 : (runProg 6 (evenMask 217) (s23667,get4 s23667 0) p23667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h36 h42 h70 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23667 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z925,(R (R (R Z5292 u42 42) u84 84) u106 106),Z925,Z925⟩,⟨Z1935,Z6148,Z1935,Z1935⟩,⟨(R (R Z2883 u24 24) u54 54),Z7184,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4342 u42 42) u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1268,Z5509,Z1268,Z1268⟩,⟨Z2236,Z6278,Z2236,Z2236⟩,⟨Z3124,Z7702,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R Z5753 u36 36),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6548,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3351⟩,⟨⟨(R u70 Z714 70),(R (R Z5141 u42 42) u106 106),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5887,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2621 113),Z6737,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3946 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R Z5336 u86 86),Z986,Z986⟩,⟨Z2016,Z6190,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z7250 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4486 u42 42) u106 106),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1307,(R (R Z5566 u42 42) u106 106),Z1307,Z1307⟩,⟨(R u76 Z2278 76),Z6331,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3203 u54 54),(R Z7741 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),Z4855,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,(R (R (R Z5772 u36 36) u42 42) u106 106),Z1504,Z1504⟩,⟨(R Z2505 u104 104),Z6587,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3460⟩,⟨⟨(R u79 Z744 79),(R (R Z5176 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,Z5968,Z1798,Z1798⟩,⟨(R Z2672 u36 36),Z6775,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3699⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4164 u42 42) u106 106),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1075,(R (R (R (R Z5375 u36 36) u42 42) u86 86) u106 106),Z1075,Z1075⟩,⟨Z2046,Z6214,Z2046,Z2046⟩,⟨(R (R Z3016 u106 106) u126 126),Z7349,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4565 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1331,(R Z5662 u126 126),Z1331,Z1331⟩,⟨Z2338,Z6432,Z2338,Z2338⟩,(R u127 Z3257 127)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4886 u42 42) u106 106),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1529,(R (R Z5817 u42 42) u106 106),Z1529,Z1529⟩,⟨(R u113 Z2531 113),Z6620,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3538⟩,⟨⟨(R u15 Z766 15),(R Z5208 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1858,(R Z6004 u104 104),Z1858,Z1858⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6878,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4246 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1216 88),(R (R (R (R Z5402 u42 42) u86 86) u106 106) u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2133 u106 106),Z6250,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3079,(R Z7581 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4652 u42 42) u106 106),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u92 Z1421 92),(R Z5712 u36 36),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2363,Z6516,Z2363,Z2363⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z658 79),(R Z5080 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5843 u42 42) u106 106),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6670,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5258 u36 36) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,Z6110,Z1896,Z1896⟩,⟨(R u63 Z2814 63),Z7106,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R (R (R (R Z5297 u42 42) u84 84) u106 106) u126 126),Z940,Z940⟩,⟨(R u118 (R u70 Z1960 70) 118),Z6158,(R u118 (R u70 Z1960 70) 118),(R u118 (R u70 Z1960 70) 118)⟩,⟨(R u88 Z2892 88),(R Z7220 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4374,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1285,(R (R Z5535 u42 42) u106 106),Z1285,Z1285⟩,⟨Z2241,Z6290,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7711,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,Z4815,Z455,Z455⟩,⟨Z1490,(R Z5757 u36 36),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6556,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3392⟩,⟨⟨(R u15 Z726 15),(R Z5152 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1737 u42 42),Z5903,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2632 113),Z6753,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3665⟩⟩,⟨⟨⟨Z35,Z4006,Z35,Z35⟩,⟨Z1027,(R (R (R Z5345 u42 42) u86 86) u106 106),Z1027,Z1027⟩,⟨(R Z2025 u104 104),Z6196,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7273 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4510 u126 126),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R u92 Z1317 92),(R (R Z5570 u42 42) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u76 Z2288 76),Z6346,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3242 63),(R Z7781 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4863 u36 36),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1509,(R Z5783 u36 36),Z1509,Z1509⟩,⟨(R u49 Z2514 49),Z6598,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3489⟩,⟨⟨(R u79 Z748 79),(R (R Z5193 u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,Z5980,Z1809,Z1809⟩,⟨Z2687,Z6817,Z2687,Z2687⟩,Z3706⟩⟩,⟨⟨⟨Z88,(R Z4186 u126 126),Z88,Z88⟩,⟨Z1129,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z6219,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3025 63),(R Z7355 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4576 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R Z5679 u126 126),Z1341,Z1341⟩,⟨Z2343,Z6446,Z2343,Z2343⟩,(R u127 Z3261 127)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4899,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5821 u42 42) u106 106),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u113 Z2535 113),(R Z6632 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3557⟩,⟨⟨(R u79 Z786 79),(R Z5224 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1865 u104 104),Z6016,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2743 113),(R Z7046 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4262 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5417 u86 86) u126 126),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2191,Z6256,Z2191,Z2191⟩,⟨(R Z3094 u28 28),Z7587,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z4660 u42 42) u106 106),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R (R Z5716 u36 36) u126 126),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R Z2371 u42 42),Z6531,(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u127 Z3298 127)⟩,⟨⟨Z671,(R (R Z5087 u86 86) u126 126),Z671,Z671⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R Z5847 u42 42) u106 106),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6676,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3617⟩,⟨⟨Z875,(R (R Z5267 u84 84) u126 126),Z875,Z875⟩,⟨Z1906,Z6120,Z1906,Z1906⟩,⟨(R u63 Z2826 63),Z7125,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5315 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u118 (R u70 Z1970 70) 118),Z6168,(R u118 (R u70 Z1970 70) 118),(R u118 (R u70 Z1970 70) 118)⟩,⟨Z2912,Z7239,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R Z4418 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,(R Z5545 u36 36),Z1293,Z1293⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6310,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3165 127),Z7720,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4822,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1495,(R Z5763 u36 36),Z1495,Z1495⟩,⟨Z2477,Z6566,Z2477,Z2477⟩,Z3412⟩,⟨⟨(R u15 Z731 15),(R (R Z5158 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u106 106),Z5918,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2636 113),Z6763,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1048,Z1048⟩,⟨Z2032,Z6202,Z2032,Z2032⟩,⟨Z2976,Z7286,Z2976,Z2976⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R Z4528 u42 42) u106 106),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1323,(R (R Z5591 u42 42) u106 106),Z1323,Z1323⟩,⟨Z2303,Z6411,Z2303,Z2303⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z4867 u36 36) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1513,Z5794,Z1513,Z1513⟩,⟨(R u49 Z2518 49),Z6607,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3498⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1815,Z5991,Z1815,Z1815⟩,⟨(R Z2696 u84 84),(R Z6832 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4206 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),(R Z5386 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2104 u42 42),Z6224,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3050 127),(R Z7380 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4604,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1366 u28 28),(R (R Z5689 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2348,Z6496,Z2348,Z2348⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5063 u36 36) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5828,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6643 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1870 u104 104),Z6026,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u118 Z2791 118),Z7057,(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4274 u36 36) u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5424 u42 42) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2214,Z6264,Z2214,Z2214⟩,⟨(R u92 Z3107 92),(R Z7617 u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u1 Z415 1),Z4676,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u76 Z1439 76) 92),(R (R Z5733 u42 42) u106 106),(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨Z2389,Z6536,Z2389,Z2389⟩,Z3317⟩,⟨⟨(R Z695 u6 6),(R (R Z5108 u42 42) u106 106),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5851 u42 42) u106 106) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2576 113),Z6692,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3632⟩,⟨⟨Z888,(R (R Z5272 u36 36) u84 84),Z888,Z888⟩,⟨Z1919,Z6131,Z1919,Z1919⟩,⟨(R u127 Z2841 127),(R Z7157 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5327 u86 86),Z969,Z969⟩,⟨Z1989,Z6175,Z1989,Z1989⟩,⟨(R u113 Z2940 113),Z7244,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4444 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R (R Z5550 u36 36) u126 126),Z1297,Z1297⟩,⟨Z2274,Z6316,Z2274,Z2274⟩,⟨Z3196,Z7727,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z488 76),(R Z4839 u36 36),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1500,(R (R (R Z5768 u36 36) u42 42) u106 106),Z1500,Z1500⟩,⟨(R Z2501 u104 104),Z6572,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3425⟩,⟨⟨(R u15 Z739 15),(R (R Z5172 u42 42) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1787 u36 36),Z5962,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2665,Z6771,Z2665,Z2665⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4146,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5366 u42 42) u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2039,(R Z6208 u104 104),Z2039,Z2039⟩,⟨(R (R Z3012 u106 106) u126 126),Z7321,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4550 u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u92 Z1327 92),(R (R Z5633 u42 42) u106 106),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2319,Z6419,Z2319,Z2319⟩,(R u127 Z3253 127)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4881,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1517,(R (R (R Z5801 u42 42) u106 106) u126 126),Z1517,Z1517⟩,⟨(R u113 Z2527 113),Z6615,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3524⟩,⟨⟨(R u79 Z757 79),(R (R Z5203 u84 84) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨Z2700,Z6840,Z2700,Z2700⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4228 u42 42) u84 84) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2109,Z6234,Z2109,Z2109⟩,⟨(R u127 Z3062 127),Z7422,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z371,(R (R Z4624 u42 42) u106 106),Z371,Z371⟩,⟨(R u92 Z1375 92),Z5698,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2356,Z6503,Z2356,Z2356⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z647 79),(R Z5074 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5839 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z6659,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5234 u84 84) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1891,Z6103,Z1891,Z1891⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z7096,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,Z3767⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4298 u86 86),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1248,(R Z5465 u36 36),Z1248,Z1248⟩,⟨Z2219,Z6271,Z2219,Z2219⟩,⟨(R u92 Z3115 92),(R Z7690 u104 104),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4758 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R (R (R Z5737 u42 42) u106 106) u126 126),Z1470,Z1470⟩,⟨(R (R Z2400 u106 106) u126 126),(R Z6542 u104 104),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,Z3325⟩,⟨⟨(R u70 Z706 70),(R Z5128 u36 36),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5856 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),Z6707,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3639⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5276 u36 36) u84 84) u126 126),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1924,Z6139,Z1924,Z1924⟩,⟨Z2855,Z7175,Z2855,Z2855⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R (R Z5293 u42 42) u84 84) u106 106),Z926,Z926⟩,⟨(R u70 Z1957 70),Z6154,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R Z2884 u24 24),Z7187,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4343 u42 42) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1273,(R Z5511 u36 36),Z1273,Z1273⟩,⟨Z2237,Z6280,Z2237,Z2237⟩,⟨(R u63 Z3127 63),(R Z7705 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4789 u36 36) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R (R (R Z5754 u36 36) u42 42) u106 106),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6551,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3352⟩,⟨⟨(R u70 Z715 70),(R Z5147 u126 126),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5890,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2622 113),Z6747,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3978,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5339 u86 86) u126 126),Z1023,Z1023⟩,⟨Z2019,Z6192,Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z7252,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4488 u42 42) u106 106),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1308,(R (R Z5567 u42 42) u106 106),Z1308,Z1308⟩,⟨Z2285,Z6332,Z2285,Z2285⟩,⟨(R u63 Z3235 63),(R Z7751 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4859 u36 36),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1505,(R (R (R (R Z5773 u36 36) u42 42) u106 106) u126 126),Z1505,Z1505⟩,⟨(R u49 Z2509 49),Z6588,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3463⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5177 u42 42) u106 106) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,Z5970,Z1799,Z1799⟩,⟨(R Z2673 u36 36),Z6778,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4170,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1081,(R (R Z5378 u36 36) u86 86),Z1081,Z1081⟩,⟨Z2050,Z6215,Z2050,Z2050⟩,⟨(R (R Z3017 u106 106) u126 126),Z7350,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4568 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1332,(R Z5664 u36 36),Z1332,Z1332⟩,⟨Z2340,Z6436,Z2340,Z2340⟩,(R u127 Z3258 127)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z4887 u42 42) u106 106),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1532,(R (R Z5818 u42 42) u106 106),Z1532,Z1532⟩,⟨(R u113 Z2532 113),Z6626,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3539⟩,⟨⟨(R u15 Z767 15),(R (R Z5212 u36 36) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1859,Z6008,Z1859,Z1859⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7037,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4247 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1217 88),(R Z5404 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2134 u106 106),Z6252,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,Z7583,Z3082,Z3082⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4654 u42 42) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R Z5713 u36 36),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z2364,Z6520,Z2364,Z2364⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1629 u28 28),(R (R Z5844 u42 42) u106 106),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2569 113),Z6671,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z6111,Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R Z7121 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5301 u84 84),Z941,Z941⟩,⟨(R u118 Z1967 118),Z6160,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2896 118),Z7222,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4384 u36 36),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1286,(R Z5541 u126 126),Z1286,Z1286⟩,⟨Z2242,Z6291,Z2242,Z2242⟩,⟨(R u127 Z3162 127),(R Z7714 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z4816 u36 36),Z459,Z459⟩,⟨Z1492,(R Z5758 u36 36),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6558,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3395⟩,⟨⟨(R u15 Z727 15),(R Z5153 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1759 u106 106),Z5911,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2633 113),(R Z6757 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4012 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,(R Z5348 u86 86),Z1031,Z1031⟩,⟨(R Z2027 u104 104),Z6198,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z7275 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u70 Z295 70),(R Z4514 u36 36),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u92 Z1318 92),(R (R (R Z5571 u42 42) u106 106) u126 126),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R Z2289 u106 106),Z6348,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3244 63),(R Z7802 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4864 u36 36),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1510,(R Z5784 u36 36),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6599,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3493⟩,⟨⟨(R u79 Z749 79),(R (R Z5194 u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1812,Z5986,Z1812,Z1812⟩,⟨Z2690,Z6829,Z2690,Z2690⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4190 u84 84) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,(R Z5382 u86 86),Z1142,Z1142⟩,⟨(R Z2055 u36 36),Z6220,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3037 63),Z7357,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4580 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,Z5683,Z1356,Z1356⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,(R u127 Z3263 127)⟩,⟨⟨(R u76 Z613 76),(R (R Z5057 u84 84) u86 86),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R (R Z5822 u42 42) u106 106) u126 126),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2536 113),(R Z6636 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3560⟩,⟨⟨(R u79 Z788 79),(R (R Z5225 u36 36) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1866 u104 104),Z6018,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2744 113),Z7048,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3759⟩⟩,⟨⟨⟨Z139,(R Z4266 u86 86),Z139,Z139⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5418,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2193,Z6259,Z2193,Z2193⟩,⟨(R Z3096 u28 28),Z7596,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4664 u42 42) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R Z5724 u126 126),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨Z2376,Z6532,Z2376,Z2376⟩,(R u127 Z3299 127)⟩,⟨⟨Z690,(R (R Z5095 u42 42) u106 106),Z690,Z690⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R Z5848 u42 42) u106 106),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6687,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3618⟩,⟨⟨Z877,(R (R Z5268 u36 36) u84 84),Z877,Z877⟩,⟨Z1911,Z6126,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z7127,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z965 u84 84),(R (R Z5317 u36 36) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1977,Z6170,Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z7240,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1294,(R Z5546 u36 36),Z1294,Z1294⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6311,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3166 127),Z7722,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4823,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1496,(R Z5764 u36 36),Z1496,Z1496⟩,⟨Z2478,Z6567,Z2478,Z2478⟩,Z3417⟩,⟨⟨(R u15 Z732 15),Z5161,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,Z5951,Z1765,Z1765⟩,⟨Z2645,Z6766,Z2645,Z2645⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4046 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R Z5359 u86 86),Z1049,Z1049⟩,⟨Z2033,Z6203,Z2033,Z2033⟩,⟨Z2978,Z7287,Z2978,Z2978⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4534,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1324,(R (R Z5601 u42 42) u106 106),Z1324,Z1324⟩,⟨Z2304,Z6412,Z2304,Z2304⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z557 79),Z4870,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,(R (R Z5796 u42 42) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2524 49),Z6608,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩,⟨⟨(R u79 Z753 79),(R (R Z5199 u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z5992,Z1817,Z1817⟩,⟨(R Z2697 u84 84),Z6835,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4214 u36 36) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1158 88),(R (R Z5389 u86 86) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2105 u42 42),Z6230,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),Z7389,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z349,Z4606,Z349,Z349⟩,⟨(R u92 Z1369 92),(R (R (R Z5692 u42 42) u106 106) u126 126),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2350,Z6498,Z2350,Z2350⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5833,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z6644 u104 104),Z2541,Z2541⟩,Z3577⟩,⟨⟨(R u79 Z793 79),(R Z5229 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z6027,Z1871,Z1871⟩,⟨(R (R u118 Z2800 118) u126 126),(R Z7061 u104 104),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,Z3763⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4276 u36 36) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5436 u42 42) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2215,(R Z6266 u104 104),Z2215,Z2215⟩,⟨(R u92 Z3110 92),Z7629,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u1 Z421 1),Z4694,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R (R Z5734 u42 42) u106 106),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6538,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3318⟩,⟨⟨(R u70 Z702 70),(R Z5114 u126 126),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5852 u42 42) u106 106) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2577 113),Z6699,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3633⟩,⟨⟨Z889,(R (R Z5273 u36 36) u84 84),Z889,Z889⟩,⟨Z1920,Z6132,Z1920,Z1920⟩,⟨(R u127 Z2846 127),Z7164,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z5329 u86 86),Z973,Z973⟩,⟨Z2001,Z6176,Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z7245,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z275 70),Z4454,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1298,(R (R Z5559 u42 42) u106 106),Z1298,Z1298⟩,⟨(R u76 Z2275 76),Z6319,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3199 u54 54),Z7729,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4842 u42 42) u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1501,(R (R (R Z5769 u36 36) u42 42) u106 106),Z1501,Z1501⟩,⟨(R Z2502 u104 104),(R Z6576 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3452⟩,⟨⟨(R u15 Z741 15),(R (R Z5173 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),Z5963,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6772 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4150 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),(R (R Z5372 u86 86) u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,Z6210,Z2040,Z2040⟩,⟨(R Z3013 u126 126),Z7331,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4554 u36 36),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 Z1328 92),(R Z5653 u36 36),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2326,Z6420,Z2326,Z2326⟩,(R u127 Z3254 127)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R (R Z4883 u42 42) u106 106),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1518,Z5803,Z1518,Z1518⟩,⟨(R u113 Z2528 113),Z6616,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3528⟩,⟨⟨(R u15 Z760 15),(R (R Z5204 u84 84) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1852,Z5999,Z1852,Z1852⟩,⟨(R u49 Z2719 49),(R Z6864 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4234 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5398 u42 42) u86 86) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,Z6236,Z2121,Z2121⟩,⟨(R u127 Z3063 127),Z7440,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4628,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u92 Z1376 92),(R Z5708 u36 36),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2357,Z6504,Z2357,Z2357⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z648 79),(R Z5077 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5840 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6660,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5248 u36 36) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1892,Z6104,Z1892,Z1892⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z7100 u104 104),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,Z3771⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4306 u86 86),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1259,(R (R (R Z5466 u36 36) u42 42) u106 106),Z1259,Z1259⟩,⟨Z2223,Z6272,Z2223,Z2223⟩,⟨(R u92 Z3116 92),Z7693,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4761 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,Z5738,Z1471,Z1471⟩,⟨Z2401,(R Z6544 u104 104),Z2401,Z2401⟩,Z3326⟩,⟨⟨(R u70 Z708 70),(R (R Z5131 u42 42) u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5859 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6708,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩,⟨⟨(R Z915 u86 86),(R Z5277 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1925,Z6140,Z1925,Z1925⟩,⟨Z2859,Z7177,Z2859,Z2859⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,(R (R (R Z5294 u42 42) u84 84) u106 106),Z934,Z934⟩,⟨(R u118 Z1958 118),Z6155,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2886 118),Z7191,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z194,(R (R Z4344 u42 42) u106 106),Z194,Z194⟩,⟨Z1282,(R (R Z5525 u42 42) u106 106),Z1282,Z1282⟩,⟨Z2238,Z6282,Z2238,Z2238⟩,⟨(R u63 Z3128 63),Z7708,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4792 u42 42) u86 86) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R Z5755 u36 36),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6552,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3357⟩,⟨⟨(R u70 Z717 70),(R Z5149 u36 36),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1735 u36 36),Z5895,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2623 113),Z6748,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R Z5340 u86 86),Z1025,Z1025⟩,⟨Z2022,Z6194,Z2022,Z2022⟩,⟨(R u113 Z2955 113),Z7254,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z288 70),Z4494,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u92 Z1315 92),(R (R Z5568 u42 42) u106 106),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u76 Z2286 76),Z6336,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3239 63),Z7760,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4860 u36 36),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1507,(R Z5774 u36 36),Z1507,Z1507⟩,⟨(R u49 Z2511 49),Z6590,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465⟩,⟨⟨(R u79 Z746 79),Z5178,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1801,Z5972,Z1801,Z1801⟩,⟨Z2678,Z6782,Z2678,Z2678⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4174,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u54 54),(R (R Z5379 u36 36) u86 86),(R (R (R Z1100 u6 6) u24 24) u54 54),(R (R (R Z1100 u6 6) u24 24) u54 54)⟩,⟨(R Z2051 u36 36),Z6216,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z3018,Z7352,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),(R Z4570 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1334,(R (R (R Z5665 u36 36) u42 42) u106 106),Z1334,Z1334⟩,⟨Z2341,Z6438,Z2341,Z2341⟩,(R u127 Z3259 127)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R (R Z4888 u42 42) u106 106) u126 126),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1538,(R (R Z5819 u42 42) u106 106),Z1538,Z1538⟩,⟨(R u113 Z2533 113),Z6627,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3540⟩,⟨⟨(R u15 Z768 15),(R Z5222 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1860,Z6012,Z1860,Z1860⟩,⟨(R u113 Z2738 113),Z7040,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4250 u84 84) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1218 88),(R (R Z5411 u86 86) u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2135,Z6254,Z2135,Z2135⟩,⟨Z3085,Z7584,Z3085,Z3085⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4656 u42 42) u106 106),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R Z5714 u36 36),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R Z2369 u42 42),Z6522,(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z660 79),(R Z5083 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R (R Z5845 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),Z6672,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1899,Z6112,Z1899,Z1899⟩,⟨(R u63 Z2820 63),Z7123,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R Z5305 u84 84),Z960,Z960⟩,⟨(R u70 Z1968 70),Z6166,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7224,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4396 u42 42) u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1287,(R Z5543 u36 36),Z1287,Z1287⟩,⟨Z2248,Z6292,Z2248,Z2248⟩,⟨(R u127 Z3163 127),(R Z7715 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4818,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1493,(R (R (R Z5761 u36 36) u42 42) u106 106),Z1493,Z1493⟩,⟨Z2465,Z6559,Z2465,Z2465⟩,Z3397⟩,⟨⟨(R u15 Z728 15),(R Z5154 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1761,Z5914,Z1761,Z1761⟩,⟨(R u113 Z2634 113),Z6759,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4022 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5353 u36 36) u86 86),Z1032,Z1032⟩,⟨(R Z2028 u104 104),Z6199,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,(R Z7277 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4522,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1320,Z5577,Z1320,Z1320⟩,⟨Z2295,Z6406,Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z7824 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4865 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1511,(R (R Z5785 u36 36) u126 126),Z1511,Z1511⟩,⟨(R u49 Z2516 49),Z6600,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3495⟩,⟨⟨(R u79 Z750 79),(R (R Z5196 u84 84) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,Z5988,Z1813,Z1813⟩,⟨Z2694,Z6830,Z2694,Z2694⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4198 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5383 u42 42) u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z6222,Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z7359,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4586 u36 36) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1363 u28 28),(R (R Z5687 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2345,Z6494,Z2345,Z2345⟩,Z3264⟩,⟨⟨Z618,(R Z5059 u84 84),Z618,Z618⟩,⟨(R (R Z1552 u86 86) u126 126),Z5823,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2537 113),(R Z6640 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3561⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5226 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1867 u104 104),Z6019,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2745 113),Z7050,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3760⟩⟩,⟨⟨⟨Z141,(R Z4267 u86 86),Z141,Z141⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5419,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2209,Z6260,Z2209,Z2209⟩,⟨(R u92 Z3101 92),Z7604,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z406,(R (R Z4668 u42 42) u106 106),Z406,Z406⟩,⟨(R u92 Z1433 92),(R (R Z5725 u42 42) u106 106),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2378,Z6534,Z2378,Z2378⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z692 u6 6),Z5104,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R (R (R Z5849 u42 42) u106 106) u126 126),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6688,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3619⟩,⟨⟨Z886,(R (R Z5269 u36 36) u84 84),Z886,Z886⟩,⟨Z1912,Z6128,Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z7132,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5320 u42 42) u86 86) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1978,Z6172,Z1978,Z1978⟩,⟨(R u49 Z2921 49),(R Z7241 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4426,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R Z5547 u36 36),Z1295,Z1295⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6312,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R Z3175 u126 126),Z7723,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4825 u126 126),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1497,(R Z5765 u36 36),Z1497,Z1497⟩,⟨Z2479,Z6568,Z2479,Z2479⟩,Z3418⟩,⟨⟨(R u15 Z734 15),(R (R Z5165 u42 42) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,Z5958,Z1782,Z1782⟩,⟨Z2647,Z6768,Z2647,Z2647⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4122 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1063,(R (R Z5362 u86 86) u126 126),Z1063,Z1063⟩,⟨Z2034,Z6204,Z2034,Z2034⟩,⟨(R Z2989 u42 42),Z7291,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z300,Z4538,Z300,Z300⟩,⟨(R u92 Z1325 92),(R (R (R Z5610 u36 36) u42 42) u106 106),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2317,Z6414,Z2317,Z2317⟩,(R u127 Z3251 127)⟩,⟨⟨(R u76 Z593 76),(R (R Z4876 u42 42) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1515,(R (R Z5797 u42 42) u106 106),Z1515,Z1515⟩,⟨(R u113 Z2525 113),Z6611,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨(R u79 Z754 79),(R (R Z5200 u84 84) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1846,Z5994,Z1846,Z1846⟩,⟨(R Z2698 u84 84),Z6836,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4216 u36 36) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1159 88),(R (R (R Z5390 u42 42) u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2107 u42 42),Z6231,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),Z7392,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R (R Z4621 u42 42) u106 106),Z353,Z353⟩,⟨(R u92 Z1370 92),Z5693,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2351,Z6499,Z2351,Z2351⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z645 79),(R Z5069 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5834 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6652 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3578⟩,⟨⟨(R u79 Z794 79),(R Z5230 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1873,Z6028,Z1873,Z1873⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z7063,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z4286 u42 42) u86 86) u106 106),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1235,(R (R Z5447 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2217,(R Z6268 u104 104),Z2217,Z2217⟩,⟨(R u92 Z3112 92),Z7631,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4718 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R (R Z5735 u42 42) u106 106),Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u126 126),Z6539,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3320⟩,⟨⟨Z703,(R (R Z5120 u42 42) u106 106),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5853,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6700,Z2594,Z2594⟩,Z3635⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5274 u36 36) u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1922,Z6136,Z1922,Z1922⟩,⟨(R u127 Z2849 127),Z7166,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R (R Z5330 u36 36) u86 86),Z974,Z974⟩,⟨Z2003,Z6182,Z2003,Z2003⟩,⟨(R u113 Z2946 113),Z7247,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z277 70),Z4470,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1305,Z5562,Z1305,Z1305⟩,⟨Z2276,Z6320,Z2276,Z2276⟩,⟨Z3200,Z7731,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z497 76),(R Z4849 u36 36),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1502,(R (R (R Z5770 u36 36) u42 42) u106 106),Z1502,Z1502⟩,⟨Z2503,Z6580,Z2503,Z2503⟩,Z3456⟩,⟨⟨(R u79 Z742 79),(R (R Z5174 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),Z5964,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),Z6773,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1072 u86 86),(R (R Z5373 u36 36) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2044,Z6211,Z2044,Z2044⟩,⟨(R (R Z3014 u106 106) u126 126),Z7343,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4560 u36 36),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 Z1329 92),Z5654,(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2327,(R Z6424 u104 104),Z2327,Z2327⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z602 76),(R (R Z4884 u42 42) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1519,Z5807,Z1519,Z1519⟩,⟨(R u113 Z2529 113),Z6618,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3531⟩,⟨⟨(R u15 Z761 15),(R (R Z5206 u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1853,Z6000,Z1853,Z1853⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6866 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4238 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1171,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1171,Z1171⟩,⟨(R Z2130 u106 106),Z6242,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z7441,Z3068,Z3068⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z4634,(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨(R u92 Z1377 92),(R Z5709 u36 36),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2358,(R Z6508 u104 104),Z2358,Z2358⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z5078 u36 36) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5841 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6663,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,Z6106,Z1893,Z1893⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z7102,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,Z3773⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4310 u86 86) u126 126),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1260,(R (R Z5489 u42 42) u106 106),Z1260,Z1260⟩,⟨Z2229,Z6275,Z2229,Z2229⟩,⟨(R u92 Z3117 92),Z7694,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4768 u84 84) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,Z5743,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6546,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3327⟩,⟨⟨(R u70 Z711 70),(R Z5137 u126 126),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5882,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6731,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3642⟩,⟨⟨Z917,(R (R (R Z5278 u42 42) u84 84) u106 106),Z917,Z917⟩,⟨Z1926,(R Z6144 u104 104),Z1926,Z1926⟩,⟨(R Z2880 u54 54),(R Z7181 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z939,(R (R (R Z5296 u42 42) u84 84) u106 106),Z939,Z939⟩,⟨(R u70 Z1959 70),Z6156,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7216,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z4370,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1283,(R Z5532 u36 36),Z1283,Z1283⟩,⟨Z2240,Z6284,Z2240,Z2240⟩,⟨(R u63 Z3136 63),Z7709,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4806 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1483,(R Z5756 u36 36),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6555,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3359⟩,⟨⟨Z720,(R (R (R Z5150 u36 36) u42 42) u106 106),Z720,Z720⟩,⟨(R (R Z1736 u36 36) u42 42),Z5902,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2624 113),Z6751,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4002,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1026,(R (R Z5342 u36 36) u86 86),Z1026,Z1026⟩,⟨(R Z2024 u104 104),Z6195,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z7256,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u70 Z291 70),Z4498,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R u92 Z1316 92),(R (R Z5569 u42 42) u106 106),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u76 Z2287 76),Z6338,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3241 63),Z7767,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4861 u36 36) u42 42) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1508,(R Z5779 u36 36),Z1508,Z1508⟩,⟨(R u49 Z2512 49),Z6592,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3488⟩,⟨⟨(R u79 Z747 79),(R Z5186 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨Z2684,Z6807,Z2684,Z2684⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4178,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1102 u6 6) u24 24) u54 54),(R (R Z5380 u36 36) u86 86),(R (R (R Z1102 u6 6) u24 24) u54 54),(R (R (R Z1102 u6 6) u24 24) u54 54)⟩,⟨(R Z2052 u36 36),Z6218,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3024 63),Z7354,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4574 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1339,(R (R Z5671 u36 36) u126 126),Z1339,Z1339⟩,⟨Z2342,Z6440,Z2342,Z2342⟩,(R u127 Z3260 127)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4890,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R Z1547 u86 86),(R (R Z5820 u42 42) u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2534 113),Z6628,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3553⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5223 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1864,Z6015,Z1864,Z1864⟩,⟨(R u113 Z2739 113),Z7042,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4258 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R (R Z5414 u86 86) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2189,Z6255,Z2189,Z2189⟩,⟨Z3088,Z7585,Z3088,Z3088⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z4658 u42 42) u106 106),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R u92 Z1427 92),(R Z5715 u36 36),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2370 u42 42),Z6530,(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u127 Z3297 127)⟩,⟨⟨Z669,(R Z5084 u86 86),Z669,Z669⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z5846 u42 42) u106 106) u126 126),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2571 113),Z6675,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3616⟩,⟨⟨Z864,(R Z5266 u84 84),Z864,Z864⟩,⟨Z1901,Z6118,Z1901,Z1901⟩,⟨(R u63 Z2823 63),Z7124,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z5308 u84 84),Z961,Z961⟩,⟨(R u118 (R u70 Z1969 70) 118),Z6167,(R u118 (R u70 Z1969 70) 118),(R u118 (R u70 Z1969 70) 118)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7226,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4406,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1288,(R (R (R Z5544 u36 36) u42 42) u106 106),Z1288,Z1288⟩,⟨(R (R Z2263 u36 36) u42 42),Z6298,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z7717 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4819 u42 42) u106 106),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1494,(R Z5762 u36 36),Z1494,Z1494⟩,⟨Z2475,Z6560,Z2475,Z2475⟩,Z3399⟩,⟨⟨(R u15 Z730 15),(R (R Z5156 u36 36) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u106 106),Z5915,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2635 113),Z6760,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4024 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5354 u86 86),Z1046,Z1046⟩,⟨Z2029,Z6200,Z2029,Z2029⟩,⟨Z2966,Z7284,Z2966,Z2966⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z4526 u42 42) u106 106),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1322,Z5581,Z1322,Z1322⟩,⟨Z2300,Z6410,Z2300,Z2300⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z555 79),(R Z4866 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1512,Z5790,Z1512,Z1512⟩,⟨(R u49 Z2517 49),(R Z6604 u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3496⟩,⟨⟨(R u79 Z751 79),(R (R Z5197 u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,Z5990,Z1814,Z1814⟩,⟨(R Z2695 u84 84),Z6831,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4202 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R Z5384 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2095,Z6223,Z2095,Z2095⟩,⟨(R u127 Z3049 127),(R Z7378 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4596 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1364 u28 28),(R (R Z5688 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,Z6495,Z2347,Z2347⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z621 15),(R Z5062 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5824,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6642 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3572⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5227 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1869 u104 104),Z6020,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u118 Z2782 118),Z7052,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3761⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4270 u86 86),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5421 u36 36),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2212,Z6262,Z2212,Z2212⟩,⟨(R u92 Z3106 92),Z7611,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4672 u42 42) u106 106) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u76 Z1436 76) 92),(R (R Z5732 u42 42) u106 106),(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨Z2383,Z6535,Z2383,Z2383⟩,(R Z3316 u126 126)⟩,⟨⟨Z694,(R Z5105 u36 36),Z694,Z694⟩,⟨Z1659,(R (R Z5850 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z6691,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3620⟩,⟨⟨Z887,(R (R (R (R Z5270 u36 36) u42 42) u84 84) u106 106),Z887,Z887⟩,⟨Z1918,Z6130,Z1918,Z1918⟩,⟨(R u127 Z2840 127),(R Z7155 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z5323 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1983,Z6174,Z1983,Z1983⟩,⟨(R u49 Z2932 49),Z7243,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4432 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,(R Z5548 u36 36),Z1296,Z1296⟩,⟨Z2273,Z6315,Z2273,Z2273⟩,⟨Z3184,Z7726,Z3184,Z3184⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4831 u42 42) u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1499,(R Z5766 u36 36),Z1499,Z1499⟩,⟨Z2492,Z6571,Z2492,Z2492⟩,Z3420⟩,⟨⟨(R u15 Z737 15),Z5167,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1786 u36 36),Z5960,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2656,Z6769,Z2656,Z2656⟩,Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4142,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1064,(R (R Z5363 u36 36) u86 86),Z1064,Z1064⟩,⟨Z2038,(R Z6206 u104 104),Z2038,Z2038⟩,⟨(R Z2990 u42 42),Z7296,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z4542,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 Z1326 92),(R (R Z5625 u42 42) u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2318,Z6416,Z2318,Z2318⟩,(R u127 Z3252 127)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4877,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1516,(R (R Z5798 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6612,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3521⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1847,Z5996,Z1847,Z1847⟩,⟨(R Z2699 u84 84),Z6838,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4226 u42 42) u84 84) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),(R Z5393 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2108 u42 42),Z6232,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),Z7412,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z360,(R (R Z4622 u42 42) u106 106),Z360,Z360⟩,⟨(R u92 Z1371 92),Z5694,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2352,Z6500,Z2352,Z2352⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5072 u84 84) u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5838 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),Z6656,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,Z6102,Z1885,Z1885⟩,⟨(R u118 (R Z2802 u86 86) 118),Z7065,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R (R Z4288 u42 42) u86 86) u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1236,(R (R Z5457 u42 42) u106 106),Z1236,Z1236⟩,⟨Z2218,Z6270,Z2218,Z2218⟩,⟨(R u92 Z3113 92),Z7689,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4754,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R (R Z5736 u42 42) u106 106),Z1452,Z1452⟩,⟨(R (R Z2399 u106 106) u126 126),Z6540,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,Z3324⟩,⟨⟨(R u70 Z705 70),Z5127,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5855,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),Z6706,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3637⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5275 u36 36) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1923,Z6138,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z7171,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R (R (R Z5333 u42 42) u86 86) u106 106),Z980,Z980⟩,⟨Z2015,Z6184,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z7249,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z282 70),Z4482,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1306,Z5563,Z1306,Z1306⟩,⟨(R u76 Z2277 76),Z6327,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3201 u54 54),(R Z7734 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4852 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1503,(R (R (R Z5771 u36 36) u42 42) u106 106),Z1503,Z1503⟩,⟨(R Z2504 u104 104),Z6584,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3458⟩,⟨⟨(R u79 Z743 79),(R (R Z5175 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,Z5966,Z1796,Z1796⟩,⟨(R Z2671 u36 36),Z6774,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3697⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4162 u42 42) u106 106),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1074 u86 86),(R (R Z5374 u36 36) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2045,Z6212,Z2045,Z2045⟩,⟨(R Z3015 u106 106),(R Z7346 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4564 u36 36) u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 Z1330 92),(R (R Z5656 u42 42) u106 106),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2330,Z6428,Z2330,Z2330⟩,(R u127 Z3256 127)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z4885 u42 42) u106 106),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1520,(R Z5813 u126 126),Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z6619,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3536⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5207 u84 84) u86 86) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1854,(R Z6002 u104 104),Z1854,Z1854⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6875,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4244 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R (R (R Z5401 u42 42) u86 86) u106 106),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6244,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z7471 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z378 u24 24),Z4636,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1393,(R (R (R Z5710 u36 36) u42 42) u106 106),Z1393,Z1393⟩,⟨Z2362,Z6512,Z2362,Z2362⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z657 79),(R Z5079 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5842 u42 42) u106 106) u126 126),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2551 49),Z6664,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1894,Z6108,Z1894,Z1894⟩,⟨Z2806,Z7104,Z2806,Z2806⟩,Z3774⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4332 u36 36),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1262,(R (R (R Z5493 u42 42) u106 106) u126 126),Z1262,Z1262⟩,⟨Z2230,Z6276,Z2230,Z2230⟩,⟨Z3118,Z7696,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4774 u36 36) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R Z5749 u126 126),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6547,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3328⟩,⟨⟨(R u70 Z712 70),(R Z5138 u36 36),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5886,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6735,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3644⟩,⟨⟨Z922,(R (R (R Z5285 u42 42) u84 84) u106 106),Z922,Z922⟩,⟨Z1929,Z6147,Z1929,Z1929⟩,⟨(R (R Z2881 u24 24) u54 54),Z7183,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23667 ok23667)
