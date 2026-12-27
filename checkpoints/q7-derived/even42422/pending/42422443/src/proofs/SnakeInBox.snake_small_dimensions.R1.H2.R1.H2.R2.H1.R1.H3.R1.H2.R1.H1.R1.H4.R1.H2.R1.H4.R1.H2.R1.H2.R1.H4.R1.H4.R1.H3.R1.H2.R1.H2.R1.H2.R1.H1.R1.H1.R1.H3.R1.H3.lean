import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s29564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 1269903) (lf 12214255640) (lf 1269903) (lf 1269903)) (node (lf 15906463941) (lf 882810539720867852) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930661) (lf 129751768203276) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 95668786282536) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929188018558074372242) (lf 122610042732580) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 1044942872669356068) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 11274838056) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 8265105209906579554348) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765696389844703002650) (lf 107764957872184) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846119099) (lf 111063828348996) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945346069) (lf 16107044931) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 123159127523406) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1044950569250971730) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 4362346513) (lf 16912449560) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 1062972117002059788) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 9002758786880050085908) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (node (lf 134704738771155) (lf 11409285162) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549861) (lf 127554489745446) (lf 16980549861) (lf 16980549861))) (node (node (lf 936836693155217544) (lf 11677319203) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1998996) (lf 105565330604086) (lf 1998996) (lf 1998996)) (node (lf 1794205) (lf 114355585286204) (lf 1794205) (lf 1794205)) (node (lf 1153060609606975724) (lf 129755928952906) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6107144219) (lf 1135030262339436640) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 138553498501216) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 7674512142180183867400) (lf 15906676933) (lf 15906676933)) (lf 3326229))) (node (node (node (lf 4630814725) (lf 3178841) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 8264916049926136627228) (lf 1466531) (lf 1466531)) (node (lf 53331750412305) (lf 891794096455729172) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 7748515297854340235284) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 94568939094040) (lf 86321394720907) (lf 86321394720907)) (node (lf 59927477723179) (lf 95669054717996) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416725) (lf 13154115652) (lf 16443416725) (lf 16443416725)) (node (lf 2023607) (lf 127554758180906) (lf 2023607) (lf 2023607))) (node (node (lf 14161436819) (lf 981884785264377910) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 9298239977124063477814) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 972885284470063172) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 134156257230956) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 7822239221555506102288) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 122604673597448) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 127552476479496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 9298023790048298139676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 12818251812) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 13959299108) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973575) (lf 864780749122306076) (lf 1140973575) (lf 1140973575)) (node (lf 61026049810471) (lf 7600923344060025405484) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 15570108511) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135256306680024) (lf 13959299128) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14295408773) (lf 12885450816) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 117660629778496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942187) (lf 1062972120894373958) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 936859778536783932) (lf 17249050817) (lf 17249050817))) (node (node (lf 270363) (lf 864783491727163416) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 972882532000006152) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 7231790286609372577804) (lf 1925227) (lf 1925227)) (lf 3457327)))) (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 1564823) (lf 12482723864) (lf 1564823) (lf 1564823)) (node (lf 15906463885) (lf 1004411577950584844) (lf 15906463885) (lf 15906463885)) (node (lf 16175177963) (lf 909804095509299212) (lf 16175177963) (lf 16175177963))) (node (node (lf 92368171745412) (lf 3178869) (lf 92368171745412) (lf 92368171745412)) (node (lf 127554691580040) (lf 9297978760649094119464) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972369477) (lf 129757338239012) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 972891874627551268) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512712200) (lf 1008913530189774888) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12550824083) (lf 100067235512366) (lf 12550824083) (lf 12550824083)) (node (lf 16846119115) (lf 122609505796152) (lf 16846119115) (lf 16846119115)) (node (lf 14020102025499227619436) (lf 127556503011396) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48929945329673) (lf 954876383787122766) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564855) (lf 119860995244116) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1099000918718709842) (lf 7047258181) (lf 7047258181)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 12953329821) (lf 1135023662652096536) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929432590) (lf 81370236092436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 107762072190996) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 1597475) (lf 13624369291) (lf 13624369291)) (node (lf 129204361715851) (lf 7896161319033439420456) (lf 129204361715851) (lf 129204361715851)) (node (lf 14295916693) (lf 882810541734133802) (lf 14295916693) (lf 14295916693)) (node (lf 2007269) (lf 1062940778772791334) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 927848737299611694) (lf 5570224147) (lf 5570224147)) (node (lf 65424633258007) (lf 116560447045686) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980385949) (lf 127550328922172) (lf 16980385949) (lf 16980385949)) (node (lf 1007727) (lf 127557308317776) (lf 1007727) (lf 1007727))) (node (node (lf 6107127819) (lf 864770297587499024) (lf 6107127819) (lf 6107127819)) (node (lf 680003) (lf 9298167932724164952142) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 74770549080072) (lf 7047274567) (lf 7047274567)) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 7084387479601361141788) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1513262256791076880) (lf 972882532805312532) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129722695761) (lf 7969939277134040809492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988683) (lf 1597464) (lf 11610988683) (lf 11610988683)) (node (lf 59926403915789) (lf 7084369473998944649260) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587207) (lf 13556768842) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 7305793452179133595690) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509587) (lf 1135007172595253302) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405154423445192728) (lf 8265006138411358617658) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 12986944728738332016672) (lf 1044942872669577284) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1958111) (lf 118753161871416) (lf 1958111) (lf 1958111))) (node (node (lf 10477894764999764770828) (lf 113259361976336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027664488512300269574) (lf 9127583752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 882780298319167496) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162407))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 123155772080156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026216531) (lf 108864469516324) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011597586640) (lf 15838576676) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9731956875) (lf 1008913529384468508) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 9298023798844391161900) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1777753) (lf 15839518828) (lf 1777753) (lf 1777753)) (node (lf 8389615723) (lf 15838576696) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910023) (lf 13825064995) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026797) (lf 138551351017536) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 7969930296323065118788) (lf 17248952545) (lf 17248952545))) (node (node (lf 221207) (lf 1008898681950502936) (lf 221207) (lf 221207)) (node (lf 14698537163) (lf 666609717040283660) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 882782497342259212) (lf 16040960235) (lf 16040960235)) (lf 3326259)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 8191210140627507527822) (lf 1008911876090232856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1941713) (lf 945860934504169484) (lf 1941713) (lf 1941713)) (node (lf 16175177957) (lf 8707745985290935238668) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 32438747504683) (lf 9297996775047603634216) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 14966636582) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675403390463279188) (lf 765703200144965670) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 88520417976457) (lf 837764099630121004) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213598867) (lf 113261375242286) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 122610042732600) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824900668) (lf 115462009143366) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 84626873552489231146975240) (lf 1080977173353726030) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705601592) (lf 119861129461846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 1099008066416705644) (lf 7315693605) (lf 7315693605)) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 15101075617) (lf 6346436651858344083484) (lf 15101075617) (lf 15101075617)) (node (lf 131405532684431) (lf 14966489108) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 118757188632596) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 878297594512916496) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633859947400709554314) (lf 8265105207707556298792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564368581) (lf 1062972119015325738) (lf 14564368581) (lf 14564368581)) (node (lf 2023543) (lf 8707773021182350671910) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 138550679928886) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266031145116) (lf 1004411581708681284) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 2105595) (lf 127557442535506) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 7084252365015470014480) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 127556167467103) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 93467615510536) (lf 16577798375) (lf 16577798375)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 8264979100320919928860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448465) (lf 1099000914557960212) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132323209296) (lf 1062940778772611108) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 95118293082253) (lf 123156241842200) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611226252) (lf 7084387488397454164012) (lf 11611226252) (lf 11611226252)) (node (lf 119311441748167) (lf 13959422032) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577798361) (lf 11945869362) (lf 16577798361) (lf 16577798361))) (node (node (lf 10182981046451145187346) (lf 927848738104918074) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 32439015923739) (lf 131953878499386) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272273) (lf 1098986074036666436) (lf 15101272273) (lf 15101272273)) (node (lf 8658067569) (lf 945863679390810168) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478020867438799912972) (lf 138548129792016) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 118211393151111) (lf 122604673761288) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621357445551783976) (lf 7969885227341442498568) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3162411))) (node (node (node (lf 22541129293831) (lf 3309929) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112241189) (lf 8265105201110486532124) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 122609103093796) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896947) (lf 108856349229092) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 774711499381112872) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 119858310889516) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287332377) (lf 105015306289202) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980599027) (lf 13556596796) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 14228676692) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860077) (lf 9298113881832055013440) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 1062960569982378058) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 9003074065242245660740) (lf 3187075) (lf 3187075))) (node (node (lf 778255) (lf 837764092583575576) (lf 778255) (lf 778255)) (node (lf 15772246155) (lf 860280996711710732) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 765688906225369100) (lf 16040943819) (lf 16040943819)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 6509830173) (lf 14362001432) (lf 6509830173) (lf 6509830173)) (node (lf 1613965) (lf 1004421473555382284) (lf 1613965) (lf 1613965)) (node (lf 16175177901) (lf 936830091722522644) (lf 16175177901) (lf 16175177901))) (node (node (lf 5033517067) (lf 3375485) (lf 5033517067) (lf 5033517067)) (node (lf 102816082665643) (lf 9298023796645367906344) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327403610133) (lf 1004418176765280294) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662549) (lf 11140562982) (lf 16443662549) (lf 16443662549))) (node (node (lf 7674566190327676371080) (lf 981879287706239020) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1999026) (lf 131953073193006) (lf 1999026) (lf 1999026)) (node (lf 1794261) (lf 107764957872188) (lf 1794261) (lf 1794261)) (node (lf 141304224719085) (lf 114362765934666) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210760) (lf 1008923977362178134) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953567392) (lf 123159932829786) (lf 12953567392) (lf 12953567392)) (node (lf 15906709733) (lf 666607514057605128) (lf 15906709733) (lf 15906709733)) (lf 3178773))) (node (node (node (lf 2483134469) (lf 3162451) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 9297915703657241051164) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 122605479067668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 936830091722686484) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652990688889487364) (lf 954870333050617872) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124898341) (lf 9298239969427482083368) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311307415701) (lf 1564732) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 107763548586026) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 8265096208204882935862) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778327) (lf 936856481008582724) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 129756868477016) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 6420241635954756255760) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 860268901815189512) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 107761266884616) (lf 16040911015) (lf 16040911015)) (lf 3490079))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 100616656707719) (lf 7600923335263932383260) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101206673) (lf 778276) (lf 15101206673) (lf 15101206673)) (node (lf 141303419347177) (lf 491556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11610988677) (lf 756694358065217564) (lf 11610988677) (lf 11610988677)) (node (lf 129753983303820) (lf 8264979109117012951084) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311441649815) (lf 14497079384) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248887001) (lf 491576) (lf 17248887001) (lf 17248887001))) (node (node (lf 10537312403) (lf 1008913531397734458) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124557991190806554) (lf 8855419042361449857082) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942181) (lf 945864779774967878) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 972892974139195448) (lf 8657969217) (lf 8657969217))) (node (node (lf 88521223348365) (lf 1008892084880637976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 909801897895477256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 8707836055084459556872) (lf 132506789388457) (lf 132506789388457)) (lf 3391789))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 7084324435803647606824) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361377491) (lf 115455096930340) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 129749620293668) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 878304193193394216) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664227982) (lf 7896161321232462676012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101272279) (lf 1004413779524010034) (lf 15101272279) (lf 15101272279)) (node (lf 16846315739) (lf 15570108476) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 15033720928) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 9298239982621621616704) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1062963868517261392) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 1319055) (lf 963864884028997656) (lf 1319055) (lf 1319055)) (node (lf 1712331) (lf 14966423564) (lf 1712331) (lf 1712331)) (node (lf 15772246187) (lf 114358605185036) (lf 15772246187) (lf 15772246187)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 1564827) (lf 954863182198259736) (lf 1564827) (lf 1564827)) (node (lf 13624713357) (lf 1004410478438940684) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930605) (lf 134149814779916) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342758024) (lf 100066832859176) (lf 11342758024) (lf 11342758024)) (node (lf 8929206032956583854226) (lf 127556167467044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 1062957271447273508) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 13087604776) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12550856883) (lf 8855401020266358947884) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844702937114) (lf 122608700391480) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9298289549712696230074) (lf 114362363281476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301641) (lf 16107724912) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 131955220676686) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1062964968028889170) (lf 1876069) (lf 1876069)) (lf 3260681))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 6509830161) (lf 963886874261880856) (lf 6509830161) (lf 6509830161)) (node (lf 44535523139655) (lf 1098983321835044876) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 93468420816916) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 129204227498123) (lf 123156577386536) (lf 129204227498123) (lf 129204227498123)) (node (lf 119311307530389) (lf 14966669354) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549845) (lf 129753513033766) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 1843413) (lf 115455096930364) (lf 1843413) (lf 1843413)) (node (lf 1056891) (lf 134153975529546) (lf 1056891) (lf 1056891))) (node (node (lf 3959644179) (lf 1135030264486920288) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 138554572243056) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 7969660047360073564168) (lf 16443547845) (lf 16443547845)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3211609) (lf 9463472261) (lf 9463472261)) (node (lf 10773096719422698307588) (lf 8855211860285916020764) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 62127843434513) (lf 909808494965243924) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 7969876226739257507860) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940491) (lf 107213926793240) (lf 9731940491) (lf 9731940491)) (node (lf 59926403964941) (lf 7600842279266732589100) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470204565) (lf 14966882372) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 129753781469226) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 981891933365026870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 105565599039546) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 972885278027612228) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 882803388063350834) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 105562780467216) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 860280996443275272) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 113260167282716) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618231379) (lf 14965735460) (lf 50033618231379) (lf 50033618231379)) (node (lf 1085498367919587536) (lf 14093533220) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3154255887) (lf 13087506460) (lf 3154255887) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 7822284272944942678060) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061571222) (lf 15571083368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999036632) (lf 14093533240) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 954848892909928580) (lf 13087801408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126004372998078618) (lf 119859653066816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 1099000917913403462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105585) (lf 1062963868517138492) (lf 2105585) (lf 2105585))) (node (node (lf 270359) (lf 11274616856) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 1062954524547579912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 7674512144379207122956) (lf 7315742795) (lf 7315742795)) (lf 3506479)))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 1826967) (lf 963872580610506776) (lf 1826967) (lf 1826967)) (node (lf 1712325) (lf 909832137485139980) (lf 1712325) (lf 1712325)) (node (lf 132507057873069) (lf 1062926485121597452) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 92368641532038) (lf 3277173) (lf 92368641532038) (lf 92368641532038)) (node (lf 127554691580040) (lf 7084387486198430908456) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327403610195) (lf 134153237332004) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329415253) (lf 1062977062656868388) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79724190736521) (lf 1134999476013858856) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308986035) (lf 7600878309163263246382) (lf 16308986035) (lf 16308986035)) (node (lf 16846119067) (lf 115461539381304) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025499227619388) (lf 129755526299716) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 48932092846101) (lf 963883583041880142) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564847) (lf 123159530176596) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1062968266563772504) (lf 7047258149) (lf 7047258149)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 1008923970718318616) (lf 15100813469) (lf 15100813469)) (node (lf 114912858300615) (lf 122605478903828) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 111060607123476) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 113262784528419) (lf 13624500363) (lf 13624500363)) (node (lf 129205167022219) (lf 8265096200508301541416) (lf 129205167022219) (lf 129205167022219)) (node (lf 134704470319301) (lf 909820589593149482) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007253) (lf 7748515307749944885286) (lf 2007253) (lf 2007253))) (node (node (lf 3422773267) (lf 954870335063883822) (lf 3422773267) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 117659958689846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2072789) (lf 129749620613180) (lf 2072789) (lf 2072789)) (node (lf 1007711) (lf 129756331606096) (lf 1007711) (lf 1007711))) (node (node (lf 6107389979) (lf 9663873040) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 8265105231896812109908) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 882780298319003656) (lf 7047274535) (lf 7047274535)) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 102265050841116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1513271052884099088) (lf 1044916484390510612) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132323242088) (lf 8707836061681529323540) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720901) (lf 113262784528408) (lf 86321394720901) (lf 86321394720901)) (node (lf 59927477723149) (lf 100067101294636) (lf 59927477723149) (lf 59927477723149)) (node (lf 48934106587159) (lf 14966931530) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 7748524317148222898218) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496389) (lf 1135014320695902262) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 1062957277017636932) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958079) (lf 129749620326456) (lf 1958079) (lf 1958079))) (node (node (lf 10478020867438799962132) (lf 116557896908816) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12027736546106338197510) (lf 14966390792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 936823494652919816) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 131951865233436) (lf 1384489) (lf 1384489)) (node (lf 63227757748243) (lf 108858027065380) (lf 63227757748243) (lf 63227757748243)) (node (lf 1990771) (lf 16375513124) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 1134996726765027356) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 113261241024556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332287348821) (lf 16376127604) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615707) (lf 16375513144) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 13825761358) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 7896161332227578953792) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 972888576562495562) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 7969939303522319876164) (lf 17248952513) (lf 17248952513))) (node (node (lf 221199) (lf 1080956277062172696) (lf 221199) (lf 221199)) (node (lf 15772278987) (lf 1004384090159480844) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 936825693676011532) (lf 16846266603) (lf 16846266603)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 1135012667535654936) (lf 2214830105) (lf 2214830105)) (node (lf 1712269) (lf 945832893937762316) (lf 1712269) (lf 1712269)) (node (lf 132507057823917) (lf 9932406804) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 32438747488267) (lf 105564391079976) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158293) (lf 882796792805621798) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 8707628905994274553894) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114908697043081) (lf 864785697394393132) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061901273685835922) (lf 116559910174766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101288661) (lf 129757338239032) (lf 15101288661) (lf 15101288661)) (node (lf 139105067245805) (lf 118760544075846) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054144109948558278664) (lf 1135020368882270286) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 96718788228421268288241696) (lf 123159664394326) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 630578717038575624) (lf 7852564549) (lf 7852564549)) (lf 3457297))) (node (node (node (lf 2483101701) (lf 3260753) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453062800) (lf 6862945485923151052828) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8781650092566125297862) (lf 1004400583371014164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 129752305074196) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 878301992559493136) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 8855401018067335692328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443449557) (lf 12819251250) (lf 16443449557) (lf 16443449557)) (node (lf 7986896951) (lf 9002956955159259398182) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403094675) (lf 1080971124630487086) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 8265069186607118663734) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 909834889686761540) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 129756465823826) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 85771570872336) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 134155384815679) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 97865662087176) (lf 15638257863) (lf 15638257863)) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 8855274910680699322396) (lf 100617059377319) (lf 100617059377319)) (node (lf 123709085573265) (lf 122606686879780) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577380161132188991568) (lf 11408850980) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10537279629) (lf 123158389325848) (lf 10537279629) (lf 10537279629)) (node (lf 15839109290) (lf 102266124582956) (lf 15839109290) (lf 15839109290)) (node (lf 135804250415315) (lf 14966980688) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248985321) (lf 107764085456946) (lf 17248985321) (lf 17248985321))) (node (node (lf 10182981044251920580612) (lf 963877535123947578) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665770) (lf 138550948364346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101206689) (lf 1099000917779185732) (lf 15101206689) (lf 15101206689)) (node (lf 8658067553) (lf 972885277557686328) (lf 8658067553) (lf 8658067553))) (node (node (lf 86322065875085) (lf 9298167898639304491024) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 882810539452432392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175145191) (lf 7969930263337716285448) (lf 16175145191) (lf 16175145191)) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833174537) (lf 9298167905236374257692) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092925651) (lf 114355585286180) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 111055640920100) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 878297596123529256) (lf 13892706443) (lf 13892706443)) (node (lf 855780147877691534) (lf 123156845821996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549291054346977364) (lf 122607492366386) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16980599019) (lf 13959299132) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 14362894422) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 8265105220901695832128) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 1099000918181838922) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 9003074085033454960744) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 864785690750451736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 1004396184787566604) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 9395699724) (lf 16040943787) (lf 16040943787)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 14630469656) (lf 2214797329) (lf 2214797329)) (node (lf 15906414733) (lf 1044912086343999500) (lf 15906414733) (lf 15906414733)) (node (lf 16980484325) (lf 972858889278357524) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 96218878664843) (lf 113260972589096) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135043605) (lf 1044957720237375526) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007283) (lf 107763280150566) (lf 2007283) (lf 2007283))) (node (node (lf 936828446616682632) (lf 1135001675037114412) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16376021140) (lf 138550143057966) (lf 16376021140) (lf 16376021140)) (node (lf 16980336853) (lf 107758515421244) (lf 16980336853) (lf 16980336853)) (node (lf 17249050869) (lf 115462277578826) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054252200188107194376) (lf 1135024766928781398) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17181450430) (lf 131956025983066) (lf 17181450430) (lf 17181450430)) (node (lf 16443580645) (lf 81372987424776) (lf 16443580645) (lf 16443580645)) (lf 3195157))) (node (node (node (lf 4630618117) (lf 3277139) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 94568469331996) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 882810540257738772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 945837291111645204) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997286160605194) (lf 1008913528579162128) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 24741897609229) (lf 6715398563727063498796) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704738771093) (lf 778300) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023667) (lf 111062083518506) (lf 2023667) (lf 2023667))) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 8855392018564662329398) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778319) (lf 945863686705791044) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 134154915053656) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 94567664025616) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 666607518017028104) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 111059801817096) (lf 16577781959) (lf 16577781959)) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 7822284264148849655836) (lf 127005875314855) (lf 127005875314855)) (node (lf 16174948497) (lf 1826852) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 13153894436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11611119757) (lf 774708756574732316) (lf 11611119757) (lf 11611119757)) (node (lf 15839109260) (lf 8855274919476792344620) (lf 15839109260) (lf 15839109260)) (node (lf 135804116164807) (lf 14496292952) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153056760913527000) (lf 13153894456) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14295408787) (lf 1135009371618508858) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 9298167921729048674362) (lf 102816351084699) (lf 102816351084699)) (node (lf 827459) (lf 1004418178912763974) (lf 827459) (lf 827459)) (node (lf 8657838145) (lf 1098993765584617528) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805813397) (lf 774711497837576216) (lf 10805813397) (lf 10805813397)) (node (lf 8486466157489704943750) (lf 936853734980976648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241449) (lf 9002983960264349253640) (lf 15638241449) (lf 15638241449)) (lf 3359023))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57728185999397) (lf 94569274638376) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605092909203) (lf 122609640030244) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 134148203675684) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 864783498371137576) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 8265096202707324796972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272277) (lf 1004417078058942514) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 15838576700) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 116562057658446) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 1062972121565462608) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 1564833) (lf 1008900880973791256) (lf 1564833) (lf 1564833)) (node (lf 15906513099) (lf 1004400582834143244) (lf 15906513099) (lf 15906513099)) (node (lf 9224444023324234301610) (lf 115458116829196) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 1826971) (lf 963870381587218456) (lf 1826971) (lf 1826971)) (node (lf 1941707) (lf 891817738975625228) (lf 1941707) (lf 1941707)) (node (lf 13429734148749317144620) (lf 76969840934924) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79174032212100) (lf 3506545) (lf 79174032212100) (lf 79174032212100)) (node (lf 15570641062) (lf 7822239234749645635624) (lf 15570641062) (lf 15570641062)) (node (lf 8929206034056095482002) (lf 127550328922148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 1098986069003108388) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728588) (lf 927848736896958504) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12282388627) (lf 8855419034664868462636) (lf 12282388627) (lf 12282388627)) (node (lf 14698569931) (lf 122608834625592) (lf 14698569931) (lf 14698569931)) (node (lf 2072701) (lf 115461874925636) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346057) (lf 16912769148) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581247) (lf 138552290541646) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 1062972121699680338) (lf 7315726437) (lf 7315726437)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3293515) (lf 1597579) (lf 1597579)) (node (lf 6510092321) (lf 1008922871206674456) (lf 6510092321) (lf 6510092321)) (node (lf 44535523139599) (lf 1099000914021089292) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211051) (lf 765693304271880212) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 102816082649227) (lf 131952670539816) (lf 102816082649227) (lf 102816082649227)) (node (lf 14295916741) (lf 1004400584847409194) (lf 14295916741) (lf 14295916741)) (node (lf 2072821) (lf 882796790993616934) (lf 2072821) (lf 2072821))) (node (node (lf 3422724115) (lf 11677491246) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 9298023804341949300790) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072801) (lf 122609640030268) (lf 2072801) (lf 2072801)) (node (lf 1056879) (lf 115462680232016) (lf 1056879) (lf 1056879))) (node (node (lf 6107127827) (lf 1135039060579942512) (lf 6107127827) (lf 6107127827)) (node (lf 581699) (lf 8265096221399022469198) (lf 581699) (lf 581699)) (node (lf 1099008067021611204) (lf 8707529810309797806088) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3227993) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923201055662114) (lf 7084333436405832597532) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 62128917192721) (lf 1004417076045676564) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855513644349823500462) (lf 8560172037099036901396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049483) (lf 107214597963800) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538124849165) (lf 8264925065921484406828) (lf 33538124849165) (lf 33538124849165)) (node (lf 9002984002601856041108) (lf 13289119814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880247) (lf 882798990016839722) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 7600923351756606799930) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 1004421477313478724) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 107756703416376) (lf 2023647) (lf 2023647))) (node (node (lf 33537050976269) (lf 7822284257551779889168) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687883271) (lf 9127321608) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129454227497) (lf 134149546344456) (lf 62129454227497) (lf 62129454227497)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 116558702215196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63227757764691) (lf 107764957872164) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011731837136) (lf 14496235556) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301739535) (lf 927848736091652124) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 8265006130714777223212) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061472918) (lf 15839256684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753864818904) (lf 14496235576) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1237015) (lf 954868679756480547) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 123158187999296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 936859779543466058) (lf 1892581) (lf 1892581)) (node (lf 2105569) (lf 8707755023276515573828) (lf 2105569) (lf 2105569))) (node (node (lf 270351) (lf 954855485616750616) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 1062924286098661384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 9395535884) (lf 7315742763) (lf 7315742763)) (lf 3162419)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 12885426200) (lf 1564815) (lf 1564815)) (node (lf 15906513093) (lf 909804096918732812) (lf 15906513093) (lf 15906513093)) (node (lf 16980484331) (lf 1098955282677432332) (lf 16980484331) (lf 16980484331))) (node (node (lf 92368641532036) (lf 3309941) (lf 92368641532036) (lf 92368641532036)) (node (lf 15570641032) (lf 102265856147496) (lf 15570641032) (lf 15570641032)) (node (lf 48933972369429) (lf 134155384815652) (lf 48933972369429) (lf 48933972369429)) (node (lf 1675407238955417700) (lf 1099008059235991588) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 114908697059469) (lf 819749701120606252) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 102266258800686) (lf 16308920467) (lf 16308920467)) (node (lf 138003407855819) (lf 122609640030264) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227553852) (lf 134153572876356) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 31338296188937) (lf 981897981551394894) (lf 31338296188937) (lf 31338296188937)) (node (lf 1581121) (lf 131955623329876) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1062972122102333528) (lf 7852630117) (lf 7852630117)) (lf 3293453))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 12953329809) (lf 1135024762163740696) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 12819005460) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960495) (lf 114359142055956) (lf 7449960495) (lf 7449960495))) (node (node (lf 7453250302387237781643) (lf 756694357259911184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 8855392010868080934952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117112149942421) (lf 1004418177033715754) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 8707745999584586399782) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 963877534318641198) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 123157516910646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745053) (lf 891820491177246788) (lf 1745053) (lf 1745053)) (node (lf 909407) (lf 134154378182736) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 954842291477086224) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 8265123247394833252438) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 972852292208590856) (lf 6912794663) (lf 6912794663)) (lf 3375389))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 7600896313666168111132) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 1062930883168428052) (lf 15101206735) (lf 15101206735)) (node (lf 13577312605488510992464) (lf 11140382756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95117487743109) (lf 117658683621400) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856010252) (lf 7822239236948668891180) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 47834326425623) (lf 13959299135) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896681) (lf 9002902914162754109482) (lf 16577896681) (lf 16577896681))) (node (node (lf 46731190542357) (lf 864793393975787578) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 9298023806540972556346) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450596896) (lf 1062957271447494724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445859000902036996286) (lf 134148203708472) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478020867438799962124) (lf 123154966773776) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12027736550504384708614) (lf 860285394489851912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621353597059760168) (lf 7969876220142187741192) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 138548935098396) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222141603906) (lf 122608834625572) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 4026990628) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 774711497837576227) (lf 11745239183) (lf 11745239183)) (node (lf 96218744414351) (lf 116559775957036) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603545) (lf 16375513183) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615675) (lf 13153894460) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 13826023502) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 8265096213702441074752) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 1004421477716131914) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 8707908145663846449220) (lf 17248821441) (lf 17248821441))) (node (node (lf 778267) (lf 1134999473395925016) (lf 778267) (lf 778267)) (node (lf 13893197963) (lf 76972189581324) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 91268860657676) (lf 15906726091) (lf 15906726091)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 2214830097) (lf 13825064984) (lf 2214830097) (lf 2214830097)) (node (lf 15906513037) (lf 1004418175020449804) (lf 15906513037) (lf 15906513037)) (node (lf 16980517101) (lf 81367618846740) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 7822284270745919422504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327403610181) (lf 1004410480183771174) (lf 64327403610181) (lf 64327403610181)) (node (lf 1675407238955302996) (lf 97867675353126) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 114909770817673) (lf 11544059948) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443138197) (lf 119858445107246) (lf 16443138197) (lf 16443138197)) (node (lf 1843419) (lf 134153237332024) (lf 1843419) (lf 1843419)) (node (lf 16980599029) (lf 129755660517446) (lf 16980599029) (lf 16980599029))) (node (node (lf 84628054252200188107210772) (lf 981902379597906006) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705601568) (lf 131955757547606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 76974940848136) (lf 7852564517) (lf 7852564517)) (lf 3490065))) (node (node (node (lf 4630585349) (lf 3293521) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 7084306414808068325404) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 105013293023252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 134150351650836) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957921293) (lf 13087408144) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913991695749628042) (lf 8855419032465845207080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564368533) (lf 14966734898) (lf 14564368533) (lf 14564368533)) (node (lf 7986798679) (lf 11408965674) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 1135014320159031342) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 9298086854736732602422) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794719) (lf 909834883244310596) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 134154512400466) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 92368640737296) (lf 12550627475) (lf 12550627475)) (node (lf 1459221260487139394) (lf 860264503768612872) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257831) (lf 9127264264) (lf 15638257831) (lf 15638257831)) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 9297996768450533867548) (lf 96218610196615) (lf 96218610196615)) (node (lf 132505178595473) (lf 122606955348004) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107241) (lf 11945787428) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11611021453) (lf 131954482479128) (lf 11611021453) (lf 11611021453)) (node (lf 129753983303820) (lf 7600896322462261133356) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311441748119) (lf 14094426194) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985305) (lf 114361155321906) (lf 17248985305) (lf 17248985305))) (node (node (lf 10182981046450943836164) (lf 981891933633462330) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 9298113878533520130106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9445746397715736690848) (lf 909835982755938374) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 8658067521) (lf 1098986069003108408) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361557) (lf 864776894657298456) (lf 10537361557) (lf 10537361557)) (node (lf 963883583311200390) (lf 891817738707189768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257833) (lf 7969939270536971042824) (lf 15638257833) (lf 15638257833)) (lf 3309867))) (node (node (node (lf 22541129293829) (lf 3178861) (lf 22541129293829) (lf 22541129293829)) (node (lf 57728185999399) (lf 6715389554328785485864) (lf 57728185999399) (lf 57728185999399)) (node (lf 118211795902611) (lf 122609505796132) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 114354578456612) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 819747502097350696) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260774) (lf 131952938975276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549287205854937112) (lf 1004410480989077554) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16980599003) (lf 14093533244) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 14631067738) (lf 14429642899) (lf 14429642899)) (node (lf 35738221912093) (lf 8855446067257749012544) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 1004418179583852624) (lf 1892515) (lf 1892515)) (lf 3227907)) (node (node (lf 1319067) (lf 11543085080) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 12818939916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 9395732492) (lf 16846250187) (lf 16846250187)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 4362346521) (lf 15033171992) (lf 4362346521) (lf 4362346521)) (node (lf 1941645) (lf 1062954524816015372) (lf 1941645) (lf 1941645)) (node (lf 15906676909) (lf 7231871355800711905300) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564368595) (lf 1062972118746890278) (lf 14564368595) (lf 14564368595)) (node (lf 16980549875) (lf 114360350015526) (lf 16980549875) (lf 16980549875))) (node (node (lf 936836693155233932) (lf 878301994572759086) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16376021140) (lf 8265069182209072152622) (lf 16376021140) (lf 16376021140)) (node (lf 14698586269) (lf 122608700391484) (lf 14698586269) (lf 14698586269)) (node (lf 17249050861) (lf 118760812511306) (lf 17249050861) (lf 17249050861))) (node (node (lf 1269787) (lf 1008926176385433690) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 138553095848026) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638241477) (lf 666607515668217864) (lf 15638241477) (lf 15638241477)) (lf 3277077))) (node (node (node (lf 2483200005) (lf 3293523) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 7600833263271384809500) (lf 1368227) (lf 1368227)) (node (lf 1712209) (lf 882786897200971796) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 972858889278521364) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997285959254020) (lf 1080971122617221136) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 6862972516317008347180) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416773) (lf 1826876) (lf 16443416773) (lf 16443416773)) (node (lf 2023655) (lf 114360618450986) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 927848737836482614) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9298113876334496874550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 945863680263340100) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 129757942218856) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 95667175669776) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 105012487553032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 114358336749576) (lf 16577781927) (lf 16577781927)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 8265006121918684200988) (lf 100617059360903) (lf 100617059360903)) (node (lf 132506252353681) (lf 105015306240036) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 13288128548) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6346382602072256233604) (lf 819744752848519196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9297996777246626889772) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 14967046232) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134952) (lf 13288128568) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10537312389) (lf 1135014320964337722) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 113262583201856) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 1044943972181205062) (lf 876647) (lf 876647)) (node (lf 2105597) (lf 1062968266563715128) (lf 2105597) (lf 2105597))) (node (node (lf 10537312397) (lf 819747494782369816) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 945860934235734024) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 81373255860236) (lf 16175145129) (lf 16175145129)) (lf 3408175))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727112224777) (lf 8264916056523206393896) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056162730178) (lf 118760074313764) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 114354578489380) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 11274616867) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 8855392013067104190508) (lf 1466419) (lf 1466419)) (node (lf 123159866687700) (lf 1062972119552196658) (lf 123159866687700) (lf 123159866687700)) (node (lf 16846250203) (lf 16375513148) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 16107044899) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 117661569302606) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1099000918584492112) (lf 1990851) (lf 1990851)) (lf 3326211)) (node (node (lf 1826977) (lf 11677319192) (lf 1826977) (lf 1826977)) (node (lf 14027415693) (lf 105012756152332) (lf 14027415693) (lf 14027415693)) (node (lf 1941613) (lf 118756651761676) (lf 1941613) (lf 1941613)) (lf 3408193))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 1237135) (lf 1008906378532012056) (lf 1237135) (lf 1237135)) (node (lf 1663117) (lf 891789698409218060) (lf 1663117) (lf 1663117)) (node (lf 13429788191944845590572) (lf 882782497342423052) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 756683911430455428) (lf 3539313) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127554691580040) (lf 8855256902879259574312) (lf 127554691580040) (lf 127554691580040)) (node (lf 1744981) (lf 129749620613156) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1098987168514752548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512728584) (lf 981877088682983464) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16308953267) (lf 9298167914032467279916) (lf 16308953267) (lf 16308953267)) (node (lf 16846119123) (lf 122609103093816) (lf 16846119123) (lf 16846119123)) (node (lf 68727329366077) (lf 118760409858116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759285257) (lf 16913031292) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 117661971955796) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1098993770618060882) (lf 7852597349) (lf 7852597349)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 1080980466318344216) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929465358) (lf 105013292859412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 9932570644) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 129205167055019) (lf 138549740404776) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443416787) (lf 105014769418282) (lf 16443416787) (lf 16443416787)) (node (lf 16443547861) (lf 909818389160493094) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570207763) (lf 13087653934) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508519) (lf 113261912113206) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843357) (lf 122610042732604) (lf 1843357) (lf 1843357)) (node (lf 1056863) (lf 118761215164496) (lf 1056863) (lf 1056863))) (node (node (lf 3959644171) (lf 702640708586242064) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 8265105228598277226574) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 9127100424) (lf 1892455) (lf 1892455)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 95667980976156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1513271053890756686) (lf 1004418175557320724) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 7969930269934786052116) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 107214866432024) (lf 10537246859) (lf 10537246859)) (node (lf 59927477723173) (lf 9297942734051098345516) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 14966898758) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1098971775351849002) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496403) (lf 1080971125167358006) (lf 15944596496403) (lf 15944596496403)) (node (lf 1405158271937331240) (lf 7822284280641524072506) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 12987084341976450662480) (lf 1044942878508122180) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 2023615) (lf 115454224334904) (lf 2023615) (lf 2023615))) (node (node (lf 85835946946058649289785356) (lf 8265006115321614434320) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736550504854511682) (lf 12818907144) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621357445551800420) (lf 74770817679368) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 119857237147676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834460741651) (lf 122608700391460) (lf 47834460741651) (lf 47834460741651)) (node (lf 1153054011731804368) (lf 15570108452) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301985295) (lf 1008895937198424092) (lf 5301985295) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 8855301941074556616748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 15838576735) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 15570108472) (lf 2056315) (lf 2056315))) (node (node (lf 1677910035) (lf 1135012670153392192) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 131954281152576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 945866978798223434) (lf 1925349) (lf 1925349)) (node (lf 2105537) (lf 8707773037675025088580) (lf 2105537) (lf 2105537))) (node (node (lf 778273) (lf 963862685005709336) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 1098983321566609416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 76969572335628) (lf 7181262891) (lf 7181262891)) (lf 3309875)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 1826959) (lf 963875879145439256) (lf 1826959) (lf 1826959)) (node (lf 14027366541) (lf 936853735249412108) (lf 14027366541) (lf 14027366541)) (node (lf 15906726061) (lf 936825693676208140) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 3342709) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 8855274917277769089064) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 12819152934) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407238955417684) (lf 93469628776486) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 114908697059465) (lf 878301994438541356) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619585683) (lf 105564793733166) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 118760074313784) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020088513050675347516) (lf 114362497499206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 48932092846089) (lf 1008919579315667022) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 138552693194836) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1062977062656868447) (lf 7315693637) (lf 7315693637)) (lf 3326221))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 15100813457) (lf 1080987063388209176) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 9932890132) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 115458653700116) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 774708755769425936) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810658) (lf 9298113868637915480104) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134704470319253) (lf 1062942977796333610) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549845) (lf 9002893904764476096550) (lf 16980549845) (lf 16980549845))) (node (node (lf 82814444134824463330082835) (lf 981891932828155950) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 131953610063926) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072733) (lf 891820484734795844) (lf 2072733) (lf 2072733)) (node (lf 115457138689183988937637950) (lf 118761349382226) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 1008885487810838544) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 9298167937122211463254) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463)) (lf 3391773))) (node (node (node (lf 882786900221427845) (lf 3490139) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 30239724216359) (lf 7822257242551085383708) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174948559) (lf 1098983322371915796) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323242064) (lf 91263491948580) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731940485) (lf 117660831105048) (lf 9731940485) (lf 9731940485)) (node (lf 130303739125901) (lf 8264961094718503436332) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215052822) (lf 13960208464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896665) (lf 11945836594) (lf 16577896665) (lf 16577896665))) (node (node (lf 10182728842672787832836) (lf 13087752250) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064422427) (lf 123157785346106) (lf 33539064422427) (lf 33539064422427)) (node (lf 106390194929471083827036192) (lf 1062972120760156228) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105473) (lf 891820483057057848) (lf 2105473) (lf 2105473))) (node (node (lf 10478020865789331144716) (lf 131951059927056) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023109831) (lf 105012487716872) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621357445551800360) (lf 9002893888271801679880) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3309863))) (node (node (node (lf 13745036271623) (lf 3228009) (lf 13745036271623) (lf 13745036271623)) (node (lf 22542605918217) (lf 9298113862040845713436) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438002440724053245970) (lf 111057050353700) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 107756703383588) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 774711505823563816) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971431) (lf 117659287601196) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348761) (lf 16376389748) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255135803) (lf 13288128572) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 14227767331) (lf 3691175955) (lf 3691175955)) (node (lf 33539064438813) (lf 8855392024062220468288) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 1044946171204460618) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 9003056050843736145988) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 819749693805658136) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 122604942032908) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 93467883945996) (lf 15906726059) (lf 15906726059)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 4362346525) (lf 14227767320) (lf 4362346525) (lf 4362346525)) (node (lf 1941701) (lf 972854491702034444) (lf 1941701) (lf 1941701)) (node (lf 139104396091565) (lf 882786895388770324) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5033287691) (lf 3219847) (lf 5033287691) (lf 5033287691)) (node (lf 90068884532266470469812234) (lf 8855301938875533361192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933972254741) (lf 1004413778718703654) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549875) (lf 11140530214) (lf 16980549875) (lf 16980549875))) (node (node (lf 720655664502898824) (lf 13087637548) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1458324) (lf 123156980039726) (lf 1458324) (lf 1458324)) (node (lf 15101288605) (lf 134155384815672) (lf 15101288605) (lf 15101288605)) (node (lf 16980599021) (lf 134153707094086) (lf 16980599021) (lf 16980599021))) (node (node (lf 84628054252196339615170568) (lf 1008923975214694486) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705568800) (lf 138552827412566) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 7231754255613330292744) (lf 6778560549) (lf 6778560549)) (lf 3391763))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 92369446043676) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 81370236256276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 882786895388934164) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887580933094851559428) (lf 927848735286345744) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1417261) (lf 8855446054063609479208) (lf 1417261) (lf 1417261)) (node (lf 134704738771141) (lf 1564728) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 11408998442) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 878304194132918326) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 7896161326730020814902) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778331) (lf 936856487451033668) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 127557845188696) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 8264898028930557345808) (lf 14698111123) (lf 14698111123)) (node (lf 1459212463387459588) (lf 630578720997998600) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911047) (lf 9127297032) (lf 16040911047) (lf 16040911047)) (lf 3408159))) (node (node (node (lf 4764852231) (lf 3408225) (lf 4764852231) (lf 4764852231)) (node (lf 127005338443943) (lf 105563585773596) (lf 127005338443943) (lf 127005338443943)) (node (lf 16175079633) (lf 1564708) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074449) (lf 458788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95118293049477) (lf 138551552344088) (lf 95118293049477) (lf 95118293049477)) (node (lf 129753983303820) (lf 7822257251347178405932) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804250415303) (lf 14966997074) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443580633) (lf 118759201898546) (lf 16443580633) (lf 16443580633))) (node (node (lf 10182981046451145187332) (lf 1008908582051905594) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550600218) (lf 8265105217603160948794) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1004417079401119814) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 972891874627551288) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361549) (lf 10469212184) (lf 10537361549) (lf 10537361549)) (node (lf 1035941177349128326) (lf 909832137216704520) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145189) (lf 9002956938666584981512) (lf 16175145189) (lf 16175145189)) (lf 3326251))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 6862963506918730334248) (lf 57727112241161) (lf 57727112241161)) (node (lf 133604958691475) (lf 115461539381284) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846332147) (lf 118753161838628) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 837761900606865448) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260750) (lf 138550008840236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564384981) (lf 1004411580500721714) (lf 14564384981) (lf 14564384981)) (node (lf 16980598971) (lf 14496235580) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 14631329882) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311917) (lf 9298167925027583557696) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 1004421478118785104) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 1319063) (lf 954857684640038936) (lf 1319063) (lf 1319063)) (node (lf 14027415749) (lf 9396019212) (lf 14027415749) (lf 14027415749)) (node (lf 16846250155) (lf 107761535320076) (lf 16846250155) (lf 16846250155)) (lf 3522875)))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 6509830169) (lf 16107044888) (lf 6509830169) (lf 6509830169)) (node (lf 1062963874826322060) (lf 1062926485121916940) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16980484269) (lf 7748380189865518874644) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 102815948431499) (lf 117659019165736) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311307530437) (lf 12819185706) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662549) (lf 118758396592166) (lf 16443662549) (lf 16443662549))) (node (node (lf 936836693155233928) (lf 878304193596047406) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16376021140) (lf 102266795671606) (lf 16376021140) (lf 16376021140)) (node (lf 2072795) (lf 111057050353724) (lf 2072795) (lf 2072795)) (node (lf 16980549869) (lf 127556905664586) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959660571) (lf 1080987068958376032) (lf 3959660571) (lf 3959660571)) (node (lf 140750441922720) (lf 131956428636256) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443613413) (lf 7231790284410349322248) (lf 16443613413) (lf 16443613413)) (lf 3293461))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 7822194192156302082076) (lf 1400995) (lf 1400995)) (node (lf 62128917192783) (lf 1004410478975811604) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 1098959680723943444) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997286160605188) (lf 1135014318145765392) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538124898317) (lf 7084333445201925619756) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295802005) (lf 13154902084) (lf 14295802005) (lf 14295802005)) (node (lf 2023639) (lf 118758665027626) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 954870335600754742) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 8855446061760190873654) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1004418178778546244) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 134155988795496) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 100065222246416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369674949) (lf 74773166325768) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 118756383326216) (lf 15503777959) (lf 15503777959)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 8855301932278463594524) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898670224) (lf 122607492284452) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464107210014928) (lf 13556596772) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1171471) (lf 837759151358033948) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 105564659515436) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 15570821224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753999134936) (lf 13556596792) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 14295474325) (lf 12885426211) (lf 14295474325) (lf 14295474325)) (node (lf 855786745484361882) (lf 116561118134336) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942183) (lf 1062958370959122502) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 936856480001851452) (lf 17249050865) (lf 17249050865))) (node (node (lf 720662262378037388) (lf 837761893560287256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328519692063694914) (lf 945830694914506760) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080992019110461608) (lf 666609714423037964) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440943))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999369) (lf 9297933724652820332584) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043744303020015894674) (lf 118753631862820) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 891820483057057828) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 11275624488) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289920813158002606098) (lf 9298113870836938735660) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 14965768248) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 108864805060676) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 16107462768) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 119860592590926) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 972892974609006674) (lf 1990819) (lf 1990819)) (lf 3178761)) (node (node (lf 1269911) (lf 927837185984806936) (lf 1269911) (lf 1269911)) (node (lf 1663173) (lf 122604942196748) (lf 1663173) (lf 1663173)) (node (lf 68727060930667) (lf 127552744914956) (lf 68727060930667) (lf 68727060930667)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p29564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xace11f82b2890b0ec4242447f876211fa130c23d04c10f661d683d889cf150427344e58a821392271c54109c50cd61c4833486730e2419c431384820c4a15ac23f05690f6e1d683da87af0eb41eb43d3875a0f4a1eac3ad07a9120e1d8848289bf150426f44e18a8213821cdc3850735144629f8510a0db0eb483650558762415281bc23f206d3f0e2a08fc29f9b0e247e6508b8c72199a844c0d32051421e08f806304c942160ca889390b21e9e44987a685ef098413385b905ed1ede3db81f28fdb224c3f650838c721982840c0771b6941fe03b8db6a0fb1a4483dc3bb20f31f544464e21824a1f2a70ece1d1c4141de3cf888ca0eb018c8248264a0e716f42da86dca0db01ac2df83daa09303d4078802a9ed7401c83143bb87460eea755c573003e0992724c5350eb6152a720c75b09e20534831900720d9387e70f848b093212547204e4386d6417a70fce1f0926123c7214e1f9c92126c7b54a839c3e3aac4f1834115053aae1a290489c3f28345908343152512061d884809c3b387470f849b1d553876249848f1c3941c61ba905ea0df0e2c076808ca0db085c1b5906b833e072a834c1bb01d208423d9c8070f65417e112905ea0cf06ac37784630a01153e29a854e8783011c1e050658c6a18cc2c050638a6a08642a547cb874600fc0a987cb0775120634284809d6706bc06281de9d5f1d7c30b87209c43388475984911d5d41867868e3509223cd2240c1410901417e29a875b0a963fec7c44869875e17e42c04363870e0d8a3ebc5e50126158c14a88690ff21f5a82ec1370905416e00b801f01054166829905780be099a82ac53f0a8211f2829c5bd0b721d3217fc23b05fd41461658de4a09f0ec409b8480a09b1bdc1b14ff38ebe3fca825c3b109014126500833f1419411e2d480550b9a01ec822c8710f0b214c3c25043808a0222820c33b02ee022281fc3ad0b660f5a81ec23d0b6a098a81dc0e305d10d961c38364a0730e1c37b8364a06f17e405582b2a06b089c068811c85f30e2c17c4399870a08a41cc50338b121732818c2f5205f190431e858089eb132427a43b787460eda14bc23901260a5a3c4c7d10f1140b67138db503123b927d1c73b0e621b8a7c5c7510e1521961d385e71f461f6a408c03b07791f6e11c8099052d0ef62c783bc8fab214c40847d39f7e054a3cfc8530f3d1f2e40987a18ff21e823c9c56f0ae21c0a3b6c5bf1f151ace2cc85b50de105be22282230eae14d4315838301c60d2c42a885b114e220c3da87db114a1e4c440902b05d20414083864f0ca20a3c2d58053012600bc2f28585052e1f543e9885311221de443287cb001a158c128816f0d6607cc397819d0dce0d92118c76d04620e72815c62b0706038c173502981da0472813c76107390e563a9837d044a0ddc1ca50258c56180c32750238eaa0e4a810c5350eae11142a6501f845a0e7280ec3a30b1e0ee280dc0931fbd3e9e2c68fa6a0331f443de501782421e6280ac6f10eba1d32809c22f200915563b685548fcb026414a4121912a1f9208dc12103f2046a2aac53d04621552808c0ef02313a1674285950b223dc2742ce830b1a3a12807c14109093fde1be8ff6a01b00d41dc500b8ff6402645387daa00f215c3d7c89d0f5d1bc637986f10b014016076811e84cb08f41324f8b847a3e2a1cfc3850ece0e7a801c1a10a0540063158650886f150c07c84369fff03b408d4ffd8a6a08947fb854d1ff7200c42ec85f10b93fe61c0833f1fef08941cb4ff5809204cc0154ff38c661d327f8c53f070e1c043a64155893604940aa4fef8b1609227f6c5ad00b20f327f5c0a70aea15cc2b782b5036a00aa7f4cf7f1fcf01e47f2c7bf0f03225c3c046e58c721992370c6e50e661b827f1c8770f813f8613e8f7e9fbf00bc08080b89fbb1dc44044fdb8ac621d444a88629f9f08d401c8fce9fb3178c302479d8bca0b0c3024777901e1ddc3ce81549faf03740e981d904213f561dc86071fa7203443bc89110ed3f463bb888b0d253f3e164824a9f9b1b2c0bd8338903f207c44a88089f97207c44a87bc848f00ec11c82bb0b2e091a7e4c593007e126c1de4fc78cb219543a64fc58b2a092a7e1c6cb02f6138a7e0c21903e6152c3da88a710a93efe3e18fbd90fa1e727ddc1f3109622743db4fb98d9a1b4c3a64fb7889e3ed631b86649f6707e40fb82f90e860cea046c63905f1022e046800f01153ec629e85548cd31b4436c874c8cc7198c39a86689f5f1bfc1b04fad8aba172a099c1330262084221bc643086d3eae1c582f69f4b150c321843a800f001c0018fa49f53150c21b481b90a6206a40ac895103d1dc63b888148fa322543e84817902e20827d3c7070c0d20ee3bb883a90db001c00085a907951dce3b9886c902f1dcc40b4fa58bc60f8a7d1c3e31f431dec3ea4f9f8c0e3e7640f889510e920963a8865085e70e2c179477b8ef620927cdc4b91f311f2644a87c89f330eac1e0410982123e5e42d8f9591061e4a7c9c17502f200aa7c8c17702e600aa1cec38507393e3e07181069f1b19942cc86669f1701ac1334f8986fa0e527c3c07f010200aa7c2cdef05923b0a7c1cde51cd20b0c7294f818592380a7bfc235048d3df639c873103620d8a7bdcefb0c923be27bcc06300ce08427bbc3a3092e0eda160c2c1058e394a7bac2250725) (ReplayFast.packedGroup 6 0x44fe2fc8fa88f4b084c0a6819b0f4a072289ec7af039944ee2618f98a1830894860513981d2047289bc84910ad44d603b8106a2673e240e691318f62200a897d0f10775444e79582c71cc13ff63b48ffca223444c14c839d03ea07e4888512d8ed6407a0d6c1ad035e3e1a885c19f221544ae0d681af005544a60da8210a2170dcc8855027845a409a43fc87f0c9d449e3c7887aa24b0a4475b51238d861d32890c6fb06c619fe33f874c845308a43b5839ca23f173488ec7730f7d1ed6401885d0a9d1dee3bd87b4a237018404251198dfe0d9288bc3790eaa3e22317c3730c5d44563a983e2a2270a64398873506ca0804872500190b6218c7ca88552012038c3159001112a09dc083502b851e40aa888d0e5221f1cf41b2510d833e442e3768356a21317bc15751078b463e62882c75522073e24880c70d21ff212c3fe50afa15e193a87ec54f1126066287dc2f305f218f415950f98b2e43de02090f5876a43ce12490f18f8e204a877cf970a9d43b6804879090eb3e4419d46b78e021442309c6130b0118be376819f06fe1d4c10c853510aa215c3f887af10960d5c1aa81cb039a1c343858fd70126179433781250c0a21d43e881210ac60a5417f86b70c5e1cba875c4452181176622b8769045e145429185d8a17f18a485f50e99f12432408250e781da439614c8faaa1b71ebc3db45d9a1b6186406a86650cc6046c08e86330bb203a41e090e387ea107a870c7b31145437e0d586ef06ad437602f8264a1b718dc0778fb7023a10247d45093a1260f8a86cc5b504c9435e0b68198a1ab16441648fcf21a73f8c30350ad87da02b2453c6ed114e18ac148887f20121fc485682e6a1a3034c08e50cf83de06423d5c14d03951c9606a811c8ca7064c3d588508c9b194c392864ca19b085c865c7591f1143263ca8802a18f03b47d550c58eb63e22803d0070399430e07690a0a1831d6c7c48ffb07c542fe0728426a17b039483a50bb90c6194285cc19f039942de83c83b4a16b41e434a4887900a221a859c76f10111e963d787a4a1630d141c750afa146153a3d4c7a9100542b60f58356a1570684854c6eb214f118c28050a587c6428e42e8884a14318e47d5509f8c863eaa84ec63105d1387e70f9060a13736fc6dc84951b89426641d880ea12f1bac28050958a96424e38690919096215a847d02120eb3e5c083506984ee399a833c16d032941663be8854a0a308a41ce504180b601741084109888a0424810503b8c6e10e2818c59320f940963758880a0470394083501b9cb6164c735500d8ea6152a801c48f1c513ff630c86e49ff318e417a47f78fee21827f9c7f106a93fbe6e1858f1b713f5e385858d0e1905be1c3816e9fab01247eb47d784721f5a7e0c5351f813f161d18fd485ef08f417b4fb3871241027c7c38b20613dde11e90589eeb08f483a48a78ea24092452c37d1ff9227629f9068913714dc83346f38de63fca432c09910c9225e1639050912b0e0c81d46b3847a1aca448c37d20450ef61d183bc91170e8c80647e58bce1f92441c2c32035220629b900290fb07ec7d94867807a3f1242fc2351fdd214e3ad8ff882ab00fc0aa4243846a090a1cbc37d072d0b9e1c182e6852b08e414a43e7874e0f9a2a6c2211f1d0f8e29a854c878f0e941e343cd874a0f32196c3810659094611b825085d30e0c17442e387060b8a1a9c3a707c50cae1c0832a86030dfc1a942eb87060baa172c38305c9092611a8248848b08d4122424b846a092a11dc23b0601213e1be8f7487270df41c9439186fa0e421c7c37d071d0ee61d183b8900f00fc7bb43b587460ed2237c3a908dd0f261d283c887970e941e5446d875211b2281c5370a05109e29d84268f2f201c3cb4805900e20123fbc8070fed1eae40387aa83e7217c0f947b190be1ec2415c85f10551fe642f884e8f2b217c3ca47a990be1ea2006c7f900191f1e3fc87c68f1f1fe43c747878ff21e1a3f4c7f90fd11de64298778906b214c41a478d90a61e3241ec8531079218e44188808fc3220c3f0412f913a04ba425c89d1135212644e884a8fe722743f947d9913a1f62397c8a70e5d1df6453877c908f229c4244829914e20a23f8c8a70fe11fae45387ea908721f4445483990fa211a3f7c87d0fdd20c6448883090472244411478b91221e2a417c89710851eee44b882e8ac722542b1476f912a1dba3dcc89510711cbe452872e8ac7218c2b147b590ce158a0f9c7b903e51e5e3dd81f28efb1ed40f9412f8f2e04ba006c77d00191de63bc800c8eeb1dd4006476f8ede00321acc37f06b10d561bf835486af0dfc1ab45018a6e1402267c539099d10a629d842887c30e9c1f043e5874e0f921efc3a707bd152e29a854a8a8f14d42a345498a6a1522724c2251c910f061d583c0a0af08f482b4869847e21a2826c387209941761d8905ca043088c8104ff78eb63fda3edc5e70fb542361169028a01f1a148074fc987463f227e7c5911f9d3fb61d28fec811b0e2c0464f9b8b3a3e6a7d7c3871f5d0bd61c582f485f70e2c17d443b8a8610ea156c23f05590ac611f82b0855f08fc15743f5875e0fd221ac543086910ce2a184328873150c21c433787120cda19dc38906750cf61c4833c88fb0ec423e4367870e0d9a1b0c38706c10d7e1c3835e84cf08f41334263847a098a134c23d04d1)) (q (ReplayFast.packedGroup 6 0x323c1c5903d050234545f0826b17ba09225f0c03d249a2ee25eecf9b1a2a323c1c4838b0b6a09a400d800f207a0a0492182090e8e1f143cf87d522762f3c5dc8be7007a0ee45e98bcd18fa13945f0818b02a6121c2468bdd24e319e48254c7d8b3612dc7cc4bcd824a049c63e8bcca277323c68a8cb707120e2c2da826900a249846164f9b9a2a0e24647838b207a09ac7cd924d04923e6c3e287d5111632dc89d8f9b1a2a323c1c4838b0b6a09a40289261187544ee3448c8f07120e2c2da8269001e1ce43a3859d1f3212c436f4f9b9a2a323c1c4838b0b6a09a4007903d04d60a045dc803d04921f143ea8fc917a6167489d84b11f3134561c48c8f071640f413582811a2a315c2ca8f9b24e62f4c93890f2a4e7315c0198f9b1a2a16546478389071640f413582490f8a1f544458cbe9f3734546478389071616d4134800f1f3644ee39c87470d121b7a68ac389191e0e2c2da8269001e49cc2ce913b19d533c668a831519e149d61c3838b24dd49ce65f8c570b2e0e24647838b207a0a04938826b21e743cc1dc5271808200d45de4d878aee0ad2645c12718fb0e1c1c4921d062619ec6c34c778dae0c72634c389071640f4140826b248631a45de8c27191600d40c392630f063ef462e8153092e1b5c63e4c5d824a049c62e921d18ed49be16d82d10bde0ad2936d2271efd40ce4058773206548f61c3838907160abc91e82ac9a8f1e149314c839906162c2c48c649907351c2cb8c82a4d70c8418c9269870e0e24933c135062549960ee81629c43126c710525f8082497c124526380aa01ea930c03d030e09e48e745c9a23a172292fc7bf0ee6480a92ec18700f5496e04f82b4a4b3024c05c45a7a4860e241c585a70b5209a402f8bd4a4af1d041c3874b07120e2c15b92570ade17ec13480190559495e1c3838b056e0af41578c9ea4ab204c3e3885ea4a717e405582b4a4a300cc42f511f8b1609ec88f524f8bce0d4a926c0330062309a925c58b223f447c42f52499fca01ea923cfe51efd491629d80e703e5490e1c4838b248316fc0358268a47f061c8e8523d8ade0064134523b8f7a1f143e088150f1a21dc1a980b90886181291cc597008248a291bd131039548d60c7807aa4470254911512fa25e092a919c5a9078d48c63248604a45f1344916c06107b148ae2a884fca453092c913c7c5244b1f541dc52238f8a48863c680bc8d1b1f0c421868ca43f10640ef521d870e0e2490dc1410d0a0c4a90cc04d1f35485e90580b8a40f0e1c1c59206a42b0e1c1c59108a42319bc092921105fe0484909c8890d2148461a1907782a641dc348520f88b60472906c0930179482e3c587c0a3ef01348fb52098b3a3e62903c09f05590f3602a83cca40b00f40a98fbf0491480e2d49032a403134482751ff89a247f62d983d8a3f719cc096846ea3f3168c25b83c0a3ef168c89d51f58d2247ce42187c2a3e301347cc51ef8b460f028f6c66f0d2147ae2ce83c0a3d319e482e51e787120e2c8f2c05f04c140ee22a903a8e5f0dfc376872e8fd71fac3fd50e98eb2088487449c9a3ca27245c0844313992726222843f139147964e78b8308822e7a8f1c041076a43c47bf51df8ae20f5c8ef51e1847e08f417a51df88f6139a33fc6830cfd4776376870c82870c340a186790639458e015904922c5476e01e8242a3b33eac17c829d04ae16028ebc22f08ba1da47d851d583fe14428e9c7330e8619828e8c03304f216548e7c07b239b3f9412451cb8eba1a8c36f50918ea642428e4c7650dbd471e07480eb00554326864839686ab067c37683548d731ae40b8832ca38b11645d051c384f2399a8e0d1bd237546fe2cb83baa2d746f4774510d833e0dcc8b5910ca37b39a413d8f3ca37736d4773827d1cad0c167c8802b060a0ce27fac09f047e3fd28dcc43f14d546de10c81a1200f401c2a551b58ece407a8d9cdff0592399a8d8cdf30592395a8d7ce651e720b246fe51ad8c061c428d5c17b09cd43f610f90fc9f0339ac7c08f40827f04fc09d8210a353011c04451a7802200640444b598dda1bac5ac51a5870e06c410851a383620d928d0c7310df61bfc7c68580a33f13c482f519d8eae180c8bf42fb84a60bea89fc2b10c7644fa8cdc0d30235466632180f90871465e15d8c56a15b03cc85651959cb237d415d8eb6a3270d5c8c78f88a18b0a441b486ef035643148c8c357231f1fcc3fe518d813e462a8a5d14b0771462e2f782b0a3130894862516ba2d6073243fc72f10fd3e5e88a8f970209461e07a825d05f1461623884e2a0b314d4277816d20b2153a8c1c05304a145c63219170a30317dc159517f8dd61c328bed16b039545ee0228084a2ef087c8bb517982f613928bbc4f12123152c848870aa2eb095487d50938ea6424a8b9d04905f145c607c82f8a2df10dc81b909ea2bb0e74399873522b945b687081cca2d71ec43fa5169a1c21c2a8b3c04901b9459603b9074a2c70a6c7d5515f86ae457c281516186fe1fc43be835502ca0bf419c515f8ff21fd2280c1a10a01456e12982f505e61d0c8ad515d84a60be48adc207067545662388fc2a2af16fc03583d8a2ab0a6484fc0f9213d454e05c91518f1e204a8a7c7290e1945362d5914b8b9a45263b9880aa28f1bfc1508364a2430e1c89051458402047a8a1c375226545063d387ff072d) (ReplayFast.packedGroup 6 0x8d42c584692452331a234c5e50b5211a41fc8cd288d30ea42a0853f0c92342c58184691609328e62d9257194532c616482bb196133a662d925719d20aec6514ce98072338c2c5928910260ee4674528999c61f1c93e4ce998b610046614ccb939235ea62dcc3118b64a7401c8ce30b1608d46658ce905923f3c2f1809520f64a6424384bf09824a2294ec03919c6162c20b8cc30772204c3e38cbd058a49f293bc42324ed4a261d387bd0f8a1f541dd8d3f1aa64a243368562a537132468252998a7a14fc3e287c10f1a21dc05e8607252f070438285309fc3162c7f04c9d9ac241b464e52958bde0aca949c325192941ee254907aa523314c8368c6ca51f08943ad83971ff63922946c0131f314a2e22080e5044643be8778106a51315042a185ab0b524a1e64a906d1a614a1602692838b423e62940c03b017a1e3c40983b8a4ff17bc310527d8b1600e4125527b84f6217a3bbc777076d49e65c9843f172949de02c85ad07951dd63ba88231905015e02b876ea4e7159c15952698b4612dc8f851cda39a498a932c5410a863f8a7e8cfd1101d497624f83c0a4af14fc2a1924d815617e41fa524780320372921c53d0a8213f25edc48f17b548ee2a0853f201d48a62a0853f0a860f4c1ea856f00320fd2912c33906760c1c8e7c25b0b0146e689983e2a35720bc40551498eb218a41108443227742ec1cb5133a14619423c5c78b0ee942ee85d8800a25f43fc385407da48e01f2881c05f011143d6243848920f63052869d22510e141ee2a0853f20f5415633c9054a0f704dc23f4bfb982a2fec807c3b1201d3f8e03083d49fb71c040de83649f3f1d5437591029f3708f41424d97a372298a6a8c4ab0781352e3b186e29a8345242e54d3b8b1234de13a85cc9a670b244334d2d9f9e346604a85e3247534563e38fce9a173f6c9184d01856215bc1324bcd8b0a2f34678d11d1efd3316210844a9953025405c4c8f83661442645c6bf09f9320e04a8c6898fb16a402a83ca98d3178c1a9440d8b52103214bc5e505860a5a632c5a90b9931763568720989f1b2c8d54c49812a178c7cf8352987700e40198d96986b141482e4c27808246fa611c5950cde092417f8c1d82421ef2608d1170efa1fea607d0d30491302e10b91329803165c020824a97e3165c020912e97c732e462b8be3180201042cb9229056e0ae41638bf1242a30725f1cc5717c632fa602c18900f52f8e020859717c61f143ea8bfd8b2e01041dc4be384960adc15c9207193d2b761bc8adc97bb17f41694bdba0f61a4a5ebc12105fd2f4e2d9922e93bb061c4ee4bc38abe0bfa5decc57243a001c5e18c830b2e16542c88c011a7635446a58315177a340468c8c3b195209b401e8bd30572476c3e2879f17b612345eb4bdb82a6062c5ebc6d71a812f56029826f239d2f0e5e18c2d196e32fc90e8bd5092233525eac00700822f525e9c12319152f0e65f800700822f0c44787c7049209b465b4bc380820c5490e8007178630446118bfd091e2f525e1c13517a601040038bc317ab09b487a4bd3890e01249324bc3a4d219ac17e8cf117861a425e7c00704da09bc5e74bc3a43a0bf4678848f1a152ef61c3838b0bde496a2d3c2c91efd156e7f18604881b01546134007991e490c2068007198910362ad8c57191e09ac13e8bbc800f156c5e1840d000e315c2c58f7f0f7e1dcc5e685a70816333a5e6c5a90c92172a5e1cce5082e169a206c40d0b4d2ed603c90450b9520762d4805508461dc41e5440d8766315c6478bc3081a20722d3c5a7176a2fd45e1cc8f056e48f462b82bb193d2ed60038c570ab6162c125800718ae156c2c587c50faa0ee465f45a7997e169c0038bb4977b479c5e34bb598ae156c2c5922718ae156c2c5824a8b4f001c6478cbf0b4e479c1358c570ab6162c92a83b88b4f001c65f8c8f056e48f462b855b0b16490c1dc8809102a169c5ea8bc3057a2f8c204841517ae2f6c04c85e708460d4a2d3c8130f8e001c62b855b04fa217a003cc57008200e4003881d0b4e32fa40ecc8f056e48f462b8bf1057a2f322d3cc570082323c206c41b0806495c5e6400798ae00cc01c80410ab6162c6478007081a20743e3824504d609ec8f38bfd08362f4a206cc8f0ab6315c01985a7007201040009243081a34b46008409082a34cc6138d36881b323c2ad8c570066169c01c80012486106c2068401180a303c6138c0a800f323c2ad8c570066169c01c80410b16001c8f3826b048a1efc3b98bf5177a2f72003cc57006600e4020855b191e490c5e98bb517aa2f8c207840317b6001c5eb4c2788460f2a5f0c18b02a521b690b8f7e902f02541a940078846001c40b886c97bb32fc20d8ce4977b16142e64bb98b52172a3c3c81706a5156e66f8c8f07120e2c81e85b5050209ac134800f00a234542ad8bbd18c2309c926818718ba01ec3c187871f7a204c0a98bb918ca3f246344bb9890e48222adcd15191e0e241c585b504d20144007903d04d60a045f08bdd0b2e16542c88bcd04861f142ad878518762ee461a8c4f18fa48d46244bcd991e0adc91e8cbf19ca327c20d82bb17e9156e6478d1507120e2c81e8bdd0b2a32dc2c885970ab60a045f082350b6a09a400d805104d61ef43e28f9b179a2f4c5f1876f083610045da809517ad3e6e3c2925c97cf3f948ed4bdd8712))) (q (q (ReplayFast.packedGroup 6 0x45d4015539989e227d29cbc06d03254e5627d91d6a727245c48a8580a72316bc2ef538fa6ae198a9c6c23d050522462b885770c8906560a6821d06f222443ff88030f4e1ec40ca538b83ee138a9c4c339066e05dc13252d786c24b5c1b15387840e047a9c2c20702394e0e22d811aa70311cc271537f89f64df635591c8a6f715e43225379844e03bc069845102394dde2f48620a2ef1bb48bb537583620c0c1b15373847a090419b53718be631d20f4c2130a96216442b87a70f5e06560f48194a6df1cf439a8720a2fb0d541b9819f22f94db635586dea6d70c1c7e652b38c7e4aca9afc74326bd224e18583628a9305342a4889303254da634d91c8a6cf094c9b0535f89ee4d7a9b2c253263d4d8e0248162a6c30c1c19b50858e6a1d0c842535f88e64d7627184df02f20f5a9adcadf06822b2a9acc3b1075a137a9abc41d02354d5612083b10d0a16029a9c4ef15dd45768ae887d84a621f2461caf3087e2baa460c8c1118616029a8c30706714d3e0218088a10b1a6c36e506389e2087c0a6908520c54d3639a87430d361b7a9a5c23f047a4bca9a4cf9309c94cde272933709bd4d1e05182b0a68b14440ff84e6a1c343840e543018dda0c029a1c3791481421e86e9086a68305340cd478b8f1602f299fc3031f994cf60bd833ca5ff4bfc87d49b7843e086c4db533b80c210d2868c22721a14ce63a187350db94cde0ba8482a66b10748bf533384a60a12998c1ff067942e61b790b8a60b0874982532f8eae153a2a3c7570a8d4cb61098a56a5f716a49254bb980aa4bec5dc532b96ce0d045975329826605f2993c0cf1f2101f6019807c8f531ea40cb5325827a0842991c0ef013a0284467930908694c8602080391c214c7e0bd833aa63b13e4371531b8082092298cc01b010949b6020926ca62f21742a35259842e0de4448484990921ff2905c68b0ac545fe11784590239078e01c81e324b13f2e01c80bb03c7482c7bf41d1834245b48bf41cf9f960f920cdc1cf03c207420cbc19b03c6065a0f4c1e903954c5624d8bf081eb0f5c07a82f2a6272d9c5978341143d4c460da8f86a61f019c1334a8793d62a5c1a08a86a61b13dc0b1831c956f011c0424aad93d62ab42788ab6a61701ac13252ff81e24bfa984c06909b20f62983c05f00ba0cf2923c00f248d1ed611287b4a5db004497653058fd60e4a981c7350e861aa42ed86dca60300c46d552ff813e0bca97ec207022d213e7248ffb109d1ed63ad87b5109d4bee8228078a5f316ac8a552f78aa2117a05fc253067502ee05f800301754bd6030903ea5e703b417952f185de1912977c227023d4bb600c8084a5d707d41008116a5d3089c0ef52e78cde40c2972c06107ad4b8e55c8377152d35066a083b8a5c3114432252df8bc63f1296ec5510a614b6e1138116a5b3049494e52d7814e0ac262ec73d0e6a31728a5c5892295458e8f09162a3b340bc8ec51a18e7a468282cc21f20b11f5e16187d69f8b163c7e24bcd80722f3296ac58921ed4b4e01d83b8a3c7165c8f1525f8b12497a8d9d1b31e7946b63a891aca2ef1d4c8bb48a786e2229a7bbd1e71eed4afe2d792be8b4f00e42d352d1807a0922699c2351a6534ee2d58d3aa59b00ec1dd524587064912875c22321d542c610d90b0a56f0b0c966520182ee4ada82ac48720a93f860198fe09aa3168c6a84c3b808230ea1aac37306a947a62519200a22f085c88b4811843244523f2c3a3102108e611c87e490cf08d4433484f8eb6213a8c6c2cf231940ee25791e8993703bc81d495b99d2326a475c1f50402047246fd2d111be256c1b588ea91bf0db41bc88dea5a325344b3837311c14b3e2c4888aa59b024c2f28294a597164c1dd52c9a1f60ab2963c3ed01e610d2669c5890082334a8bcc6cb22f14b162d785b10e994b0e04f809b1f554b0603483d4a3bf006c0ba91dea57f17a42cc8580a57b14b42908482a57716dc1eb52b980ca084295bc2590675470e13f91c2a56b2e845c784f11441233e2a180ef0421233646688cf0b01269e10b8221043a269a959c63b0b014ac639e8fa8a28708643ad9142914b1d6c45252af8c061d44327442981ca110c3148428a55b027c15952ab8eba1b6a954c22f08ba0472392c22d0e494a9e35586e0a0ab123424c84971aa6415469f52a583424a82951c21903954a8610c81cca53f21844028ff6a53b19bc17f52998f7211ba8fdc4c923f54a465c384ef17154a260c5818917a12fce15e8bf2979b0b245e65287883a3222928c4bd1f3148c62a08543252141b62a08543198e41b464852298a82150c943507d9f7e41f25f0c127091a2f82879c4930d2141f601e81529a17010483e4ce999d21d142e187370dc533a639b87450b86332c36e4cd384f60922665c53d0a82328e35584fc993b09f49284c75813e0ac262dc04121e530ce623900f18652c163b88fec8213088c084446998b610142344b03894e4152234cb0308d2316c671925718aa1794161858507fe319c01d83b9101a21dc1fc923118e92c0e2348c888b9719b4348446998b6338c6748ca308d2172c2a085430b5616a464e45cb8a86162c92b8cb1007214f45818f7f0f8a1efc3c687d50ee649641dc85cb01f6353c32383f719952c0e13d8d1288d330c46518c5b24ae33a46588ce3015e1d2439b866105aa11a483d8cd688d3) (ReplayFast.packedGroup 6 0x4fea9fbc4b123d51916322940496932d249974ea19d4209b473346458c8a4fdca0cc6552831513e1388e968b6f16dc2c050f19dd23b6c6f98e570b1e513c8788fcea89f0ee45fe803b1bcd3f4e7e983b4a88b3b9c72b8e97289e3b6a7c2c013003602227c1cf83288a3e1415d8e00a8ab01840444afb8b5e16742ef4af993ee2bec2778af8a8a750a471ac495092e38d24fcc4eb09e227e2a28c11305b5513e1388c5aa89b029c1ad813d037d4b9e00a801d011125fe21f897ea16b017ca194b05960a202262dc59718b541862c9803f093642d2782c03b25cd38be7828e2f20c137b66ff82711bd9404611784532021045e0768116a89716e413153f9a7f2500a852c757214a193aa24c161009d2ac62768ab0a5e316e497854479b6a3b9c13b8e969187230c57a54459f060af47c24ad395362a8c21f8aa494a3294456953f9910e4fe2a21ca9314f60dd451b50a3a146432a9cdd39b143d5106208811aa147221c851524f8132493a573ca4315cd50fe5718a3f06d62b5a85ad0b507713f967f282429c7f38dc71f848f1c7536be13c8dae8f97049c24887caa87b2fc46dc53fd86424ff418c543b891e40c2a1cc5951e8150de1398e4c9d17163c2c48e8aa86b162c2c885971ed950ce2dc8264a49716ac138924aa86300d4818542f89464f2280dd01b0b2a165c7864f5ba85e126c2488f5aa85f3d542498f50a81709bca05542d8c92370aa15cf3b093638c2a14cf0d1e0e12647145425809212a49e45069a0d23704a128da6a0d350a48348e4ca85309f41378ea0a38746ec8e18dc104f6369aa13c809102a0f92782d0610926126c782542584fa09c46d754238cda1a4aa10c81f06a5507e5c68b7b087e2e2aa0ece971b6a09bc72b541b9e560af475e54198b5e505e2cc85de9fcf09f47f354159d823be415c8e66a82736fc732827d1e6d504650684f116bd503e5c984ed143950363ab91b8a5571a949554e41929e23244bd897112c63904471540b80a63f9aa04c5e31d75386e70d81871ced3f9e0198fe70491375e24484951bad3abe1208eaea80f00fc24d90308c8b1914a02c73d0e6a4fee3528720a7b71a149ed53dd807a367a9dac59104914eae2c78e8495a72b4c52e523f9cc20b246fc4ec3a35e500256dcdbf1e263cec7328ee51c62015491f42c185824eaa525ca4b14ae2b7c1b78b4285830b0476182b91cd127664ec8adaa7573adc77d82bd1cb12d263ab913295a72d241b78ae49497292c1ba836b15a5292e51d836914952b6e9df93b494a704fc23f4a4395b6290c1b48a52a5c3089410e8a1c8c8b104432252a39e263cdc783925f1cc945d60d092a28c8b4d5c04086a50c8a00a429793aa8c8b1a949ab86450c3e020403f80ed2696186c817852f22ea4e1447592e100424eaa9e5cb6527f62d9a9d5c52b02c60c828bac08101da4d2c3a5873d0e921d0c06181111f0e45d409f8686a5c31cf43a1902f005645d434381370285191629786150e6a17a43a5873d0e924b84228889126f64f2c32292bf20a60a12970c5e90c2a107430d874327864e1491292e111224f2c95f93dca5c3107430a93c30bd24b8435293ab04820c629d5c7350d4a1d0c36f863f0102186c29285e90b024eac27b831906420c340b153ab8c7e020403f83d909fa4b1c23b830d1f0d4b869d592e10235500e3ac8396a8033c1c9368e64a1471d643275003965e10fc5934e2fa00638ba2a3c547214619329ffc21d03252cfe59f8341145d4ff609a8162a7f710fc5ae50af8eae42ba9f6c2251ff71d6c2a78ffb231129469f68a5106d229029fcc7590c954fde39a874327eb1a9436e53f387d210d29f8c7590c964fbe44390ca95b70dd41b58adaa7db0dd41b58ad8a64f030c9935225a6e648928e7d37302f64c7c9a891ce83c70aec0f153eb83ee081c08c49d9a77e087410b89d8a7d3035420f470d8dda067c38650e18dd61402386d0e10e194f9e06a917e8fef20443fb910aa7cb035416d53cf8e961d242f982b5279e028c10853e388822d729f0c23f05a1016602c8250a2c3458442a49b1843a084c4d8469f862e0c6434f8162a7bf08942a742eb851e0baa9eec28d050a017c9d6532590961c22757d3250055317639e8eaf0c2e317483253db8282120a9ecc73d0e864ea618193a906c549b62cb926c9eaf010c0424e4784563ec26e9cdd31c8e3d5a9ebd38506794f5625a81dea7a705640ef53458e7a1d0c9a2539ba7362872992c74b0e9204e4992531183724c429e8c22f01de114c08e53cf814e4eea9e6c241027a3e1a9e5c5750af619129e1c3ad27854f2609b8162a78f05ac19553c586da292a9e1c3af26f64f0607784349fd300cc7f4447588ea138a9dfc2250432087c4ea53bda4020c129ddc5f30569391e0c38e46a77308bc7d853b7844e034408b52fd83ee4bf2595c16d02d62caa757c69d1d5d4d269ac9348a70f07dc9c353b59422084c52e53a78cf64e9a9d9c363056911de39e87430afa1a1c23b802aa6f715cc9bd53ad8e961cf43a487352759027604e809b04214ec603283d6a75f17cc15853ada0a609a29d5c5af0b720a2a8a2c1f522894136181904d275307fc19c53a7a6aa13129d2c02102c507a60a6875309e207a29c2c1f727094e8e0b2833ca74306840f9539f83423f029cec5f3055d4e6e21f8a14a2eb15fc2be830d0616)) (q (ReplayFast.packedGroup 6 0x306c01c8d8f05920ffc6968d6e97cb10640f84bdf858e3e9a5eccd15106d219e29c853509e6121c24c848b187a30d469e41f183e2330241dc53b0a6a52c21e4c5370a722e420f8c1f119da15a42c183c9107600ec5dd8d19077220243b888152466091c63c8c6b18de31fc28284d1093a11f241dcced0b06219c247846d1076203c1da486787922fb420e8866977f20643b8882310120f8400183b890cf33b40f883c917da15a42c1853b0a7214d45df92331776219c24d8fc910161eec22386491b06362c6af84d1093a11f428a8baa977714e429a8495076a46ac27948678ad2160c29d853510ce0ed440587bb17752efe2c1853b0a6e14d440c87711062208c40484470772192400183e12915219e2b4853b0a6a219c5ddc4470c92360c6268d8b23d2357a433c5690b0614ec29b882d0f76205440583b900060f844338c87080e359c8f48d54879307c42e185a50792112620e8bf68793160c02083b91012205412383bd880a3322123c53b0a6e52ca0f8cced0ad207c467085990792202440988150f8e091c5f28bbf07be01041de8bd917be14142038c41176e34cc5dd424790161eec40488150a7614d467383df0892111c080824717da101c6374247848e01c462d4867880e310a123c8130f8e091c433860320c1091e40480fb102a0f7c2c180351a32204c3e38569185e47441238c3718020adc6148bb10142027c6554c2f80ee316a614cc13185e30325d8c1dd22cd192e6098be9180e47a460b424790261f1c12343c98b06222c5f28bbf008240720f8cced03e215a42c1853b0a722ec4028806118520ed44048771102a1ee41e483df08da35646aa8c2f0c953106254905c98532ec4030805103e214ec29c849b091e30a44048771079231ac6208d5898532ff480e8c2918f200eca028bec97632ec48bd864a990f121c24a8d7f186a35aa617c4a91869192e3258c58983f0494192929c8c9707c4a47864b0c064184617464b97fa204c3e38867185d091e15e8c0083e32ec403685830e5a079c0f88727190e010468c94a917fa523c4048813102a1f1c3b88d290b32360c6ae8247189a219c32588850f2a040c1628d2a848f15b42b5853b0a6e011409b802b011e0f846b880a10156307c657824704d6020a6aec53b0a72014403083c91abd34a66438bfd10121dc440987c700da14ec29c8d29189652dc028806107923572a5bc0450106529e1358c5a9a531cb40f381f10e4e219c32588850f2a040c1628d289a33123ca5b4c87990e32125d8c0fb17620144030853b0a7214d4a548449105a1dc41e48c6a976303ec2b4853b0a7214d468c84950936123c5d894a9089220b43dd87711016407400083c918d630a463c91e918fd2ec607d85830a7614d45d894a70771346607d85831a3152de1dd909908d9522e60f84071ae111b629b85390cda11b25d8c0411762321e2cc8c869a3314ec29a844929160ed25d8c03f007600b42b6856b0a662ec460d8c4b0222042c09980c300550ef629b8539091e19b4a5b83bc988301042b485832972301c1648c0117e23464243849b1aaa30d462054b9a9720ef4404881507be101c6aa54b98936501462054b7a13211b2420c7b91081026e04d80a11f510f7e29d85370bc60f7a919c53b0a7248caa5ac27b25a152ce04a83e0a963192422354af826e00aaa56c5350a762e02a55c055079121be418886ea95314ec29a8bfd294f522c22454a5890e2fc2a47c53b0a6a523a339c67305fd528e2f183e4a1d70de487554a187121b043a6432d8d621d0c196824d05f1184e3058612a93701aca4d549f8bae174c2c0549d8d7e1b727bccf7904d1526e2df83d6a933406412554978d8e1392a48c639011a524417a549588ae1552a49c01901e2099c046467d8d0219f43a6549181e20acaa47cbfd2916111aa46c5b504cd522e418880ca913115c33354878cee19d43a65485842a0dec05a81cca9071d8c372509d81ce4272688c37922e9343e6888d0f0421520635e86bb0b0151fe3158894a8fb18a4221864ea8f30884a3c547b844201dca3cd0c9020d51de3ab8223088a153a26ec4dd00d20f62a3ac6bf09c951ce0259208a89f15bc2bb848300360f5a750d44f1d4209ec13a8e4ca8e311348cc546fa3c200ac824805f05f13efe1108f88914f245c493894f114e261a0a7c03d04923efc0a754538afa15fc0a1802aa85751942195429a8a650aca144915922a245c01553b18ae24ec2a36c6ed03c151ae19083170cf60c4aa34c5650ade1882a33c08700b6018421c50e9888643a2a27cee7289e395aa32c3d900ca3ea29e9c1f90402034497493d302ba471a8c9c5eb0c411fce39e87310cc11f7639e87310cc907962eb85d30de107861b482910eb218ac0f082e703ca07ac8c941e18fba40243f987fb06ae0784865546399d2338aa30c7651f61517e2ee945d8ec6199a0abc5970922049c902415182ae00140a8545b8b66177a519c36d146516de1d685b6940f0d1419f8a06951728d454c83731515516617790b496f31d5c3a98b78a8af2e845b2837914d1509615d8ec0a18b089486252f18be64bc2745c5971d1550160ee9424a75717f49d549b1843626c29c0c6c327011d863b0839aa6a31b149a853678d8a4d9a9b2c6c126c9477e36191de8b4f16442d3531f8d964c7a985c5bf26154fee39e87352832) (ReplayFast.packedGroup 6 0xf3c1d685150d12148423c83de87c3082410380030a6a1d0c31f863b0862139427383b10cf213e44bc83de84130f8421e8bb707c21cf410484d70cbe134421686b7191e147c410447993422344473847912ad208629a872703ce07b439580030d122e8450e8a6908f22d3a396cb3f16e9197e21e93f289af14541f0447986e610be8b487aa87c3082427c881887bf1aa42c04209800614dc29a843d07c208243a183df0cf2138c0fb8fb117310f7e3a193590c76121c0019337085a0f7c2d18f99002a16da1efc637000614dc39692b30b3e166c23c83df085e2e6a104c3e1090e000c29b85330a6a10f47d4843904120f3c26d84d70bfa1cb4410859b0cbe2e64723843d090e14dc50d8a67173605343248c4b20ba2e42410c3af10451cb629b897489b70ebc2d18f99002a208a26bc40508f3121c6a68d8b092e1224626905d1b050fce1d7859f190d0f8621e83e1176d0826a4386790cea082427143e187e60fa41f0442f8c9235221f9c003087a10bc33c874326b218ec31f83f30b010f8600185a30b3611e41ef8d3507c235221efc4d707be35bc6378649291d135e40a880910421eec41d8bfd190911e6001859f19cd10be3a18ba709c610b45df43f38a6a14544bc4003908a145400141b7836e00aa0f8c75d0dbd000e29d85351702211426b800303e21cb429981e70e4e14d421e842f07622eec23c897925662eac26d83cf106e16041f984371f522c5c10680ef0e9a27343b18b9f1852147c3b38b6528ae4fc47df85fd0ff617ec804902a97574acc219843907e6081ca4b8580885f21141f4884509ae10f4217851104023ea4325c7430e6a1b7a217c43d108a14e429a842f132e266400181f119da1cf441b84330b66192c28c8baa977f07fc10392b10a2110be42284d7087a2e9c21787430e7a10b48ea84e2885f10f4422842f040e2eda217c43d09ae2e9c42284e30e7610bc5dbc3e91f5110be100842f0a212e9e27084df040e1d0c21c4ba58b261a425c8d4610d7e4e2a1c9d1010725211640c84d70a6e14e45c888418d7e4722411c3eb0b01135e5d285370a6a135c5cc464b890e360424784931045135e5d284d70a6a147c5d044d7974a14e429a8b930c962efc21e81f1174a2edc29a8841075a135c4bc884489af10f43258bb7177e210426b83ad0d6e2e9c5d281f103ce14d439e8c8f12f229a45a792b30d0e287417e814d22f92efe21e81f10c962e945db853507622eec2688479086625e49594bbb8a7214d45c94bb78a7614d45d28b808d6f06f435b4ba7974a14dc29a8b990a322e9429a8b8a974b145427c83c890cf14dc5bf484588663ea426883cf040220dc2884841a68a10ca41cc5370a2a2e2241bc6f90dfa160241ac6371f5120ce204811a906303bc21c48239a9247c4625464b8a6e14e43258b910a7614e429a851507d22e9a325c4f90c96206629b85351731192e676864b0a0a14ec29a84050a2a147c1f48519174a2ea42478d830e0e348a325cced0a7614d41ff84050a2a147c1f48d4d17521c1c68d44f3802a009c0b1446d80224e921f3c5b10d8616021f0c6491869000e1f38ced00060f8466043e787ce000c0f884b1078210641ff846d0c9230d45ec8c6e88db2edc41b8bec87cf33b400183e10c9214ec29a83e7186a13cc919846d103113ce69783ff1aa90f9e676800307c20f9c32585390a6a350c69e848b108213ca325c3e70006192461a864b07fe35aa325c0030c9230d4676864b09160ffc6b3464b8006192429d853518362114236c831088d0f9e67685870006192466d853b0a6a111c41a88710b8e174413583e1186a20cc41c85ab07ce10641ff8c6f17b230321f3cc1b0932121c69a8c3d1926219c28281370eda4dac23f43e18c92161c41d8c35177620b43dd8771101648cc7e483b5203a222c247803b182e101c635400399da161c65080031a9a2eec6c583e70936123c6268d8308da13446af92330ee20f844048d71077200ec63f446d826e121c29c853508fe14545c943e78b0e35345dd8d8b0a7214d41da88090ee21ee4919846d1abe360c26883c90a2a12745d54003883a000a1f0c53b0a6e2efa001cce1194233b42c3853b0a6e10146578cc107ce301c91988190ee2208c40483b9000600ec1f08c0c87cf33b42c3848f1826126c274853b0a6a0f0c26883e70c8e111c3dd880b0772222c01d8c1687cf33b42c3848f1826126c24381f119920f9c1238be90c9604dc2bb847f0a3e1882609cc13048e359a657cca1198210146708ced0b0e0ed440487710f7248cc2368c0717ee14e41238d67093a32ba603cc07048e355268cc0452235338666d8ca119da161c5dd8cc0995f13445c34cab80963e62650c41719cd2106420846c990f17b42c04c7f87ba522a1f3c58718fe0b3c64383b9101220541f38ca0990f010462c4c7f8b0e2fdc123c03b048e31e640f83b8982f304c3258c07176e15c460b4c6b981a359ca028c4287cf14ec29b80990bce0f9a60bd22f182d20de324853b0a6a111c41b87c7193930d629d853507be111c5f2c7bb104107c60f88c3517c930de35f86da986b16742d08c37087a198c3248c34986f16846734c358a6e14d45cf8515173530be00d8162983714e429a84f297b314ec29a864917b2111a5f2c1f117ca167464285a10b06306a614c5370a6a14842938b989837)))) (q (q (q (ReplayFast.packedGroup 6 0x24f48ae905b20fe24123fbc39b033e0dfc11882150a7603943fb8945133245743b5877d1212267c3c880770886041a3fbc3730dda0854220909310221fdc2fe8857051e1ebc16b80af1abd0e6e1189111042a4ac44a8893712b203948ae844111f245944084381918a245c88888b5042a4ac41d783b1070205ac11888c7115625444ac853b01ca110440888550efa06740d089550a221cc41cd48ab82d60e0415b821525620e840cf8373119622ac4c78753119a3f042a590070c5e03fc3238ef325ee3bda466c4f109de26249b5898a9197067c0b58381042a14ec072877d03e61eb43fa8d5f221602bc14782d0918f08544c9895d134614ec072819f19b62184810876b1349231645a92b1118a039446548c5a562321448b9111116a085446688d7118a231c3768373033e08c43b5839b11a623543999161204123369588c85222223340cf88c6990b14ec46548cda562233443088cb11ae08c464288d2919b0e0410a879702ca05c42be856b0af215cc1d683b1119a139c399839a922f4fc448b53f38052007c012801712294fc611888b5256225ec4b68215130e0dec05a84411022215c3d78d5f254a4e961d783b1129e1adc4bb53a18ec2258a4ccc3ad076205ac0b68945189e2662327c5fd0c9d4e2e0fa839ca6d713dc99453598c5242ba9a2c62f10214cf63bf807aa6531afc9ac52cd86060c6295dc6bf09f24d628eec37323b94ac632183ad075e03e421d52ad875a0ebc31b843aa55318dc219529d8a4e238a91ac73d08753e9607c8fa4908b164c42252338aca15c42e989aea35745c495d82f88a1b1d3428691aaa45b1c7438b874ca44f167c899520f88a2526a8eac303145546f635486e0a35719f42415191a322077a8b6d16d067546460d8926ea2db16ec365922ca2d30c0c9375153887e2a6a8a8c45125e9424e10c90928d471d7436e86e30d4613f28a4c5bb0d7e48b28a0c22f28c117a62f485eb0e9944de30e860f0b0144a61769129252944ce81785810bde3eaa891d12b044e084408e80c11f2144062f485ef218d169635485a4a1d30aa431e90c6a19b032416a5091853a0b4a83cc49721f141de0ba8fda9d1719e424140a5814602942fd44758d7e11d2741c7430e6a1b8a740d4351d163a0c2c28e808d2f1a5c3508580a0bb08bc08e503387d617ea815c2b1055a17dc1b143db8b761afc1ed4ff18fca00ec8a94fdb8d7e138a104c76304113dce2f78f729f4f00fc1dc4fa18e661d0c3334f73a52a0abc05182f88473493c7d082389eb317bc16786209c8f46f462d4e3f81da0be222ac0ef0c6e11547d44e3d8bde0b3c9564897912e39a41628e009b5f29ec4dd807713e9363e365933c9b1740cc9674d378b5634da6c1c18f24c536060298273246935ae2538d6a9aff0b7495b442b8856526a6b8c5d7290135be133903d00c63eaa6a3cd470f8935ae33c85050905109e072821706fa14eca01914910064e8421341c381ca14ec3ff88030f4e1e540f981910386040a213c80110c6200c41587950eb20884a3e862901ca161421381050bc602d405886071f3a528a6b3c36b2199357e0cf8373039935761628bf09ab3141481d4d558076163c9138fce9a9b12fc2364d498a82448a6a1c0db05b534f611380d3241d34d633f83129a5f03b4954876908ba10743324d2d8886428a695c0ed27cd34a6336812720ed348e75a8ecf069a3b62670c045295d336e1c0816b0f2d32be0ff836299431d540d08c0a99270394874450387c644dc2814c8f86d643340cf9190990f1d9c1cd476b8ed60e6a642c4411021224e37d889298ff512c81e866698df09b41378db498d736bc74b4c4b8d4a1b8261ac6c10dc53076315875728ee11148994b578b222d5a60dcf5b1c7d305e9ed8c4e9827065c10e91408ce704b43394c0d825a30743394c078b1609125f6c743216a0cea5f4c5dd0cc52f662ea85db0b012eee9948210975f0ee45d6d151016d2eae9ed903b06312e9e2c785890b263dca5bacf531eb2124471e4b5780720b2469648678846219a59fd17926164c7a538c5dd1a9528ae3608338935f4194330455b8b22156c2d3487b8f1e21ec7d349a18ec619924cbc21d044226ba0f8c6a503e125d619f824f1d2d255e107853d03fa150c08e89c891cf15042a181ba91a3103c33248a3a2a6222a433d42117f9211624792cd20f2508a41dd30b01f2526a41cc2192121208e0fb839c90431afc26f47d38d4e1a642c0465f871619043a64209a0ca199a001c53b0412000c4334533a7a640d2104c515041106ee2d983d2836f06ec0db44d7a2da1c2a104d4ad0007082426b8533000614d4290871b0a321d9c5c58ba10a6a135c5348a1d09ae000c344872b03da079c393853528ae10ba299c81909af1d9410443e188064faa104c4d707c2082429a85191715135e1f0881888f3476c01e81250fa50f86291820910710f260de870106c508261e48539041214d41f08a2a8863228c4028f8887c308241e480030a7214d41f08a710a6e14845d643e18a7214d44cb89990a6e2eb4344872b03da079c39386a90d4a1a6c5d792b3085e0dcc1bd8b5716023f6c15094811fe10f2628a83c887bf16cc91643c98792082621e820903f20f7c40c84f91f610f7e1f0843d07d210cc104851f041a14cc00194870e5607b40f387270a6a1afc7f8874d0dfa) (ReplayFast.packedGroup 6 0x34ba097c54d21da2252039c92700e609340c1818d075a0ec44598c4f01be4fc48b0801f002e0214232894f116a25cc0718539025e260c0d181f30fc6427448441a38356067c4bb88e30a3a145c27e412f81c6458431582e90fc621740f994770356067c4bd89770a2e238a039c183031a061c45983ad0762313c191802501be15e415a93f104d6458400f8017010a1194a478cdb03ee0bf445a806f00e6253c49388a912e6038c29c828b0b86177436b81a3130618ac60e897b09f625c417281a705220a4c1cf812f039a258a0d3c3ab075a0ec47658ec9091e3b320d1c0e3115209ac8b083a10b86177436b89830c5630744bd84fb05ca01642d687cf0f9a206c3f783cb068e110c4ce888503e6068c0d3877885cb25c401483ab002e0ec41748e1d0fc6058c0f98517035625da0e6d1830d6a133c41f88050f2e0d3c865412f8a720e841d583ad0f9e1f343e4877910861ef40d182430f6e04bc73f8e8708d6119c5d240dfa9160d0449d82e50d82037ca458345043a0d041be83b1075e1adc1d691d5060641340b281ff040e336c4818253039a22c491b93d9087622dc4799161131a263c9cf88e491631b049bf88b905d622c44c448b9a3aa081c1d683af263622da458c6c123aa059482683b1075e1adc1d68c4f132a0df4175898d1316264c29388e5215606847dd42eb875a0ebc46941cd85ca1b0482691d529160d1406f890305d64dfc1d683b1189e4a740b283b1075e1adc4ca821d06fa22c40d0877d0f5a261c1bc81cd0f5622e20e6c21d06fa05940d0877d0f5a081c1bc81cd015e45fa458c34b27490bae1a593a50606336c129824d23aa07fc8b088d5116222ec3188e4910aa4024175835e91ab1b04826830319b6094c8ea820703fe05941d883af0d6e0eb46278995043a23544d188f3117a23a2479c0250af20d7c15880d1206a104416d48d58d82413491b821d22c2152c1818cdb04a647540ff8165043a458442c87a711aa0adc4cf932506321b5c0a2939705192356012857905620d7a172d48b068a0b94a458345069623e418191d503fe03ec8b0801f004a15e400b835f05620adc4cf83190dae021414648bf849a0ba245ec37d0342304206fc0df1167522c426c34112751f8614c88cc88c7089c84440dfa9160d041a280df05cb0c0c66d82531205037e45986c101be413417240df81be0eb41d780e301ca1f8449442e591661b041d683b1189e07ac06f83af0d6e22fc1728763255a118c4268545117a039c482895d0bba328c36e48bd8ec6458449788f3125a177472486dd10aa1aac42390a91255213606f884d126223cc22e933517d1213606f92ad01ce25b2231c8b101ce22da172c8b301be0eb41d7893308c622c445e92b105ca1f869ec843a88c722cc46a915d124e0b9636081eb07620ebc35b80e7131e26344c591d506064dfc0ff8cdb131209342319097109a1f8417248bf926a22fc07394a9132524ce4599235127a24cc073899129534f648c752358d82037c1d683af1162039c45b9235275124f645981eb07620ebc35b9161127a24bc49683031c922154423909708c624ac3558318927b18ac8b091d5060607fc66d824d1c92215480482e586be0a3c17248b3923a038c07388b311aa24f2a47c6c10675436e07190db2909522e6438962a8fb313c49d48f99d56266447c4909921225b24a9c3ad0762254c6278936a8471914332515da84645744945457843a500aa1ac61f05b54ac6314862b116e4ac445854238c5218c4499529fa53e4f7aa10c8b5088211144b689091305463e1d683af231d4fc61bf8383123d4f0675a8e57057a3ba29d0ceb51cae0aec6f95329844641d2992c303062d229e95488a6932b14e429b8994a637113421a48d5875a0ebc46a506b86e641aa4c5c3ad076224f4627898a925b0eb41d8891d189e24b297bd32510ad34b63148d2ca5530eb41d7843d087e4f044b652378eb61d544d151cd9cae49b476d518f81de10ea8b0d1cd12f645848c7499d8eb21942288c511133947368c78523119213b44b8518f92e613a49945165a46e3efa8b0c4ef119145763158990a217085c0d081caa16f1bac3aa870aa0ff09e487c505ba31e0d5282cc0b51815401e7328f3b9d7e0aec6fe4ed7840a1d3274fc597263534be98d848f23e9336e3608336995f0eac1d7841e990b108c969881f903e320a5ebc1b106bd29c62488f2e812f42dc3484057812e015a4d2c753273d05be0b784452001267e4cf92391cc9267e1d58f0693371d4c803499986060cdc19a873b195d25763608a7088cb39946df83ab075a25741358f07006a3c4c02a83b11e5e165c772828324c238c44cc8323189e25cc2328f3b091e43e2232c3ab1e0e165c1d88f2f21f2092418a846508ce1ef45eb8ed69333007c2b9893b04d20e041a091cc92bb240c77282731d3e3aac1c08345119125562c7888a92a31cec39886de80b316b402c49178e761c82484c44f075a0ebc95448d78446111485248d588a24f02469c4532781233606a82d0919718e469748c789fa322c27348c58c8a431a1c0c381115746d44b1439b843644d21c0c3810736258a3fbcf9510b60f8a1cdc39911c50e064b188b52742245c462838122224ac41d683b104620e6c4c9895d1296268c072837f033e313c3b58441133626943ab905887374ac41cd83730fee)) (q (ReplayFast.packedGroup 6 0x3a943ed90191801078611e87a30696060c120823f06c21b9c1af81b11d22393c5ee891311de246446d833f042e32840f08f9f00721654a4c82968feb090411e8cda8fc7090411e823f06c20d7c39d93308fbf08fc16047cf8bfa02bc16c47cd8ada15d42ef408384da09bc0418dc68f470e643c8c241062e0c6435584f28ef30394a3c472386da2442388c91312ce0dc44a6470f844234b236ac36d1f7d1b3e1a2947a8d6b248c327c23d047e4d2c7fc801d047a0054042864f0ada08f42ba82830bbd1a8e2bf856d0af615d49c9464fa0d20a1c47f45d99bf20aec73045ad847e46522bec23f05a60b442fe80af03a115e611f88cc837b086c03b8190830706f40c145738e221c8c387456b84260d543fa917d10ba062c806454d8e761ccc9c583628a73005400e80848a67005c299451b8b2e502a28bc5b50502415a288c4d122ad133e1b1835f08d717dc63a44678436433c081401f844a10fc314801e88cb13dca3a445d8d9e1b543a643b18b56162c13885cc875b165c2c48e6687571af42e04367808e021a0f0c755225e0e420e6c0170df61bfca4f41a38432085c10a89c68307090411f870106cd00960c3818b1b7d007e3ac913a802f060c4818017003e02242b58573039a191c2ef80252375060e0d1826b03c20eac0128edb07623b8c13586d71dd6406c0c18e568703089c9ea42eb8ec6420a0e6c1cd05d609ac0f042eb85d607320f0c02507560eb47738edb1dba497c72b41cd93060784481801f039a15cc1338381004a0eb449d88b5193641bc4b6892701ce18c412782e90fbe40243f687fb0d72214c4b992bb12f50e064b1912d1169078600b801f01f6021c0f080251b6907860e681e113061d8c80f8963003e15cc133906f120624ec4ba8926868f1d6c94f41e1916a240c03b88c8839b07841d681cd03460ec4627801f002e02241a3802507560ec47718edb1b6a3bac01a834f8cda50ea0f0c1cd03461b041d683b1189e260c0f08347994613ec4648971004a45842928527130e065447141cd92c61d9c1c081cd1d56208ca4741cd839a0bae2ee8982839b0a344b1801f002e46d404241a3804a458477240df8502177a039c6c1052100a621d845e804b2324039802512060d14455402580e600940e68029130611742ee938e805301cc8da8963043a0d0401282eb257645840e6846501be253c49d897312da068c0b68629031a249c07392450fc60ba41268282804b45840e6846500e6037c2be8029004a0c4c8da896306820d1a012c073236a258c1a28903039a0a34039834f01be07348da8963043a25ec9549161004a15e42e184670506094c15a932f10b6218c5ee864c88cf4584954932f10b6218c3ac80250af20acc8ad93f31ff619441b4862b123d0ebe85d8f88869f01cc8da88b3039a258c1a2890322c211941d683b1189e13f435586c1130607863b185dd0db9073603991b512c60d0406f91610afa00a400f80170112073415b899f03c20a141a783af08ce4ccc1898347868e0c62233c01f0ae609a436083470dba1d8c4c143af869e078400b801f011201cc8da896306820ebc99988cb128d0ebe03982eb0eca14f40f08017003e022406f8285049a001c2be85790ae609a43608291075e4dec1d0874c875f01cc0e68017003e1764044434f83c2005c00f808901be01cc0e68285049a001c2be85790ae6191c1a7853d0eca0bac695826926f61b043a6829107431454381434f83c2073400b801f011225ec06f8073236a258c1a09161056e267c1a387590c8e08740128579109a1b0499986dd056a1cd48c7915d2552153c42d88630c9e0b4a1a3c3ad07621a2435286ab09fa131c6278953128a252c49f836d22ed07868b081cd056e267c00b801f011201cc8da8963068201b42ee82810dae260c0f0875922c2087449d897b2552523c2a7816510b21e9c9ff82e5828a0c820f0c073236a258c1a08017003e022414081cd1276523c10393e6839b005c00f808900e646d44b183450682037c012857905660b941a381cd05024fcc4c192f3124e46d44b183af07620d3c4ac894503c2523c37386ef03fe14421a7c21d22c2253c95483691ff507360128017003e022401481cd07420d3c48a846713050d3e9b580250af20acc8da8963069e1a8c3a190c688cf00942bc82b3236a258c49d915b114e2564498946d13450e861d683b128fa13f21a7d36b0a361a8c3608937121e24744a290c512850d1e039845b002e007c04485dd00e6037c3b182e5236a517c3a18e830dba0d1c06986ab1c810d1e1d683b1270a139c65142e5802e007c03991b501be00a401282e51196149c48a80250af20acc4a7892714964492172c52508b215ac2bc8621045e4aec3b2853d004a0acc00b801f011215f401483ab195e02bc08585270a2a06fc3818be3042205f48ad93c329410a4e31588be85231d749fa41cda2c20eac1d692a2834f31bc6354073803e15ac2b98017010a01cc0d38eab12060d141a18963039a177c83441cd8ec60e740fb948f1275069e0398381068a240a039c01f002e02140398381068224ec0c6c253050501ce8b0801f002e021423280df075a0ec49f888b3189e01cc4a788b5124e25cc0d1821b01c614e40b6877d0f2e1e8c3c88851032606344bd9421020d06368b0846509f625c40a688e30a2e226c4bb41838cda) (ReplayFast.packedGroup 6 0x122483d8d88933f415424a848b187e41ec69f4995a81e13ac2788a18929f2d842778a0c91cf150429f8cef132a19bc336894e869f07f4105834f041e1504102899f1a1e26749448b0328c6286468688e72535267e29e854109fa12cc4cf49a38e6e1d1458186de869f318c5e8820f041607f41028c3913460d3c68749af80662f521a7cc3920f6343401994630dae486468b834f1a05268e83d8d0d18c633fc4d18d0309122fc46ae82c717fe107468949a387fe105c20c840b1a0e344c5ff8b571a11267e68b899d093a12d46868c39096219b4a038d02933b1cdc3a286de9337164c71049978c1219924caccc3206233ba4c9d23b19492646164926c931f12f48f7498d896612f46a2498b8912478a137c03300a609bc03d44f589ea48c24c4c0210565259e2c58966930f340c1058745067233d428b92930ce5261602f904293071d149b6497fa01e356a4bdd2c3005525e62da85de92c72e844b18a208eef00fc3bb497789923fb24bacc53191231b46338bef18f632043f284c91609228e08088a292e7239c663496b8cda19bc4b58c7a92e3150429f8cf9201e35a24b6c5410a7e33f48078d8492d748ec62f496784e243da4a7c94f1969208e4118a6c92c713bc5cb495d99f233ec2118cf692b311a460a49538b26342a4a7d00f19ad253611290a29297014c02a906c92931d0c39a863f0c76251e4a186de90474f1452b454d8a9a4ea419c873110452516306861b11e9250e354869b0b01185e3af861691bf517c2ee9085116d185e30b88df0cc925069859178927f0a14045493d830e34a249dc127092211ba49cc59700822f6a49bc0b51f2d19463ab8650926b1d947d4843303f23ec427c83d892671ebca4249318b321882497caf913f227ec2768b0080d301a495c492d815617e4158492b81ee00aa494c3752181249e06592e892474c2c21b949a86cf01841b3491f83420864281491d888a088c84740018002002c0a94879808209e49248e9e907b20f443c491ba672198248cc6790956412a2e8c5b5047a166c3698fb9290e17dc2c040df8b6a037a2e7c5d10aae173a104c0311809005e00b8208922b005c8994913802e448a488c017244d1a5e00b8696921f005c89b490d802e48ca485c01722e5242600b8d70920f005c6704905802e2f623e9c0170fa520de00b883687cf005c1f34903802e26ba0dbc017036d23ee00b946e91f3005c89548f7802e4f4a0f2c01703c923d600b948090eb005c43a48f3802e527a309c0170c2523a600b8eae91cb005c99348e3802e4892470c017239d237e00b8c5c91bb005c98841ad802e06b246dc0172779236600b93cc91ab005c95948d3802e4afa466c01722c5232e00b91c69193005c8ec4305802e0c12460c0171fe922fe00b902e9177005c8d048b9802e3dd245bc01720c922d600b8f8e8d67005c35948b3802e4052378c0170de122c600b8f90915f005c7c948ad802e3e1a015c0170055160600b85808ae743fc2b948ab9d8209c474748a989ee1b7a453c3a325a600ec859489b92d625fc4bc434d869a107a44ac73d0ccd214e1018ed6909b090419ac23d066915e62b48578907f08644cd454989e2152236ac7550da91f8e315899c8fbf163c64247db80760eda3e7c379194111d627b84748f571d6c9ef47a3979e315a3c8c58b29691c8e11289968e230884a01470d89f22e42358c75b16f1000e0018cd08d47000c69c45d9800631ca2d6c0031af115fe0018d648afb005c16e86b5209115ee1b9870c88ef15fc23b45798ae24e9a2a4c2130a9114e610987aa872315c49af435f8c3e4f921a8c6bb26d10d3629083f484e7069c7268e5704e6369a194d41b1cc10b862ec8ebc85bf03bc7d442979bde0ae46f240838f2214bc04141e1a312402c174408383c210743ef808283c307842d6808283c3261404182b70f46090411f837706f61c445eb88e081071a8c04193e1047a0a0c06a85388307000c69040838f46090411f818303c223ec489894d01060a5c170834d05be394a170c241047e395416fc26d1a450a5e120823d047e3a3c1a68e9481074f843d188fb01aa020a0f0c2df0af207840c187a30afe15b42bd823d0aea246c488835f0eaa3a6465d8e5904da0e4440187fb052e087446042df83c2060c3d182e112362444457835f0eaa08847df8cbb05bd0b863d193e10106036c46f4083803a08f400a8e99010639620f0c1830d6a0e0c120823d047e242c47788f703c21d542bc88ad1d3232ec75b8ed101c6088436a82e106a2200c3fd81f30e5e059419486b1067a23d21afc72312250b7e40187fb052f1ad41c18241047a08fc74c8eb71da2093c17082df06a2243439781f30d624e8a0f0c90b06da23da0c1c18312161f8c4a486b50f46259c11e89748307090411f835f03621f8c3d186b5047a060c0f082970afa25d4470457d8d6a1e8c120823f06be06c40c181e10fc60a5c1278379122615f4168841d069608f411f8e511d26101c75887db0fa21ef420c8c011d5915f63d18379122608fc5ee429792720de446e41e191f60de446c41838f461ad40c181e1049e15f44774183848208fc1af81b106c21b9c3f18183127224344a088dd042e0a5a2bec241047e0d7c0d8818311f6241c46c8755042e15f214bcca10f9e44120f0c23d1c9e08fc748834b03c23aa420284171d4e))) (q (q (ReplayFast.packedGroup 6 0x774298924319ba08141d986a5133d083e02b820515f21224640415597f2083c6718155040a1e6c87c826b12b60d3c0219102841f25cc0aa8205008246fc404812121f2101c252820f0476325c1368d06847741ec2038d69069e010c3a4823d00be145c25883230ce633e409a897a841f05541028041237e20243b881fd24ee32440fe820502aa01048df8809102a1dc4211823b024212941a78749041e12c47d5834f0a2e0c8c02f823d0086027c0158123026a0bfc65a44a580ae30c20aac20502aa163c9434155a8c6150c1a792f5080e010c02b81fd040a1d240aa851709620c8c6368c7118562be41da84231012048440a8673249e317c62a8135013e23ea0aac543069e4bd46298c6d080e07f41028c71076a3f7493b4057840a1584248805724ae1014203815517e232c45f98c2082ab055466582050ac2124401f8057076e20243e88407080a495c2308543069e518c97a83b318aa25d46448bef256e0b742584155840a00fc2b0849100ae0edc40987c7080e0f740aa84a5184a3f3c64640578ac2049c102849102aa150c1a7946325ea00fc0fe83a30a7a150429f86db1ae62ecc6b184230d260edc3bb880916fe2df45bd8b8112d213342958057134a2e1236dcccb040a1584248803f076e204c3d086db1ada2f8468346db840a00fc2b08491076e204c3d08543069e518c97a873717c23414349c2050ac2124401f83b710121ee440a877103fa1324211823b127515860aa8cef1606335a11dc5610abe1f9a0aac7cb02aa08142c9803f09360eec4048693047632d2349c8150ee2150c1a7946325ea07f42a0853f04820bf4807896d1ab610142cc89710d2649dc3ce8c990bde145c2da83070b0105561028593007e126c1dd8809102a150c1a7946325ea150429f87450f96055411d8693080e2fea349c1fd087a150429f8971249e2574211897e84771b6c10241558e8a08142c9803f09360eec407884310261e8440481210fca19bc4cd812502aa08ec349821322191f9610287e520c11f9e1a9800907951f963e5870713f11f2e102866d280d1d161028593007e126c1dd88130f8e34cc3a280af0bfa07f421e82050766315492b841e8f3b264c6564745840a164c01f849b0776203443b88130f1e150c0fe853d01261e741618647017203ec4e444a59b2210146b941fd894a07f439bcccb19b9129610287370a7a15043a286df09fa121c25a849d094a31146238c51082619b45f5803b20611296102803f040a0ecc47341fd840a0ecc25281fd09921f2c66b8b03133e1f9401f88e68fcb08141d98cd71606267c83d841317d631447828b008f9712940fe84c91aea0814581907b247635f467d8c450db719bca0344a5894a1b6c6ab841318111b6e932834e894b1b6c1a7926509491e6e4b38204894b338c83682050b1200ec05784a50776202c3b98d3b1a091b6e102834f0a864bd46ab879b082630242088d610db61f923cdc2050766267c2448b788db70d3c2a192f510261f1c7e78c6c8963017c14090d8894b08141d9899f09124154581895883fb13a42a084a5170e08141d9899f091241545818c471a4a07f468644a58e6e260a102ccc3082e330c20587490e6e199466182050832102c4ab4205998612c420582051afa35ec6bb858d0db612946ba44b1998608141a787370e8a12c48f586dc8db70814661840b1afa19b41a792651aae132424586db19c647ac25f8c45024e2c1423746db89d2081439b87450b861b6a252c34f094a47aca314781896a490a39fd21724f913d67e7839d8072485a105c5710ad2177a102c4f50a7a1504102898d09fa3512102c4f5040a300c29e85410a7e1aac352841d0a62353c06d8d1d125e0b1c63342058d562c0c27a8d3f069e082c3a28543199635143c08c3f08d24bd46988315130e0ce43f38517103625dc64a41fd8e6e07f41ce873f0a8208143cd87cb141e0c543528363145a0db450547cb8a7a15042788b928f371cdc0fe839d041615043a28b6b14460c541a08339166d1e0627a8ccb1a8a2c0c69f834f0a82150c82a878125ea34c42648d030316288a3c0c7370e8a1b8a27ac98f069f2f2c3e58781069e13d413c8c5b105e12d42588c3f1aa6061c3cd482fa4861f2e3a287370f021b7a3cdc34f09ea252c8e847838cda24e23c0c78109ea1e0c20c841708160ffc25e92431b1a35b460c8b571aed1e0e1a784f504f2316c3c08ccb1a891e06581834f09ea09e401987810f36121c25e90f90f051e6e3c084e909ea0d3c0fe8b0304f200cc29e82050e8a14fc0f8853118b6487c3c1cd3f0f3630fc3c18fbd17c11e0627484f5069e518c2cd8279006614f43a2853f098207c429881dd18b61e04601879b1a3a0b147f2479b9b02360c914478189d214fc29e874503e214c40ae8f9889eb0d3c29e87450a7e2f043e58c81031e13d46158af90f0213040f886a90a62057450b84891f32319a3c0c7cb133913d65e080310f9632041a7818f134631ec2468be10f361e044178d8109e91f2e5e0834f1722061c3e584b124851f2e63387cb19c61b5c646896b280d2e465e08c2b15f233a467186d724323234633896b091e50c25bccb031ab51f2e63385890f9631ec581923b191a266c62f4b058cda121c3dc92129603150429f8c3295f331ec83d8c2a93f3349491d8cf2933f41544cf8d5318a2) (ReplayFast.packedGroup 6 0x4932635c5fb0b01319e2cc8c4498c7042c09988ac98bf164c2cb93ab1d1931762da86f282af061c0ab4c5585de0a0a629cbe3027d314637d86ff1209056e0ad802a91bf1aa422d88de988f11648a04c458bd2188261fd0730dba1b041344c39818622ba61bc5e90e0530ce35e82689863186c30686c898573f348ab4c2587da3ea248dc763123522563988894984348f40fc93470ade1bca60cc58b029d3056364823a9823250c36e4c0987160bd47d580631389301603182669807313c27e4bff8c720b7435a838b0ec623d411d4a8986822a224e2c53d04cd270673a8e71084639ca4d6c9c5135a0d044e04bfb8bd61bec2c04b739a921b1c2c04b6ba93a13f2107c20f142e2dac2778b6c841f083c27884ed16e52fe610f89a897e71da4a444bef8dfe16025d9cbb31b4a062c6ec4b6f8a0a493259dc13f2095289e5b78a2706822cea364c6c90d8a16025f5c6ab078117d62fa823a97d33dcc17a4bdd8bde16024c1c9071305253e4a78b6497b71a0c3814bd98c8a4dda5dac5e90c4219145da4b4b925a107a26cc3d525ca13647f5821094bf297c1b78b4a97af020c46e836497ab034c54f4bd191ea1b725e7c15911952f2e97592e897832ecc7ae4bbb97261cec14848bb91764a525dacaab0c412ece0c781871c952e9612680070cfe0cc42f4858097271a945c8c75d0e412de613388f91162084259bc4f722ad2c1639d87310db92a7e5828a9f14ad2c161bb837514d9157604180ed0aba245247dc8fb06ee0dd4537455d8c72430c8a2855d1c7923ee5b8837b14b51e6e31c92c3008623ec1c580831c7a1e6c0da88b10272145c1b187310ccd2c0e030949b23550c7e39b867f063d2c06022832095f305f410847e58b3217bc32d82810fca469c1594ab186221602555c8f508d12aa61858318953f0dec5b44a9b89b20f52529c5891a8128b602985ab1769288e44888d2861f010c02f8c75013e15bc18782ac9297252ca4d4a0f92964bd2505c943267127e66a586e10b3e23d2187c083005609a40da830f099d236609a802a8c0b163c7e9860489af068437584d685cb016c99d4005a3d61aac1728004828701fc18e824111b223a445681390286084448287410bf527a641b83f493cf148c22f49a5861e0aac01549a3a0fa476a4cfc4bd0641267691f8f2a933722bc27340a9815208424cbce611bf20b1477949938c8a11a2106c1fb041a04724c3c419130d263e39987430cc91e660938be109924a643cc498d827205f24c3c41705b5260e90d831c92ff523c02e808492f712f48f549778b2a4b424bad1b11dd125ce06188ac92d7148c4e4401d863a090446c88ad02720842002c01d04d64bd48f5840b000a105c25f841907fe38cc7098ddd16ae38aa4b4c2c912251c963a387390dbd13d616484f4895b1afc9ae4005890e39847878e2d0972130c2568f271e5a3c942ca84c90cda1a44444888f0f721f1c2378005049116c63e981fc839f178c0e7408d96ba110c5b3401d811610648f586ab003a4864190401d8b3a102c8d4801900b6017c046872512d645fc4b691eb003a25a42ef85b111863e0c0f8946892d31aac2ce896892e318cc4cb496da3160ac49d7856f1342177a392c40b2352016c39291eb00ba017c25f948f1506389a4b5c40b1c5a12fc8f549698ec61b7c3a1899711e902360468afb05f1259e54f8aa309de278a1fac5f507e925764da84411535256e9f189c292b327445c28441174107361c381cd0475244e04a84f487df06dc1f780ac837306e40da802a810f16744ab804712260fdc228843b01ee021a4abc6372721252e204845492730da49f649139062519a473caa5136a2a8c418915287cf0f9c9a4454d86061532460c8690bde107a459c2a50372443c7d548a38b32516a41cc06700c60842417c0351145206e24d90f8901b074c10847e78c6e113c7d48437268d1f962da85170cb222ec2c086c504751f7e05382108fa31b0436e47cb8dda0dcc41c47a18b2a00f48f69211111e1f1c96846b38b321acc8c9479d8f3a1e840c781891c291e866d4818b1b311e7670d8dac80d31644122405780ae01a22e8c0570ba1117602b845c8f37015c89445e980ae17a2286c0570a191e0602b922c8eef015c489474d80ae2eea3a4c0571a69197e02b865e8e8b015c529409d80ae027233ec0570cf91cde02b94868de7015c7bc46db80ae5282349c057258919fe02b867e8cd3015c8d2456180ae230209fc057027d157602b91208a87015c820454180ae3f5229fc0570de514f602b9052894b015c7bb446980ae22ca1e3c0571f710ede02b8fc6869f015c334413380ae04ca11dc0570e99084602b8210841f28442758a0e840b08141078aab09de2aa2107c4f1156108164f289e709d627a20fec8f50dbd05563b284f9186d015e2a1834f040a0ecc0fe805702aa02bc01d846925ea08ec1db85fd185631b483d87810fbe083c80e8c7112ea202492b84b10fa235fc62a43b78476322425287810476150c1a7805702aa11a497a820503fa00ec202820f18da320457c8c71076e132404a842310121dc440a83c7099b15741a9423b80ae30c4102815504762fc41628cbc847741ec102859702aa00ec24392430772204c3e38c01058a349c2448d2482ab015c102853d0a820554243823b17d643d427e8c188477129429f853d090e)) (q (ReplayFast.packedGroup 6 0xe44364875a6e621d263fd3610b012cf673b91e31ea52ce61a08b3894532dc4514834116792ac65968a1d06822d92542c6970dbd0d960418ab106c927a609e8210819727a406a80ca93d3032c4f482da93cb2a144f24c719952449c7ec49478ba61d8c4848946946b0b4451a926e9533001c1368c5694070d1419f8a029523020c4654a8b946e2a9c1bc8a92946b0d7418b4a33946a28ca544ca99142528e654489ec946b2a2c1bc836b152128ce51c8a33146930de8a2836486c30c2c1b043938eaa0e4a5eac8dd15a12f3e9dd801927592ac61508ab106c52ee645784e2975b208c1bc8b7386d62d4a590c081115a22bc09f84e6849f2a4c587824f16412b760f28cac95a3029c15a49e98c32032a477c75325ee0f8a333d49b0b664c7c1e9445b860e22da073c115021e0842065c8ef01ce032c22d866691df17744f446678ec6199c29e8f9b11dd29e65b9823a921b1d8c48649e98196039c53d48e593d22b92429caf3068e2b7a31ac6392895146ea1b8da6861f3c1c5f88e6481cf116c3b1826b01ce0c3c28d86650c6618d49c3884d26a223ca31ac26b01ce0c3c28d87630cca1b9497390b501ce1b0419d88e52709146e2e985d70d821d8c1c4865b0caa17a431a811b270e213428d8cbc8c6b1d8c36083890bd2195432d85d30bae469c97388f317ca19fc94a9307218609949a793d6861f116c18741b38366214a22ac4e922f22252187c30f0ec6199c31a80e70d820e2433185e9270e2134608430f8ec6199c31a80e70d820e2433185e904d64b9c60840e781ce032c8968ade81cf116c0738615192d039e22d8a79019627bc1c680e723ae4e54274830e81cf09ac22a906f01cd11563b1823d18fe430c31c94832202422c7c68be518e1039e53c838d01962684065876301ce11542028fb694f3116c113826b1a7a034c10080eb19ae046a53ac083175a0c824f7c345067e27ba529caed27322bca507c37315a1282e1b58adc93d34d0c58349db82b2057401548538406214c0d88c3693432bdc1bc8a3a929727a436d494195be0d144fa48df897212dc19040e795be2b045658af301ce2baa44ac9f526a62bca3f2c67b116d1eee663833a8f0f4c2c8b6473f80721cfa2f3c0451f0a058a2aeca7913b60d0453a453d8c6618d450544cf800e14f2187caf713ea2b7c51d819515d90c2657b8adf14761f3c57841e19282363a065c5e70c2a1e1c89680830bce0adc184865b061e45149c3851b231a07845dc80cb099d146e32c85990cb641bc2da855c83c30c3c3c385e708363bb4184865b1de6396446f864701f6430c75b81e11b6e03ec985851b1d310c3e2f383090caa19642cc8787225a020c187860901a62f941b8430f861e430c25887870bce196c3f284090f751f962f38a0f0f0d1eee75b8ef31d323bbc04c8ef086131e1c2f387bb0fca463444a906f0f0e179c32380fb12960c223f2c7bb11be191c07d90c3282a1f9444ac45b0f0e1eec8968083112a45149c38cae8fcb39646db83090b1600cc98582771d311eee3c3912d17aa1e1c2f3830f0836010c46f86471dda440c72c8cdd28290c3e3c381130222179c15b918d061e41ba0f0c4091dde07847784787a706268422d8787225a4e144758bce8f0f179c14b85ef1922020c15b86110f0e196432a87e517ca3dca3c3c5e70c8e3be43c38eef0f7616a472c8df50072294c13d8ca28f0f179c22d864701f63be47798e590f0e1eee20b8eec8f0f2ff43c3880b1d321eec662949a99bb1e1c74c4bcf81062a7c5dc822725d219a45d6c15d179d02b60ff80ad116123e601d8bad0fb51d3647c874c867b0e24458802b042204f419e4cd7a086077a592c6c10bd2304254cca9906862c92668c7532129005e3b18fa1002e167c36e4a85952a0d045424ccb8266058a57cc54315f1331e47293ea9987011ca2a40e7849e039a5f2c8f503992d367308e9d04da3b82516cdf71cb60aec75c49a18c2a179e22d85e70cc525b604186970e411e1e02085ab0f0d24f636e91f90dc51e1e1388a5284ef09dc51645e788b60adc4b694830bce4dc41604631806224f22f3c45b13410786211844b17ca493a073c0e70c62078204cc5e70132108c3c3927694ab40fc1e9800f09ee3e62524c04d097e3e62157c5f7055d0dc65a68a5514920dc45304cbd87121604364867f271125b622d88df056e046c7c185d72906469c4b64cbb95264fb45514cb59db2395c1638ee899631d8c48691d30cc21b7464fc63312852a6e02b8a9b04212fd65fa8ce50592315a184ce591df236dc13e8308857b327c67282bd18ad29561b4837714a932be5dc80cb06c52d361ba837b06de2d325dccbb916d20dc45a14cad8ebe1c825dcc37706d22d4a184ce591df236dc777858b00662ee2065ca9f0612089c06588cb0cd11e6e79c82c71cc90c3e3cd830e857f396462d8eec852f465414b82c5057e394a652c6830631324615b92151921328e76c8df3058a395a650c8971cb237d41648efa91bf116ca2f85dd1f36237c99c48678bce219a64dce6518b63c1a64cce5718b63b6a64bc75f28453256a4b82689923327c8cb8bf4991b16242c28f0a99133ad477482c31be5321601f8e1299031644a1c4c7b944228344eb87cf1435318e0888c6298eb19fc4794c738d920ce2638c2b3292216d4a494c6f8a2a438a636c41f0a2a) (q (ReplayFast.packedGroup 6 0x3b6c24b8e268be317c42fa4913a522285a488c2b713c91f2e46a88308a0b141423f4793995e313a1d8c3b10b1633c2350c6a108d11e1e9368f688b4b0e2436085e88ad71ca4882450d8eba2f42275c8f503e112c6a3a8894894b0e2460a4491980233a4121408989620222107c9e3154628dc553856b151902ee51c8a88811302ec023910301120174a478cc3010e129424882db1986021c04580fb041e1432248cea1150612421adc35b05ef361c18940bb894a0b6c05d420f99420d0a05dc20f05ee1b4436b80bb15062c0467b42f781762a0c04584eb021e469c973820f094a1b0467b804522fe0bdc0bd84fd0a171aac19042f78712039c8ea948f05ee0acca2c83210bee117217bd48f23aa01cc1c485a505ee2fb486e832108ba142c3c944eb8176022c2529385150613ac8ea916d0f0e45bca4d40bb894a3b6c6f9803b1dd2163c04580fb1f0a25d464b8e57090e092c48987c51dbe1e3405d81c10bce389c537849b1ad63baa2e3c6c10609157610882ed291d0d0e1a1855c89d743c44888e8109d6171c39f8df70072396a39fc04119fd171e56483b91026202c3e3877319a6171c2d48e5c8a1b25d41fb873e89d724445b786491cd2391c785420f841e330c04386e1237a2faa19fc33f0b6d12467748df31dc23b9c76e8bcd1cad083e2588ce3041e28147414365954e2a3455187cb146d097e2b785670bbd083e2528365041e3ce4783858f1bfa00ec66c808b01f63e1473291af04962fc448987c5090e3c743c680bb0382179ca148e310da61b34248850d1e5d083e67184a504be022c1b285c321e213ac541917919f61aac22c820e99f72a0c360843d23921b7c4b3894f0e9e4b841a28451143a287c50a8629237113ae12f915101150d9612f84a50dc23e8c35590f119f62a0c36d91790eca0d94107c967041e0d1450e8a1709d6286267dc08b021e2a0c228806116062cfc1ea4ac99cb63bfc503c27b25f528169c886a90c95280e4a1864a84bf097c50185af19c6192c2cd85de94073a0c12fc25f096346d4045425f894a0b6c25290f119c6280c0459385234e2a0ca4791d50962097c86392730bbd280e2528ce305b6328450149ef9dd23b843248ee6867f083c1028a07068a0cfc2758a04868727bc564834313e533a601c803d1bc12b460d88ad09407244457a8a030c92340a5b7c99d1a052c8e39e868711a9280e73492391e1523062bb856f118127964968f8293bf2dbc20f4365a35e0d92488d1b319f519a61008faa8b83277c1b689ec8b6f27945018b230686285a252cf85234e4b9c04584a51a1a167c34d86ab0b6e01142f380892206232c113805d05f219a493745b79a1a167c35583c10d363e148d392e7011612946719275062e24442db9391078e38fc51a45b78b3e0b442f788f50d36243c64382b70b6e170445f8ce927752446168945912224794873831292230b44181891124dd16de2cf82d10bde1a6c4878c87056e16dc2df8e3f24de33a69928ce89a1f0d1450b4d0d894a321c19080450112018468785a1010e34341e04d0fa206022402e948f056e33a65418ce89a1b12e43704d0b9b2e29a2684c76509f64ee2592c379168529be76d8e2709223b8a39fcdf31dce395c76f80950e7d296e11f814124360a7c01548e7949e29bc1b68a5a894b10442528ce30b32022c9c885df041a1af43c0946891570a44a3444a5a34e4b9c04588e70d4a01cc3ae8291160a1af42528d09115616843068bd091cf022c8da9385041a03ec8d392e719c651a45928ea1291e342445585a119860f045118d0b0a46239a685cee105c21572684c5ef2316250c99c8e3e9157022c9c292e7234e0834592948f236a22aa592c05f20ae099459291d50e6a4a548634d078ad218824d0c9a115bd22ae7508d071a12157451688ab075a3794726914d25a5254e33789529a1337fc733942519f5341e9d08ce89a0b235421c42f9917e0be2681ce6124723c0a67fc03b1bc90bde97990c705ee4d4445f4cfda30e2332639ce5924723bb204ccc7324723bfc7808e9b1e06026475c4cfb9e1248e4733491184be244267cd00706c90bde8f3805f23ca03b417b4cf7a2063eca67acc5b1cad33ce62d8e6499df114416f4ce99db648e472b41e19f864f6c0f0491185da2442672ce651bfa0b1477b4ce38196022a610d20d017a025475d41cd8ec607324d2c23f134918c62498630917b085c45e49158c9e2452488c64f12212f661768c209447032c5ec490b8caa288a470d1e11215232636588e08af315dc2bc48b58c9e232237dc64f11690d8637d836095332a6465b48b384324032043c087000903c607888b299c3115c7fe4475888642fa0bac17508e9133e12684ce99bb085486d41c38436070a66bc21522c9109e2218426885f084c21748bd8a6e22f2662c37520b1156e164855a860b4dcc18242bb9c26388c15d8ddc915728b462d8ded057622aa433ce571be63b6c76e8ee11d6a3b7c0498866995f3f3412f93548f371e6c77b4cad86220d8a654ce5b1e160b246fb43659cca48e478341b5836a0d92538ca711c6e12347a84c739cba397c7268e610132394a538c489092e38ea28ec4c50a3a1212187cf071c6229c418748b186724dcc4584335866a31ca651c76f10120eea64bcedb17e2395a63ac7630482195463a46598caa19642da8cbc90db) (ReplayFast.packedGroup 6 0x1b8c35f86bd0cea167c7418ac90aaa518420e808303f20fcc47a8fa90bde0f4c541886682f302ec2cc808302f213aa05dc16111da2b2411887651d06198405d48ed91da104c65048ed82c208c43b29461010607dc3cd825f196a234654186c1291e47242da89428f3719942e98c9f0c9502ee8e1879b196a2a1c4f580bb0c06370c77d818f06ee2782012d02d155a009239fc5f70e05199e3018b8e8a3b526c28e462f92ba2a8a28dc23f0a3505e6304894682c3058453d8179282615760bc81610dc21aac52944558aba11522b9c8ed14fa23c45188a7f14ee18bc459455d82f205843708d4b0d561afc4974541a87a369a22ac161019636bc6df417982f2058422a8a7a804b3b940128e3088ab297c77242b3a62e22120bcc16114f609cc0b08a530d56225435f86df0ec6097c3b387250b6a05e44f784550cce4cfc0bd909f22de0acc053855d08a214b4119433f8be2107a15cce611b7a09e4770416182c20cfc77282b90dc246f435586a50ae649fc2a0841d19f115ce2b98cab235d15ce6df8f3704fe326a15cc161067e15cc39f8ebf1cca0ae477b473f8b3208fc275457382c21e6a2a0c41b200d147698f83d3258216ec19d433f82c2020c19f8e650a3a1d8c4a386330a82106c2f78f3a8a8323448d7451d9cca3b9452f8dbf0c8e3cdc64e87bf0ee6173c79b433f82c23c1c7728a5f19e50af608089b4840b16d46b741a796de3b6a0b0c1a70d56058410281610106069c35587630d9a251c19f851d156a481c15e451d8bd21e8c547433f8d9a1d8c19f8f8317ea27b219fcc910bd1069e0b087630dbe1afc32589510db615cc0d3876b067d069e0b086e10ec61b7c35f89670d76192c4a886db0196175c2e987250ae61cfc0d389c5261e098c00c801b00c6491c48a85410a3a103ca41473f82c21b843b186df0d7e259c35d864b12a21b6c04189470bae174c3928573034e2714131801b00c6302448a82a729060c4c205873e8ae705842b986ab156608166a586bf23860812559c161010615cc65b87630d9a251c2f489ed27812a3e4f18aa309e22a722b9c1610ec6020c39286e112a2192c36f85d3128e1b6c35d86bf12ce0c8418c8135062650741318573054e468a524ca49083d15ce06589c504c6491c15393a0872b00640df883882c315cc5478161034e2acc34d859b072a020c0b087a30b6a160455ac9ed05812ace5478161034e2acc18c864b12a20e545478ab50582027c12f82b306062a0a55ac76707321b6ca4691b5248d2ace1ca8ca0955b063c0c58d9a8a3727b44a141a7834e146a54bc59d12f12a569c4903c8e7f3e0465484950e7e40c43378e5504f236ca547c573072a32d251fc59b0d9a1b4c3528c4489d7097c275893093db17cc2fb83c693d72e4c39d81f092a7254c7674695943e180c510468f82720c4a1cac3950b3207c435e85de8b6f04cc9b14573a38605821cac25f1261083e34a85590d1d05860b08aa313d6083c37086890d561a9410289ed0d7e180c37187670b6e27841ca83770ae516de35286ab13da13c40c7818b0b6e28fc54a420f93c6058455189eb04be13c44b38a9d0d7e1aac0f886df154e24c43b3860317662a0c0af933f1f9a0bf410749eb955a27ac35584ef12a2192c3928ab30d7e07c411d8ab90ece2a1c54b92e3267e45647e68395151e2d6455a82fd0ff606ac7f94a3f9f9a0ddc18a8d9c82c3058437086890d561a941028aad0d7e1b8c3b38aa313da28fc4f084f1152905862e18aa313c6087c2788967154a2a7435f87570d5607c436f8aa70ece2a4c1bb8ae282b705840ad4b3fa22a247442a81eb108e425a573c5ab1b152b8e7fb87fd1096180c8a793f894bf36fc13c8e64947f3fdc3fe884b06ee46b24f7c76d261e51d226fc4df22ad0e4e30193f90e520e4a26fcfc30eda137c27085bd261d23ee228883082f32cfc130930b04c605e4a4b48e78b3a516a3d2c0ed268d179e46a8432849f2eb41274509883e14241fa450f8aee341a1cfc39f11ce2dc41b98b4689872a9c1bc8a36890b2d7c5c7837914c90e7e473837906d62d52138c2710489077e21f9358836706cc0ef41d791f62bfc5718379147d02260448389070a06765418cb68113075c044808b033a04449a7854303a6179c25c84c300c2021c37041d7833a02240458111269e150c0e985e7090e017402180610226032c8818f85073e1194355948f03ae082c5418edb1cae3a5c76e8ee11dd6309c020880920621dc433692771dc63b7c287848483af2a0c5e68eda833b02240458113033a4d3c0308087083601740658043220646d4a478ea1150627bc552419d8112022c0898a5f22822fac044808b02224d3c2a18a5f0226075c8a084fb09d2067402e8043220602bc03691b5291e3a8454189e3146e1e9454e4a5f8112022c06a8089011604441cf8a5f15ce2fae36b832095cf02249a7804322060174a478a832889297e044808b0226032c9a781110a86067402e80610216010c8819475291e2a0c7708ee501a622544a780af080e10d468583752286302c3ac8b9e867b1b0419e49e9977a04e609c89e89487290c52f8ae6979b3a845b7d0f91cad2b263b28c34955f1d1c39c86dc9513167c2f487130c4127b655784f113d929be72c91e31dd91e1e3c38e8894731d7436e4a058b12480c01d90d293cb277c16a45f59dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125c7164bf39e52398413d8ee0856b133c13441b5804206d415a4103844243240814bf18f0a002c03d4bed9212523a5d2c7f5174909c62c5827086b7029c1ad42f98c9e0be2127c765049d2f661008bd8921b15d448642f18be60bc246cc24111b12f7611f8bdc976b032c5da44d980c213620b7c75702dd2de611e8b7894ab0e0c66e477787121dda331c5b314a9005e00b8662974b1b046084799891a1e6258ec241174925b63ae896c949f18943138562946318a458e4789894628c214ac369149d024e049920d0f120a525f4ce6105f7316c78140bf817e081c17d4be58bda24c2422c8451e4920be76d8df31d6a36d4775882f1dc12f360ad93fc8d4f1a9c11d4bb38316063c6d042f185e24d1a362c5710d8a4e222bec57d117e3eaa471ceb323211cfe399873e8d931b244714bad862603c413447839cda1e0c7a34b779f5210d431f83d896df1a140a08b6e96e70b9404242618eda3e941304a5f886e4c2c52f4b6f81e623547d44b5996b200dc01e8dea96b3386401c8de296ab09544664b4ba79e10ea5a3c01326312c96079843888e711cc2624ae788da4f245dc4ae3805603cc61246fba48203d684f80f48813102416840f58df6526c2b280f49573493c6d84ab5a4da369a49bc34b126d2ace6ed848f1ba92ab639490a4950f1bec985474d82ba1d3253fc035007e366253ec8d1241e51d253cc23f04ae0bbc5554a77a4723c32539c1db0fbd297e21a843301ee50ca518c4d1090127be9368efe8df7427ca4d86fb27620bca4e2cde523c637da4d0c24d000d1ed63da8b5e91233984794827d1b79208e2be8faa8697208c4488b2506960dcc411499596ce2e8c1bc8a6a931f2e8c5d0843f1709098698582612896018c21d492b936a2a942228aa2905f164c41740f381e624aa4c4d1f3041d2576031843883b7076c0ea8210926f3d7c8f18e7c920727445d18443170920be049882e91cb19f4827489196e62da21fdca17153a01dc4e5402987f600a23efc00f185d11f623e88910fc91cfe39d87430e8e29e2390c0830a7a5172353c5f706ba26243a4464780324a5230bc8e50c2e2ddc1bd8a5c8c2f0ddc1ba8a728c27088c49b460b9dd23b6c72b89911be5181637887208147028c3ef45a5997e316c62b4573813a459a127c6bf263902b6056824f0abb020c29e8bf287ab0f541ed931c87572a7c4d0424f850602b41d5824f0ba608c42cc86550ed2020c29386150c32182405d8be50dae2fa465e834306e232e44b3834e849f02b41d585d30462166432a87690106149c30a86190c122f945f48cbd049d0eae0568457015a1da42ee85730ba6175c1d5855d150515ce1398c988abb020c4b8898f18fd0eae11880ad815a157466d87630d821b7433d948f040e1b8c0fb81ff263e0e2404185730b4a167c00b88b70b020eac2278a9a8ae71d8c36086dd0cf61b8c04189030d4e13f22aec76b015a0a2c5418ee71db636d474b944715cd14fe243904b183511561ee8fa4879f0f3c27e439596d228841a08b3086530d7439f419da6b627d2056c19d291e0e2498f876306521b0436f84fd19b6175c041830711e622dc2f886db0bee0e540bb80ad019225721cac19d07120ca498f87630d821b7c27e808319b60c1c47985a50bae22dc36d85f70a7e0c0c2ee855d04e6191c19082c102be15ca194c5d30bba1d8c04186d70c0a02ec32a87370c25067619483850bba0672194c0830652195c2ee865b072a1812194c3290ba6020c22a860b18ea250c18c44558bba19540418455072b1b4436b834f039a259a194c76b0652032c2ee948305b60e545418b4b19110ca62eb80cb01061d8c33288b70c66177430286d729063ed43b58aa924b60ca430b86d71552496c19480db1506093e74b824f1db10ca61ca82730c5e0ca2056c207289202b24b3cca511e1257606c830492b7368c24d8dda928f316c6f2494192b62d92484c20701591e6e25a84b306411576141879b09d218642ae479b89d20a0c302c60523a6352a302c60508ae18143b480830f351f9633e847c8f4718e467e4605810602ec4868605049a1f94003865712121e8a478c31924ce0c82302c0bb0c0a23c44a08c870106251c319876312a21b6c54149418106336448689098a360b4a478c605190e2a0c98f827312cd1f962eb8083121a1d8ca41898f0cca40f49c487e50dbd1e8e3b1808312a21b7c36d890911e2098a33ac44f207d181677287630c0a259c35f86df0d562a3a302c7630106251c319866508163b6c77487a30ec6020c4a386330cca02ec2bb85e10bae243432382b70cea181436686ab078e234441b93368ceb020c4a385e10ec6191c05d82b70cea181636f86bf11a2121c30246758f46020c4a386330bae1aac1e38837089e19d2050c0a1054617ea489c06b10e923fe06c804e91e30a7410248ed93962e2c2208b7a91a3265448948678b3a47c233ac3d3289e12b22aad46503750e566d783431b69058600d83948177058405d91c314f513ae4fa84ed15dd05862aa8161046219d422c84ea8ceb05843b2825f046202ec8a08fb1010636bc0fb88d11b6915560b080cb046213ae05d8daf1b6a0fce4a08a7a82f3372c0c48e38817702ec20b80bb02c21d940bc8ac90dc21b8c2cf83f30462470c47f88f50bde2a0c9d043f387e6105405d43f382c202ec0bc86e10eca) (ReplayFast.packedGroup 6 0x11440448281263e0cfc1068027003a176c8da81430b86026c15980cb143e10f4122940c856746d404d875b022610f41a094510af613d435a85f91c7e22fc3118391075e194452982b28bf32c2c55d8629075d13d627a8897033915ee065932a89eb1f8c44391888137044c21e809b09ea0d045998629075e514456744f5822610f423dc245075e51444fd43af8eb2225c1d7433f82864b8419f8143236a2d9219fd1b5044a087c50642ab8eba25143068a84848b188c31586291c7e11444ff41e381962d9a099c3071209026e065872c804f02242ea801d004e044c13580fb013604cc0f18c610a35078e2ea826b24da32fc28d41339cae04cc9368ec48267078c2cb8eda813700740448027022609ac07d809b0266023c72b847b03c621b46f8413381f602241358113048a04540878e5708f6078c6538df11d8e04cc7e5833f115a070424384f283c7078c6f942459cae0aac23d81e3048911ee2ca85971ea90aae7638e25262a3b12122ce071c1a4c546ef409b841a08fc00e80890502009c087811328a2091446e809b11260aac48242459682022413580fb206e4b2404782451cf2379c73d8e6f1ce639b401d85e310f602e2122c2450f8a1f043c6887708f6382c99080b888f713d47068e091c0a178c5ef420d882200720daca4309f9009e089841112e9007604485db0baa032c00e820d004e06d415b93a112ea288c93f823f11822aaa0dac1b501110b860658b9e804f02241408143004e00749c2948f236a11ec28482e105a20672284c0cb27364f2c1a0900301964e6c1a08b2c88f714242fe80890502050c013801d08f64e14a47820d11d6176c8da85d5010209ac065823f17ba1aec4c9850f056e14cc4ec93fd06420c6404d8893090e0514341829b121608ec3a7893727364f2c6858341165a2b842bd8b1e8a1302241408027003a11ec2ed85d500fe02043a0841f047e02ac2fc886913be00ac28488f5061a1a1a3a0d385291e46d47c182d5033911ee10685d50d9a1b4c04189430be217a420f401d803a1b3436b80d30222042c044814301021aac23d85b701062b9c4688cd888f702bc5f1810b022211ec09c831688f70c5c044824112e50076069802725ea02240a1847b0186007223dc47b0222042c044826b199e16dc24387259cc243e4781447b811201fc04080cb0186007444d815b18c6241c392847709f90076088810b015e2f8c00e44778d7e266a04dc08306420c6409a88ac804f02242ed808101de11dc057811101361b5c366847b0042009c6298bb907be009c077869b1a0911ee23b8089010625ca04dc7410112175423b847b013603bc03f808126f2101c9868b768e8311dc325840705bd026e08880af04822ef4456809b2646192a23dc477022202bc07789e9011203bc03f8477022200840578c530102176c013847b1062452416f808901de044401380af18a623a43a08687192d23a60448021004e318c18e447b8e8623a459144778112176c0a1807f010208345fd8021004e31b465288d50c9611ec186847688f7009c46a874309fa11ec1868b22994b022410680ef023a089c5fd80270bb617540a1883107be45240ba8469194a11ec83b834f0df214c2652c2df192f0fac4824c6d804e1b5c36686d318da0b7c39b85f1120931b6013894897f70224040807f17f6020c0154bfb81de0474113808900fe020401192c715c60f7c4a486d709ee4ff219fd1e30b2a3b140f18e06836b09ac8e6414388b206d40a193d120ba083400280e922821d943688bfb067e31ba5fdc0cb0eca08348a086d10a4a17a416889308287030c0a1446b89f245020a1c0890286020c4564143883a06d48a086d70da20224085822f015e10646298081080e050c09981350e821a1c93541b5845e0224140823f192e06d4085846b071638fc09c813f0e861cd439e85f327721b5c343890488d706d4044823f192e008406a93af240e11ac1a79140836b022411f8c9718da08bc81480210b32462c93785d50bde00848c5823f17f606d2636d3d1000a31b264bc081119622b404f905c96fb022c05d4b4580723dfa4aed24112ba09a259dcaf5137611145794b2b98b63c22528cde51b2a09f46ff4a4381da38fc23b82f886d349e45be41df948629440ef8368952305640ae8a9095d3275c1bc8a0c94b303bc8b8809f227d2936579884f15bd0dae5b38a6b17361f3c5d1436986d62ba4526836914b12ba61b783751689283e26a8b3a865319fc194823a9403283c5744171965628640b88a0096eb16ac12845e58bca5022548ca9103b529c65388b74992318f44a14c7f812a528a3dac7b51715317e71784810639305e60b8fcc986b0b1c77c4b4198be3a1259ac23d00d600aa570cb35087e2d0256ac00d104e0d4a51ed085260623521b5cae1147a0dac56a4c2f8e7e139a5d3cba7185e3dbc2c68f6c985f16142c38f70984b0d2c76c4c1b853e0c4a5fcc5931fa12a2639d8731151128465348b9f17322d945a786ef191d1c8e3918bf8938f1c8c508821b138d305687c8e6895b30a841694a118e462fe4508454f8ea6153a0e1c077038529065208b0706e62b62050c0a118230a8c16b4bf59e062fd479343ad875a396c2c58f089817094c8b84947928e37da5fcc22317f1302677a848f1df90bd68508c0505e927566dc81011bed269e4d389d497eb)) (q (ReplayFast.packedGroup 6 0x1fc00e80cb11560f5a0c8c50901964f2c9cd821d1dce3b6c7748abb0c921ffc59785cf0f4e05ac438819903221f54403446581120da428e817b08ca305c98f805f0d061afc19c8141109a13841ed843d01024d9445688cb01860fbc4ef933f2211138636386c307821594972856d23de011c1b4843d0d7e139c2708339263e050402f9103119622b43bb8d4d064113861b486bf003a1b0c8f786e10d8e0f042b292e509ce011c21e80890d0e01fc134846309c11b1e36183c10ada011c1b4843d0a651b0e00e8369087a011c0448f9b0a661194342d49b0d0d14ce61c938487b70f6c3428089010201fc06a843d270a0da400e8687293611948f783c10aca09a423186bf09ce1394270d42f06410f6e044801d1f36022400e853306d2035421e938500fe0f6c27084e729360a12270c0d5087a1b0c3638c8b121e4fa428c924d05a90f6e27183db09c114ce3428089010201fc06a843d270a0da400e91b50a121ea446f80cb087a13dca0f85332736342ca17814d1c4d1ea634291b50a12032c06a843d270a0da49cd806d01da118c5818d0b08ca51d4a0f84e9158605343d448df93360a12342c51d01aa10f49c283690d96022419c8241010245e4627868511be127c94182da91bf2794487825b263d0da621e8369236a142446f80d515564e14a474aab91be03541b491b50a121fd421e8089270a096c9a8890f05b5237e1b491b50a12032c9cd93cb003a01cc1a28aab0112020446f83ab057d237e56e88df09f92b768de92a71f312b3e13580889557032c555839927952aae06580d3044e0da49cd843d071a0d142848ad300fe020489c85c686d3032c8da93cb003a01b4065939b043a0da455590d70f4e1ffc55d4ac381964f2c92c835f131d2aeea2b8ff7173d2aae27492a711a12a4650e89ab088a287a542cb65088a2d9a31fc63f086616cc2df868694eb45c42df919894b30b248f14a439a6e41146c04a3184fe063c8234a2f869e02ea2adc58b0c923eb42ad4a2387f23e924ffc4f928e927ee87c8e60899b1bac66843cb902a1dc402a8423099a0f2a4f4c20706723012457c8af185d268623691669337490464a49938ec61b7a4b9c4190159255654c84190b49058e04480ac822301240b18b47003a04420d5c1ab22bd0446088810b0b6e25364d08686823b253425c91ef044e034c2058a7502392536022808500be486434349399eae24de02f8686922f4b64767474b8e961cd43a1865518cd242e5e592fd152104ce0768132869b036c1a648e988660bc421a48dd8db21b4463347838f063d323a4c74d199506e609c874903722be2162c2c5247102a611e8139065e02a401548c1837240e221fc629087e253244dc3070d89221e2fb930908d220dc1948334910b19b4879465381061a9456e46058c0a2eea1f8c16d04260fc40a68652817b3f3c3e2878d0f7a205401c85e3012a0f9486a80bd09fe4a5a43dd19912b9191e2ee861901962df20a7d48d0c8e0812005c00b00de053a1d0c5710ade14941d0486f8af616d4139415784f2055a436c27920f1128e251904e908b165401982790491112e437844a903f020c0228b4716491fce022942e8fc70a0404447ab8f1a3f7a3a7c81f12a90d9e00e808a810f0d9c043474181a6050a399cb0101091bc63788c6a8c0b020c3ae85d50bb61812189c02b04b20c4a396c733122d1a860f287f28d0f0a1404446838a3a313a328c03924462d122fcc039006636522bdc26b0112470a27ac5950d1a092223dc28d01750fc60d090a6875f0934003823d0d410e467818f2d108a37e2046c08d13850cfe0ee85b6867b0a048b842b398a22e92157c345072d0a8e04480ba841b2e7c9478b668287022408d41338112047a04dd1fb2132309a013d05b222d0076044807f003a00148f5802708a203bc2018b7705be13dc355864a804f009c04480810bb60074002845101de47ac03f88eb270a04cc041809a8267001485691eb0dae13dc25c83df28a60c741208d04804f022404085db003a001422880ef050247ac03f823f004e23ac9c2809b09ee12e41ef8d05258e514a04dc09b07be10e468286990c95026e0ba938111aa2b8a013c45101aa296200ec01d0546026c1068027022646d4650819c81370224106828119b61fd400e810f00fe020408a833d022604cc04d91b5003a083408981431f062b7a0a1c143013602248da8281263e253c00e810f19b60e2410681130bb62b7c1838303235e0be4157939d069d026e19f820d003a044c21e808902860a042e180cb01360acc23d8a2e8567026c0a180cb173e009c1a0809b067e083400e8113087a02242ed81430502170c15183910d6a0acc71f88bf0c460ebc9b38ace872310f431583af15e50ace21e8ac5075e114451842a3841a514400e4245a7de1f8a099c2d5054604ca04dc5c301120a040a1801d041a0cfc04d84f50fea043c03f8081022a0cf41228cdb022610f40658391172a0c1c18184ef120a2d441f8893917da0a8c57a4245822610f40658a1f056609144fe83af25e60a6c4fa44f5804e46d406593130723050c00e85c301120a0419f809b08a20834089843d05660e44997885b10c6514432893ed0c4618a444b8e3f15850e460a1801d041a026c21e90c10226225ca2888948567044c21e87e30c5622141d7885d28a222543d5409b803a) (ReplayFast.packedGroup 6 0x149c5328515171214945c780af0f9e161210ac529076a10440e08dc3042a102c20983f90a6236e46ca8dbb09fe1f6c04a85e3284d08561da8529171e10f422c844d13962dec10a90231f2a200488b858584622d7a294c525171614a42098d948a5310446e183b50e0a10f420583f90b0a36e46dd89cb0076178c7e282cb2182409c5af422d9b7a08b4532852901a61692116cdbd0a4a001c0578b8b0b4a032c06a9145270e507c576851f119e2e2411681a122862d7a2d2cb8b139623b42228b8d0c2a1d7c7da43b5882229942938dc314ca10f45c5840b08260fe42978db91fde36546dd8b8f076a025440488f9102a088c64190bd22291616205841307f210446dc8d951b76370c01d80b525bd15be9298b4a8ab712749ed4389800e166436986cd0baa17a434b8c44870f466449688e8858f455c0ba8b348583175c4a542ad8ab644742d34287803a046a13bc0830d82266496693a904b61aa434d8bee821b234c99c410b853203d2075cf290b523c3a074c0cb021a0adc16087a50216097c14182b70582081c5ec8a2b01da0adc16087a501d22f6415680eb019e2692086c2b705821e942b780ed0216043407481f904020a1c7308e691cce19242c2902b0b4a042c6d38e6701d603a407d8e4d04ee033c01888d91c250a1e1c2810b050e370c1638db6870b16442c58f3c850f0adc16087a50ade042c08681f907120a1c1c280530b4a3a8a1c2c38507110a1e15b810b021a03ec14385c128163a72143c64901d203b407582b7070e032c2e08287154917063d2856f03f216961468684871330d479e438784d63404834438581f63f9a145d1f10ad247a213ac0b10edd080e2ca86e683f70e9c04a877483bf077c4d889a6800f32dc0fd8cdf040633ac2d287470e721b7c90c8c2d000e315c54c859512ee1ef43e181211086221466a921d183e32ca101c1fb19be16941c383850dae336454c8203010e2f1c0c789e10d4a170465c420383f6337c2d28007049a25ec14141fb8b4a001c126838703f6080c1c285c304ea0a2c65983890f360a1465c921f0d4a28ca3cdc5c3051632cc1c48c2d243a33546758587110a223c3e3879118ad0e2618a8aae8517169414591f70b862aba145c007064a0e24616828b000d0e262e1894c851709d42e1824d07120a2c4ee8bc68b4b2a642d2471b8e2a1c6c26747938b6a2a52362c23d116e18e436286348f0f1a4c371477789a249c23a6c01d01091cfe13f8c648e4738040808f2a8e331cfc5dc43a387460154651465f807e126c38c43a18742197a38ccbf925951c4e597854d16a11c0e35f889485d318ac17446ef84d61c0c377470994be2722381ce1304f2389a377c0891b35159692e8565245d1b9e01e8977240a2fc43e243ef84f24812011c02307dd1b1e4aa8c628d87191c4fc46858266421a167c7f5059d06ae37781aa8cef020c46042af843a0aba331c59d0cc515864aa85608cb3011c88d464f85de2f3a1adc9c70a8a1c8a09ec13d06b5021e00e80868333032c0cc40dd809203742dec1d912aa20322dcc23d0cb105be111816e8afb00645d64573888a2cfa2b6c01d12fd0f5681f83d487df00641f745558c9e15f2299cdd71565139e1208b6e88ef25542b9446d8b661552232c793263d118e1f48cee87b70f74812438b81aa0c46065831081a3032c068831185b6066416842f9835a4baa167c6c111b50aae3b286e3159230ca14fc5c30519085e28a8aa083bf084c10a8217135106ce34982aa833306640d981b508224d5a0dac01d0dc106660cc82f901da4cd20ccc411083a0be4167861f053e13a42fe908d023627640cc82a522de06440ef8ef283330be416781b30c36050c11f811b115a187c94a807f010223ac076838b0bde0f6c53c81990622477c0da43db8dee29d46568914859f0be414f81b3047e0f6c167829b0822050c7ff807f01022f3419043db85f249fc2d08411083a101408d8143086e09ac0c88be8870312d423642f9a31a0be400e944085f306cc14f918d05f20a34040879b27f90be62088142853f118c8c682f9053e510217cc5ef15a246341c0429f8a4e14840d9829f27b60c6214fc4fd1916104400e918d26f24e1434284e6836717bc11f859f05f20074044808108ca49fc7ac83db0a661cec398873d0cee2f7412b85bf17aa3e8c23b85270a42089c1c081b30e0640ec27e829f115d11de17c801d01120204232859f24fe0f6c299824d0cee2f7412d823f04ae3e8c8fc84e90e7a16fc47d86e7236a0adc7ac826b00da1a242fe84b30ada051423687f308ee47340b8839526261d44384889f11321e9c80485b913fa427450a45b9a7fe4cb40c9456d946a0c5c0108c1a8a67105c2cf85ef08ca1a6c5ee85b90b7e23ec17c8089047e095c5ea85bd04b6133c126800724fe0adc7ac807f010209ac22e87650d5606442b6853311a21b0c18b898d01ce1e1a361c31508da4eca2b6c521044e23dc47193370e9914ce11f882115ce296c18b44638822118a232c59f0bde08fc232869d0b01119638c8713099e0f6e17c8369803a1a1a17cc59f05f21a9493f42f9859e51020ccc0ed05f1065e46a82de832313841ed836901964e6c21e801d00da1afc2328089236a3e6c1358081279614242998191033213942748ee71db62aec76e85890ffe480c3d38871032e1f547d341998112))) (q (q (ReplayFast.packedGroup 6 0x163468d82471a3d06be1648c48826704cc6734143896a19f43fa8c4109a6141c11d4133882e04cc20886a282670ef46768593048e112208fc4f9108104662fb834e822f14b42908c1709f903c6510834516d103a62e4927a81a3118487040c1920a3e8a00fcb13003e0d7c00f80c101a2223c6958b8b142e1d6c0768089276e0abc401885d171e2994408843d01aa050a068c0c11539007e060801f15390336074811e803f032c5c6888f019a0344687801e81a3089410e8a24803f032c44794031002218c0668aed16262e2c068941f16f60d1c314801f09d2234495785c30d7e4aac5c740d19716500c3fe884b0c8603445c7864319de427c0cc90370dee2e4a068c377233a118c5c440cd95da223c0608b131a1e03b406680d101e2087450b40f1942e03c422c846a81e3500c3fe87d90ffe1e9c117838d170e2dec31480f121ae01b422c8119015e14949778b8f03ae180c166827d27f103c62748c4681a3032c5c640cd88a608bc09940c1911e1ad458980cd0182034407680cb171a285ca2b87ff0fda221c594816b065a2bb40788641192103c60658b8d218e38fc0cc82571dd20ebc33340d1871a034444381b106ee1a9451440d181a206bc08b822f01e106be34d86a90d4a0a642e040d181da007403f8081110e034434d8765049e1aa41178749117e06e418b40d181960342078c0cb10fa0346344838d0362226451391890d4a200c3fe885d109639248d692b481830334589888f0d6a034414a80c1035e0a1c179888701e10bce143811b01963b847738191213e06644ba8ee90c922bf20d7c6b5111e2c4c06680d1052a03042a0825304d606bc21b8403057d06be065889d283e3b82060c295018203b482e9013018608bc2db81af11590a5622c80d1071a10f414a87b504d613a4529864b218e06644ba8e57081e0a9687c8eda852b10f444390c1113106c6566834113ed06be09c831c81e31b8444c84e920bd0306078822701a203b406588870362093412a839f018206bc814821102ca0c6417e841119422bf456689f70eb20d04982832a8363089c0e080ed01f64bfc87d8df52052102c04788f91dd903c607681b1054a09540788294854b03b417982a51c7e1cf40d8822706c604e44568c5481a3150407680cb04ae094c12a80d106ea0e7c87480c125b6007447885690a1a143c6508ad706da2bfa1cfc9db06410dd612b80d104aa03b407881b1052b089c4ed8927063604e401540d1871a075c06886f7118a0664153896c81a30e34a1f837505290336589888f071a213c3f080ed01a20e7c18880cd27fa1ab434e88b48a8303b471f854105e5213e4478b131a56221c427889d942e0d04594489996722892427c899109e2e2a44cc0ed09d2226400e8283003a13a406a828725fa29f244cd1bd0dc21a6c45a48958c064292447d1b516bd221e0768253266638fc179801d18a917ee2c88c0e899f133c15a8581117e17ea440c28301751e1e64e80331a8d18c66de8f2d1c5a398479285950c61001e00387868367001c0d9468f800e1a3a434c007110d06e600381b88e93001c3a4484d800e332a054c007015120e600388dc901b001c485433f800e0cfa051c007014516de00385b6900f001c507447d800e11f2194c00706511a9e00386a68feb001c47247f3800e29ca0edc00703b51f9600387e4863f001c18f47e7800e28fa0b0c00702c1146e003851a8fb7001c4f64139800e04e23d4c007151117c600385f08f4b001c63a479b800e2c82073c00701cd1e060038a9a8eeb001c62e4747800e20e23a2c00716f11ce60038bb489b3001c26c445d800e11722f4c0070bd11cde0038780869f001c1a74701800e1d1204ec007013919f6003867c8de7001c39b46e7800e1bca349c007119d19fe00386928ba3001c33f413f800e04fa2a1c007113911a60038542878f001c23443b7800e0f1a1d0c007076d08ee003823a8423001c108435d93962bb405a8a6480af001c0e989db03b2015a14cc28d000e0a6411f86e685330a6436b80ba8533166c6558007056e08fc64382990dae27b4369925b0742250c2da886f0d2626641ae8701062e2eac5418a8b1e8a3d24736898b1e8d0e86003829913da496c369823f12861a4c1ae81dd062d0a6606d829886cb001c1d04299853a0a64003836504e60e8617785d086cb1b343698689047e250c1d08a8f06c91b9e4f6869b120912de25b91068d8f2bd405a8a6a86e30dc451d8a0b14011a5e5d98dd28d0b18f450145c1917e431a2d8c007145d169636380888b0b004401084f68a83032c32192f118aa007414245298dc6176c2d844f796aa23821dac4f7182d08b627b86bf230908564348a751259059e10a8dc302ce0ed210ac22d0196272c10a8dbd0c321824576841d082e10146ca8db91b7602d43ed8a651012149c40a8b8b11da11043f38ab8845b08546de8b8d083a046c4e584451716365420b852714ca02d42a04167842a08b45c78dbd1b8616145c6852902cd16166e1858502cf059c5c54585842a032c6de854511da1d8c7da4529888a180c4e580d515d90ed66ca85fd1b4e0b2416d8aec82cf08546de8a170bfa25bc29285150a4e2e3c5c48a650dd60ed46ca811b139603fc058816707fe36ec5ab8da682cf36540d0821317922f146dc8fef083e0f7444088510f2e059c0b488a6876b) (ReplayFast.packedGroup 6 0xa6e2f58978825b019c09885eb0bf616d4133832f02f6261411e802b05364c242ef808f0b0615a42cd84a31b6a395c7678edd1db63bac7718033046a04b424783a2853708f40988067005617ac4c290d901760a6c1f3859921990f9e86c8985017608f41f345fb930a436411e859d2432013405d83e780560a6c1f345eb84d612c464c44dd80ce16d48fe84dd1f8611922dbc6d70b36019c1038253116a05f42328679104116c62cd83650d320ef47d54587808229fa2aac03f007a4c0226dc0891b7911b627d91c880f700f45f3807a84eb01549304149806e052413a4465a4820d9437d439d873a169a22dc01b20950026164800887cf523486c8cfd269a15520bac4331f5211b40ba80f28097100c025840f000a0b943a6434d8f9204845e1918286874864041859d000a4bb41f5864b07ce0f7c40f4329881602b20b0c16104cd0bd66d78db6853b0ca42e986470bba032c14e86c11326146c1698b7c853b0ca42eb85d30bba18e406582f50a3625445ff829d16f90ca63b19083063f182404186c285af0de486042cd8b220b2432842ad84fa0ab2154c6cd0be20892131c03b006a01046c94009820216445a28fe90f8a00243d5425d822e020c658811702ef10443904159860e1b1208bc5dd0196045c5be86d702b20c8208bc17702b217740448117015a16d42978263063e0b5c12e82a90536013c16642a98ec61b6c36085d70b6a17747d589e9163a0aa43ee42d78d82177416b8792863f17740448117015a18e431b86330caa50cc32b8019069905de2eb85dd0112045c05680830a5e07dc0bb82631456116c16bc6c10bae1d8c2da80830db62c7441b87dd06520aa620982d684c7175c3b181590bba022408b80ad0b6a020c1318635040a0a7418f858082ef17740448117015a16d4065808316fa1b440bb82630c6a0814a4985b1039a46020bbc5dd01962df411581f70112045c0568a2b02ee14b427e4177860e175c3b185b50bba020c45b88f30db620dc2fb8a87076905662ee8089022e02b42da815f02b2057445c8177291a4c3c3f9417782ba17740448117015a16d40ac815f0ec6175c06580830d82161c5be81770c72136c411823b055221a4232834282ef17740448117015a05742da81591172057c13281770fe5161e0ae81590b6a177406d87a304ca1e4c00c91688687149c27e41178bba022408b86471a8602ea08bc98708161b443b190510b0e174c2ee8089019609cc20b84191f6a149c08b862f133a0d0a2c3c40b0ba61d8c2ee858704c6105c37245878ec61b042c3921923ee1b7a2c3c6c10ec616742ee80830b0e1d8c2db4587a906199422d879286eb44f41ba427198a23e8a07bcfa901ee24d20f2c1e5069d08de2f183a70b0e16ac11b85630f7a09c22ecc5e3074e3dfc2fd920b0f791726794827f1b79170602d805d0fe516de32382990da20c742f487a48b5b288c22f4119823224120abcee11b7a38b478181571e490cee97882d4848b09145724117822e0cea2c9c0191225045e9848527022d15fe4108679266d15067d590d88a770c2c18d45378bba0d9a26dc25d0b8d005e00b891b0106005c4868763193e1982269c5a31f32004c0078083116e174c1db86cd0a6e40fc8fe84db106e120c26945379f32003c33a453580b610ea06ed2ed065645ec02d80dc89cb10e410384e489a74d742718207106912fe0df8210896312fc43343e7808a0f9c38c8061120d035e01993dc809f035c02744af9ec639f4707899d017a3d82256c1410639128625a89a088d732a4231d0f91bc9114e1ff8f1888930cc4141441b87d6179a20acdb923c6369a1fdd26d1cd10f2604188b6877b0b7435a88be856b0a14146805f0569000e001887e875f000c52a439f80061cba1bac0030f6d07ce00181f286df000c3be436380061e5a1afc35f190a396a1afc041007a38a21a3cedb1dd6197c713432d91b222c2195c05d22f50b361768744858b1d1c13342af8d421b6a0b3c3fb02cd058e27484b0802f058c14c84150106005c34d8162848f122477a4163882a058c99c945c82c71d8c04185dd0ba6191c32a841b0da207342f48e3d0f4a058c4f48fab0f2508962cd86f30b0104ce2d984ad0375000e099800283db12843bb41d798561bea0d8c4af2791015e0418056835f007468c418391a6166c0d885808267104c11285370a6a2e6461481d70a3214d45c5818308220fe429a8133029a2872099c133035e2fdc6218c4d0b1e091a0f3c08910dd04ce1628133055e0b1429081d7058a147c112814503062fdc09986890e5614ec0f681e70e4e14d416681cb0f5a1ec43f888a10e162ea45ad845106ae274c14780b5160e0bce20882d4859b0b14290851f03061044112853505e62d6c1bd82cc85e7089416285210a6a147c0c1841106de0b3616d8a40858b089440c42af862a0f22112c1830a7614dc112418397ee060c0d782c50bb10a6636b8646852b1ea49bb845c8373452437141af835e14ec29b81b9044b113428a8b7e837330a429a8225037230f45fb8a69038a346a112c40b035f2fdc0d786a283af14dc29a8a690a2a299a0d7c3ff082e15fc0d785ac837333048fb8132836317ac1db4133800604cc2098bf6826704cc00141af8bb214ec6418d15104d04ce0d8813307f233b42c6853b199206bc62c41b199da04cc20583f90e0e)) (q (ReplayFast.packedGroup 6 0xcc1438f0305164bec7874111849238b40ab8111009a3ca47308ee104a212dc79642518b16000c0758dbd108a1f0c3df88430ee647b439f8ed50f123c3a0abc2491c5a48640ab424981d636f412481871dc1092650b849d000504766138f0280073c9408e8f2d1cc216540018e2d04921f0c42188848493398408e8f2d01d636f44228ee081d3100479540039e4a047412480031d3a3ca47968e610b2a03ac6de8ee1050e0a344228f030f7e1dcc39f8f0f07fe248a001c0eb11223ca47968e610b2a36f401982350cda0ea466685ab00a63b8442280e90f7a13d452787510f92158c5ba86e90bfe0c9c00142499e4a047479692191e06123c0abc0eb05721c9208ec11d1c5a1b5c14391f71e0504760758dbd1cc20ae47708f25028a049c0c381570dae10647948df918320714779411184a203ae08e93f7023a47e47968e610b2a0444716803d046a3b847948bf30f221f0c42188851e4a497424f85650b4203ac795841907fe37e44ce8f19017a176428a87a127b63b5208ec1111c5a3c0c124828682230a9400e81110972099a088c2a5003a0a1c78192851e56398407d811d022237e44b48452854b0114042805f054a0b04433868685830224730826b05f50a9624384b91e06022413589fa853712d42e0428797e6316c730426797e62fa2132c5b32611094677085c90e49092636b8acf1cc23c0c40d8f2c847b3ca43ea8f03259e36f202cced5024a05141358dbd030e0a3473080591e06165c9028bf509361b5c796405980023a741468e611b7a051402c86d71e5a18c42ca851104ea3c3a02cc28d00023a747308dbd030e00c411e8ed5024a09ac79380590646092496892050f8a12643c28f2d1b06119478742499cc2164420b8f2a80b317747308187006204941358c231e5a016412193b502430adc1c48f2a80b309ac3e187ef0691000676a812504d60c940008dbd0062061c029834d2679000676a8325049a049413582851cc200f46118f2d000247ac8fc84ab1e4e3c94339901717c100061928125028a3c0c74f87bd0f8a1f24090879f00b219cc17f8f0f1e4a157c5e982511e4e2fd40c5800082f3374c34b8178836700a421c41a79d421c24448412d8c36183438b80830e3a04b4252871f034e506428641a78c36183409688c90e0a1c7c0a0861f0c2a147c292852b080a107420b8411025a020c30d860d0e2e1c7425281a7186248040d98b77040e1b220d9c9c908fa0e420d3cc0b26ca456c43e89c905e21c041c8412d8ec204b40d1c61b0c1a020c38f850c825b020c38e871703661c5c2e181410a4a185409685fd09d20d3c0d18ab10a8e4c4a0d1c6230a5e149430a861f0bfa2cec558931311ae26cc83889c282831c7438f81410a4a14ac20e8411050e2daa0a0c0830e3a1c5c38f81b30dc104b638f871d025a1834041861b17a104c69df81a314b904b620887050e3e1c7438b867f0b32105c09680830c1a16043358346825b020c4a285250c2a107439b812d0c863b8414389c8825b1c7438b8083128a1cdc0d9852f083a1c7c30f852b082e1f7c1c0918b0c8a45ec9d0882e821b017c09d89788157006c2da948d04d202ac096810d0a2e17742da823d0dae1e7436986cd06ca119450b909f0fa616c450a85f101da279c4e0410d826204b4055801b291a177413585b504d2145c0108013047a1b5c366836508ca4d2408682b707124f02086ce27021a478c59e847914323d3c7a184c902823d42098c12d0b36004c928412d8156006ca46826b0a2e389c09180131cae3bac4bb85950f8648144218025034e16747cc849f110a3b8a086cb3d1c4e1e740c491e31b9102ae055801b0b36121c2da8269002600ac11e810d117e04b436b846514e21b4c1db9475106e1f92096c59b1f310436243859b002619e47cc86d714e102ae24380132412389c2568f5a805704c4355810d00ce081c0fb81ff00560cbc09c8248805700ac8f5810d056e02ac713806703ee07fc2da812d0dce0994191817b02e609ac48c8db51d9e395c7718031181a090a096c5b5025a166c36b829d0bbd0926a4685b70ee900ae0fb8067005652340ff8775025b04342cd8207116a15dc2da823d128500ae0158067015616d411e86d7128618f4096826480571b4c199823b0b6a08f411285f70be205cc0868067049200ac0648908849304340558249050223fa124c23d0b6a0ccc11d82250bee019c1038540821b09242da8067021a1774133832f015631da124c067021a177409dc29d21b10436086813181560c82086c10d0156389c11e87e3017609ac1c484dd004a395c6da8ee91dba00f46a393b4825b09ac72b85f50549043636b812d0d6602ac71385b5047a505c41c826b069e1c140868e571dd619ac2ca868d12ed04b62da80ab00ce1b5c0968267152e082c0bd8173065e14fc72b8eeb12a63b6a096c26b0dae02ac71380671cae3bac01e8c8104921ef43e181211086221477184d5027605f4191832f122d02ae2da80670bd64364096829d2612081c0fb90a10ac218e409885fb04ce05ec4c280ab053618641d094830b6a08f432e844f05810e8620f84b524550a6e2da806721b2081c8508267066608f487883a10cb622ea055c08f01563b7c6da8e571db643c476e80330b2e0ee462d865b10120f2c15c412d8bd604b40248067026217ec14d859921e1) (ReplayFast.packedGroup 6 0xe8e04185d50d36060a1d0c403081e10ca1c8c43907fa10ea0a5c14b1fae31c21c4c1a1044d0c16a168dc082f71b2c0bd8c170a860c121b2c45700010d362b385770bda179a1a3cc071802476c722434389a2116c8ff42f581120bd2060c6f90dfa0302123cef7048e3bb2199c0850006117a13dc27b00660ec2193c1410e590ace4cc830326ea096c7be86ff05650c4e35f86ab0ece22a217fc6eb04c50afe27d82be85f7445c424902485e311142a481ef12390b060f78548857f1b049be42b98e2a14c2073c0e709aa48aa152cddd1c06126c6fb429b8dca436214cd3db06350a4e55e8ac706da2afa090c43d02410a461da91788047004401140d7801e164a020c04101ad0a2e023874c8493081c12442898b7240f2120c24106250a1e010857c84eb088c2b9426389da0fc2128c76507a909260fb8806847b15ac85142378c2620440f5893310ad04be315812e846b0c8400393fc844f445c1bc91310a71086642e88b310221fe43d8821322ea06848128181084a07ca0f6c37b0432180c44a872921250336066811a839f129c74541af81c63074a3b85c310aa40241498288835b117c4e4800082af3c0478d848f1e45001e024800705b504ee6158cda809b04ec056401591a25002003c049000e01140d6800f002a004414185b513b60134307890f12860adc63983190616055a0d6c00f002a00444ed8007008a013464386190c3e505c4378a8b057d001e024804d008a0adc8e1828d035a251c4da8411000e27540808ab4835b012418841758eca1f420abcc87286a0d2a0a9c263187636ac0178de882a30a6c8bd412787d610ea092c75d128a08ea091c937156d04864188190823b16a48a5411197424a3c5b4410d801629ba074c6c110e903762088c8881370a446458c4a80fb1a94302407b8eaa10c485b406989d62bb2005c40b0832002c1df83ff082e002c524899e80b306444e4400b801647bc190400ba3de011c9fe800b01b6034c06e400b8112002c2059385008e002c29383ff010606b4205822725061a4c27084ae80170cac023808500b6076a001c0610a69000600180011e52026c0348f2d000e38b4730858b0016121c2558f25024e2fcc902400380b2001c71680031e4e062426d400b80d23cb404d85a30782000c79380011e5236f40038e2d03122244730858b0136106477989971bf201ec03e81c500150166074805900d23cb48f7809a81d30004146405980d23cb425e809a800301a4796809b0b46001c71680031e4e3b840c5810d04d601646de8047000a47ac1408d51090e39840418e9d1e4a0004093867b240a23542c880e902e9016608e8f25000e38b40868ee100da01640348f2d013612ac9ed84ff0cf6168c9c682830b6a1604730826b0d9a1b4c2f485f11956044208ec06d021a3b840038e61271a38b42ee826b00063c9c0c580691e5a123409383ef13461644090410d800e38b404d80871b7a00c400180bb056e3c9c77080691e5a398415c91db0f8a1e7c3c28be11b063c9478786790956134c473409b800e38b40018f270136062c77040eb8502043204dce6100d23cb4133859b0136001c7168f03007e000c5fa8f271dc203ac7de815317c2054409181251e4a3b5477981c51bf2129c6b580430902139c97a917921f2145c5a640eb8f863a7c135810d1699026e00180071b7a2fd47818e6120fe3b82034c0070d120c82003c0eb082e001c08e8f2d1e562fcc04d8e611de6444c383898900d104768fb80ea8137026c075c00704cd026e04d8f25000e2fcc730841707fe03ac2b48c4109fe1064088cf191e5637e42d38095039d03ae24391f08137000c793848b02ad001e0018f27000e3c9404d8487091203aa04dc0071e4a39840018ee101363cb4336859503da1a446de888d02221f5408e409b9cc23b840038f2500063c9c18a8ed5046a3c0c04d8f0f20fe06bc6de42358982166c8f841ed8b2a47d44224157a3ee3cb2088c04d003a47ac00283430106192c0ba40078952001c075c8671e05001e0038f2d1cc2000c793849521f209ac04482b8800f12a473080032076356478c8007022203ac78141119e56398420c85151bf2267405e4007a076141c33c82990da61b343f38083000e243a075cd591e323cac2f1903b09fe2ff4404881507ca0254a028df88007000c0ab92191e060444a538e6080cb12748f48571261247fc03287f2800703ac6de8003093a38b40888ee100b212042688f0f00aa061c73081ed10f23c0a0f6c0eb02220a347308003093a38b47708059090213447878dbd082e1b5c640827482931b5c146411181d636f40018111090e055c0f68f0f00aa0e9436b8f2d046e4864a398e2d082e37e45ac83ff1cc23cac4ce8d331e3208d44b487bd0f8a02540a49220846f3c0c088800302ae1b5c796849b1c5a08dc73080491bf203ac36c8143057250644c88f2a846f0444781800302ae1b5c796849b1c5a1b640a18ee1285e5014a0c839905b6265c1f941ed8b6613448ff83d30036412c2b4868112ae0d3a0abc111090e000c79481571c5a092426884811daa39840f68f2d093619bc7818511082e10641ff8e9d1e56267411b8f1883db03ac6de8f291cc2000c64e87c503da004c25b823c84933ca4730858b01d622446de8f0f193a1efc3b98c6482af3ca40888487000603ac6de8e611122)))) (q (q (q (ReplayFast.packedGroup 6 0x14545cf919f0a322e320bac421043a1d54382838d132a3e2440187f914d605d45cf84470a2a20b45cd8815204a320c7cf4175887a08743aa8705071a26547c487fd1096200c42e8a6b233e22cc5c684e909de2e5435f814b17360fa48c28471177d052e42e88b30f6208741be81a11a22052c0c080ff03e504fe00894710365048600587ca816f02dc0ce40e78832039a08ec00b003a466a077c3eb032d03b635283271471039e00e80e681ab05d4541408187fe3c7a00ec01d01aa0c4400e407f81da0a1200ec00b000201fc0c88089003a3e6c51e807f0322007409080810d0e002c16f83eb003a02247cd80ed8b7e250a040c07f0322002c16f83ed024245240778bb721a20224040801d14721a1c163853080ff0074005822f0eca3424a3085270a2a0224040807f03960e0442684f30b4a0b3c07682b5003a002c065873b160a1ea41fa813e80ff022403f826b003a093c3b2822f00165184343915700f210648fc9029187d01e61af807918b6399c08e8e5c83e32a8c5498a8b218107b6065808b03c7177404180111961075600886e4836f0044a0b41b5802219920bbc551000105ce50689ab143e285434a870e829f45c40d64011863e18640088176803f020c29e40118bba19541a78089082e1cec2ee86550c12184404180ad051216d43d288f3039a27a40a78fab003e0cd494a825d02e6004434f41a7882200020ccc43d051a069c495417b86821ae203cc7211e123bfc2d48001075a396c2bd85cd10d621c43b8878502f636e4146805518fa00cc552844300f105ee76d8f091dfe16a40bd8e290d0e017c8bd8edb01123e6c78483ad1dfe16a42bd85cd10e61f1c0bd8e291cb606d46fb85a7168a3c2c0cc8a2c836b030c2d2417b828a0d7c88f8e5a82af008400888e08287102c000413f927a107a09cc9c3136a0d144d54115833e07ca05ec2c90179044e0898dcf1b3e12646e641139c6a256a087c00b0001039e005811a81732ab4477400b801602e4352832703e1002e1c591b508b2043c170845108b2002c087861701ce27645b28459087a428c3148b80821f039c005845913b210f4087811308a204e408a8a3b06ee10fc5314139875610fc5c2411586f208f2089c43d14ae2b7c0f68b68821f032c0f18ba301962bd421e811281cf116406580e7021e180c5cf843d01962d9c089c3772181043e07391c5001610f4536892916d1039e57b8adf001628ec22c843d222e200c42e881115e503765cf84f10419002e00580d3101902e63ae86450d4a03741a786d10dea1bdc29580b881bb14ac22c875d0d4a2daa05cc45909fa08ec22880b902860a6205cc68312cd02de06593130c060e52054c6bf0afd029e2919208811f001c46c403b867a4bd2011d475125d007e15783368017002c27480a90369002e00f811305e610442288459015200740448b050dc246d400f807f0102044c08780fb01360be401d85c70a3a023c011829109fa121c5eb852d06e23bec6fa800b1fe23bb204dc52b013500ee8da819d08b2007c8da8113087a0374429401f88160664044826b022603ec1fc817b003e3c0404a8ca90271007e00e80a90dc205ec0548199014e0454087808901021144135803b003e3d0452c8e6a80772c0c26c401f803a0224054801f093a05ec01d8199174e029c1dd880b0ee6203c421826b0b960ed4798401f82f600ec0548199003a2e9c05383bb10161dcc407884310261e3c08a810f011202042288459047e09ac21e80cb01f6007c5c684fd19160b7431591b509b21e6c04780b9016e07044ec80e7041e2254301837b047a2db2073cf1724063cfa053c17b003a02a40cc8ba7090e06dc05380e702ae0b2c60440e79e82123c79940a7847e02240878115027e039c05388ac82af022424383f90152020408781151c5e055c426809503824a020dbc48702f600ec00e8115021e0224040807f015206645d3823f01f650a442689db0382023c5d7417b822605ec6fb8487015202240408113021e04541528e03109a075424a848f1bfa039c6fd417b83320224135811308d6271209ccf0b1cb60e746fb40a9882205ec208869d0d5a191404481150102043c054852f0d5e213418b40a9811200747cd807f0102043c08a8139050a22b405480a3065e1c6c14340a98cee1a3c12d80a90de105ee0ff817b08a2022403f810f022a0f5c0db878082f70be422c86ab03fe13f40448113062201fc040811502f602248da840b04d6044c0ce860a85f3044c65041ff82260c443558ca108b2102c044826b022600745298f371e0e37f401d81ff023a3c4a0ffc45106d24b920dbc5bb08b211447f181ff0aea022408982f900c202040db8531094e12cc27143698b7e0da207bc083129203da1f2c1891c4d09be0198fe504dd0f562aa8e1687a709e462d43cb92f209ca19cc6df06531b0481e402b822e00aa157c02b0671071e32d865701061d7c2ee82af03ca0a741b3903d065103f607e81c68793176c8de433f846e4d120e5c0ef045e0cfc42680452021052e3758755043a06841bc82fb0f9e3e7c0a581ca877f4c0c1de417195be2bac0b88af713762bc407288bc876b480c788421f95822bcc4fa89bb15ee038c10f90750a9d0ec69e58d0b06f2263a112c6d304490ea681e876311360f2436d410d852e04321d2c04716e500a646a80291a09) (ReplayFast.packedGroup 6 0x32c5c886f70dea4dbc8da84e90116043c00588310a5e342c46193cb021a27641c7905f1e96200c5a787b121720b0c50841158716007405d80af0196050441c410da36a0e2c52540e9821e032c56940d39db6396c13c8db8815f002c00e811b0af6278c045857b154615ec0658aa501a628dc057838b003a02ec2748757021a03a48db8a9d0a322a82086c57b071629ec0698a3706f6510c8138aa681d31d5c7b5934081a7002c3a040cd803a0a32045c00b003a046c005822f07160074057841d0a4a034c28a8231019a0c22034c01d00161eea02ec6d71101011e1bf81148087154402e804700860114007801d011608c41358b47010603a42ea83a30bb61b342268527207e01a411283b70a360f1c37e86ff05aa0dc40e78247021901a600e808b0d9a0e8c2ea80830a46250c00e8b470be60b547c18515039e15fc034830e81d33a0c22687650de6154c00e852700ba003c3b28b4725da020c1fc85150822073c1288821237a24fc56486e31f460aac267817d11ea0bb415384be80bb0074042855308d20174045805f00c227fc1188b4725da020c34380e90baa0e8c2928515089a149c20981bf18a20b6c1db89430be63e0c0b88a3a826326fc2218b2682530f7c8ab8284822f00748bd410583c60162081c3290f2503763248058816b1c8455240738002115c03940b3821e26d451b8aa3046e29ea039c76b0166078c36080b50022043c54989c316ca01cc506835b022e14bc03b82eb1a962da458784e90ea6038c87740b3816608a405a8a0d016a02cc114810f138603445b281e3152601dc2978b690ea603743fb810681bb043c4e181e3152601dc0f780e321fa037458740b38ed601ce08780b50262270c0f18a930002283403b8073204602ca039c0b514ae2d940008f9510b620440398b6881bb13a414e40b5816a000408780dd016a078c0f683651546287407fc3452101037622b89cc816b02d40008073838e01ca05ac0dd021e1d6c05a854503c61d8c36088a5022e352c36e84e90d564fb427e836d267e28241a28a8c81bb043c3ad80b505ae15141c681e303e2275c1a288a4816b274406e80010ec6004406580b51f6e256205ac221071a078c55380f1072e200c3ca87ff0f4e288403b85270a4629b45c7814d182606f4037846709d205ac5cb80b516622bdc28a8ce103c1037621e81e3154e113c5c280e50d9e2882068c21b141902ce2278b5c80df13b48334059801a149c006823116ce01645d18a1f00de145406840598a4a003606e80b300b200345cf8a1f01ba0e645358b8d0ea607a4831837302d61c4a06ec00d00b22e3406e8a1e80b32e7c0068b8d143e13c402c8a6b190e2d9c98983451c862a9413b8b5081671d845d14059873200345c6852f1746287c278808316ce4c4c1a2905f154a0db41598b50801b14645cd852b1746287c0068b670a5a0162006d1b50a462e7c4e782230a562e8c3a98519173614b453581a1001a2d9c1b58995198a0bec0588f9f00f643042f1858d08823f647ce8352801b14645cd852d14d606840818523173e273c2958ba3000227240068af50d8e0deca42883f0f5a13a4423902521c20f74230843716320ebc0b284cb1fb62e52006c5230a562e8c4e781030a5a29ac00089c90a322e6c0d08b9f04461d4c24382b701662c64006838301c603fc81290e1020a135c1ba883f03a21634336812909963f6441e846e820b14645cd8a6b0342148c5cf852b17461d4c1b98b510a9a2cbc50f816b020a3f0207fc22310a2211c3d9836310aa07244598181143d02ce8888437213e2d441ee828f06e606aa006c52b1746273c081852d14d6000407f80b301620adc2918b9f0882088c58c800d1166287c082c523173e13bc1898b94801b0e0c28c8b9b0a5a29ac0d08523173e14ac5d1875312fa260442a88572012211c1b7884b204a4384094800d02d2287a006c1fb001a4774413886506a618b417341038a462e7c4e782230a322e6c2958ba30dd61d4c4be8981087a117c88a852d0842215442b885b10c229ac80488470f5e3e5440281a1290a247c19f90e1222e2bd45a8886516ce444458c838301c60b8c1b18105020e0b9c0298129016202cc3168ad480b301640378b8281a3287c5cd8b8300b208c45b3405994d6084c0d0875500b20de488b810f1006273c3ca80e519ae408c0bf88bc80df016408789cf043a1d54382838d132a3e24401879514d61fe442e8811173e0344083806f032202cc3d8897d084214545cd90251f3e442c0a381fa81a303940718b831632113428a843707b62e6a02cc21d0eaa1c141c689951f12200c3d8885d14d610f402c836b26822e340688b9f11664a8427484ef0336357c0f58b95028a062c0c48b510d5608b423884c502061adc4e7801d07c1034602c838d0e0a144c1b5405994d601640688b9b0342089c2918b8c81a3145402cc0af043a1d54382838d132a3e243fe884b100621745358b9f233e22cc5c684ef172a05d40a58b9b045a034421e805927d627220bac21d0eaa1c141c689951f12200c42e8a6b116613bc5ca919f171a02bc21e837d016a273c00e80d127d62e0c11682191735034621e821d0eaa1c141c689951f12200c3fc885d14d606440578175016a273c00e93eb20222e7c8cf88b3171a13a42778b95045a3f6c0688b9a83231c141c6899506d6)) (q (ReplayFast.packedGroup 6 0x259c18c852527b61b442978c0304ca035ca4790d9107600a407a41fd8d4a1d74625822f04be27ac2cc81fc847f44d455241678112059a099c663026508f60088838845f004432940d184420342108c01117c905fe2b3817e841f004493f420d8022464a0fdc01126ed07660088fb6839b004433041a78022143a0ccc0110f510606008946882ff15dc10741598da607ea09fc27d0f0d04e68e486bb0d7a059208dc231002903ce222932928ed03b66f28e671cb6281472e40eb80221ea407683b6816700442cf829480ff02ec1d1847a802b107400a8011025a01fc49885ef034e0a5c0ef407f80fe03ac0308117002a004409680b30b3e4ddc3d4845d24fe104420e800103be401c15d93a1031608ca075c015025a0044059859f26ee1ea422e847a8167069c0598011080a0662059c07f00c20732043c0b3154d01fe00881ad002a04b4208822f0c42167c99c81d880772a1405b40158822004400a861d011200040cb80110796470a00ac011035a183c30e8015050a08341468411080a10dc31f942b086623249204015882200440d680150746183c0a08aa90db20c8418c800702a20c1c18685d1050600ec079864f00d6102421a4029819e513410840158822000408d801100fe16640758087082e17540b28c8704d60adc02c91cd00521114558856d263e336c02285790029046e00880010466105c03f8087074609ac15b9401239a063c84d8414810f16640088979011210440008273032d01fe03f81a7011200448e1819680ff0a34370859f0022104400080e90c1e046c091826b1d061b8415b92a700fe139400a403b8c864eb2014c029190e04e2014c029007608f42ea83a324820a0c00280ef07be01846438165022e11cc29d817f1c3e060201dc3a30c96161409f803b010d04fe09f8011035900a60ac85990022228c4bc820b035a523c103802882b31b042cc85d5240208f409d815907b108f61d18011035a192c20881d9880a10ca041c6410105074e06d82d082b33f0c3079354810f0a0c12a8086827f190c07c813e824f224c8a380cc810f0c64047832080970044486851b05a900160438281000a45c42ee859d23d6071c145804b00b6175404e86bb0d3211b4093840107ee244416d81df0001049e002840b04590276066810d024d008600388cd00420cb2024c5dd06ce486405686d10db2056402484b50479012602485b50bba07640e9802b058a02743a3832c847b17743ef829a82b3175c36c86d10bba0d9c90c80ad083e17c408a866502b218d211bc2ed116901062c3804107a904c61fd8f0a8017002c098408d80160232041c0830d0904fe005813e80ff020c03f41238016048a119c00b1521053e005814e8273002c09c4199801606620b9c00b02e508be041834c843f002c10f40298016020c014422d80160e92114c0830565030604180c0844b002c250421980160bd210ac00b06b9054600581508427002c19941ad801606b2092c0830249083e041841a841b020c51e41fd810607f20ffc00b0b5907ee04182a883cb020c0f24119810604620b3c00b02cd07ce005832a8307020c0c141e9810614a20efc00b1675074600581de839f002c4a041cd80161cca0e5c00b1271072600582bc838f002c32c41bf80160d6a0dec0830d9106ce0058b468357020c571419b8016240a079c08301e5065e005892a82b7020c0ad4191801611da0c4c00b0c5d060600589ac82ff020c4c1417d801625aa0bac083039905c6041894282d3020c4a441658106243a0a5c00b1b5d050604189048243020c41b411d80162ec208dc08311e9045604188f28223020c46d410f80163d5a086c08311a903ee00589b681df002c97640ed8106234a074c00b1391039e005845e819f002c119408580160212066c0830b01032e00589b88187002c4e540b78016270a057c00b13a1022e00589b480fb002c4d54069801626ea00ec00b137900367cf8aa08017047400580ed001a020c1c586a500fa1d742ed85d5064e1ce2005d1b500d20e2c066808b001602bc06580b71df5002e045800d0106030c2ed800d003a002c663935101de1b22061c0cd0116033c210800d04d6030c08740cf801a020c1c5801d0016032c51e883305bd032e00580cb17ca1d2c16f40c39df23dec08780fb0896173a045c08b001a0074005811b0d82480406780c30b8d022e8da80690116142408740cda36a022c08780cb0762033400691b507160dc4041808b01ce1cec39886ff04e2314436e89430d560f3a073c00d003a039c2ed828c81cf0e2c8da837101d2002c06680e705be007461b838b00160852074c38b003a002c2bb8893061607d480292d681cf020c006838b00161cf4216863b0c864c0c96b830b032d033600691b507160dc4041800b019a20c41c3836126060482066c08b236a043c06583b080d3039c0348eda815f03340064069801a09ac67a400d801a032c045810f00d24e6c0748345236a4f2a034c00b00d2297c00e8407023501a6006838b003a02ec05780cb0da21f3403491b515050036006810d236a0e2c00e800b23360eaa006c10d019646d408a838b003a02ec274808b1e96003452686030221043605780cb236a0e2c00e80bb0416045436b870517221bdc08688e70282052c2978a4a82971e0c7a24141893a0d0a086c38b003a02ec05786d7022a) (ReplayFast.packedGroup 6 0xac0ee8224802f00ac04f80210026486436b8407023a0adc00b8da71cb605cc72f803525bd00ae01080130002486436b8b41001237946d38e6b1cb6040444588091026107c3b8878f096a220c0618e53091e398c09b80650a0a277c72e84c7084252aa010c0150042005427d86d7000e149c9fe40218a4a08f200bc2b714ee054400b401f800202d43248b2a8013007c65080130042002453b8dc524323cfc1568142801347dc00886d723860a3455280130056000400483048057004c36b91c3005626446dc402b80261b5c8e18ca11322004c2d387bf0ee61f0443b87bd102a12ec2c8802b1e02178c1668c7f0c0e070427f870525b900ae36b8f091db61f246328eff08563a6c18a805316ea0c947694021994217e400985911b2a380c36b8a511efe1f143ea9269111637da00fc01f07fe005a00fc0210002005c90c84b5002602d43248dff003e3c7a010c40b002f005c6dc84b5002600846fb801f1e020fe400980171b7200846fb8db90002034c00440218066004c2c681dd080e089478082b70bc6092c3e0887717be3bb200bc01703ba03d411240178026355400b401f817a2d5c0bb40178026365462d923904f246c2009c0171b86004c0a880171b863ce400f8f0b0042071c78a4021802e370c79c801f1e16001479e8e690832380401c8a071dd1007e00b8dc30026007c7a0802109123ccc33c8137008a4af40d8402180223ba400f8f411cd2005c6e180210b36305413680df1d4500867348f3d22d64b5200fc4951cd2005c6e18acf21f1005e00b8f3d1cd200cc00f924b1d45007e00b8ee91cd200cc79e801f140e3c5200fc02b1e7201b400b828d003e38048e0801300d61db4985949b0d82427c1778021190e29ec44b81c922ae13e465d402b80da005c1468ee91cd20e140198f3d002613a45218a3108f63a8c78a806b0eda4c2c74186c10041007e00b806d2382007c2018f21081e00047348f3d1dd20a3401582b71fc209ec3de8ea30ee2297c206949b1e2900ae0368017238200ac00f84031e42103c00080131cd200cc79e8225018e217c02b87bd103a3c52015c01700da47040158131056e11ea015c013002e47dc37040179dd2005c78583d31cd1005e2588013802e3ce471980131b863ba40c38e6904f200ac0188f3d051a1e4409f87c31e2a1fbc3b68323069100c60098dc304f238cc0c386d71e824744101849300a2015479991ff1e2900ae7348dc31d4609bc4d782b7070a01746404017802638cc6e18ee9002e3c2c4368e68802f005c78a80131c66370c774818700563cf413f828d13c500ae0088e330026370c0c388e704d639a401584870d56080c7a0402b80fa004c6e1947308161c8a00bce330026370c774818700620154734926104f221e42ac85570b0632041048f0b0f321dfc799877109560f34263928d1231004e719808900263ce400b8f3d007a071c78a85a91dd200ac734403d9c66004c79c8f0b011209ac83c8e68802f09ac0028e6920f23c2a009c013000a005a009c08904d638cc79e8e69007a49540918012805700f488f401f9cd2316c78540178026204c3e38e331cd2005c36b8f41159e25da00bce691c663cf43c88ee880273c2c719803f1f923d0436b8f3d191a0ee2008cc870ec600440e6801f0023012400881e30026195c00081890c721cf429b85d7075209ca008c0110096102c08d40118a6e1d8c00880ad081606d2008c5d303ca175c1a78121014e013400980110a6200ac46340118ba6175c1a7812103c61b440f2817500222f6c081876303aa10f4009852d019e01cc0b040118ba6175c1a781210da205d40f2804d002e078c00885f7040a0a4408a852d02660dc47c182188267005c00882d4822b004c27e40a78a6e175c2e9876303c619f408a80a702660d3c05681210bee12742ad8205049228aa099c0a7009714dc05685370ec6078c05d829d00960ce2053c7630cfa045420589708097005c025404d8bae174c0248763207e06eca4d801b0d7e08ec090804d0cfa134424180a709561b7a053c53701590136a4d8537026602b2024c76303b1004e3b481d90026157422b801100922faa009c4570a2a52540f180890a46004c00085270a4a070c2ae80a7037601340e889d700fa28545068a21143631ec17d8101084637420e8c515292a149c29281d1016e2da45b08a5716c601dc17f41d1868a3b92009c5270a4a078c27494950a46145400981c39526278c51b8a9d154e0e24550401388ae1da400981b4809b285c5af8485068a2e1c50b8b5f14ca030c5bd816d21620df40e1401389d2157405385d30a2a078c04485230c66059c026920910ce004c377847f093212340b88f34809b115c00b81e3002231bc00c804c814f115c3b48fb103ee14542918017002227fc386903f289e003c00c80a718dd03860708106802f07b400b41739cd239643838e6a82371d8c0da401788261d8c0da80170bae078c39e8639075225ca005c2b70302005437082110016113407b400b82360adc00a86e10b32149c0e8874b041a1d9436d80110b861044000808d03362a7c02c817300160d041c9412d95ea2bac2218068824b001409140b5851a470c05a40f5856e48e206bc5d50d7a1b8a014c0290d4a04b4302402980521a945829339024a2eea014c1fd0d4a1d743688c8727f608ec37b86f50a56))) (q (q (ReplayFast.packedGroup 6 0x31e4641403b8aa2054400b4037807600dca0880a8807700dc028894f015202dc111802900a60144549803b039e0f8c42d8f95044602348118b5c807702dc549808d016e014401d80a9044600a402983e310b63e5408380e310aa211c210852d0a3200dc27480d516c601645878275007e190c000846107a2137c20581570d56056c2624037805201dc02c80b700ea02a40298051008e27642a5885b1f2a21544238a932002024401b83c3013e00fe52b8b0f007e2d7204fc0e50736283201bc051008e27640548053152601d42a580b7200221544148429006e01445ae8b0f015a466201bca930152014402389d9016e014c2a58855105210a403a9001006e027c59b8b5d22e22c3a04fca930152014402389d9016e014c2a58855105210a404880752002211c5ae8a57161e438423084df22e1024606a80a8806f02dc03a80a900a6014402389d90a96216c7ca8a93006e29845b88091142500de01b8077813e2d8a01bc04714ae02a40298051008e27642a58855108e40941d380b700ea216c7ca88590f4e2a4c05880c7142e259403b839b021207bc0c981c5006e1332058c0a900a6014402389d90a9602dc03a885b1f2a2a4c506809180ee0bc416080de80eb014401d404780a200ec0e0809f0152014c549800b016e01644af896101a22b7c06a8b6328ee1bac42a885b20021fc44238f95161e011c00080350842190c07c8091016617fc05880750a06425c06e80fd21ca0f7440b8261051e2d0c413832306b21fa433940b1816e02c402c407583d606a40d280f300ea1e2a059ca9300a200ec02c80b7015251dc42d8863016600d4210800b15be036c0688015215e02e4312862701c225844af852d07f2102c5af8f670d161dec40b40e188163842059c5c50c021932048c0b700b251dc42d8863012216242c7864c812302dc02c86eb01a2070404880b1811a0422048d28101220254281409f9526027c058852114ad02c605b80a9016214645af40b180b20bc450640a996ca01460288a93013f02dc046c07714190146028852714ad014602c800b15be148c5af808d0382149401e875100a20224506851501662d8c5b086eb034213e404f8689015210bc085834a813f13e41d9811302aa14cc0328c40811b148c5af80e109f2145404481e1150636d2028c08900b203ac05881f901e2000420b8305013e014421c808c81e3154c05840eb811236e2058c089016251842058db881c328345b080b38a4a00f428a852716c60bfc52b40b18a4a00f428a85230a4e2d8c5af8a570dd613e4506826316c102be408885710961ebc42a87f10dda0dcc03fc35520d63e2c17e81450d120c6a018c031218101c61138b1280df19c43eb40378bfe1804810885710961ebc42a8847105245d495286eb21c2409401b814701623e2c442866d111220543dc85630ede31a423783c50851011e03880e0807f11548124021800200fc784400b80520084023800b00de0544190406f80520084023800b056e08f42bd828d0165011e01482b70042167c0fd806f056e008401481a701d6011c0e5807e80df0adc0cc845c808f339402384e900520adc01081a703020a8c0058183050a167c03f805f041e045c15d404789d200a415b80470042005420b800b0b3e083c5168527092e148c10a4047804213a415b8417054637dc135849708c500860098029007a180c02c400d82a20084006403d944203545d08231008e00f4078839504ee2a9a023c03d015e086c06a8ba100b22d4c0818a6d02022da407883950696359c55386c10ffe200c3fd937f0f4e40245c780f5029a2e5c0b684ed008e4ffa01ec0d5174208c406a8ba10a4e01645b4875900de02bc5368115007a2e1421381850ef10456536811b015e01645b487110ff640241be821b01aa2e8428a8b9d0342047458d80e305d204541b7411da2aa309208dcaf702062a7c76c4115849a05ac0b68b31263e2e5a081c0d50a4e2e82037c06f02022da2037c0af00b21c443ff87a7043603545d08ee509f213ec5cb8b8f00de05342938a6c820303541188ba081ab321c06a40fda13e00aa07ac0af00b24c7c9b2824d28fe2c6a06acb69144202bc02c80d501e20e5455380f500da063c0c681af163503d602c8757015e11142a280f512c64a2c0798b8501c6302c58d40f5815e016498f9365049a04bc58d40d5815e016422288a516d1011e3d8819f01fa011a065c0b501961114562401f851a003400980010186192400f8e66801b470c146800d0167105c00a823101663262006c28d2386187c00a82310bfa2a4c0458aa70a4e145411084c3001902ce00a81a301660352074c0250061039e01f80588023004409640df802208fa01dc01100750236008808c80b3004402c40dd8022053a063c0111719030e0088aa4817b004410940b580222bd2056c01103fd029e008833a813f004447340818022077a03ec01112f101ce008819680cb0044105405d8022097a02bc01102f9014e00886b080a3004457d404d802203a2025c0110bbd01264f78e5c808b00944f1403d8022066a01cc1230072011401e8049083237fa024c40b00022d5c04040458022470c1468aa50286105c01fc649002500e6008840b000200e4733403d882e004a01cc41701ba004a01ac01101cd00c60088232805700440d64017804200ac00b82d28057) (ReplayFast.packedGroup 6 0xa3200cc30b019a0ef41538669223100461df86c1023202fa007c0b500d22b2c56f89f5033a1c443f593c68007000c000800f002202ec00480188023000400f91c310de06dc6a1400f8006149c001800f0022057c0048001051a0a0c2da800b04d6005400d924104d2018c03385bd00463b0a00dc003001e057418a800105060a34183844902220cbc00a800912a2192c0a080a503b500460048d43002a08ac2089460801f0004146800b06421b5c01f8001051a0c841d1859b050616d4001804f001e010c09e82d2801f0cc41978111037a03146084003990e003c00d8009062a000405d800b002208d4a5280028037003c00cc0350641003e643800100320c5414686d7050616d433d859b019a0e8c005802104d20a1c007801b04822b6401f4021801609ac0008019062a010412187c110ee0a3414185b50cf6166c06685e10dae0e8c17e8303004228ec00980250b2227cc4f880270c0d00860008019062a0a0c33d80208033321c1908001051a0a0c2da804504d21f7c243800105060a342da82690642002409a826b00160f240148019075629ba00cc019008e0b4c09c8014808f04f409382f6808b0c840008283259a0c1c2248259065e0024000828d04d600a44a8864b0282472400a80cf008a0dc400981911bea264477640458142023a021c269024e006ca354021865e096c181800102ca23fc01080c905b2494c051841f0aa6033a01ac001003e470c437859b009500c65068031143900b600592390005008619881108007034c000c021024a000400580030012045c0f9806102c6002c567940080030004010c003022e149c29187de8003000c08b806100b6017c0f98009159e007c00a8d430fbe000401a91710d0e00546a185d50bb6321c0b486ab013a033c1c88aa90ade0b52000cacf0006045c00f80151a861f7c030805b00120004026802d087205fc01087430e6a16bc0f4402d845a100c16d402180b2316c0104003805a000c091402d805a01140218320808b2b3c001802d049e007c0948078805b000c091802d159e000c343801f04ae4ccc07e81b3064251ac1538170805b00b4022800300160054009808104ce002c3828acf00060d1c3e08877002a3a0430385e101de0ac41fc85e4808b0c84016800b010201b43558a53043d00b600181cb008d000e567801f00160a0400285d500061d9419080430d9a1b5c0b887db0be203dc97a809880070c8400a8acf003e06cc2ea800b000a1b3436b86d30d5605c43ed85f1008a000401a81692066000c05e80c1021e00b424882d50f8a0ae4529878d038230846fe4045802a10f40268081083e0b940b480d90355007e022823100e60144014808713c603ec0288045005201cc00580c31546022c01e8a3711fa240440880af003e2a32028c399008b01142938011808a278c014803d006e28dc291821d153a004410b40458052011455180c3011611140f8404580d60112023c01505b501160058a7a803f44440b7801d990e2c3c00f8053003a011c0228a46808f007c005852f00ae27f4029801d088a011c54088a5068208a4584401f803e149c58b401f962e01440058047150227f4037801f15820154586819f0a4601c200fc06f00a601440058047150228ec02a801e80df27f427484fb1626291c02880471502089c0ca819f06822c3413b8b0880ab1d9406b8351079203340b2812705420b640fa841328c1014601e8525162d00be1a0817b0fd61c4200fcb0d06da0144005801f0002007436a84430ff61fc428a8b15005e437c523828f03a500be3768c8f04720bea00fc01d087a2c341b686ed0eaa002c11086d510061fec400879510561fc443180750c521c3c6498475003e408c214839f124224942ff8095005e01542d4806f01261e2c180812b06ad01be30086ed004e01bc6474075889a2c4202bc03d008e2a0402b8105190e4efc58686ed003a111403a8a4506e6204442a88570fe21ebc425807e80eb43ac523405780ea151464382930196430402b40758a8a01ae00a8d4280af002c55f4053808e0414540404784d6321c023405180162b02023c01d006e2a044fe808901fd01168758046803f18a44124011a22e200c3fc87b106f21bac03d910b09261402002c01f002212c4002828304e60112023c029007900ee0c783e4803f1b5c2588320802312c45f5801122ae007c08f84b1000a03a40a1401f8022455ca4d859d00fa119409d8fc30cf612ac08693db01820eda008c40b09622fac2da801f0076146c0ac84330002167403e83a30016004420c82d48077167403e801f074612c4002800b007e05a401d403f804a27d201dc0a70d5651ca00fc00b003e00ec8cc8011000100ee00284b10b3a01f400f803b0c9616d4005895d002205e44fa403b863a002c224832f2392058c56d401f8c9612c418e80050b3a01f400f84490002472420b804d07420b6a00fc64b0b6a000443d841700ae51cc16d40178b6a0fac04e8fa5040207e41038a2b0ee900360eb806b0b7e04ec11b82688013054400f803b0aa2005c00691c30011007e01d85510002003407340099cce002420c801e8077005400b81510056108401d828d0002470c039403b82a2004c20983f90816002472f8da71cb61d3c6f24017a4321b5c0a8803b002e0054015841307f2004c21080092036054c72f8e5b1bca)) (q (ReplayFast.packedGroup 5 0x1e00180010db21b4436b800909d2170c005802b001a001c025800f0d4e0c72006c003010206fc05a862b16922bca000c0210006000400592a7001a010c0ce400d80060a14005828d006a017c0238a528003000c00882850002010c126800b016a093c0064011800613a4005808110a6000c000804300490006142826b0022093c8ab828d024a0002008c09b051a000c005808109d201b4024400d95be01a44fa8acb005e2bba003c0410021000e0018007001a019402e859b019a079c00f400d80060072003c32100121b8400d8003000a00ec0048035092a0084014803d190e00dc00f8a8302ce0d1415f815f15d200c2001c00d0baa000c1d180188007004c0048035001a001401d801b092a000c6438b5f0026002401a80070042285c0c78341004e2ca404286c12401000e009800d000a00ec24386ab0036406c04b801b0cda12a40014013801a001401d80210066004c01a84970316142c50b401380460036006801307924a9c1e0828c801b00ec135828d001a00060e58000801b004c370869b051a0a1495383c90052321c01a804d001a005418a80331a8600b424b8484802700e401f8009006609ac01d83ad06be452c7d392f90abe16a4404801700261ee48ab8511098e24ec001404d8eca06e200ec57b003d0046008801c809703f400e4001800203b2024c2dd043d011e16e82aa808b302c00e4043a6660072020d367003900fe0008e668077000472d403580023992019c0011c2500b60008e58804f00046d340218002395a00dc0011cd5005e0008e4c8027000472e400f8c860072001ce630003000400191c3000a00b2001c01f0026000414682830b6a003c001801b063236dc643859b006a1a6c0b886a50fb6005c7d7802b0a4e0dc200dc001051a0a0c2da80030632006628d82d2801f003c009c01b0746009a007c0130032003c019826b276a1f143c2800100160a34010802780060c62010c001050600cc1358035193647346c1804880330024019826b0002000c18e82830016090c3e287850032009c01d800f24c6008462d8f65006a3db201dc03b1781009e001831d00020a0c00c8027007e003c2c8803304d6002c12187c50faa1e149318fa7003600d477f403f8076061c77240358006455c7e68464804f09ac005926d001e38a2010c001053d0066000800302920c72001c003000a00e2007c0050035000e016801f0042000c000828304ae094c00783150cf6166c1d180cd00324244a3580ab190e0096005819c801f321c00180010506094c0108321004a0bf40008283049a002c0074025826a008c0018007010613da011c00917d5008600f801b8002) (q (ReplayFast.packedGroup 2 0x2c004800d033a000c35586cd000a002c900803500762bb44fa8497031e00cc08b8026801b000c3b2800b0c96254436d819c8013000400385c300160024001802b001601140ce4009800602040df80b50c5600345298703239614b4a0686170489001e00384fb00021b5c08f8009000a000c0058c5f15d9) (ReplayFast.packedGroup 1 0x321c000801f000e00dc00580031b6a0d14002400780020222001c0030295001600189f48003008400180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29564 : (runProg 6 (evenMask 217) (s29564,get4 s29564 0) p29564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h94 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1956 102),Z6062,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2764,(R (R Z6957 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z179,Z3829,Z179,Z179⟩,⟨Z1006,(R (R Z5212 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2133,(R Z6216 u82 82),Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R Z7254 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,(R (R Z4215 u36 36) u100 100),Z366,Z366⟩,⟨(R Z1260 u26 26),Z5404,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2318 u46 46),(R Z6454 u92 92),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3166 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z569,(R (R Z4579 u36 36) u100 100),Z569,Z569⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5764 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6663,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,Z6096,Z1977,Z1977⟩,⟨Z2801,Z7067,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1058,(R (R Z5272 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2165,(R (R Z6295 u24 24) u88 88),Z2165,Z2165⟩,⟨(R u124 Z3002 124),(R (R Z7317 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4329 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94),(R (R Z5598 u36 36) u100 100),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6507 u94 94),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R Z3225 u94 94),(R (R Z7544 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4718,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,(R (R Z5785 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2573 113),Z6741,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5084,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2039,Z6135,Z2039,Z2039⟩,⟨(R u127 Z2850 127),Z7131,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,(R Z4058 u76 76),Z275,Z275⟩,⟨Z1085,(R (R Z5317 u36 36) u100 100),Z1085,Z1085⟩,⟨(R u110 Z2181 110),(R (R Z6363 u24 24) u88 88),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7408 u24 24) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4450,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5651,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6550,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z4831,Z671,Z671⟩,⟨(R Z1762 u100 100),(R Z5964 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,(R (R Z6803 u24 24) u88 88),Z2645,Z2645⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z964,Z5147,Z964,Z964⟩,⟨Z2083,(R (R Z6186 u82 82) u92 92),Z2083,Z2083⟩,⟨(R Z2907 u88 88),(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),Z4146,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1142,Z5365,Z1142,Z1142⟩,⟨Z2237,(R (R Z6391 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u124 (R Z3121 u92 92) 124),(R (R (R Z7505 u24 24) u88 88) u92 92),(R u124 (R Z3121 u92 92) 124),(R u124 (R Z3121 u92 92) 124)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4515 u36 36) u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1495 u94 94),(R (R Z5711 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2518 49),Z6596,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R Z7705 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4926 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),Z6010,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,Z6891,Z2700,Z2700⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1960 102),Z6068,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2782 102),(R Z6974 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3842,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5246,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2138,(R Z6228 u82 82),Z2138,Z2138⟩,⟨Z2965,(R Z7273 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z379 u24 24),Z4240,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1267 90),(R (R Z5433 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 Z2329 110),(R Z6468 u92 92),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R Z3198 u46 46),(R (R Z7528 u24 24) u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z580,Z4624,Z580,Z580⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5769 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6672,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z787 79),(R Z5041 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2002,(R Z6103 u82 82),Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R (R Z7085 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3934 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1065,Z5292,Z1065,Z1065⟩,⟨(R u110 Z2169 110),Z6310,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u124 (R u90 Z3006 90) 124),(R Z7351 u94 94),(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4340,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1357,(R (R Z5610 u36 36) u100 100),Z1357,Z1357⟩,⟨(R u110 Z2390 110),(R Z6523 u94 94),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3238 63),(R (R Z7549 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4740 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5834,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z888 u26 26),Z5127,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6150,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2871,Z7158,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1095,Z5341,Z1095,Z1095⟩,⟨Z2191,(R (R Z6371 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u127 Z3062 127),Z7444,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z466,Z4466,Z466,Z466⟩,⟨(R (R Z1418 u26 26) u60 60),Z5659,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R Z2476 u46 46),Z6559,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u127 Z3260 127),(R (R Z7638 u92 92) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4860 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1787 u36 36),(R (R Z5975 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2669 u60 60),(R Z6819 u92 92),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,(R (R Z5153 u36 36) u100 100),Z969,Z969⟩,⟨Z2095,(R Z6198 u82 82),Z2095,Z2095⟩,⟨(R Z2911 u88 88),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z328 79),Z4176,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),Z5372,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2242,(R (R Z6396 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u63 Z3126 63),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4557 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1502,(R (R Z5716 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),Z7749,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4933 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1899 102),Z6031,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),(R Z6907 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z5008 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6078,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u102 Z2791 102),Z6999,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3854,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1025,Z5257,Z1025,Z1025⟩,⟨Z2145,(R (R Z6240 u24 24) u88 88),Z2145,Z2145⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7296 u94 94),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z390,Z4266,Z390,Z390⟩,⟨Z1280,(R (R Z5465 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2347,(R Z6476 u92 92),Z2347,Z2347⟩,⟨(R Z3203 u46 46),(R (R Z7533 u24 24) u88 88),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z586,Z4640,Z586,Z586⟩,⟨(R Z1628 u24 24),(R (R Z5774 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),Z6712,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z794 79),Z5057,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2022,(R (R Z6116 u24 24) u88 88),Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R (R Z7090 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z3992,Z249,Z249⟩,⟨Z1072,Z5299,Z1072,Z1072⟩,⟨(R u110 Z2173 110),Z6344,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3018,Z7375,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5616 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u110 Z2397 110),Z6536,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u127 Z3248 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4757,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5943,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z941,Z5134,Z941,Z941⟩,⟨(R u102 Z2060 102),Z6168,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2884 u24 24),(R Z7186 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z287,(R Z4106 u76 76),Z287,Z287⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5352,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2217,(R (R Z6375 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u124 Z3105 124),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z482 u26 26),Z4484,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1464,(R (R Z5669 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u110 Z2491 110),Z6566,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u63 Z3266 63),(R Z7646 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4867 u36 36) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1809,(R Z5984 u92 92),Z1809,Z1809⟩,⟨(R (R Z2673 u36 36) u60 60),Z6851,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3517⟩⟩,⟨⟨⟨Z147,Z3799,Z147,Z147⟩,⟨Z974,Z5179,Z974,Z974⟩,⟨Z2110,(R Z6204 u82 82),Z2110,Z2110⟩,⟨(R u49 Z2927 49),(R (R Z7229 u82 82) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4191,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1171,(R (R Z5377 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2255,(R Z6402 u92 92),Z2255,Z2255⟩,⟨(R u127 Z3151 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4564 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1509,Z5737,Z1509,Z1509⟩,⟨(R u113 Z2531 113),Z6623,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7768,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z739 15),(R Z4940 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1907 102),Z6042,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2738 113),(R Z6934 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6084,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u102 Z2795 102),(R Z7046 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1051,Z5267,Z1051,Z1051⟩,⟨Z2152,Z6272,Z2152,Z2152⟩,⟨(R u124 Z2994 124),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z401,Z4294,Z401,Z401⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94),(R (R Z5470 u36 36) u100 100),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94)⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z6494 u94 94),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3214,(R (R Z7539 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z590,Z4680,Z590,Z590⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z5779 u36 36) u100 100),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2568 113),(R Z6731 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5072,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,(R Z6124 u92 92),Z2028,Z2028⟩,⟨(R u127 Z2841 127),(R Z7111 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4024,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1081,Z5311,Z1081,Z1081⟩,⟨Z2177,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2177,Z2177⟩,⟨(R u63 Z3037 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u92 92),Z5634,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6543,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4784,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5958,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z951,Z5140,Z951,Z951⟩,⟨(R u102 Z2071 102),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2896,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u102 Z292 102),Z4122,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5359,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2224,(R (R Z6382 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u124 Z3114 124),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u90 Z491 90),Z4500,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1473,Z5699,Z1473,Z1473⟩,⟨(R u49 Z2511 49),Z6579,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R Z7673 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z708,(R Z4917 u76 76),Z708,Z708⟩,⟨(R Z1815 u100 100),Z5999,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2686,Z6876,Z2686,Z2686⟩,Z3528⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3816,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z984,Z5197,Z984,Z984⟩,⟨Z2121,(R Z6211 u82 82),Z2121,Z2121⟩,⟨(R u113 Z2946 113),(R (R Z7236 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4208,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5397,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u124 Z2274 124),Z6420,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3162 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4574 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z5751,Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6647,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3325⟩,⟨⟨(R u79 Z744 79),(R Z4946 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z6048 u24 24) u88 88),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u113 Z2745 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4984 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1957 102),Z6064,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2768,(R (R Z6958 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z188 u76 76),Z3830,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z5237 u36 36) u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2134,(R Z6222 u82 82),Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R Z7255 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4216 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1262 90),Z5405,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2319 u46 46),(R Z6456 u92 92),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3175,(R (R Z7524 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z573,(R (R Z4580 u36 36) u100 100),Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5765 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6667,Z2541,Z2541⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),(R Z5036 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1978,Z6098,Z1978,Z1978⟩,⟨Z2806,(R (R Z7068 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1059,(R (R Z5273 u36 36) u100 100),Z1059,Z1059⟩,⟨Z2166,(R (R Z6296 u24 24) u88 88),Z2166,Z2166⟩,⟨(R u124 Z3003 124),(R (R Z7318 u24 24) u88 88),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z406,(R (R Z4330 u36 36) u100 100),Z406,Z406⟩,⟨Z1341,Z5601,Z1341,Z1341⟩,⟨(R u110 (R u102 Z2385 102) 110),(R Z6511 u94 94),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u63 Z3232 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4720,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5787 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6743,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u26 26),Z5085,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2040,Z6139,Z2040,Z2040⟩,⟨(R u127 Z2852 127),Z7132,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4060 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1086,Z5319,Z1086,Z1086⟩,⟨Z2182,(R (R Z6364 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u127 Z3056 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4452,Z455,Z455⟩,⟨Z1402,(R (R Z5653 u36 36) u100 100),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6551,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7568 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,(R (R Z4849 u36 36) u100 100),Z676,Z676⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨Z2647,(R (R Z6804 u24 24) u88 88),Z2647,Z2647⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z965,(R (R Z5149 u36 36) u100 100),Z965,Z965⟩,⟨Z2084,(R (R Z6188 u82 82) u92 92),Z2084,Z2084⟩,⟨(R Z2908 u88 88),(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4152 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),Z5366,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2238,(R (R Z6392 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u124 (R Z3122 u92 92) 124),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4516 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1496 u94 94),(R (R Z5712 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2524 49),Z6600,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7716 u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z6022,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),Z6894,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R Z4996 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6070,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2783,(R Z6980 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3847,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5247,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2139,(R Z6230 u82 82),Z2139,Z2139⟩,⟨Z2971,(R Z7290 u82 82),Z2971,Z2971⟩⟩,⟨⟨Z380,Z4250,Z380,Z380⟩,⟨(R u90 Z1268 90),Z5435,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 Z2331 110),(R Z6470 u92 92),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R Z3200 u46 46),(R (R Z7529 u24 24) u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z581,Z4628,Z581,Z581⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5770 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6683,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z788 79),(R Z5043 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2004,(R Z6104 u82 82),Z2004,Z2004⟩,⟨(R u63 Z2815 63),(R (R Z7087 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3942,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1069,Z5294,Z1069,Z1069⟩,⟨Z2170,Z6319,Z2170,Z2170⟩,⟨(R u124 (R u90 Z3007 90) 124),Z7356,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨(R u1 Z423 1),Z4344,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1362,(R (R Z5611 u36 36) u100 100),Z1362,Z1362⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6527 u94 94),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u63 Z3239 63),(R (R Z7550 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5839,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6754 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z889 u26 26),(R (R Z5128 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6159,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2881 u24 24),Z7165,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z284,(R Z4092 u76 76),Z284,Z284⟩,⟨Z1096,(R (R Z5342 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2193,(R (R Z6372 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u127 Z3063 127),Z7455,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z470,Z4468,Z470,Z470⟩,⟨Z1447,Z5660,Z1447,Z1447⟩,⟨(R Z2477 u46 46),Z6562,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3261 127),(R (R Z7641 u92 92) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4861 u36 36) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1788 u36 36),(R (R Z5976 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6822 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,(R (R Z5154 u36 36) u100 100),Z970,Z970⟩,⟨Z2099,(R Z6199 u82 82),Z2099,Z2099⟩,⟨Z2912,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),Z4186,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1155,(R (R Z5374 u36 36) u100 100),Z1155,Z1155⟩,⟨Z2243,(R (R Z6398 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u63 Z3127 63),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4558 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,Z5732,Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6611,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),Z7754,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4934 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1900 102),Z6032,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2731 113),(R Z6910 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z5011 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6079,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z2792,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1037,(R (R Z5258 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2146,Z6255,Z2146,Z2146⟩,⟨(R Z2990 u26 26),Z7305,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z392,Z4270,Z392,Z392⟩,⟨Z1287,(R (R Z5466 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u110 Z2375 110),(R Z6488 u92 92),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3208,(R (R Z7534 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z587,Z4648,Z587,Z587⟩,⟨Z1629,(R (R Z5775 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2549 49),(R Z6714 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z810 u76 76),Z5061,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2024,Z6120,Z2024,Z2024⟩,⟨(R u127 Z2834 127),(R (R Z7093 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z258,Z4000,Z258,Z258⟩,⟨Z1074,Z5300,Z1074,Z1074⟩,⟨(R u110 Z2174 110),(R (R Z6350 u24 24) u88 88),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u63 Z3031 63),Z7387,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,Z5628,Z1387,Z1387⟩,⟨Z2401,Z6538,Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4758 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z5950,Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z948,Z5135,Z948,Z948⟩,⟨Z2065,(R Z6172 u82 82),Z2065,Z2065⟩,⟨(R Z2885 u24 24),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4108 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5353 u36 36) u100 100),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2218,(R (R Z6376 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u124 Z3108 124),(R (R Z7491 u24 24) u88 88),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R Z483 u26 26),Z4492,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1469,(R (R Z5671 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u110 Z2495 110),Z6568,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u63 Z3267 63),(R Z7647 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z702,Z4900,Z702,Z702⟩,⟨(R Z1812 u100 100),Z5990,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u124 Z2678 124),Z6864,(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3521⟩⟩,⟨⟨⟨Z152,Z3800,Z152,Z152⟩,⟨Z978,Z5189,Z978,Z978⟩,⟨Z2112,(R Z6207 u82 82),Z2112,Z2112⟩,⟨(R u49 Z2932 49),(R (R Z7230 u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4196,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R (R Z5378 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6408 u94 94),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3152 127),(R (R (R Z7515 u24 24) u88 88) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4568 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z5739,Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6628,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z7852,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R Z4941 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,Z6044,Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1969 102),Z6091,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2796 102),(R Z7048 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1052,(R (R Z5269 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2156,Z6284,Z2156,Z2156⟩,⟨(R u124 (R u90 Z2995 90) 124),(R (R Z7310 u24 24) u88 88),(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4310,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R Z5472 u36 36) u100 100),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u110 Z2380 110),(R Z6495 u94 94),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u110 Z3215 110),(R (R Z7540 u24 24) u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z591,Z4692,Z591,Z591⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R Z5780 u36 36) u100 100),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2569 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5078 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6130,Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R Z7112 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4036,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1082,Z5314,Z1082,Z1082⟩,⟨Z2178,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2178,Z2178⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7403 u24 24) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4432 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u92 92),Z5635,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6546,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4789 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),Z5959,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z952,Z5141,Z952,Z952⟩,⟨(R u102 Z2072 102),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2897,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u102 Z293 102),Z4126,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5360,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2229,(R (R Z6383 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u124 Z3118 124),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u90 Z495 90),Z4510,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1490,Z5704,Z1490,Z1490⟩,⟨(R u49 Z2512 49),Z6580,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3274 63),(R Z7677 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4921 u76 76),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1817,Z6002,Z1817,Z1817⟩,⟨(R u124 Z2688 124),Z6877,(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3536⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3817,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z985,(R (R Z5198 u36 36) u100 100),Z985,Z985⟩,⟨Z2125,(R Z6212 u82 82),Z2125,Z2125⟩,⟨(R u113 Z2947 113),(R (R Z7237 u82 82) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4210,Z353,Z353⟩,⟨Z1181,Z5399,Z1181,Z1181⟩,⟨(R u124 Z2280 124),Z6424,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u127 Z3163 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4576 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,(R (R Z5761 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z6648,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3326⟩,⟨⟨(R u79 Z745 79),(R Z4948 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1953 102),Z6052,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2750,(R (R Z6953 u24 24) u88 88),Z2750,Z2750⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4985 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6066,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z2776 u38 38),(R (R Z6971 u92 92) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3831,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5240,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2135,(R Z6223 u82 82),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z7256 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4224,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1264 90),Z5409,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u110 Z2326 110),(R Z6460 u92 92),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3177,(R (R Z7525 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z574,(R (R Z4586 u36 36) u100 100),Z574,Z574⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5767 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6668,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),(R Z5038 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1981,Z6100,Z1981,Z1981⟩,⟨(R u63 Z2808 63),(R Z7070 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1063,(R (R Z5274 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u110 Z2167 110),Z6300,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u124 (R u90 Z3004 90) 124),(R Z7343 u94 94),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4331 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5607,Z1343,Z1343⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z6512 u94 94),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u63 Z3234 63),(R (R Z7546 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4728,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5819,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2593 u82 82),Z6746,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3727,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z886 u26 26),Z5091,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2050,Z6144,Z2050,Z2050⟩,⟨Z2855,Z7134,Z2855,Z2855⟩⟩,⟨⟨Z281,(R Z4072 u76 76),Z281,Z281⟩,⟨Z1093,Z5323,Z1093,Z1093⟩,⟨Z2186,(R (R Z6366 u24 24) u88 88),Z2186,Z2186⟩,⟨(R u127 Z3057 127),(R Z7424 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4456,Z459,Z459⟩,⟨Z1411,Z5655,Z1411,Z1411⟩,⟨Z2454,Z6552,Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R (R Z7633 u92 92) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z688,Z4852,Z688,Z688⟩,⟨Z1785,(R (R Z5973 u24 24) u88 88),Z1785,Z1785⟩,⟨Z2660,(R (R Z6805 u24 24) u88 88),Z2660,Z2660⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z966,(R (R Z5150 u36 36) u100 100),Z966,Z966⟩,⟨Z2086,(R Z6194 u82 82),Z2086,Z2086⟩,⟨(R Z2909 u88 88),(R (R (R Z7210 u24 24) u82 82) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4160,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),Z5369,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2240,(R (R Z6394 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u124 (R Z3123 u92 92) 124),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u124 (R Z3123 u92 92) 124),(R u124 (R Z3123 u92 92) 124)⟩⟩,⟨⟨Z512,Z4525,Z512,Z512⟩,⟨(R Z1497 u94 94),(R (R Z5713 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2525 113),Z6603,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7739,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4930 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),Z6023,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1962 102),Z6071,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2787 102),(R Z6981 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3848,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z5248 u36 36) u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2140,(R Z6232 u82 82),Z2140,Z2140⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z7292 u82 82),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z383,Z4262,Z383,Z383⟩,⟨(R u90 Z1271 90),(R (R Z5444 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2338,(R Z6472 u92 92),Z2338,Z2338⟩,⟨(R Z3201 u46 46),(R (R Z7530 u24 24) u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z582,Z4632,Z582,Z582⟩,⟨Z1606,(R (R Z5771 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6684,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3378⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R u79 Z792 79),(R Z5046 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,(R (R Z6114 u24 24) u88 88),Z2015,Z2015⟩,⟨(R u63 Z2821 63),(R (R Z7088 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z244,Z3982,Z244,Z244⟩,⟨Z1070,Z5295,Z1070,Z1070⟩,⟨Z2171,Z6328,Z2171,Z2171⟩,⟨(R u90 Z3009 90),Z7360,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4348,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R (R Z5613 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6534,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u63 Z3244 63),(R (R Z7551 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4744 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5853,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6759 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5130,Z917,Z917⟩,⟨(R u102 Z2058 102),Z6163,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2882 u24 24),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z285,(R Z4098 u76 76),Z285,Z285⟩,⟨(R Z1102 u24 24),Z5345,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2204,(R (R Z6373 u24 24) u88 88),Z2204,Z2204⟩,⟨(R u124 Z3099 124),Z7460,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z472,Z4470,Z472,Z472⟩,⟨Z1452,Z5662,Z1452,Z1452⟩,⟨(R Z2478 u46 46),Z6563,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3263 127),(R (R Z7642 u92 92) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4864 u36 36) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1789 u36 36),Z5978,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6843,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z972,(R (R Z5156 u36 36) u100 100),Z972,Z972⟩,⟨Z2104,(R Z6200 u82 82),Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R (R (R Z7227 u82 82) u92 92) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4189,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1167,(R (R Z5375 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2246,(R (R Z6399 u24 24) u88 88),Z2246,Z2246⟩,⟨(R u63 Z3128 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4560 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,Z5734,Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6612,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),Z7766,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4936 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1901 102),(R Z6035 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2732 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1966 102),Z6080,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2793 102),(R (R Z7041 u82 82) u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1046,Z5261,Z1046,Z1046⟩,⟨Z2150,Z6256,Z2150,Z2150⟩,⟨(R (R Z2991 u26 26) u60 60),(R (R Z7307 u24 24) u88 88),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z397,(R (R Z4274 u36 36) u100 100),Z397,Z397⟩,⟨(R u90 Z1324 90),(R (R Z5468 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z6490 u92 92),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u110 Z3209 110),(R (R Z7537 u24 24) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z588,Z4676,Z588,Z588⟩,⟨(R Z1630 u24 24),(R (R Z5776 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5062,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2025,(R Z6122 u92 92),Z2025,Z2025⟩,⟨(R u127 Z2837 127),(R (R Z7094 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z261,(R (R Z4012 u36 36) u100 100),Z261,Z261⟩,⟨Z1075,Z5304,Z1075,Z1075⟩,⟨(R u110 Z2175 110),(R (R Z6352 u24 24) u88 88),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u63 Z3035 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4368,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1388 u92 92),Z5631,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6539,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4774 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5954,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z949,Z5137,Z949,Z949⟩,⟨Z2066,(R Z6176 u82 82),Z2066,Z2066⟩,⟨Z2886,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z289 102),(R Z4112 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5355,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2219,(R (R Z6378 u24 24) u88 88),Z2219,Z2219⟩,⟨(R u124 Z3109 124),(R (R Z7494 u24 24) u88 88),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R Z484 u26 26),Z4496,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1470,Z5692,Z1470,Z1470⟩,⟨Z2505,Z6571,Z2505,Z2505⟩,⟨(R u63 Z3268 63),(R Z7651 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4910 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1813 u100 100),Z5994,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u124 Z2682 124),Z6869,(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3524⟩⟩,⟨⟨⟨Z153,Z3810,Z153,Z153⟩,⟨Z979,Z5195,Z979,Z979⟩,⟨Z2113,(R Z6208 u82 82),Z2113,Z2113⟩,⟨(R u113 Z2940 113),(R (R Z7231 u82 82) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4202,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R (R Z5379 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6412,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u127 Z3153 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4570 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1514,Z5747,Z1514,Z1514⟩,⟨(R u113 Z2533 113),Z6632,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3321⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R (R Z6046 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6094,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u102 Z2798 102),Z7058,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1053,(R (R Z5270 u36 36) u100 100),Z1053,Z1053⟩,⟨(R u110 Z2163 110),Z6288,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u90 Z2998 90),(R (R Z7313 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z403 u88 88),Z4320,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5484,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u110 Z2381 110),(R Z6496 u94 94),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u110 Z3217 110),(R (R Z7541 u24 24) u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5782 u36 36) u100 100),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2570 113),(R Z6737 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5080,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2030,Z6131,Z2030,Z2030⟩,⟨(R u127 Z2847 127),(R Z7113 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4040,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1083,Z5315,Z1083,Z1083⟩,⟨(R u110 Z2179 110),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7404 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4440,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5637,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6547,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4803 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u38 38),(R Z5962 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,Z5144,Z960,Z960⟩,⟨Z2076,(R Z6182 u82 82),Z2076,Z2076⟩,⟨Z2902,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z294,Z4138,Z294,Z294⟩,⟨Z1129,Z5362,Z1129,Z1129⟩,⟨Z2230,(R (R Z6384 u24 24) u88 88),Z2230,Z2230⟩,⟨(R u124 (R Z3119 u92 92) 124),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩,⟨⟨(R u90 Z502 90),Z4512,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1491,(R (R Z5709 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6591,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7680 u92 92),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4924 u76 76),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u124 Z2691 124),(R (R Z6887 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3538⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3823,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z986,Z5204,Z986,Z986⟩,⟨Z2130,(R Z6214 u82 82),Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R (R Z7241 u82 82) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z354,(R (R Z4213 u36 36) u100 100),Z354,Z354⟩,⟨Z1235,Z5400,Z1235,Z1235⟩,⟨(R (R Z2290 u76 76) u100 100),Z6444,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3164 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4577 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5762 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6652,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3327⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1954 102),(R Z6054 u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2753,(R (R Z6954 u24 24) u88 88),Z2753,Z2753⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z751 79),(R Z4987 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6067,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2778 u38 38),(R Z6972 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3832,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5244,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2136,(R Z6227 u82 82),Z2136,Z2136⟩,⟨Z2961,(R Z7264 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z378 u24 24),Z4234,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1265 90),Z5414,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u110 Z2327 110),(R Z6464 u92 92),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3195,(R (R Z7526 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z579,(R (R Z4588 u36 36) u100 100),Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5768 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6670,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),(R Z5039 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2001,(R Z6102 u82 82),Z2001,Z2001⟩,⟨(R u63 Z2811 63),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1064,(R (R Z5276 u36 36) u100 100),Z1064,Z1064⟩,⟨(R u110 Z2168 110),(R Z6302 u92 92),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u124 Z3005 124),(R Z7345 u94 94),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4332 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1350,(R (R Z5609 u36 36) u100 100),Z1350,Z1350⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6516 u94 94),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u63 Z3235 63),(R (R Z7547 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4733 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5824,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2594,Z2594⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z887,(R (R Z5092 u36 36) u100 100),Z887,Z887⟩,⟨(R (R Z2051 u36 36) u38 38),Z6148,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2859,Z7153,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z282 102),(R Z4076 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1094,Z5326,Z1094,Z1094⟩,⟨Z2189,(R (R Z6368 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z7433 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z460,Z4460,Z460,Z460⟩,⟨(R (R Z1416 u26 26) u60 60),Z5656,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R Z2475 u46 46),Z6558,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3259 127),(R (R Z7637 u92 92) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z692,Z4855,Z692,Z692⟩,⟨(R Z1786 u36 36),(R (R Z5974 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z6818 u92 92) u94 94),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,(R (R Z5152 u36 36) u100 100),Z967,Z967⟩,⟨Z2087,(R Z6196 u82 82),Z2087,Z2087⟩,⟨(R Z2910 u88 88),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4174,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),Z5370,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R (R Z6395 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3124,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z513 15),Z4550,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,(R (R Z5714 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6607,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7746,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4931 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R Z5006 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1963 102),Z6074,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2789 102),(R Z6985 u94 94),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z194,Z3849,Z194,Z194⟩,⟨Z1023,Z5255,Z1023,Z1023⟩,⟨Z2144,(R (R Z6238 u24 24) u88 88),Z2144,Z2144⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R Z7293 u24 24) u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z386,Z4264,Z386,Z386⟩,⟨Z1273,(R (R Z5454 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2339,(R Z6474 u92 92),Z2339,Z2339⟩,⟨(R Z3202 u46 46),(R (R Z7532 u24 24) u88 88),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z585,Z4636,Z585,Z585⟩,⟨(R Z1627 u24 24),(R (R Z5773 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6703,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z793 79),(R Z5051 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,(R (R Z6115 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u63 Z2824 63),(R (R Z7089 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z247,Z3986,Z247,Z247⟩,⟨Z1071,Z5297,Z1071,Z1071⟩,⟨Z2172,Z6343,Z2172,Z2172⟩,⟨(R u90 Z3010 90),Z7361,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z429,Z4352,Z429,Z429⟩,⟨Z1381,(R (R Z5614 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6535,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u63 Z3247 63),(R (R Z7552 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4747 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5859,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3452⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3739,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z922,Z5131,Z922,Z922⟩,⟨(R u102 Z2059 102),Z6166,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2883 u24 24),(R (R Z7177 u82 82) u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4100 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1112,Z5348,Z1112,Z1112⟩,⟨Z2214,(R (R Z6374 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u124 Z3100 124),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4476 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1455,(R (R Z5668 u36 36) u100 100),Z1455,Z1455⟩,⟨Z2479,Z6564,Z2479,Z2479⟩,⟨Z3264,(R Z7643 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4865 u36 36) u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1808,(R Z5982 u92 92),Z1808,Z1808⟩,⟨(R (R Z2672 u36 36) u60 60),Z6847,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3505⟩⟩,⟨⟨⟨Z146,Z3795,Z146,Z146⟩,⟨Z973,Z5177,Z973,Z973⟩,⟨Z2107,(R Z6203 u82 82),Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4190,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1168,(R (R Z5376 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2249,(R (R Z6400 u24 24) u88 88),Z2249,Z2249⟩,⟨(R u63 Z3140 63),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4561 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1508,Z5735,Z1508,Z1508⟩,⟨(R u113 Z2530 113),Z6619,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7767,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),(R Z4939 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),(R Z6036 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6083,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z2794,(R Z7043 u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z207 1),Z3868,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1048,Z5265,Z1048,Z1048⟩,⟨Z2151,Z6264,Z2151,Z2151⟩,⟨(R u124 Z2992 124),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4276 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94),(R (R Z5469 u36 36) u100 100),(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94)⟩,⟨(R u110 Z2378 110),(R Z6492 u92 92),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u110 Z3211 110),(R (R Z7538 u24 24) u88 88),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z589,Z4678,Z589,Z589⟩,⟨(R Z1631 u24 24),(R (R Z5778 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z6721,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5063 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,(R Z6123 u92 92),Z2027,Z2027⟩,⟨(R u127 Z2840 127),(R Z7108 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4020,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1076,Z5307,Z1076,Z1076⟩,⟨Z2176,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2176,Z2176⟩,⟨(R u63 Z3036 63),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4424,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1389 u92 92),Z5632,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6542,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4780,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5955,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z950,(R (R Z5138 u36 36) u100 100),Z950,Z950⟩,⟨(R u102 Z2070 102),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2891,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z2891,Z2891⟩⟩,⟨⟨Z290,(R Z4120 u76 76),Z290,Z290⟩,⟨(R (R Z1126 u88 88) u94 94),Z5356,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2223,(R (R Z6380 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u124 Z3111 124),(R (R Z7496 u24 24) u88 88),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R Z485 u26 26),Z4498,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1471,Z5694,Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6576,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z7668 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u110 Z706 110),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1814 u100 100),Z5998,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u124 Z2684 124),Z6873,(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3525⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨Z980,Z5196,Z980,Z980⟩,⟨Z2119,(R Z6210 u82 82),Z2119,Z2119⟩,⟨(R u113 Z2943 113),(R (R Z7233 u82 82) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4206,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R (R Z5381 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u124 Z2271 124),Z6416,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3154 127),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4572 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1515,Z5749,Z1515,Z1515⟩,⟨(R u113 Z2534 113),Z6636,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3324⟩,⟨⟨(R u79 Z743 79),(R Z4945 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1951 102),(R (R Z6047 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2744 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1973 102),Z6095,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2799 102),Z7062,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1057,(R (R Z5271 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2164,(R (R Z6294 u24 24) u88 88),Z2164,Z2164⟩,⟨(R u90 Z3001 90),(R (R Z7315 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z404 u88 88),Z4324,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5588 u36 36) u100 100),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6503 u94 94),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u110 Z3220 110),(R (R Z7543 u24 24) u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z621 15),Z4712,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5783 u36 36) u100 100),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2572 113),Z6738,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5081,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2038,Z6132,Z2038,Z2038⟩,⟨(R u127 Z2849 127),(R Z7117 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4048,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1084,Z5316,Z1084,Z1084⟩,⟨(R u110 Z2180 110),(R (R Z6362 u24 24) u88 88),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7406 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4444,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,Z5647,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6548,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,(R (R Z4828 u36 36) u100 100),Z669,Z669⟩,⟨(R u102 Z1755 102),(R Z5963 u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2636 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z961,Z5145,Z961,Z961⟩,⟨(R Z2081 u100 100),(R Z6184 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2906,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2906,Z2906⟩⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,⟨Z1141,(R (R Z5363 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2236,(R (R Z6390 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u124 (R Z3120 u92 92) 124),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4513 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1494 u94 94),(R (R Z5710 u36 36) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2515 49),Z6595,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7690 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4925 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1892 u38 38),Z6007,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2696 u100 100),(R Z6889 u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3539⟩⟩,⟨⟨⟨Z173,Z3826,Z173,Z173⟩,⟨Z990,Z5207,Z990,Z990⟩,⟨Z2131,(R Z6215 u82 82),Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R Z7248 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z357,(R (R Z4214 u36 36) u100 100),Z357,Z357⟩,⟨(R Z1259 u26 26),Z5402,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R (R Z6452 u92 92) u94 94),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,(R (R Z4578 u36 36) u100 100),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5763 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6655,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3351⟩,⟨⟨(R u79 Z747 79),(R Z4958 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6056 u92 92),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2755,(R (R Z6956 u24 24) u88 88),Z2755,Z2755⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29564 ok29564)
