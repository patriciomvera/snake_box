import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s39149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 972854491231944716) (lf 57349)) (node (lf 1826977) (lf 1080977173353726030) (lf 118753161936944) (lf 1826977)) (node (lf 516143) (lf 105564391292992) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 90166329376804) (lf 1925227) (lf 1925227))) (node (node (lf 1188963496839159812) (lf 3178869) (lf 972858889278455828) (lf 1188963496839159812)) (node (lf 12416524453) (lf 783705503489703952) (lf 9002947960054632546364) (lf 12416524453)) (node (lf 129206509461643) (lf 963875879145439284) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332403) (lf 122610042732592) (lf 8255332403) (lf 8255332403))) (node (node (lf 82208726765350394861289480) (lf 107212584484888) (lf 7969795170742057713700) (lf 82208726765350394861289480)) (node (lf 32439284441139) (lf 92369178017816) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007257) (lf 9150666042126304673878) (lf 2007257) (lf 2007257)) (node (lf 8389615731) (lf 1004418178912763974) (lf 8389615731) (lf 8389615731))) (node (node (lf 1253401) (lf 107214061076526) (lf 8707836071577133973542) (lf 1253401)) (node (lf 94300641436780481776877592) (lf 819750793317302300) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 942183) (lf 76972189843468) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 801715503818473480) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3162443) (lf 846753700323491852) (lf 1204363)) (node (lf 2214797329) (lf 131952334995552) (lf 1062968266563715120) (lf 2214797329)) (node (lf 9445602264933595545760) (lf 131952670539866) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9224444023324234301610) (lf 105014500917286) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6198790635083801870468) (lf 3391869) (lf 7305757411287486660628) (lf 6198790635083801870468)) (node (lf 8633913991695749628042) (lf 1116971880478572560) (lf 9003074071839315427408) (lf 8633913991695749628042)) (node (lf 44535523139599) (lf 131948912263220) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727597867061) (lf 1004421476105519154) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 1080971123154092056) (lf 7969840206738331500580) (lf 1204243)) (node (lf 33538661834789) (lf 837753097467363352) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215052822) (lf 122608834625599) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056863) (lf 1004421478118785104) (lf 1056863) (lf 1056863))) (node (node (lf 119307280507029) (lf 95668451377198) (lf 8707691958588081111082) (lf 119307280507029)) (node (lf 1116998273120665752) (lf 864793387331960860) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1990851) (lf 1099000914021089292) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 9002839845076273135624) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 9002983962463372509196) (lf 4630814725)) (node (lf 1400995) (lf 6715299469142098378768) (lf 1098976173398458418) (lf 1400995)) (node (lf 1630279) (lf 95665833541678) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 1098983323579875366) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 878285499884830736) (lf 7674593222366639472676) (lf 7453250302387237781643)) (node (lf 7315267597) (lf 7896134284241535614992) (lf 7315267597) (lf 7315267597)) (node (lf 62127843434513) (lf 9150512902146787754038) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130803) (lf 1098983324787834936) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 117660831105052) (lf 8707773020082839044132) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 837753101896597528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956297240) (lf 1004400582565707784) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2023663) (lf 1099008064269221996) (lf 2023663) (lf 2023663))) (node (node (lf 7969822190145161560200) (lf 131954482479156) (lf 8707809052178392956970) (lf 7969822190145161560200)) (node (lf 9224227824150619963546) (lf 8322285596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547813) (lf 1004406080929234964) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 7969660049559096819724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 747678905225494548) (lf 9597689991)) (node (lf 100617059377319) (lf 927820693310242832) (lf 7969939296925250109496) (lf 100617059377319)) (node (lf 1777863) (lf 1080959575597465646) (lf 1777863) (lf 1777863)) (node (lf 111225898279995991998988336) (lf 122607492284464) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956871) (lf 878307490117713936) (lf 828752495148138532) (lf 9731956871)) (node (lf 855780147877691534) (lf 1116971880747565072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 105561438552128) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 111057050353732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268876933) (lf 105564391891008) (lf 828753594659766310) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 1116976278525394968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1098983321566609416) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 6789068426640514777096) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478020867438799962124) (lf 107214866743354) (lf 909828284765110320) (lf 10478020867438799962124)) (node (lf 8389140541) (lf 117659019165748) (lf 8389140541) (lf 8389140541)) (node (lf 16712081639) (lf 1004393987374891044) (lf 16712081639) (lf 16712081639)) (node (lf 3424567) (lf 747674507178983436) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 6936777489418304241676) (lf 155655)) (node (lf 1826971) (lf 117658683703382) (lf 972886377069330480) (lf 1826971)) (node (lf 1564847) (lf 105564391571520) (lf 1564847) (lf 1564847)) (node (lf 7449960523) (lf 1004413778584485924) (lf 7449960523) (lf 7449960523))) (node (node (lf 92919001325703) (lf 3252619) (lf 6936777493816350752788) (lf 92919001325703)) (node (lf 1400875) (lf 783705506442493968) (lf 9002983988851651575868) (lf 1400875)) (node (lf 14027415693) (lf 1116998268757737524) (lf 14027415693) (lf 14027415693)) (node (lf 16443662547) (lf 134148203995184) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849055752) (lf 878297595049787416) (lf 828752495953510436) (lf 82209907429036952849055752)) (node (lf 133603213631667) (lf 92369178296344) (lf 133603213631667) (lf 133603213631667)) (node (lf 134154915823764) (lf 8322285658) (lf 134154915823764) (lf 134154915823764)) (node (lf 8255135803) (lf 1062972120894373958) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143619751945) (lf 878307492130979886) (lf 93463052156970) (lf 18143619751945)) (node (lf 101717107875993) (lf 1080959575597105180) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892581) (lf 909804096918732812) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 891787497708060680) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3359055) (lf 7748479264659274694668) (lf 1597587)) (node (lf 6509830161) (lf 10939760736) (lf 828760192534904882) (lf 6509830161)) (node (lf 565315) (lf 136350717116512) (lf 565315) (lf 565315)) (node (lf 8389533805) (lf 860288695038050342) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033271307) (lf 3506557) (lf 1098959680724041748) (lf 5033271307)) (node (lf 7315267627) (lf 7896026197850478526480) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929465358) (lf 136347495694388) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936103172250681396) (lf 860290895269298232) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5570207763) (lf 107212585271320) (lf 936838887815807012) (lf 5570207763)) (node (lf 64324987412517) (lf 83568923934744) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 860268901815189512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974959) (lf 972892981051457618) (lf 974959) (lf 974959))) (node (node (lf 101715631349909) (lf 102265520603188) (lf 7453331375972059414570) (lf 101715631349909)) (node (lf 94905178124558541550665754) (lf 1080969471201902620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 860278798225293332) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 936823494653018120) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 738671705970737172) (lf 10000375941)) (node (lf 125355601207458) (lf 7895891089861657165840) (lf 9002956961756329164850) (lf 125355601207458)) (node (lf 12027664488512300269574) (lf 819750798014988334) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943791) (lf 122606955397162) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 92369916657680) (lf 6567806592340562624548) (lf 9887580933094851559428)) (node (lf 7315365901) (lf 963849491537641488) (lf 7315365901) (lf 7315365901)) (node (lf 1513271052884099088) (lf 9150666024534118629430) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880279) (lf 122608163520572) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 13087014940) (lf 8707800041680603316260) (lf 15944596496403)) (node (lf 30239992635415) (lf 8855301930079440338968) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 105012487815176) (lf 16711885015) (lf 16711885015)) (node (lf 1958079) (lf 6051162634893771505672) (lf 1958079) (lf 1958079))) (node (node (lf 6107127827) (lf 878307492667850806) (lf 9003074050948594499626) (lf 6107127827)) (node (lf 35738222026781) (lf 819750800967778350) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986798663) (lf 1004411578487455764) (lf 7986798663) (lf 7986798663)) (node (lf 3162411) (lf 738667307924226060) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 6567806583544469602324) (lf 11208351879)) (node (lf 127005875364007) (lf 1116971880478375952) (lf 891816085010546748) (lf 127005875364007)) (node (lf 1712265) (lf 9150666020136072118318) (lf 1712265) (lf 1712265)) (node (lf 16175194321) (lf 122608163455024) (lf 16175194321) (lf 16175194321))) (node (node (lf 13892706443) (lf 963859940119330832) (lf 909817289648767012) (lf 13892706443)) (node (lf 4362477615) (lf 864774695634042904) (lf 4362477615) (lf 4362477615)) (node (lf 12470512451469747699730) (lf 8855401038958056620110) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130777) (lf 115455096930372) (lf 16712130777) (lf 16712130777))) (node (node (lf 5838675991) (lf 117659019796566) (lf 936839987327270950) (lf 5838675991)) (node (lf 35737953558581) (lf 9150666008041444212760) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 666609717040283660) (lf 778319) (lf 778319)) (node (lf 141303889133760) (lf 738665108900970504) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 270359) (lf 107215269347392) (lf 1062950674377408560) (lf 270359)) (node (lf 68723570810909) (lf 136350717116468) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711999657) (lf 105014366699556) (lf 16711999657) (lf 16711999657)) (node (lf 3211577) (lf 7305676342096147333132) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8707664920497642422284) (lf 1138821)) (node (lf 1564815) (lf 1117010368419266646) (lf 1062960569982206000) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 1117005968560816206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 1004418176631062564) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731907717) (lf 3424633) (lf 7748434233061047418900) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 819734300642934800) (lf 972892974139195460) (lf 90068884532267569981440010)) (node (lf 1941713) (lf 1080977167783411764) (lf 1941713) (lf 1941713)) (node (lf 16846315731) (lf 860290894866645042) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697043081) (lf 878307490654584856) (lf 7969822192339821985828) (lf 114908697043081)) (node (lf 1089973376620322978) (lf 7600842268271616311320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587159) (lf 131949717749856) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926889558125) (lf 1004417079669555274) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48930482233353) (lf 963877534318641198) (lf 972870983906361386) (lf 48930482233353)) (node (lf 136902151184553) (lf 105557411659804) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876131) (lf 945832893937762316) (lf 1876131) (lf 1876131)) (node (lf 3391763) (lf 1062924286098276360) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 945832893065232396) (lf 1409359877)) (node (lf 12953329809) (lf 131952335093872) (lf 7969822200036403380274) (lf 12953329809)) (node (lf 1630403) (lf 136350717149304) (lf 1630403) (lf 1630403)) (node (lf 16175177957) (lf 105014501081126) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722763) (lf 3408255) (lf 8707836061681529323540) (lf 9597722763)) (node (lf 4093992973) (lf 819734305340571664) (lf 4093992973) (lf 4093992973)) (node (lf 8781650092566125297862) (lf 136347764326452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114419) (lf 1004411580903374904) (lf 16712114419) (lf 16712114419))) (node (node (lf 82814444134824463330082835) (lf 107214061027356) (lf 1098968476817063972) (lf 82814444134824463330082835)) (node (lf 64325524332597) (lf 83571205636120) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777753) (lf 1004392885984198664) (lf 1777753) (lf 1777753)) (node (lf 115457138689183988937637950) (lf 1098993765584617535) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 119309428007061) (lf 117660831105076) (lf 9002857878166480322602) (lf 119309428007061)) (node (lf 138001394393267) (lf 113256140750876) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 105013292957716) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 6051198665889813790732) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3391835) (lf 738671707312914452) (lf 1105927)) (node (lf 1368103) (lf 9150269686876188377104) (lf 7969840217733447778360) (lf 1368103)) (node (lf 14430101703) (lf 8855301942174068244526) (lf 14430101703) (lf 14430101703)) (node (lf 8855513644349823500462) (lf 1004411579963850794) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 878297594512916496) (lf 7305676355290286866468) (lf 1171471)) (node (lf 25841409253391) (lf 79171280388112) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 8855365002464456196160) (lf 14027448465) (lf 14027448465)) (node (lf 16577650871) (lf 1004418178241675324) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465157) (lf 136352529055772) (lf 9002956954059747770404) (lf 29139004465157)) (node (lf 101717107957911) (lf 927825092565123096) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777817) (lf 909801897895477256) (lf 1777817) (lf 1777817)) (node (lf 8658067569) (lf 6936606350433440595976) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944730714125) (lf 100066497658934) (lf 936846584397054000) (lf 15944730714125)) (node (lf 68723570860085) (lf 963865989043896366) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023655) (lf 1004418175557320724) (lf 2023655) (lf 2023655)) (node (lf 3309873) (lf 738667309266403340) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 8707628896098669903892) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 819747500822282256) (lf 7748524327043827548220) (lf 8486322021408760414342)) (node (lf 50033081278475) (lf 963870381587218484) (lf 50033081278475) (lf 50033081278475)) (node (lf 1153054011731837136) (lf 108864469516336) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7600842263877932630150) (lf 89619862126608) (lf 1062939679261065252) (lf 7600842263877932630150)) (node (lf 62126769446959) (lf 1116976278524887064) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309182611) (lf 1080977167783559246) (lf 16309182611) (lf 16309182611)) (node (lf 16712114393) (lf 129755190755396) (lf 16712114393) (lf 16712114393))) (node (node (lf 12282175639) (lf 13087604832) (lf 1098969576328527910) (lf 12282175639)) (node (lf 66524816023607) (lf 11274715164) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450662432) (lf 1004392886252634124) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3285391) (lf 7674584199774221926408) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 1116999922857476160) (lf 909830483788398640) (lf 221199)) (node (lf 12886450362) (lf 963870387090407478) (lf 12886450362) (lf 12886450362)) (node (lf 2040037) (lf 1004400584444756004) (lf 2040037) (lf 2040037)) (node (lf 3391803) (lf 8707628891700623392780) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 7748461250260765179916) (lf 1138823)) (node (lf 2214830105) (lf 131954482479194) (lf 1062963868517138480) (lf 2214830105)) (node (lf 141300197728441) (lf 1080981569588297814) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 1062972118612672548) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001391241) (lf 3539321) (lf 6936804515414115024916) (lf 92919001391241)) (node (lf 837765199679471754) (lf 963849490866274320) (lf 7969939304621831503942) (lf 837765199679471754)) (node (lf 129756332376204) (lf 117654187327540) (lf 129756332376204) (lf 129756332376204)) (node (lf 2007157) (lf 1004411580500721714) (lf 2007157) (lf 2007157))) (node (node (lf 936828446616682632) (lf 107212584992792) (lf 7305757420083579682852) (lf 936828446616682632)) (node (lf 33538930286643) (lf 8855220865286147522584) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426781003847) (lf 122606552866852) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227553852) (lf 1062960569982378058) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 84628054252200188107210760) (lf 1080959579020197934) (lf 6936777505910978658346) (lf 84628054252200188107210760)) (node (lf 1116998273120780456) (lf 136347495333916) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892515) (lf 1004421473555382284) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 8707664918298619166728) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3227987) (lf 9002947933666353479692) (lf 2483134469)) (node (lf 352291) (lf 684626310076760080) (lf 8707709977384637136946) (lf 352291)) (node (lf 178125514752004) (lf 927837185984856110) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584210991) (lf 1004417077253636134) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 89619861889040) (lf 747687701318516772) (lf 11476787339)) (node (lf 3288637453) (lf 864770299735310352) (lf 3288637453) (lf 3288637453)) (node (lf 8781650092016033906830) (lf 8855301946572114755638) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 1004418177973239864) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 107214597963804) (lf 8707755005684329529380) (lf 14161191059)) (node (lf 33538661720085) (lf 8855256894083166552088) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 74771018940424) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105567) (lf 1062972122102333528) (lf 2105567) (lf 2105567))) (node (node (lf 7969714099905612644488) (lf 13087014964) (lf 1062942977796112426) (lf 7969714099905612644488)) (node (lf 138001260109995) (lf 6443188252) (lf 138001260109995) (lf 138001260109995)) (node (lf 2007269) (lf 1004400583371014164) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 6936642381429482881036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 7748371182666264117268) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 79168327090192) (lf 1062950674377506872) (lf 10847144912193109418018)) (node (lf 14430036103) (lf 927837189072076846) (lf 14430036103) (lf 14430036103)) (node (lf 62129722499121) (lf 1062942977796333610) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3154239495) (lf 878301992559493136) (lf 7969759141945038684196) (lf 3154239495)) (node (lf 96218744414351) (lf 1116971880478933008) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974481) (lf 9150548936441364922432) (lf 1974481) (lf 1974481)) (node (lf 70926621122649) (lf 1062952873400983612) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10182836929063844724740) (lf 107214062026798) (lf 765703199339659302) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 8855401009271242670104) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 972882532000006152) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658034785) (lf 8707493781512778776584) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 1116999922186387510) (lf 1098976173398310960) (lf 33537050976269)) (node (lf 4362575925) (lf 95668786921518) (lf 4362575925) (lf 4362575925)) (node (lf 16040911015) (lf 1062972117538930708) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 7748371178268217606156) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 846758097833033748) (lf 9739988966106397196292)) (node (lf 101716168335497) (lf 92368641196048) (lf 8707773033276978577468) (lf 101716168335497)) (node (lf 12175328513094792527882) (lf 100063880069172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 114355585286192) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175837705) (lf 1116982327450206224) (lf 801730898189238308) (lf 26939175837705)) (node (lf 7583703057) (lf 819747501359153176) (lf 7583703057) (lf 7583703057)) (node (lf 14564352149) (lf 1080977168588996686) (lf 14564352149) (lf 14564352149)) (node (lf 17249018041) (lf 134148203995204) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159239) (lf 136352529449080) (lf 8707709970787567370278) (lf 12282159239)) (node (lf 66524279119897) (lf 131952670539804) (lf 66524279119897) (lf 66524279119897)) (node (lf 876645) (lf 1004400582834143244) (lf 876645) (lf 876645)) (node (lf 3490055) (lf 8707610875103090622472) (lf 3490055) (lf 3490055))) (node (node (lf 1319067) (lf 113262784626766) (lf 1062952873400696880) (lf 1319067)) (node (lf 1564735) (lf 100066833432630) (lf 1564735) (lf 1564735)) (node (lf 16712081577) (lf 860290893927120932) (lf 16712081577) (lf 16712081577)) (node (lf 3350935) (lf 846753699786522636) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 1062926485121531916) (lf 90117)) (node (lf 1269911) (lf 1117005970372755534) (lf 129749620391984) (lf 1269911)) (node (lf 1581247) (lf 105564391342144) (lf 1581247) (lf 1581247)) (node (lf 7449976939) (lf 122606552907812) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432583) (lf 3277173) (lf 1062930883168043028) (lf 84122371432583)) (node (lf 11342749833) (lf 6715398548333900709904) (lf 8707809062073997606972) (lf 11342749833)) (node (lf 1053955576127045770) (lf 105559156588596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 129755190755376) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907356971112272592904) (lf 92369916723224) (lf 8707664933691781955620) (lf 82209907356971112272592904)) (node (lf 92487031301390908245950482) (lf 92369178066968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777813) (lf 1117010363654537302) (lf 1777813) (lf 1777813)) (node (lf 8389615723) (lf 972886383981690950) (lf 8389615723) (lf 8389615723))) (node (node (lf 13745439023113) (lf 819750800632234030) (lf 9002983976757023670310) (lf 13745439023113)) (node (lf 106115288719529) (lf 864786790262095900) (lf 106115288719529) (lf 106115288719529)) (node (lf 942187) (lf 122604942295052) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 828737101985349640) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3195211) (lf 7305757406889440149516) (lf 1335435)) (node (lf 4362346521) (lf 131954482479200) (lf 1098997064119550000) (lf 4362346521)) (node (lf 1153027620231151776) (lf 136350717116506) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1941613) (lf 122606686961702) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3416479) (lf 7674692292762348781588) (lf 1138699)) (node (lf 3288686629) (lf 79173159125008) (lf 9002984000946279481426) (lf 3288686629)) (node (lf 44535523106831) (lf 136347495645236) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528306044981) (lf 1062947375842844722) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1543675923) (lf 1116982327987077144) (lf 8707709969688055742500) (lf 1543675923)) (node (lf 33538661834773) (lf 864774695634239512) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415315) (lf 118760074371160) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007735) (lf 1062963868517261392) (lf 1007735) (lf 1007735))) (node (node (lf 101715094462601) (lf 107214061666350) (lf 9002839863767970807850) (lf 101715094462601)) (node (lf 1531963) (lf 102262903357468) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 860277698713649172) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 7674692286165279014920) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9003074034455920082956) (lf 9463472261)) (node (lf 1466531) (lf 6862873421732043227152) (lf 9002902918560800620594) (lf 1466531)) (node (lf 56630687948871) (lf 819750796135940142) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194319) (lf 1098969576328912934) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 89619861569552) (lf 7969741127546529169444) (lf 1155085)) (node (lf 4093943821) (lf 927820694518611984) (lf 4093943821) (lf 4093943821)) (node (lf 62128917192721) (lf 1080963973644025910) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 1098979471933562936) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 10939482140) (lf 9002920925262728740900) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 7600923333064909127704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777879) (lf 860288693024784392) (lf 1777879) (lf 1777879)) (node (lf 2023647) (lf 1099008059235991647) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 10939760692) (lf 9002956957358282653738) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1117024657037197340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 105013293121556) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 8707529812508821061644) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 6936723450620822208532) (lf 10134560903)) (node (lf 96218610196615) (lf 79170877227024) (lf 8707836081472738623544) (lf 96218610196615)) (node (lf 14564253833) (lf 1080959575597514798) (lf 14564253833) (lf 14564253833)) (node (lf 13577380161132323012656) (lf 101159298072624) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11745239183) (lf 927820693310300176) (lf 846766893926055972) (lf 11745239183)) (node (lf 1071961176664260774) (lf 92369177509912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618214931) (lf 9150666030031676768320) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259286072) (lf 122609103093828) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 83572884127876) (lf 107215269986368) (lf 846767993437683750) (lf 83572884127876)) (node (lf 9076653869361651826838) (lf 1080947480969609240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1098953083654496264) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 8707529810309797806088) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478020865789331144716) (lf 102265521143866) (lf 936849882931986480) (lf 10478020865789331144716)) (node (lf 68723839311901) (lf 11275026484) (lf 68723839311901) (lf 68723839311901)) (node (lf 1974503) (lf 860280998322323492) (lf 1974503) (lf 1974503)) (node (lf 3506487) (lf 765688905688498188) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 801717704049704972) (lf 155659)) (node (lf 1237135) (lf 117660831187030) (lf 1062958370958917680) (lf 1237135)) (node (lf 1581121) (lf 963883581229940814) (lf 1581121) (lf 1581121)) (node (lf 8255266891) (lf 936838888822538276) (lf 8255266891) (lf 8255266891))) (node (node (lf 10268778631) (lf 3277175) (lf 801722102096216084) (lf 10268778631)) (node (lf 3959808043) (lf 8855220860888101011472) (lf 9003074060844199149628) (lf 3959808043)) (node (lf 1941707) (lf 105561438289972) (lf 1941707) (lf 1941707)) (node (lf 16443662515) (lf 134155384815664) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 89620398637080) (lf 7305739405685070168100) (lf 79724190736521)) (node (lf 133602945163411) (lf 783709901536215064) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 1117024657037197402) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 1098987168514957382) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 927837191689322542) (lf 891806189405732906) (lf 31337759285257)) (node (lf 136901614297257) (lf 1116988373152940060) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925349) (lf 936825694683004940) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 909801896485978120) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 8707709956493916209164) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 13087244384) (lf 7305739413381651562546) (lf 6510092321)) (node (lf 581699) (lf 11275305056) (lf 581699) (lf 581699)) (node (lf 8389501029) (lf 1004403883113906214) (lf 8389501029) (lf 8389501029))) (node (node (lf 2885804043) (lf 3539325) (lf 9002902902068126203924) (lf 2885804043)) (node (lf 4093992997) (lf 819734303461523472) (lf 4093992997) (lf 4093992997)) (node (lf 100949364644900102929432590) (lf 8322285620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724918087124272316468) (lf 1004406083345154104) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570224147) (lf 11275624476) (lf 945846087204765732) (lf 5570224147)) (node (lf 64324987412501) (lf 83569326587928) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571222) (lf 1004384089891045384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974943) (lf 972892974609006674) (lf 974943) (lf 974943))) (node (node (lf 119307817394325) (lf 107215269134388) (lf 7674692304856976687146) (lf 119307817394325)) (node (lf 94905178124558541550600218) (lf 1116998268757737500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 1004393986301149204) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 8707800026287440527368) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3293529) (lf 6567779561946705330196) (lf 11074117765)) (node (lf 1026913085091496068) (lf 684626314237509648) (lf 8707836078174203740210) (lf 1026913085091496068)) (node (lf 12027736546106338197510) (lf 7600923345159537033262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 860288695306485802) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940491) (lf 92368640958480) (lf 6789167521225479897124) (lf 9731940491)) (node (lf 11068532865974057385996) (lf 8855401004873196158992) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1513271053890756624) (lf 1080963974449463350) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880247) (lf 891816085010505788) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 131952334995484) (lf 9002947946860493013028) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 9150449835259330035736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 74773166587912) (lf 14564384921) (lf 14564384921)) (node (lf 9445859000902036996286) (lf 6272523563778688778248) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 927841589735833654) (lf 828760191729549360) (lf 12550627475)) (node (lf 68723839311931) (lf 837765199477293102) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798631) (lf 909808494965243924) (lf 7986798631) (lf 7986798631)) (node (lf 3457325) (lf 6567779557548658819084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 6789167512429386874900) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 79173158928400) (lf 945859281344299068) (lf 6715398561535624495238)) (node (lf 1777801) (lf 1080959576402952238) (lf 1777801) (lf 1777801)) (node (lf 17248952557) (lf 12818350128) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 936838887815643172) (lf 11745222791)) (node (lf 3288719377) (lf 963853888912588824) (lf 3288719377) (lf 3288719377)) (node (lf 12470512453668770955282) (lf 9150548944137946316878) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130745) (lf 122609640030276) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 117660831776854) (lf 945847186716229670) (lf 5838921751)) (node (lf 31339772813337) (lf 1080947481775046680) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 1004384090159480844) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 6567779555349635563528) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 107215269396544) (lf 1098979471933243440) (lf 270351)) (node (lf 8389107741) (lf 11275305012) (lf 8389107741) (lf 8389107741)) (node (lf 1892521) (lf 90166329212964) (lf 1892521) (lf 1892521)) (node (lf 3277113) (lf 7674611223571009454092) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 6936804511016068513804) (lf 1204357)) (node (lf 1826959) (lf 117660831416406) (lf 1098989367538040880) (lf 1826959)) (node (lf 96718788228421268288176160) (lf 113260972965966) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906726091) (lf 972882533879054372) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001325701) (lf 3449251) (lf 7969795161945964691476) (lf 92919001325701)) (node (lf 102816082649227) (lf 837748699420852240) (lf 1062968266563715140) (lf 102816082649227)) (node (lf 1712269) (lf 1117005965339246644) (lf 1712269) (lf 1712269)) (node (lf 16846315699) (lf 1004406082942500914) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817677) (lf 927848735823216664) (lf 8707691955289546227748) (lf 114909770817677)) (node (lf 1089971177395601554) (lf 7895990173451506008088) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 65426915254343) (lf 136347764326496) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329366077) (lf 945866978798223434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48932092846089) (lf 95668451098670) (lf 1062942977795948586) (lf 48932092846089)) (node (lf 136902151184537) (lf 117653515960348) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925351) (lf 1004418175020449804) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 1098953083654111240) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 7748524300655548481548) (lf 2483101701)) (node (lf 1335331) (lf 131954482577520) (lf 8707691962986127622194) (lf 1335331)) (node (lf 1663171) (lf 819750793317351470) (lf 1663171) (lf 1663171)) (node (lf 131957302051044) (lf 122606687125542) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10403029131) (lf 3441023) (lf 9002983966861419020308) (lf 10403029131)) (node (lf 7315365931) (lf 837748701971038224) (lf 7315365931) (lf 7315365931)) (node (lf 8191291231262545068174) (lf 7084387493895012302902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114405) (lf 936853738202202168) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 10939170844) (lf 7453376408669798318116) (lf 10134659219)) (node (lf 31339638464533) (lf 7084369463003828371480) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 860278797419986952) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105595) (lf 1099000918718709842) (lf 2105595) (lf 2105595))) (node (node (lf 101715631349897) (lf 10939482164) (lf 891806189405896746) (lf 101715631349897)) (node (lf 103916399583387) (lf 1080977167783411740) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564517) (lf 81370236190740) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 6272559594774731063308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 7305649324896429572116) (lf 1006706695)) (node (lf 56628540203047) (lf 684626316519211024) (lf 8707709980683172020280) (lf 56628540203047)) (node (lf 15503843527) (lf 9150449847353957941294) (lf 15503843527) (lf 15503843527)) (node (lf 1974385) (lf 909820589593149482) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 89619861766160) (lf 7453250307880231714852) (lf 3154255887)) (node (lf 61026049810471) (lf 1116971880478883856) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948559) (lf 9150512907644345892928) (lf 16174948559) (lf 16174948559)) (node (lf 9150697582724241866934) (lf 972882535489667132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83417800140907063963435012) (lf 10939760668) (lf 8707836070477622345764) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 8855364980474223640600) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711884953) (lf 936823495659749384) (lf 16711884953) (lf 16711884953)) (node (lf 8658067553) (lf 630578719186059272) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537051025429) (lf 107214598307894) (lf 945853783786012720) (lf 33537051025429)) (node (lf 4094124061) (lf 95668786692142) (lf 4094124061) (lf 4094124061)) (node (lf 1892551) (lf 972882532805312532) (lf 1892551) (lf 1892551)) (node (lf 3326257) (lf 7305649320498383061004) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 9002776801278559600660) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 864783497096069136) (lf 8707755018878469062716) (lf 8486322024707295297670)) (node (lf 58829979607051) (lf 100061598367796) (lf 58829979607051) (lf 58829979607051)) (node (lf 1990771) (lf 108858027065392) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 107212048171024) (lf 1098968476816900132) (lf 1187857)) (node (lf 62125695688721) (lf 83571205439512) (lf 62125695688721) (lf 62125695688721)) (node (lf 1089988771729391762) (lf 1117005965339394126) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712114361) (lf 129749620613188) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429659287) (lf 131952670957680) (lf 6789203551122010554406) (lf 14429659287)) (node (lf 66524279136281) (lf 105564391079964) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450596896) (lf 860280996711710732) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293443) (lf 7969732104954111623176) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 105564056027200) (lf 936852081955274800) (lf 188431)) (node (lf 12886450362) (lf 100066833203254) (lf 12886450362) (lf 12886450362)) (node (lf 16711983273) (lf 860288694903832612) (lf 16711983273) (lf 16711983273)) (node (lf 3440955) (lf 9002776796880513089548) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 7969822179145682452492) (lf 1204359)) (node (lf 2214830097) (lf 136352529055834) (lf 1098992666072973360) (lf 2214830097)) (node (lf 141300197728417) (lf 1117010366607327318) (lf 141300197728417) (lf 141300197728417)) (node (lf 16846250187) (lf 1098983323445657636) (lf 16846250187) (lf 16846250187))) (node (node (lf 10268844169) (lf 3187075) (lf 7969822183543728963604) (lf 10268844169)) (node (lf 1053944579064422562) (lf 79170877423632) (lf 9002983994349209714758) (lf 1053944579064422562)) (node (lf 1695823) (lf 1080981565829988404) (lf 1695823) (lf 1695823)) (node (lf 66528306159669) (lf 1004417078058942514) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 936836693155233932) (lf 89620398997528) (lf 7453331372673524531236) (lf 936836693155233932)) (node (lf 31339638579237) (lf 9150368770466037219352) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 122606687084582) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020088513050675347516) (lf 945870277333106768) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84628054252200188107194376) (lf 1080971124630487086) (lf 6936804527508742930474) (lf 84628054252200188107194376)) (node (lf 1116998273120780440) (lf 8321925148) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990891) (lf 1062926485121916940) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 9002812823478508863496) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 8707809035685718540300) (lf 4630618117)) (node (lf 417827) (lf 756688309945827344) (lf 9002857882564526833714) (lf 417827)) (node (lf 1459221259480481796) (lf 95663954493486) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449927759) (lf 1004418176765280294) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 13086654499) (lf 6567788577942053109796) (lf 13624270987)) (node (lf 7315267621) (lf 8855301925681393827856) (lf 7315267621) (lf 7315267621)) (node (lf 1712209) (lf 9150449851752004452406) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 972882535221231672) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 105564055535644) (lf 9002902910864219226148) (lf 12013723795)) (node (lf 64325524299813) (lf 9150404799263056248856) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549304248956297302) (lf 105012487651336) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2105535) (lf 1098997069152944216) (lf 2105535) (lf 2105535))) (node (node (lf 7969822190145161576596) (lf 131948911951907) (lf 9002902914162754109482) (lf 7969822190145161576596)) (node (lf 7010609527555859234970) (lf 131948912263196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876133) (lf 860288693830090772) (lf 1876133) (lf 1876133)) (node (lf 3260709) (lf 7305577262904345001996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 7969732111551181389844) (lf 4764917767)) (node (lf 10847144907794593103878) (lf 819734300642738192) (lf 8707755016679445807160) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 963865984212058158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242064) (lf 1098983323848310826) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301723143) (lf 864770297587589136) (lf 8707628904894762926116) (lf 5301723143)) (node (lf 131403384971431) (lf 79173159485456) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712273) (lf 105559559454784) (lf 1712273) (lf 1712273)) (node (lf 66528305946681) (lf 1099000917242314812) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836931262867980292) (lf 11275624500) (lf 6936741474914936373286) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 9150548914451132366872) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072629275) (lf 1004421473286946824) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658034753) (lf 6051198663690790535176) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 100066497888310) (lf 846777889042399280) (lf 85835946946058649289785356)) (node (lf 35738221977629) (lf 100066832859188) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 1098959680724262932) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 7969732107153134878732) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1188959098322862084) (lf 3482023) (lf 81368424251412) (lf 1188959098322862084)) (node (lf 12416524455) (lf 1080956279210246160) (lf 9002920938456868274236) (lf 12416524455)) (node (lf 12175328519691862294538) (lf 864793387331960884) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 122609640030256) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 1116999919636250640) (lf 7305712384087305895972) (lf 44531361882121)) (node (lf 62126769446929) (lf 864783497632940056) (lf 62126769446929) (lf 62126769446929)) (node (lf 2007251) (lf 117654187360342) (lf 2007251) (lf 2007251)) (node (lf 16711884985) (lf 134155384815684) (lf 16711884985) (lf 16711884985))) (node (node (lf 14429642887) (lf 11275624572) (lf 972868784883269670) (lf 14429642887)) (node (lf 66524816023577) (lf 136350717116444) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 860288693293219852) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 765686706665242632) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 113260637192270) (lf 1098981670956531760) (lf 1319063)) (node (lf 532543) (lf 1080966176425508922) (lf 532543) (lf 532543)) (node (lf 1974441) (lf 846766896274964516) (lf 1974441) (lf 1974441)) (node (lf 3375425) (lf 76970377740300) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 1098955282677366796) (lf 155653)) (node (lf 1269903) (lf 113262784905294) (lf 134148203774000) (lf 1269903)) (node (lf 1564859) (lf 1080969474960392256) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 1004411579561197604) (lf 7315742795) (lf 7315742795))) (node (node (lf 92918464454791) (lf 3309941) (lf 1098959680723877908) (lf 92918464454791)) (node (lf 12416524425) (lf 7084333429808762830864) (lf 9002956967253887303740) (lf 12416524425)) (node (lf 1712331) (lf 105559559241780) (lf 1712331) (lf 1712331)) (node (lf 16577896691) (lf 129749620613168) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072140) (lf 107213659242520) (lf 9002812838871671652388) (lf 82209907429036952849072140)) (node (lf 92487031319405306755432466) (lf 1080956279747117080) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443449493) (lf 131948912312410) (lf 16443449493) (lf 16443449493)) (node (lf 8389615707) (lf 1004421477447696454) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945346069) (lf 837765199141748782) (lf 828755793683021866) (lf 48929945346069)) (node (lf 106115288719513) (lf 927837185984806940) (lf 106115288719513) (lf 106115288719513)) (node (lf 876579) (lf 891789698409218060) (lf 876579) (lf 876579)) (node (lf 3326217) (lf 846751500763267080) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3244363) (lf 7453331359479384997900) (lf 1597579)) (node (lf 6509830169) (lf 136350381572192) (lf 1099008059235991600) (lf 6509830169)) (node (lf 1153027620231119008) (lf 11275305050) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8389501035) (lf 860285396503117862) (lf 8389501035) (lf 8389501035))) (node (node (lf 1006739467) (lf 3441021) (lf 8707709960891962720276) (lf 1006739467)) (node (lf 4094042155) (lf 7084369458605781860368) (lf 9003074076237361938520) (lf 4094042155)) (node (lf 61028197556295) (lf 8322236468) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329300533) (lf 1098983324385181746) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1812111379) (lf 1116999920173121560) (lf 9002857874867945439268) (lf 1812111379)) (node (lf 64325524299827) (lf 927825091356950552) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 630578720997998600) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 1062972121565462608) (lf 1007727) (lf 1007727))) (node (node (lf 119309428007063) (lf 100066497314868) (lf 846770192997908522) (lf 119309428007063)) (node (lf 33539064487979) (lf 927847081589604380) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 738671709124853780) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 8707709954294892953608) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 6125057704176870785044) (lf 10000343173)) (node (lf 1351717) (lf 7084234350616960499728) (lf 8707800049377184710706) (lf 1351717)) (node (lf 47834057990151) (lf 8855256906177794457646) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194287) (lf 1099000915765919782) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957195) (lf 107212047613968) (lf 8707610890496253411364) (lf 1140957195)) (node (lf 7315365925) (lf 9150512881256066826256) (lf 7315365925) (lf 7315365925)) (node (lf 1513271053890756686) (lf 1116992771199860790) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130775) (lf 1099000916973879352) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 13086965788) (lf 7748569349845961801764) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7896071238244798824472) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1004403881100640264) (lf 16711885015) (lf 16711885015)) (node (lf 2023615) (lf 1099008066416705644) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 13087244340) (lf 8707836073776157229098) (lf 3959660571)) (node (lf 1548349) (lf 131949717749788) (lf 1548349) (lf 1548349)) (node (lf 7449927751) (lf 81370236354580) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 6125057699778824273932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 9002758786880050085908) (lf 11208302727)) (node (lf 100616656707719) (lf 79171279880208) (lf 9002983986652628320312) (lf 100616656707719)) (node (lf 1630345) (lf 1116988373153349678) (lf 1630345) (lf 1630345)) (node (lf 13577380161132188794928) (lf 105015708942384) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 90164517273636) (lf 13892722831)) (node (lf 1071961176664260750) (lf 783709901133414424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512453668972421186) (lf 1080969472007602240) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130805) (lf 114355585286212) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 113260973285454) (lf 91264028901414) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1116976278525444120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1099000913752653832) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 9002677715489687502856) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478020867438799912972) (lf 927848738507571264) (lf 945857082320945200) (lf 10478020867438799912972)) (node (lf 4094074909) (lf 11275075636) (lf 4094074909) (lf 4094074909)) (node (lf 16175128745) (lf 1004396186398179364) (lf 16175128745) (lf 16175128745)) (node (lf 3522871) (lf 6789167508031340363788) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 7305712370893166362636) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 1080981571400237142) (lf 1098987168514752560) (lf 1564823)) (node (lf 35738222010417) (lf 113260972736590) (lf 35738222010417) (lf 35738222010417)) (node (lf 7181262891) (lf 1004417077119418404) (lf 7181262891) (lf 7181262891))) (node (node (lf 11342520455) (lf 3375481) (lf 7305712375291212873748) (lf 11342520455)) (node (lf 3154468875) (lf 9150368766067990708240) (lf 972886377069330500) (lf 3154468875)) (node (lf 1663117) (lf 963883575726948404) (lf 1663117) (lf 1663117)) (node (lf 16577880275) (lf 860288695843356722) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059469) (lf 107212584681496) (lf 7674674287159932289060) (lf 114908697059469)) (node (lf 133603213598867) (lf 6715398552731947221016) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 131949717749850) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 1099000917913403462) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 927848737299611694) (lf 909820588183650346) (lf 48929945329673)) (node (lf 136901614297241) (lf 95665833492508) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990885) (lf 1004417075508805644) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 936823494652854280) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3490127) (lf 9002857861673805905932) (lf 1089541)) (node (lf 10805780625) (lf 1117024659922944112) (lf 7674674294856513683506) (lf 10805780625)) (node (lf 614467) (lf 1117024660258488432) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 860290894061338662) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033287691) (lf 3359103) (lf 9002920916466635718676) (lf 5033287691)) (node (lf 2885984269) (lf 8855256889685120040976) (lf 2885984269) (lf 2885984269)) (node (lf 131405532717255) (lf 1117024657037197364) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 105015709040696) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570256915) (lf 13087604764) (lf 972867685371641892) (lf 5570256915)) (node (lf 33538930286629) (lf 1080947480969248792) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061472918) (lf 860277697908342792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 909407) (lf 1004421478253002834) (lf 909407) (lf 909407))) (node (node (lf 101715094446217) (lf 113260637044788) (lf 7969840210036866383914) (lf 101715094446217)) (node (lf 103916399648939) (lf 105561438289948) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 860280997248581652) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 9002947931467330224136) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3342681) (lf 6789140490831622602772) (lf 11074183301)) (node (lf 1026913085091496068) (lf 684626314640162832) (lf 9002983983354093436978) (lf 1026913085091496068)) (node (lf 12027736550504384708614) (lf 864786792007073838) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911023) (lf 105014769516586) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940485) (lf 107213659176976) (lf 6936741473815424745508) (lf 9731940485)) (node (lf 1433647) (lf 9150548910053085855760) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 864793391358541882) (lf 1712335) (lf 1712335)) (node (lf 16577781975) (lf 1004411581171810364) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 131954482479132) (lf 7969939285930133831716) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 864774699660869656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043033) (lf 122604673859592) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105473) (lf 630578717843881992) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 846774590507466800) (lf 12550627467)) (node (lf 4094124085) (lf 864786797241565230) (lf 4094124085) (lf 4094124085)) (node (lf 6912794663) (lf 936830092729516052) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 6789140486433576091660) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 7305676346494193844244) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 783718703803252752) (lf 1062952873400762428) (lf 8486322024707362447522)) (node (lf 118761216065672) (lf 1116988373421981742) (lf 118761216065672) (lf 118761216065672)) (node (lf 16175177937) (lf 6375899184) (lf 16175177937) (lf 16175177937))) (node (node (lf 13892706439) (lf 89619862077456) (lf 945846087204601892) (lf 13892706439)) (node (lf 7583703087) (lf 83569326391320) (lf 7583703087) (lf 7583703087)) (node (lf 16309215443) (lf 113256140849230) (lf 16309215443) (lf 16309215443)) (node (lf 17249018101) (lf 118760074313796) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893331) (lf 13087604826) (lf 972868784883105830) (lf 10268893331)) (node (lf 66524279136309) (lf 1116976278794076184) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 860277698176778252) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 6789140484234552836104) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 1080969474624847936) (lf 103358656905264) (lf 778273)) (node (lf 12886450362) (lf 864791195288076342) (lf 12886450362) (lf 12886450362)) (node (lf 16712081637) (lf 122606552743972) (lf 16712081637) (lf 16712081637)) (node (lf 3326265) (lf 7748398199865981878284) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 7305739392490930634764) (lf 1335429)) (node (lf 8191210140627507527822) (lf 10939531354) (lf 945870276460675120) (lf 8191210140627507527822)) (node (lf 96718788228421268019740704) (lf 117659019198550) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726059) (lf 1004421475165995044) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268778629) (lf 3473785) (lf 8707664924895688933396) (lf 10268778629)) (node (lf 129205167055019) (lf 864770297587728400) (lf 1098997064119550020) (lf 129205167055019)) (node (lf 15906513037) (lf 113258019799092) (lf 15906513037) (lf 15906513037)) (node (lf 16309182643) (lf 105015306387506) (lf 16309182643) (lf 16309182643))) (node (node (lf 720655664502898824) (lf 963859940656201752) (lf 9002839860469435924516) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 783709904086351896) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106488855) (lf 1117024657305698416) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672658419772) (lf 972888583004946506) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84626873552489231146975240) (lf 95668451147822) (lf 1098971775351783466) (lf 84626873552489231146975240)) (node (lf 136901614182553) (lf 6442876956) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990887) (lf 972882532268441612) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 6789203534629336137736) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 9002902897670079692812) (lf 4630585349)) (node (lf 303139) (lf 136350381604984) (lf 9002839868166017318962) (lf 303139)) (node (lf 1728707) (lf 837765192095268910) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1004411579695415334) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3506559) (lf 9003074038853966594068) (lf 11476770955)) (node (lf 7315218445) (lf 7600923328666862616592) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092566125297806) (lf 7600923349557583544374) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136355885498596) (lf 936849883938816056) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10403094675) (lf 13086654492) (lf 7748524313849688014884) (lf 10403094675)) (node (lf 64325255864357) (lf 7600878297068635340824) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348761) (lf 1004393985495842824) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105591) (lf 1062968266563715135) (lf 2105591) (lf 2105591))) (node (node (lf 119309428007049) (lf 13086965812) (lf 945849385739649066) (lf 119309428007049)) (node (lf 138001394393259) (lf 113258019799068) (lf 138001394393259) (lf 138001394393259)) (node (lf 6778560549) (lf 122605479002132) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 666609713886167052) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 7453223277486374420500) (lf 2617319431)) (node (lf 56628540137479) (lf 92368640638992) (lf 9002857885863061717048) (lf 56628540137479)) (node (lf 13893165191) (lf 864786794288775214) (lf 13893165191) (lf 13893165191)) (node (lf 62129856946257) (lf 1004418177033715754) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301739535) (lf 107212047810576) (lf 7674611236765148987428) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 79173159436304) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 963875879816708160) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 1004421476776607804) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 13087244316) (lf 9002983975657512042532) (lf 10182728842672787832836)) (node (lf 101717107859607) (lf 9150512885654113337368) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 1004417075240370184) (lf 16711884953) (lf 16711884953)) (node (lf 8658067521) (lf 7674476113383164837896) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537051025421) (lf 1080963977066709046) (lf 972875381952888880) (lf 33537051025421)) (node (lf 8389107771) (lf 1080959579355742254) (lf 8389107771) (lf 8389107771)) (node (lf 1892519) (lf 1004421474092253204) (lf 1892519) (lf 1892519)) (node (lf 3162419) (lf 7453223273088327909388) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3408241) (lf 801722100888240148) (lf 1122313)) (node (lf 101716168335525) (lf 927833891879370768) (lf 9002902924058358759484) (lf 101716168335525)) (node (lf 12175328519692063694914) (lf 1080963973643681844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986913395) (lf 111063492804656) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 1080953530431176720) (lf 6789203550022498926628) (lf 44531361898509)) (node (lf 4362477585) (lf 783718704340123672) (lf 4362477585) (lf 4362477585)) (node (lf 1777875) (lf 113258019946574) (lf 1777875) (lf 1777875)) (node (lf 136905641107641) (lf 129757338239044) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159251) (lf 131954482937968) (lf 6936804525309719674918) (lf 12282159251)) (node (lf 35737953542169) (lf 117659019165724) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471083827036192) (lf 105012756086796) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326211) (lf 8707601867903835865096) (lf 3326211) (lf 3326211))) (node (node (lf 778255) (lf 107215269625920) (lf 945859281344233520) (lf 778255)) (node (lf 1548474) (lf 1080963977402253366) (lf 1548474) (lf 1548474)) (node (lf 1876137) (lf 1004403882979688484) (lf 1876137) (lf 1876137)) (node (lf 3506491) (lf 801717702841729036) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 8707691942095406694412) (lf 1335431)) (node (lf 4362346525) (lf 10939760730) (lf 972892974139195440) (lf 4362346525)) (node (lf 869299194305118368) (lf 117659019477078) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846250155) (lf 1098968476817285156) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342585993) (lf 3219847) (lf 8707691946493453205524) (lf 11342585993)) (node (lf 1053937981793255562) (lf 79171280076816) (lf 9002983996548232970314) (lf 1053937981793255562)) (node (lf 44535523139655) (lf 1117010363385823284) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329415221) (lf 1004418177570586674) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 936836693155233928) (lf 107212585041944) (lf 7674692301558441803812) (lf 936836693155233928)) (node (lf 31339638579221) (lf 783709906368053272) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003799) (lf 122607492390962) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020102025498824900668) (lf 1004418179583852624) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 84122774184073) (lf 1116988376039227438) (lf 7305739408983605051434) (lf 84122774184073)) (node (lf 1116994424628641944) (lf 100062001020956) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1925315) (lf 1098983321835044876) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 7674674271766769500168) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3293523) (lf 9002956940865608237068) (lf 2483200005)) (node (lf 1351843) (lf 6420151563962208682000) (lf 891810587452407858) (lf 1351843)) (node (lf 1459221259480481796) (lf 1080959575597154350) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 1004421475300212774) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 13087014947) (lf 6789149506826970382372) (lf 11476885643)) (node (lf 4094042125) (lf 9150449830861283524624) (lf 4094042125) (lf 4094042125)) (node (lf 62128917192783) (lf 864791192335286326) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 1004421476508172344) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 107215269134364) (lf 7748542328248197529636) (lf 14161207443)) (node (lf 64325524299797) (lf 7084387477402337886232) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549291054346977304) (lf 122604673695752) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2056439) (lf 1098997064119607384) (lf 2056439) (lf 2056439))) (node (node (lf 7969822186296669536392) (lf 131952334995508) (lf 8707800044979138199594) (lf 7969822186296669536392)) (node (lf 9224227824150620029098) (lf 131948912312348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443613413) (lf 1004403881905946644) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 7674512144379207122956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 8707601874500905631764) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 837748699420655632) (lf 8707800052675719594040) (lf 10847144912192639614982)) (node (lf 14564335815) (lf 9150548926545760272430) (lf 14564335815) (lf 14564335815)) (node (lf 13577380161132323242032) (lf 1099000916034355242) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5301985295) (lf 864780748316999696) (lf 9002776810074652622884) (lf 5301985295)) (node (lf 131403384971407) (lf 9150666003643397701648) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948497) (lf 1080969471202164800) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259515480) (lf 108858027065412) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10182836931263069331460) (lf 13087604788) (lf 7969759143044550311974) (lf 10182836931263069331460)) (node (lf 7010591510958326464662) (lf 963853891463200792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844703002650) (lf 1062924286098661384) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8657969249) (lf 666607514862911496) (lf 8657969249) (lf 8657969249))) (node (node (lf 10477894764999764770828) (lf 107214598537270) (lf 101159633616944) (lf 10477894764999764770828)) (node (lf 68723839311925) (lf 105564391079988) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 1099000914557960212) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 8707601870102859120652) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188963496369373188) (lf 3506545) (lf 891794094777827348) (lf 1188963496369373188)) (node (lf 11342766217) (lf 1116985076229275664) (lf 7748569363040101335100) (lf 11342766217)) (node (lf 15772278987) (lf 102262903357492) (lf 15772278987) (lf 15772278987)) (node (lf 7986896979) (lf 118753161895984) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398541) (lf 89619862355984) (lf 7674647265562168016932) (lf 44533509398541)) (node (lf 11216124835161333678096) (lf 927833892416241688) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728661) (lf 1080981565830070358) (lf 1728661) (lf 1728661)) (node (lf 9445854497302812229816) (lf 1004417079401119814) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429905047) (lf 13087604860) (lf 8707800042780114944038) (lf 14429905047)) (node (lf 11511056563710617616408) (lf 11275304988) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 827427) (lf 1004403881369075724) (lf 827427) (lf 827427)) (node (lf 3211529) (lf 6936741458422261956616) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 113262784675918) (lf 114354578554928) (lf 1319055)) (node (lf 516155) (lf 927847087629516864) (lf 516155) (lf 516155)) (node (lf 2039977) (lf 1004406082002976804) (lf 2039977) (lf 2039977)) (node (lf 3408193) (lf 891789696731316236) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 6789203536828359393292) (lf 90119)) (node (lf 1564827) (lf 117660831137878) (lf 936857579513495600) (lf 1564827)) (node (lf 1564855) (lf 1116998271979421760) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 909817291058266148) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907719) (lf 3342709) (lf 6789203541226405904404) (lf 9731907719)) (node (lf 828755251310133384) (lf 7600842263873569800208) (lf 8707836083671761879100) (lf 828755251310133384)) (node (lf 15906513099) (lf 1080969471201902644) (lf 15906513099) (lf 15906513099)) (node (lf 16846332147) (lf 134153237332016) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072136) (lf 783715955561054232) (lf 6936804524210208047140) (lf 82209907429036952849072136)) (node (lf 102816619585683) (lf 1116985076766146584) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007189) (lf 136347495694426) (lf 2007189) (lf 2007189)) (node (lf 8389615675) (lf 1062958370959122502) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945346057) (lf 864786796906020910) (lf 846770192460939306) (lf 48929945346057)) (node (lf 136902151184567) (lf 95663954444316) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 1004411577950584844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 74771354484744) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3260747) (lf 7674692288364302270476) (lf 1335443)) (node (lf 4362346513) (lf 136352529055840) (lf 6936804531906789441586) (lf 4362346513)) (node (lf 1597507) (lf 131952670539872) (lf 1597507) (lf 1597507)) (node (lf 7584194661) (lf 1004400584578973734) (lf 7584194661) (lf 7584194661))) (node (node (lf 2885787659) (lf 3473789) (lf 9002857866071852417044) (lf 2885787659)) (node (lf 3288686605) (lf 7600878292670588829712) (lf 3288686605) (lf 3288686605)) (node (lf 43435743043599) (lf 131948912312372) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681444) (lf 1099000916571226162) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 89620399226904) (lf 891802890871013412) (lf 3422724115)) (node (lf 29140480991253) (lf 963853888912785432) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1004379691844468744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007679) (lf 1099000918584492112) (lf 1007679) (lf 1007679))) (node (node (lf 88520954912905) (lf 107214597963828) (lf 7305757423382114566186) (lf 88520954912905)) (node (lf 67623924949019) (lf 105559559241756) (lf 67623924949019) (lf 67623924949019)) (node (lf 8929278100447367282850) (lf 1004392886789505044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 9002857859474782650376) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 6272631656766815633428) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 7600743184681767469072) (lf 9002947954557074407474) (lf 10773348927598900822020)) (node (lf 12027736550504854511682) (lf 9150404811357684154414) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943823) (lf 105014769352746) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946296333) (lf 92368640696336) (lf 765702099828031524) (lf 1946296333)) (node (lf 7315169293) (lf 927820696397660176) (lf 7315169293) (lf 7315169293)) (node (lf 1513262256791076880) (lf 100063880413238) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130743) (lf 105015977476156) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 10939531292) (lf 7969930278730879074340) (lf 1220629)) (node (lf 31339772796967) (lf 864774697781821464) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 1004406080123928584) (lf 14564384921) (lf 14564384921)) (node (lf 1958111) (lf 5460866824533992112136) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 864791194952532022) (lf 9002983978956046925866) (lf 6107144219)) (node (lf 35738222026805) (lf 95668786331694) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449927719) (lf 122605479165972) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 6272631652368769122316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 765693303735009300) (lf 13355786375)) (node (lf 100617059360903) (lf 1080943082922541072) (lf 9003074058645175894072) (lf 100617059360903)) (node (lf 1777873) (lf 95665833902126) (lf 1777873) (lf 1777873)) (node (lf 16175194349) (lf 105015977410608) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222795) (lf 927848735286345744) (lf 891802890870849572) (lf 11745222795)) (node (lf 1071961176664227982) (lf 83566373601304) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470404365078690807826) (lf 963883576398102606) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554745) (lf 122609505796164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 113262785265742) (lf 891803990382477350) (lf 3691192343)) (node (lf 1515577) (lf 83571205996568) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 860268902083624972) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 6272631650169745866760) (lf 17248952513) (lf 17248952513))) (node (node (lf 270363) (lf 963877535526600768) (lf 972878680487821360) (lf 270363)) (node (lf 8389107765) (lf 131952670539828) (lf 8389107765) (lf 8389107765)) (node (lf 2040039) (lf 90164181729316) (lf 2040039) (lf 2040039)) (node (lf 3178809) (lf 6936741460621285212172) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 7748434228663000907788) (lf 1106053)) (node (lf 1826967) (lf 1117010366271782998) (lf 972888576092618800) (lf 1826967)) (node (lf 96716463925156082222497824) (lf 1080977171541786702) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040960235) (lf 945860936114782244) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454789) (lf 3408249) (lf 7674647256766074994708) (lf 92918464454789)) (node (lf 7181033515) (lf 783705508321542160) (lf 972888576092618820) (lf 7181033515)) (node (lf 15906463885) (lf 113256140750900) (lf 15906463885) (lf 15906463885)) (node (lf 16577880243) (lf 1004403883919212594) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 878301993096364056) (lf 7748461263454904713252) (lf 88520417976457)) (node (lf 837769598262853778) (lf 7084333434206809341976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65426915254355) (lf 1117024657037197408) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084845) (lf 936859779543466058) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48932092846101) (lf 963865988708352046) (lf 936842186350526506) (lf 48932092846101)) (node (lf 106115288604825) (lf 102258474123292) (lf 106115288604825) (lf 106115288604825)) (node (lf 1876163) (lf 945860934504169484) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 972852292208689160) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3211601) (lf 891789696731480076) (lf 872488965)) (node (lf 12953329817) (lf 1117024662070427760) (lf 7748461271151486107698) (lf 12953329817)) (node (lf 680003) (lf 131952670638192) (lf 680003) (lf 680003)) (node (lf 16175177963) (lf 1004406082137194534) (lf 16175177963) (lf 16175177963))) (node (node (lf 5033517067) (lf 3383707) (lf 9002947938064399990804) (lf 5033517067)) (node (lf 7315218469) (lf 9150404794865009737744) (lf 7315218469) (lf 7315218469)) (node (lf 131405532684431) (lf 131949717749812) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250566708) (lf 122607895085112) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570453523) (lf 95668450738204) (lf 1062939679261229092) (lf 5570453523)) (node (lf 33538930286613) (lf 1116976278525083672) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 738665112055087112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909375) (lf 1062964968028889170) (lf 909375) (lf 909375))) (node (node (lf 119307280490633) (lf 113262784528436) (lf 8707709972986590625834) (lf 119307280490633)) (node (lf 103916399648923) (lf 963883575726948380) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693605) (lf 1004396185324437524) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 8707836055084459556872) (lf 3408159) (lf 3408159)))) (node (node (node (lf 738671712145571973) (lf 3359067) (lf 6936714443421567451156) (lf 738671712145571973)) (node (lf 125355399856260) (lf 8855121781696298680336) (lf 9003074055346641010738) (lf 125355399856260)) (node (lf 98531217821735768159698950) (lf 864786792409727022) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040714415) (lf 122606955561002) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174300680324) (lf 783715955024183312) (lf 765702101170208804) (lf 79174300680324)) (node (lf 26941189349415) (lf 963849493416689680) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948559) (lf 927847082797678656) (lf 16174948559) (lf 16174948559)) (node (lf 16577781943) (lf 1004417078730031164) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029701) (lf 136350381572124) (lf 8707809048879858073636) (lf 29138736029701)) (node (lf 101717107957927) (lf 7896134288639582126104) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040025) (lf 1004411577682149384) (lf 2040025) (lf 2040025)) (node (lf 8658067577) (lf 6789032397843495747592) (lf 8658067577) (lf 8658067577))) (node (node (lf 102264984453258) (lf 107214598258742) (lf 97861098684464) (lf 102264984453258)) (node (lf 33539064504349) (lf 927837192024866862) (lf 33539064504349) (lf 33539064504349)) (node (lf 1958119) (lf 1004417076045676564) (lf 1958119) (lf 1958119)) (node (lf 3178801) (lf 6936714439023520940044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 7748398204264028389396) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 92368640835600) (lf 7453376421863937851452) (lf 8486285992611741450374)) (node (lf 1663051) (lf 864791188308672564) (lf 1663051) (lf 1663051)) (node (lf 17248952529) (lf 14965833776) (lf 17248952529) (lf 17248952529))) (node (node (lf 13892968591) (lf 107212048121872) (lf 972867685371478052) (lf 13892968591)) (node (lf 35737416622097) (lf 1080947480969052184) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430134419) (lf 1080977167783510094) (lf 14430134419) (lf 14430134419)) (node (lf 141303956283577) (lf 122610042732612) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893319) (lf 11275624544) (lf 1062940778772693030) (lf 10268893319)) (node (lf 35737953558553) (lf 95668786282524) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450662480) (lf 738667311078342668) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3219847) (lf 6936714436824497684488) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 1080971125838446656) (lf 891816085010481200) (lf 221207)) (node (lf 12886450362) (lf 927841590071377974) (lf 12886450362) (lf 12886450362)) (node (lf 1974501) (lf 860285396368900132) (lf 1974501) (lf 1974501)) (node (lf 3359035) (lf 7969759128750899150860) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 7674674273965792755724) (lf 1597573)) (node (lf 1318945) (lf 13087015002) (lf 972891874627551280) (lf 1318945)) (node (lf 106115557171361) (lf 117659019247702) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943819) (lf 1062939679261450276) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520453) (lf 3506553) (lf 9002812830075578630164) (lf 11342520453)) (node (lf 129205167022219) (lf 927820693310439440) (lf 1099008059235991620) (lf 129205167022219)) (node (lf 1941645) (lf 117653784674356) (lf 1941645) (lf 1941645)) (node (lf 9224480056519836713138) (lf 122607492431922) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674566190327676371080) (lf 963877532842246168) (lf 846766894463025188) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 783709904489005080) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254295) (lf 105012756471820) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020102025499227619388) (lf 1004421477716131914) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 84628054252200188107210772) (lf 107214061436974) (lf 6789203553321033809962) (lf 84628054252200188107210772)) (node (lf 864792845495894168) (lf 131948911951900) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892547) (lf 972854491702034444) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 7748434226463977652232) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 8707800028486463782924) (lf 1409392645)) (node (lf 319523) (lf 136352529088632) (lf 7674692309255023198258) (lf 319523)) (node (lf 178127595151426) (lf 864786790262145070) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584211023) (lf 936839988334166054) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3539327) (lf 6272640672762163413028) (lf 13624254603)) (node (lf 4094042149) (lf 7896071233846752313360) (lf 4094042149) (lf 4094042149)) (node (lf 8781650092566125265038) (lf 864791190456238134) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 1004417078461595704) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 100066497314844) (lf 7969885242734605287460) (lf 12013707411)) (node (lf 64325255864341) (lf 819738701508034584) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882073) (lf 1004396184519131144) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105583) (lf 1062968272133914712) (lf 2105583) (lf 2105583))) (node (node (lf 6789122479188201341064) (lf 10939531316) (lf 972870983906525226) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 1080981565829988380) (lf 102816351084699) (lf 102816351084699)) (node (lf 1941733) (lf 860285395295158292) (lf 1941733) (lf 1941733)) (node (lf 3178789) (lf 6789068428839538032652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 7674584206371291693076) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 783705503086903312) (lf 972878680487919672) (lf 10846928735012479320070)) (node (lf 15503909063) (lf 9150512897748741242926) (lf 15503909063) (lf 15503909063)) (node (lf 70926084186193) (lf 972882534281707562) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5301723147) (lf 819744752043212816) (lf 7748398213060121411620) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 1080943082923098128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 8855401031261475225664) (lf 132505178595473) (lf 132505178595473)) (node (lf 66528440393785) (lf 1062954528037240892) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182836931263069331474) (lf 95668787241006) (lf 9003074047650059616292) (lf 10182836931263069331474)) (node (lf 135802102669479) (lf 963853889584152600) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 1004418174752014344) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034801) (lf 7969624018563054534664) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537319477269) (lf 1080971125167358006) (lf 1062947375842476080) (lf 33537319477269)) (node (lf 68723570860061) (lf 1116988376374771758) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 1062930883168428052) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 7674584201973245181964) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 828743699055116308) (lf 9739988966106397196292)) (node (lf 11342766245) (lf 963862688898400272) (lf 7748542341442337062972) (lf 11342766245)) (node (lf 12175256455500754599946) (lf 1116992771199516724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255348851) (lf 114362027737136) (lf 8255348851) (lf 8255348851))) (node (node (lf 44531361898505) (lf 1080971122617221136) (lf 6936777502612443775012) (lf 44531361898505)) (node (lf 7583834161) (lf 92369177706520) (lf 7583834161) (lf 7583834161)) (node (lf 16443449555) (lf 9150666037728258162766) (lf 16443449555) (lf 16443449555)) (node (lf 17249018073) (lf 134153237332036) (lf 17249018073) (lf 17249018073))) (node (node (lf 14429642899) (lf 136350717468792) (lf 8707691956389057855526) (lf 14429642899)) (node (lf 66524816023605) (lf 11275075612) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 122604942131212) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 9002749773083725561864) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 963883583041880142) (lf 972880879511109680) (lf 86441664369572614215221262)) (node (lf 1573053) (lf 1116992774421282870) (lf 1573053) (lf 1573053)) (node (lf 2040049) (lf 846766894127480868) (lf 2040049) (lf 2040049)) (node (lf 3522875) (lf 828739301008605196) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 9002839847275296391180) (lf 1597575)) (node (lf 6509830173) (lf 13087244378) (lf 1062964968028782640) (lf 6509830173)) (node (lf 1153027620231151800) (lf 11275075674) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15772246187) (lf 1099000915631702052) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342651529) (lf 3375485) (lf 9002839851673342902292) (lf 11342651529)) (node (lf 1053944578863022218) (lf 1080943082922737680) (lf 8707836094666878156880) (lf 1053944578863022218)) (node (lf 61028331806795) (lf 117656066375732) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867109) (lf 972882534818578482) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 936836693155217544) (lf 1080953530968047640) (lf 7748479277853414228004) (lf 936836693155217544)) (node (lf 64325255864371) (lf 819738698689445912) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 122607895044152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056879) (lf 972891875097378896) (lf 1056879) (lf 1056879))) (node (node (lf 101715094462613) (lf 1116999921649516590) (lf 7748461266753439596586) (lf 101715094462613)) (node (lf 9150449853405433495704) (lf 1080963973643681820) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1925283) (lf 1098955282677751820) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 8707691939896383438856) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 8707836057283482812428) (lf 4630683653)) (node (lf 1368227) (lf 684626311687372816) (lf 945853783786160178) (lf 1368227)) (node (lf 1459221259480481796) (lf 1116988373152989230) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 1062954526560845862) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 734170311808974864) (lf 6936723459416915230756) (lf 13624500363)) (node (lf 7315365937) (lf 864770301614358544) (lf 7315365937) (lf 7315365937)) (node (lf 53331750412305) (lf 8855364996966898057270) (lf 53331750412305) (lf 53331750412305)) (node (lf 113038991888536552793096246) (lf 1062972119954849848) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12013756563) (lf 113262784528412) (lf 7969903257133114802212) (lf 12013756563)) (node (lf 64324987297813) (lf 8855274908481676066840) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248486510616) (lf 860285394489851912) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2056431) (lf 1099000919121363032) (lf 2056431) (lf 2056431))) (node (node (lf 7969822190145161576584) (lf 131948912074804) (lf 7969939289228668715050) (lf 7969822190145161576584)) (node (lf 9224227824150620029082) (lf 136347495694364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676901) (lf 860290892853379092) (lf 15906676901) (lf 15906676901)) (node (lf 3326245) (lf 7748299120674179547148) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79187223900077411688054791) (lf 3440993) (lf 9002749779680795328532) (lf 79187223900077411688054791)) (node (lf 88859811120685952352403462) (lf 864770297587531792) (lf 9002947957855609290808) (lf 88859811120685952352403462)) (node (lf 1712327) (lf 95663954804782) (lf 1712327) (lf 1712327)) (node (lf 13577312605488510795824) (lf 105015306240048) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956875) (lf 864770297789153296) (lf 801730896981262372) (lf 9731956875)) (node (lf 131403384938639) (lf 1080943083728535568) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948497) (lf 1116998268757999680) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259515448) (lf 122608834625604) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876947) (lf 107214598897718) (lf 801731996492890150) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 1080947480969560088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844702937114) (lf 1062972116733624328) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8657969217) (lf 6567707497755597504520) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478020867438799962132) (lf 963877535123947578) (lf 891813885987192880) (lf 10478020867438799962132)) (node (lf 4362575901) (lf 113260972589108) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 860278799299035172) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 9002749775282748817420) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188963496839159814) (lf 3539313) (lf 936830091722620948) (lf 1188963496839159814)) (node (lf 101716168319113) (lf 92368641425424) (lf 8707800054874742849596) (lf 101716168319113)) (node (lf 13893197963) (lf 927847081589604404) (lf 13893197963) (lf 13893197963)) (node (lf 8255332435) (lf 118753631862832) (lf 8255332435) (lf 8255332435))) (node (node (lf 44533509398537) (lf 107212048400400) (lf 7748434241857140441124) (lf 44533509398537)) (node (lf 1466419) (lf 963862689435271192) (lf 1466419) (lf 1466419)) (node (lf 16443400341) (lf 117656066457686) (lf 16443400341) (lf 16443400341)) (node (lf 2056315) (lf 945864779774967878) (lf 2056315) (lf 2056315))) (node (node (lf 7896026202252887867526) (lf 95668450787374) (lf 7969939287029645459494) (lf 7896026202252887867526)) (node (lf 11511308769138242404404) (lf 95661001654300) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 876647) (lf 105012756250636) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 8707628889501600137224) (lf 3227913) (lf 3227913))) (node (node (lf 1564833) (lf 1080977171206242382) (lf 115454224400432) (lf 1564833)) (node (lf 516151) (lf 963875884648546368) (lf 516151) (lf 516151)) (node (lf 1117024664420122792) (lf 105014366863396) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3440961) (lf 936825693676109836) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p39149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe601f843ea7ef056c9fad37b087d4fce094843ca7e316e42ff85950d691f563ea889b11021aaa421c86510851f8644987e0a7df15440de53ed845a04729f5c6ab087e4fa64088884a7cf049c21e53e5845e108a9f1c79911094f8603493dd04dd0b7e3a582df04294f7e03885df08b54f7607580e700554f6e2cb801f04dd4f6620386c702e20d829ebc5630ec215c29eac40901c64be29e9c23d0baa4d5c0078270a7a3087c43381df0f57201c3d553b784564eda9e7c22d036d4f3614a83bc8aeb158c2ba53cb8c8218fc2d353c9880e05c41ae53c790be22464498890a78b4f1457d837115f14f161bd837317d94f0e2ea85fea78301949dfc04501414ef608f8808887b10a401f815926f610f29d7d3af160d4eee21a8508a77315ac36684570a594ede2b187610ae24ccc20953b58866187c2d353b38b2e007c13843bf880a0efa9d8c1f9040606da9d7cc0706de2fda9d6c201041e06da9d5c017003e02829d4d3a327494e9e00d80a0a74b019413853a38bba17643a5430384760c0a9d0c2bf05923f223c1c8590f054e7e11681bea73b4834909849d24354e6e11f85d504d90f0620283c0a733187c05f829ea72f1d3c350871685cf1024173424f847a1704127539585c64e4e32686490b4d4e46286853ea71f2b640638bbe9f833f040c9818d1f6d3f0680d818b1f814e3611e827506c209ca9c5d38b1f0603ec7fb538b81fa03fc7a74c77a0ee3e0c0c691e6963f2cec58f938b18de0dec63b538b86de0dcc6444b1f96762cbc58f837116454e263a88716a70f05cc295443b807610ea9c2c1f9040606e29bfc23d26fd204642c8810a70707e410181bea703170435a479990b21e629bfc04b049d4df62de86b4a6f7204c3cdc7f90f354b4e2ef92d2a6f321849bbc87b10f2198a9bac63908020bcc06982d490eb22844518874a6e7038c08d53718eaa10429b7c5630eba130c2b9536d8462108a9b5c429087716b421d53698b7616dc89753678cf6049c0ac830326cb047c3c953638dd61be43a55361831a056208fc89b0fa9046608f81fd02314d7e83d818d2401093611e804d04994a5e0728116838307042d985af252d070689785ab226106f60de81fb03814d760a184f286970ffc1a5535b806a10ec03c93598efa202a9abc5bb04954cbe1fd932ea6ab00d421d5353886201ac077845aa6a30d3c969534f80564b641858360a69b16ec9a5c04b04951f3645787cc83bb158c2b981dd269321743d1c8a30f454d1e117934582e606fa9a1c53925ed4b8e9718828a68308c499fc0e302394cf630b8650849708f4125426f847e09ba969c23f25a510962018765070e109299dc40308494ce62dc86f30bfd4cde2188231023a01ac072845aa66b071c2af44b58ada03bc25a53339006218e4328862a66308c408e532f84561052996c049026a00aa995c171045e0e140df5329880a1c3431f874aa64f1a540a18312a64b0cac093815aa647173402e844ca64301ec3dcc7b90efb22743be531f8c8a19c298ec76d101110de2148436887f10a421f531ba62a04d408580cea633018c030800f262a4c5e1d9821490df22244375315821e033a3b8c77111061ab2410c6d102fa0d820d3c821113620220cec1a7033a0852989c5b1007e10fa988c66b0cce1d2a987c12902b54c36368817d0a554c2e10f81f70ae21eb4457885a8f2f21c43cb530983ee214445187aea60f1b94376874aa60b05a435c819926071b8c980c79f10ca225a97fc4cf25fb190c33852fb83fa07ec173874106c54be632282e6a5ef0ffc0b386bb069a1b8c3ef88af11194bd62dd8248a5e74bcc15d82b91eb14bce7a482c11ee91bde05a80ce8dd31ba437b874aa5e3175413d835500da09c2977d2ef0352058a977c135042a067c0b152ed8e1a0ef2975c5a70ca21a1c3a54135826a04cc10a44b58c9e12d2974c40905c94af612192bc8f8f15b425a47778eee1f1a973c7c5103b216440e52e58e62198c45692e3915e21ca40ac89b10411db63b68814a5c3181c30290d28f93226c3e4483b8ede208a3f6c7770fd9205e3b8883a8edf1dbc40b47c38f8622743eb52df913a1f0a170c40905c11f0644d87c0a5bb08f4127410982124b6e430878b90f61e2a0bdc17702f600aa96cc17902ea00aa96bc16f02da00aa211c40308454b562db8670a5a701c413852d18fde22bc44f441387f6104a967c13706254b36042808f00554b2e0638100a5934b241bb836917ed4b26603836d17d92cee59d92c906f20db459952c9967632ec1b58b4a96770ddc1b4837516754b1e7f88fe3058e464a7f8c2bb05720a8c7f852c59f9243c415a90c6a587454c87782c11fb54b068ab90f305823f7a95fc2c70576401295ec1370d160c4a95dc171037d4ae611f801f0b2e09ca95ac23f0b2a0c24139431986324ae495a5009a0123f3c194902ca5734aec892831b24750c6695c833106320cb488252b7a56e0cc419690f2a5770c7c19a90f6a5634ac44f788e105e62622958d2b113360bbc47b52b5a56a4ae695c8325067643d295cd115064248d295bd0e1067647aa95ad107244e0ca492a52b386ea0ddc49252b185e20bec46852af8e761ce4956c06900da085221cc42908714aae95592ad005e00cc7d852ada5563d6c01c8f46a55700c401b803d1e914aa615982bf058a431a953c22b0821) (ReplayFast.packedGroup 6 0x32c45cc8ca907ee51cca47ccad0bf62fa2a46c22f071e4ceaa39cbe9078a511c5508231291a523c25e8c93013a51caa47d48d078a511c55086290ea6087c5f4847910ba218443888790e321c9433082ed187e02749a0548d878a511c26d8aa0a88f087c26182f9018e4dbca23886103e21e2c082548b813252261168114a90f130c17d9440a90b05c41b0543d8c6e50f2a41cfd71fd60a8c7ff547f8e1651faa40c0e1023951fe0e5830d078551f631c82f128a221fc330547b8f4a1e740cb54798f461ebaa3bc7ab115551d604e8118a8e7039408e54719fde0b1c8e2546f83fa082c0dc546d82e20d8aa35c09b27d951a63b3940f092e4c7aa33c06504dd519614e83c2a8c70abc8ac546188ca0472a0ed41d08f1517e2ea826ea8bb16fc124545b8c6e12a2a2cc7050abd515e3fc88a8a88f087ca2354559946087c0e387050e3222a443187f90ae2157c29a846f193a514e22884b28e3f114425b86658e8214b232fc6650e3e197aa28c21d0ebe104aa27c0e325d11f2e3e58800a89b1d84209544b89b219c2a24c0470495511e9b79445a6920782a21c0e3285551063b08413287f4ccc23c543d81aa12a2a1dd4330cc550e60e281e0a86f4fa4357487f900a21faa1ac76b101150cea168574a8631e7c401542f88f250b6431887ca857191497454298c9e4ba23c7c1070f1e198a3d3c78b0f4d509e40b880ea84b1c142ae542381aa1dd2a10c20b037d507e2b8941d8e32506e438885ca6cf190c9b387c6a83320443d65417809a4d5aa0ac15f0375504e8f49185056a3fdaa08c77510b5018e030806304291dce3b987aca7d716dc2ff53e1845e4cea084c4c302124dba9e6c1f710d14ebe08286610f1f1e3c43f53a98c8612da9d0c0cf272b0064050538d8b624faa9b8c4510a594d9e651846f10f71c1443d5361808e4d5a9add0e50b6243ca9aac7530ae14d3e7a68f91056a3dea9a1c6f7019e039c170533589b232b2992c64505c54c6e0a1869506290b7e20482dea63301240675315a71a09ba985c407269d4c162b1930aa5f7006498c52f780924c6a172c23f05c94b2e2049394a54f08fc9d448b784764d9a0eec21f03b922d6214935a916714dc98248b1847e4f82457c03126c122b61b992f691470dcc9a148a184364b2a44ec4092799226e16293a091274f149d7488b87f64dc2444c42926a9220e3b3867090f7159499a486583fe4bea42cc043262915ce01f9324882b0fec20a42d588020b52148c239052111e62b18572888f10ac223444d885611321a6c3ff0699097611b825c84b308dc12c425b846e096a12bc23704ad097e11b825e85af100416b442d885a11e2123c235048d0c1611d830490ab0fec953441187f61042207c3fb081d201e01f843889d310bc274444988561122225c42b0895113e215844e89cb10bc27244e7885e139a2afc5650abd12a62b484a88f23201c3c84805900e20123fbc8070fed1f9640387e48f1f201c3c741f790ca07da02fc86500bd1ea643287a8905b219441647f990ca21523c6c8650f191e7e432879e801b1fe400647d38ff21f4a3dfc7f90f7d1e1e3fc87868f0b1fe43c247db8ff21f6a3b9c8590ee5212e42c884a907b216441e487990f621e2415c87b10551f2e43d87ca8fbb224c3ee484191262102098c8a3026121c645188a090a3228c42847f191461fc23d9c8af0f651dd64578774909f22bc427483f915e20fa414c8af10511fbe45787ee8fbf22bc3ef46bf90e21afa436c8711105212643888488fd721c43f54831911220c2412c8891049211e44e8846905f227441747e9913a1fa22c3c89b0b0d1dae44d876a906b226c41a4731916e1cc2435c8b10e6121a645a87308f6b22cc39847b3915a1cc235fc88b0d7d161e43485868f6321b42c347ad90d6161a0fbc7b303ed1e463da81f68ef31ec40fb47758f5a07da098c7910261017e3bc805e801b1dd400647738ee600323b5c76b00190ea61fe83a887570ff41d5455d8aca157228fc5670a3d14862b38520895715a42554477885a11da23dc42d08f511d6216847489d710bc27545718ac615c22b7c5630add4f5e11593d6a7a709dc9e953a5847e4e929c3c56b270d4ed612093b4a6a3177c9a8536f84524dba997c761265d503e1189372a6bb1a549ae531388524c4a97ac23d25e94c8e2159322a5f3102497c52ed880a4bb2171c40905c5092611e8248897315b425c429984820a6214ec24105390a6e120829a890710cc24152cf84864b3a259c56d096512c62b684b0896f15b425b435f880e0d7a1b1c40706c50d962038364878710141e143bd880a0ef21ddc405077509c611f827084db08fc1364273847e09ca14fc241053d0c3e121830e8627090c18944f3886a13ca135c23f04d514be2b5852e8a5b15ac296452b8ad614aa1aec40706b90d862038360862f090c18b431184860c4218ac24306290a8612082a088b710c422d45278ad6149a294c56b0a51107e201841e8843100c210441d880610729efc43127bd4f661c693d8a76716fc9a5539984824e622d2c5a5276550362e0824ca61b15ac986532784864c9a410c40710414bc611f92f0a81716e435a5409823a501e034826ea80b065ca01c85f0f3b224c3ce42e584d609c42ec82e4a803136c08c53ff89be4c7a9fec2e101d6038c05053fb89b24c7a3d7c7af03ed)) (q (ReplayFast.packedGroup 6 0x100c71495912b1a08340ff85550375564657b836f17b9563eac694172b1e101c2018397041a07fc37d85bb289206e2ac7c6f5282e36a410681ff1c5216ec12580471a6606dc0c58af6ab1b1bd4203840315420e64714958786e22f7237ad5871c4a101420186f51bbe0c841f88e2c8deb561c712840708061bd4720832b063e36a4714824d0be20e6237ad5871c4a08340ff8407080650342e08da904960c740238e29072e0e6437a81b8ab17011c2e0824aab0f10142039586ab131bcc720558786220c3ca81858d0d16004c6d4824b1c820cfc6ef5585880e1024032826aa753135c9d455638a6e558aac1c3dd11150ff61fe87070f6556063ef87faaaff090411f82e2aafb1d9ca46468f8d261a3aabdc7070e3155e60fe87c6999b33345d0557782e606e2666cccd07d231eaa7dc7050ea6087ca2383e929f502ee05d80b1093155d6117841caae700cc2d983350f7301f43dc8246aae3015401a807d2adf4d6421c53038d7205a43ac82252606065aa7ec75329f955b606f80e1005555ae0e28707075155a639b92af05cd30fe11484bf187d559e118955b8722556aab2c3eb051652caab1c1690d72147aab0cb090c522c12aafc5b5087d5576a0d871caab71d9499d4d038a7214d4681532d816a090499655598d760dcc36f5557813a5502a22c21f038e51142b8548f843e523a0a0c373028155561b981670d760d32aa9d5531fee0aec7e65553858e0b048705551a03a0ae488952c3a586554416382bb2001554691082b9207d553e31b87b2aa9b18a438e554b82fa14baa50c22529415526382941caa8f08940cc55458d721b820a0c1672a8504f60a0813d0429550e3ac82250a7252829ffc76727fd550626d9340aa7f088c1ee875506ea1042a9ec7330e161c3496a85a6a8074ad4a01553b8eba18a4a875539aa72343c56e84bf19ed54e6a9c84c3098233caa9ccad9097a2b12a9bc64f01de12daa9ac2ad1bd154ce1568f68aa63438c7fc82ad230d53d60b594f4aa5f02d4a95552d813a0472a95c615053954a614e80b9016a046aa26c22b2899523e0e287090756523c0f0552781aa086c25f9525a88e548e96d8104aa4305ac35e81f70fc60d2aa8fc0eb04ce0b9aa8ec15f02c200aaa8dc043019d546602a825ca9ef193ca7b551785c2082c1b255158c3a0a7aa89c1df03de0652a88c14d0432077aa87c7050e31543619b832b069551eea3d81e4aa170ca47c9550985c20a4c96c5507860e4f72415c82b10c1541618091caaa0704dc187550182fa14b2a7fc1730a5953f62b894fba8361c5aa0ec753283953e69ee82e6a9ef03bc17354f58d7a0d2aa0ac4b527322fa2049c85b08f1022604481bf037a058496b40898112024c96b9415005553ce00d8162a9e305ac35e93cca9df151c2964c9387064cec39a873719255396a3b81e0a91f1ea43fa47798f3a1de2453c8a728e721e432e542980921bda656c0c703c132a60b993709913098417182e10e823222649c26105ce3226105836297d303bca144b2f8e4a1c62550d48f165e2a8417b8c88954332b45508be9097651cc118842319521cdc25e8c9301ca5186a3084b6995b53946568be9097653c40fe94f31926190c3e394ef17d212ec3b3848b0ce153ce5f484bf195153c6a728cad28e652fca77cc8905ea2cbaa60c405298153b60228063005553ae0d6804529d3018c0504cb1a83615c2651c20502392e661ef94d4965f2e645978c89043a32c4a5a87fd10e2200c3d487f90eaa0f8c65493b70a62328c0e3870503be1c5c2ae81470d3251562708508993b1fe40e3870503ee14442ae4b2f993a2e6459794551961539e22a84b2a8ab51cca638cad07d618a4a39849723f12cbe6548cb1193a51cca638cad0ea608c45cc8be9097612f464980e5252e026c59783eb0c52515264ecb991542327465853678f46078264ed4e5195a086c5f484bb29ce07f41178ca9165e12fc3a98c930c864d9c25b884f08a2216c64e85350ae1539ea728cad0ece51cc21154e597d2130c65454e182e206eaa20c22b2881536e2e0824897d32fa46585335836a0e825f4cb99266a51cca6d933517d251cc1f594e1092e49fc15d911d29c716ec9bf54e18232409c15c82c1223a49fca6fc04729bb16fc96e54db87d647caa6cd2d725b20e72a6bc85110b9535620994cf83c253363d48802987f03540824be995424cd4a398be919120bd48f983df17312fa65509473299e32b43b38423083e07f4a6682eb17d230fc13d92f8a99b2e6499a94732999534e33880b50c7e0a72a68c5bb05020932a67cb9928e62a8499a82f9299b47cc1f58cb0a997188c24c54c9907e216c2ba54c78ece4db2a58c1c5296153160e58214a66b136c99a54b187ae52c2a01c3590625066e2ba94030335530e364874aa9831c2c1df868f8d1e1d2aa5fc76708450b5631e82d4849f013412754bd809a4b72a5dc8032973218c2ba54b78e1a0f02a5ac3e30eaa104aa23c75308f14cd65cc8ca9154232c499a83eb288d52ce0e294b18e0e0eaaa57c61505353fae15c8feaa95b1d54a55c41329531c64a53c8710ff952963fc855ca947136ca3a5433a8661982a50c57528060662a4fc2e105ce192414f549d80ea0472a4dd0eb293316d4a4bc041292b10dc12387bf1025524e04c822d2916524610581b6a8631044a188198a8e7) (q (ReplayFast.packedGroup 6 0xb3c6f446f5880a10242018c35186e0f2c6204555880a101cae383110b1a15549bf8d9c8aab1014203830f062216342cd840900420a8433981212b6632cc1e486f51a2e4dfc6bf8d731aea0b3c01f8337080e10242018c330aaa30da68bd37f1acd1bd620284070622163437a937f050235ea659c0ad196616c42d58dff1afe31f47784cb3815a101420395bf0b5a38fc70d8d9d18fa3d02056c2ff015a16d42d995bc815b56ccadd8dad015a571c6ce40adab7656cc6d68d671c42363c0948d17008210142038403067e19e412380ad0f7a1eec3cc886d02b2056c35586ad043232ca6d6cdad2ad6571c74382a31b52396aab5c33f292d36b620284071b5a0c423dcc0550f713b0621f942709d136b66d8859b1d820a8c6d64cb386e60decab583d7196555ae17f8405080e100c1b9837b196607140f087a10fde0ea4ab586770d5902b619f80acaba30154aea55c7880a101c71f55bbab7635fa056c2470cf204a421783c9046e0fe43db87bd0f7620d43cc886d09d213ac98781590d561ab429b86b902d21c140e382190e9e1b8c459889700aa1fe40fb876b015a157aaddd5bb1cd556fe17f95bcab7736a41518e4cab67101420395029d83101420495ba9d67015403e4e8d9c9a0b3c7354e0f880a102430a95ba9b7702bc306849d085935860c781589a7f136c08e4d2d85d60bd46284d29907610b21e4c3c9080e10249cd82770baa09f413d827300a234fc6948d2d1be6368cad9818b1c1e57746a1c07d0f021e5c0ac4d299a7e0f242038409273609ec6a18d290b6a39acaf083c89a8756fc6a18dbb064e3a326a1c3332bbd34a620383c908124e6c13b827d1a7e34a46a182469a5300f4ad98d289a8734fc1e4840708124e6c13e87bd1022350c694803d087e35226a1c7bd102222241e48d3f1a863582752c12902b135862038409273609ec7598eac9a87101c20485d504e60144ae38dc29a7f101c1e48409273609ec13e82771a7e3a942d98d611a92350caf283352929358675280331a7e16cc1e48ec1066a091c3de881111123582760cea5080e0f24204939b04f657447324ea59a7e0f2420384090baa09cc00c8051273609f413b8dff1a5a16c4af2843f10261e1403d80f32632575a69fcd3f0792101c204939b04ee37fc6b0d5e11cd534fe1e4840708124e6c13d827d04ee5794af185b51d4a350c6b092bd1a7e0c6ca4a4ea5abc616d420383c908124e6c13b827d2bca1754139805104f610fc40987850f7e01f412395bf1d4a574c282819306363a7a752cec106363a92af1c407079210249cd82772bc6386aaf3d56f00f5578e20383c908124e6c2ea82730036003c13d827d2bc5579602080351a59578e10681ff02c614140df55e1854638a472655df863656fc6db55dd863a56fc6f74e0f824e04a46f78e211c1d576e36a86aaabb30cd412355d79bd203e46b655d5806a10fc9ac807aaba7101c204939b04f6399413b8df32ba30a8c7148e4a9d67101c204939b04f609f46a182771be601042da8e650baa09cc0288dbb1d661ef412383272b7e3a32759c78300fa01ec0c680ff1d76119c75955cf801e092a714c405080e102414d8e29053157360b495452b974c040cb5591ab222f6aae4c05700f9571e01e818b0f71571607c807aab87166c35a55c180ae062c03e55bf880a101c2048311061e165400d8272ab7b10142038ef71c7e3a52addc0b505414ebe17c93aeab73187c05f82a0ab6f210c43455b58c1a10b2ad9c0330062368aa5cd4b90fc556c629c8cfaab5f205c40d55ad8b6656ae1948246959314dc29c8ac8959b2b34528853515b156a62038403072d4f8e2b480dd03ed38c65208371148938b62ef807104e538a62c9801904e538960c9807c9c43101420381430d2a0c5a6efcce306e632e26d4c40508125682699c405081252ba2aac37106de05649f186aa879338841e48da92b4e38b47128e311bbe155414082831c5234cc10681ff08060d9c206818b036e2c8aac4cc8705de30f2720c099165938962028407067a0c8c7208e251c7f1a2c1884c7d8b7e4dfa1e4ce311bbe01341e494dd1c7d0f26ac48e41080e1014a818e250806569c71683250e26322c5cd83c918f95626718824f1bbd38c6ac48e251c620c8471695a7880a100c1f6558f8f8e116a718ce312b1e15541428d33006616d4a4a55a5902210faad1cb91171e0f2c5cd55a1816a0a62acfc0570899566601e959eab1f563c2aa820d03fe566404f81b6ab331554ac782452b3206bc143559b8db62a82accc555041a07fc04f81beab271a0c09784e8ab1f38a42aa8407080617f458f558d81f628faac4c405080e100c188830f2a061a2c0908da91c820cfc01e85b3048e1ef43dd879910da0564acd81810daa0e6c58f8e288aab1554203840908062fb45e482e91c411bd6202840706220c3c2c6801304951556ac6958f1bbe155437a85b32b111bd620384030aaa0e5cac981ad1b525664ac78ddf007a060437a959f82b21e5c3dd8246ab3b19ec355559b880a101c18886730d161aac7205599880a101c0908127061e3892ac9c407080a07fcac984030aaa0e5c10681b92a063894ac68d330de6390433d958f1bbe16cc01986d50dea565e12387bb2b2b21b435555938aaa1becac64555ab1a1bd439d8745080638a4ac895930aaa1bf2ac9c5070dea) (ReplayFast.packedGroup 6 0x5532a3ec75f28f94a9eac292a6916f0cac45b56ad85d62322b45c5cf2d155aae10f8570aa4708a4a9154c98a665322b28c03d2ca15aa601d843ea7c710049f1556981d655a2a43c229290d228e3ac88a2ad4f1d9c99d568782f25a1aa28c3df28a13d060b88f409ebf190c7af54b5843a52d2b52c21f288d2276386889c887710a421d48558ec221529d4c0e527515a8e0fc8205023546ae15b82a323555a8607e80ff1e915a7e00a801727954bee2d8843e80c302d4030806525f65a76a4f8298ad3711fc07484b2aa031b44a8056998b9e17443a556978d760d2ab4ac5bb050d5a4e05a80b125d15a4623c882b09555a3e3a0873f0d2e4f2ab46c61709055a2e30785b70b4d5a260358214ad0f09941b15685ad0a03ec07f9000ad0b3d5c07e8f8ead075a0c193833f248d5a0e8578329211d42aeb418329064e42aab41d08d067e490ab40c28326c159b63478314922f15b40728214922b245448b85a6944b14ccb364a0f941e14d4512567f8c8e169aa91c2f301a6130ca91936e9733087c3b08b98acfb18a43a88660a8a30bdca28567b81aa130431b84aaacf302d414f4f6b8eca3daa5dbc6372b792ebe5d784bd176d59de0e39670aceb087c0ef5673845212fca235671843e0782b37c37106de2d92b36c7592a8959ae33d8302a9931d6411294c92ac559a619f832b1be133a62868ce8accf01047605665906a13a2b31c50d2b2559862c786b4acbf04a40938e9cacbb049c193843c8e4f15743938774acb70e140dd56598d16378ab2bc1292b31595634586b4aca70eb414c483f907e2232b28c333048d593e2de937d0b3618cab26c7592889592eb258df106723a4ab25c327064637f2b24c0210026033ab23c001087d59161d692e8ab8300c4ae0561b8ad615b4b0d56138ad615b4b094d6182523582756c11f0476161c18286011d59590e2798508ac83006c189486f8ad615b4b20462d901a21bc31656419d32389e9ef8e26ac7f15ac2b68e3b27be3c02b1ec56b0ada3ac49ef8e2aac7709e49d256398f821deab1bc0b505391ee601987b8ac6b15acab5d6352ad62caab1ac5330a722c9ab19c21304020472b18c76d264504261148108ac5f0c4c1e1562d825e1a0c3d8562b832655c2b14c13702c5589e0978304ac4b1274a595623901e21249c856218a063852b0fc615053d58763068586ac3737849ef8e04ac3308ac3b0841526664f5ab0bc1a7087d585627184450ed5584e71993df1dbd38f62b5856d1c7a4f7c78256118ad615b472293df1e19583e15c8e6eac1b1854319560b826e0c52b04c5c12c0f011c96e451b902e146ab02c7390402108c1cb54b380ba17342254ceb8a7233aa429c2250eb215c43fbd3c70dc51a0629c8cfe80b319ec3cd85b108520cac2b981270d5a1aac10c81c70d020c14181855d07ae059c42988570fc21fdc3c8955500b252caad8c56b0a6e56c2b01c169044a14d43a994050ae158062d68436abff0cac21e55fd901210da3b8c771101d57ee2d8843cabf304a4aeed5dd02b157de2b695f5817e57ce30f8482abe304dcaf7c68b062957763cb851b901e10e228cc037025210bcaee843a894b146c28c84a7094a4f32af6c019019d036e3cb880f100d035e06b80db0ed556fe17d95beabd717049bf55e9875a0fbaaf2c56b26b9578e99d8b3aabc316c419b843c85ab037416a55dfa6f211e2aeed37b02a9576e29e95d7908e202aae9c551037156fe3af8637044e13049bbd377082956f63ae84c326f24dba9bbd377100156ee11587610e0a0f74ac195a5a94e1c5aab5c5371931552e2b581210252049c6c98d790d2a13ca6a4c67b024e10fc4048813101e047c3cd8d48a6bb10d49ae54d58b7e5122a55c5bf297952563a9871ca6cb1d5438294aa8d031a0438383049ed708bc1c9933a9ebf134c25b4f4187120d8a77bc1270cf60cac0ac936506093bb65648acc9d5b0e8c14f4e9580ba096a748c5d51bdd3a361568f7e9cb7396c194832b1eb5396e7af833f1ed5383e30a8e0e9c7f0eb49cc483d907a1f6270dc3ad069e0c3a707c3ad053d37fe0548605085937be1a782709bc70d3c1894dc38f3605626dfc6d12a9536dea13843e8f331f6c05687992b4e36dca4c8321064e36fa6dbc5b5008236dc7488339292936b60dc82850375352643683050ae60f5c35647bd8082091a3ddcc350dc11e663ed80ad1afe569c74a83c91b8636b41a38ead064e00f47638799048e16bc7788e0f055639323ccce951b86049c193803d080e100c3de87bb0f3221b40ac81812b52352477b839b0b6619ecaed4d498a023bb40c682851a9136b601e8327024e0f246d682588deb047c3db42598dea1edc123857b0aee0c0c3e182588deb1f0408f86f49b5b36a47464da3843a53526ced3e310d1363e6d48e4c9adb063403e4cb38b6a010421f4c35900a22623edc0ad1bde35b4ad38c351b4637e419183c9080a10246d48de3074a1f6a61ac0ad2b4e37bc61a8df9064a141c70d4c35880a569c6fc80ad1bde35b46d48de3074a0f2420487db996630d23d8c3050fb61ec202cc237015601640064d7b824e00fc0ac9365060535ce21f8d67a6b201f268bc77710251bd612c85818b020c0a2aac3032b4a1f62056c0ad0aaa1014203830f2a060c44010868b2b4e10142cd84090542378c70d8da3079237e419e86f51967)))) (q (q (ReplayFast.packedGroup 6 0x163c2c585890e921d1c021846b08ca11a42f893fd0216026c04385550ca212cc05b802b25ee04f42844555882e163c2c5839d2dde0d142aa95ff2d6a59e4b7f9506abff0aa42c496c1208e43746f7976f065643229fed4ff1bee5dc402182850b725d542c7858d0b525b5c37b93fd2eba0b84bac8181070a06b49ee96bb02425dcc1549047219257fc86e5773a2064174aff9156aee353fc142962d013617c41d0576f85525ad4bac9047219243749898127277a59aabb6c58b0b12503cb72d6e5023550c61119430aed70cac8235769a276414c19590faaecf5d9c1608fd1100e3ec2bb3d12f100e4172bacd759225d5d9663582eb15bd5d8e05980ceaec32b7417a8ce2aebf07341fa573b9fa60b0489c4fc5a18a0b047e253fd80865d749fe56d7ae760be41768a6cac5b5b5c17b962caebb1cfc3a38737254e01941c280a0aeb745241608fd6aeab09fc9b054ffa9fe17d4baa57598552433ababc4ef00555d562f884db0b161624baa865101ca04741189751aea20bdc1768bccaeab038c9a0811d045a0e82ba8cc0505d22f52ba7c07104dd5c8e9ac8080ae1b01b4b8654ff8bea16ecbaa85f50b725d3cb9185f1185a5cec3278c0f0e82309c25f975108be5d5c29c8533160a53fc60c575789264b0abaad74f14f55d3629c8a4ead4303fcb5082db2e995d3e17c85f50be229f4b91974f08be29e4baa93690c5229fabaac74125e25ad42968a770a665d4e8a982a921b15d3e17682f90b1617c42fa8a7d14da193c53c8a75097a451c7b89745225214e4ab890c0ae47119cb9153698b524da47ba95d121893f7686d82a71fb95c8eb9185b90df617d4ba88a7b1eef03fc6168be72e9e3ddaba8d14b185a2f9cba7c6a1185d5bde07396f6ad435a8407f96372e9b3dd4ba5c2a91ecd5d2616082a91f8d5d1e72d8f76ae8b4524b9f82c105b658dc7eb55818eb6088cac0574385ea5d0666884bf19b95cfe8a482a921a95cf62088c350dc55c8e1b382f905da1bec2fa8a6d14fa193c53a8a6f0aa25c8c51d482b85ea33746688ce30452035425f8759095620ac2ba56ff840a5bfc170573b94f60bac5ea5739949e0bac58c5737953e0bac61e5509875e0c52a83d50704165422a83c7490e8e1d0410a950706c95cd6643973385ea2a7ab98ccdd05d2318ab97cc8705d230f2b95c2252e5534b66968abb05d22a2ab95c5390d76059c3ac972aae5b309ca5d8c04adaf5b5c53d572b8aea217cb93c79d0fc22244b935729952228fc54e8aa10d761d7429c82250fed5c9eb4b819706561b82b92c5392c995c8e53c85310eae089425e857510be22442a18a772a8a1a8453f57218e9e1a8437053fd8e921d1c02180a100c24ff29e6c6bb02ce4f32b8fd2f104295c76b508fd701f23dc2b8dc759044a14e42ba55ed801e57b2b8cd14b063e43f22aac4170b1616a42c480e3281e5bbc2aa8def2d825c5e1d696788aab41748ab91030656155285dc32b21755c5640997138f0a5722b88c05d0b9a096c3e288112c015b5602496d4adcf162c2c496e6ae1f1f1440e9322ae1b0d54138570b845a34fab84c22b29755606aaa958108215c1e404876d08995c1607f95d4ae0708b404d8d3e8aab44bc8ab905d220600fc33d81270aa95c0644688990fbe20141a681e908215bfe1d980bd293d5bf61d9829eade3088cb784d67806a4bec02a8d66adf70394b7cc22d2db15bde05a82e0adeb07f437b82e0ade70534a02d4050ae95bc629c94baaddf1d243a396ed826a058ab5dd6bb06255bae2c4873f2d6a37bc1e156e984160452b73d341023a5b960728650adc74f5c9998854a9771d84a5d8854adc308c499d56df80ae5752b6ec6a124cd5b6e2c585892a82194407296d989a20472b6ac1632d770084067547b82ce50660a68e41843251ea6fbc58b0e6e5aec6fb841f057e0aa42dd96bd220e43342dc80b5224a0a7416d94192daa0bd4b6c85f31c815b6615f82a9219a162cb5e80b5053a193c2dc9125181e1234249911b223a127488c85f108c25b3436d9120adab1cdc20f8c050be65b42a0cc2bf083e196417b82f90c525b5488e8abf02225a523fbc7f70ae93d061308f409bef16e415f8df69bf71aec3714df78b760d9c89296bd0bea0aa486680b50e6e5b546fb84230462546c7b78a7b01fe124c88e4df78e6e5b5461787372daa0aa4866858b016a0a7416d90bf046e0b0488b84291bf637dc2d486350c4a1c443878c0516f2087420888030ff61ea43d981e50cea172ca0c9312adaf0bd460256d585ee0be43148a7f26da3022b69d31d11115aee2fa96baad83038c17056bbada65b0439b96ba8cb7218443c865aada716ec8914e41ad2a39041bb837515ba02645b44e4195422a7c1bd8e40ada3339467186a1190d5b3e17b82ed18a55b3661682f7180d5b2e16d8650ad9307e41028114ad8f047c18256c5985e0f8460256c38cf6049c18256c1ad820f9c1f58b96ad8332bc1f28bc4ad7f134432856bdad7a0afc15e8fdcad7b3f3c1609122ad6b162c2c496b4ad770bdc17c96b9084608c453f83eb14a95ae660483eb16e55ade093966aac830d3cb208deead6b0b6c13796b380320a72b58c0bd05395abe16d829aac5b0be453955cd885e58b2ac2c5372b9954862b39520833708940cd553d8e7e54f2985c5a126154bde01092f6a80701b4a01554d8ea2) (q (ReplayFast.packedGroup 6 0xbb417b8b0eadb72d241748b18ad8f5bfc10a56b5826a05faa6cc0cd25b1527635d83730dc5523e3ae865b0ae901862c88060a863038cb8547798ef2065a96dc13f0429491625e8140889f173422751b98a721d640cc93010dc145f63e08e94a02305f41b140618bea0182081d2db02053a562e68e949bef0bfc20883c5077d01868088df700c208c426d976c9f8b08747cdc3e311150186ba88df7202201842c5864f1fe2136c24c80bf090537de6fb901100c20a8c15d8fc501e6162c2c48f9b0ca258dc24d84d1237a13248dc882f101632ca7e2c2ed202237dc118806105460aec2c585891f361944b1b8bd309a25b9c04d846b0be22bd48e2853917ad3e6e39b823108465b6ca6c83f49ecb071ca72950e9bef018480897511eca3e6c15182b716f237dc6028c270ec208ac071858f0e921d1c06580cd22fa5bfca4f9507042a05940bd92d718322c147e285352e5a50c425d949ca2fb033406580c30b1e1d2439f87470e6e34fc953806525b200ac10a81cb1842523c5fd4df7845a2c1408781fb03f25d447b280e305460aec15b80f30b521d04065917d2d82527c1d683651f8a4914b5a8df72d8d5ad602a95d5072e4962922cfc5072e45da8becc050b525ad47bf8033237232ccaea881300a21efc123837507da5bac8d04f9b8c9e0a8c15d82b705ee53fc6018b730eba3e6c07180c30b1e1d243a380cb019a45f412896ff042a4b5c0bd8afb17fe14d4a228c00a2fb491408891bd2d6a45f2922c0e31a7d3e6e2c5874103f608b408991bd2d6a59e41d6917d06ca49145f68347072e49727b2d75101c6193c15182bb056e46bcb5a91791eca3e6c607848d092649e408e927f093a11949394f9ba9fe124c93f4f6581e6043c7d280550b5257549364e5b848a396c7b283271f35536607180cd01961cdc11896e10b1e1d243a380870be200aca6c94c4adb708c4b6d41e7aef2078e0f181e703c95de635087510f4a1ea444888a9272e1c8c36f524f8e0a1ed2808c061249e4042a89c21b2d4a4d2442f885d01f21e743d19512ae2f07bc0ef50118b725c5cbb782bb1fe20ae4bbc83ad20860ca480857798b1a162c15d8ff105720a7c821802106520c54808576faede2f9ab8bc2b705760ae4815524fac5a018439b9717083e4cec117858b0b725b54bbc96d5249e5dbab8bd71700c15dde39f87470e6e1d04b8682deae2f16e4b8b5771ad4a506caa65717adae5dc4b1684172eee162cb8b9779a49e2f9abbbc7490e8e5ddab8bd62d2ee2105cb6b87490e8e5c5cbbbd6d52632067c07380b304295c5ebb797710b16493e15d82a32eee0cfc19391c92e2e493abbbd0b520e20ca4b3c83ad21295dd63f09696a6935a949a481e4aee7223436f5771ac5a1cdc21181f903fa5dcc2dc97752ee22f9abbad7712edd5dce3a487472632012401092eeaee30adc15d928b067e4292bb7c2f914dd5d9e17c8a54aec3343c5b497458a6a3402648cc91153e12fc653571dae920be47bb56e5a6e65b92030c5f500c15abebb090c185ee0be455e4d2d8552432a2aac1cb2599018669685550e6e0184b5796e126c243042dc846b0be24b0496186db2de95abeba8864f0b763f74b5a8469218258b4ba880e32eb6046ca7f822d10ca3f126fbcc0517ea2c14613875b02ce14e4a1840619a5a15546fb858f0b161d243a3873700865abcb1697510222042c08785b90b760184b8e96c12dfe59e405a82152a0e4b5c2f88892ae3b16ecba8864f2c5a162cba294ff01364ff4b63c5f12d9953fe17b94fe80c3010c2c7858b0e921d1c889911522120aa48659679016a01841d183ad00564cb487a8121209a19ec989832b2d8e2022b57c04326765b846bdc22f272a2162696c5551bee162c2c487370e8234b46bd933b03f65c74b4a85bb1fba0b6cb57829d075a00641b08272aebb31a41758adcae935d24bae8a3f06da2902baec37306f22a42ba4caaf15420dac528571d9af61cdc99d822f2dc25b5c32785bb25e64304ba48b0514f6064cb8e975988ce4b0aba4c2f9147629e453a8193097a4b0c233975aadeb29f417c8c2cad432c149b4cc2d06f22f9a6bdc5f51af544a680f82c124cd4306aa991129af735ec26d962c9af70464b168a852d2a0b6c2dd8fdc9a5b15546fb8d2d0bea35ea85eca57147a05345404f779eee2a8463a837316593dde7bb837906da2ce27bbccc906d62da26bdc4930b721cdc99d96e12dae4d34327822f03fa162cb5082e12dea59e402483ad1af617c4a9c90c11eee42f45278379153d430617c865926d135ee8868f71229644a4860905721fa0cdc0c583470cf635eab50c7372dc25b5c327858b2e8a5a84b9dca7b14ea57fe25e8a789a5b17d4aff4a859a5a0bdc17c82ed15095aeeb5d973b2e5d5aee17b82ed2d755ceeb7782e906ee31a2b77cb4906f2338ab5dd6cf161e0de461b55ff8aaa58b42dd85f109b65b34b16975101c6193c079858b023a08b485e889327fa219417b974529ff2ff425e8c02a17b16a488991091eda0aa486596b52ba242f29fecb0506f6301297bc06d04e13f165828c0506de2fd22aacdf729fe5dc420b85551f8a11a4bb64fc5aeaa0a147ee96b51f8a105c3a487472dae0b3423285f12e760b74b7f85cd00ba0854a7581a3073a0d1412f87c510225d9a7eed7491fb915566fb9771082e53fc14285b92eaa) (ReplayFast.packedGroup 6 0x618446a48d7848208fc17081fd30c627b499d836711ad27b6c3288f505ea27b2c32c2f705f22372c31ca2d05f223e246bc8d713fe23d44de89d53056247a46bc2f911a6239446b88bf30c312f4b9555178c8a1d04649951727266176c2e89ef05ea23dac2ec2f705f22382c2dc64500c21cdcc2d97f32726617cb70836712f20e74c2c985cb0bf25d417b8962b0bb191448289750a721d64112864f12ba259c4b584bd02d250140a6892cb0b70184322985d30b61914b168737048208fc17081fd073a4ceac2ec6450e82545cc2dd393119a0be44ba5517848208fc1219516aecf5d9c5bc58598e8205f4c2b8dbf08624e4c11f824306c9615e324864d0e8210d4bff9393047e0d92c2acc2f05f229fac29c11d0232082c066852b09de55b2c26c55130996146116855109be026ca0493ed041603849cf83993002116c236584f813205c41c4939eb09b1904117874109be026c9f6820b037211b499b84fd270d612e10e83db0821612611f823d050d611e11484bf0ae961162ca859b0ca15c5e0a683db043210443ff88030f3a1ea4b8b547783be51dc9cb5065859e4192ae5c1670d76572ac21c375154161069a5824b008e0462c1fc309279560f61b0835f02f209bab58c309077a5ac41df583b8ea660e60a6981ab06f082c08e583582fa13b41b2974f1b7d60ce2fd839cb063082c08d58258e7e1d04184982506c960b626e81188f770deca9f86a10f754f1e11297bf278e60b2c04c4e1301160be28f970eb05b14e43ac8dfab05712fcb9558298e9e60a2a49d37f297a524ac14c21f30315e76c0c979cb04f070c982582584060f0abc6c4510a4d1f6610c814d2b950ff629c822502ce1d5cbc641978a7208942b186bb02ce0ffc3ab98190ae2217c42d879d0fc20ff43d981972d2e5554380814900620c1402a807b0f061f62c11c04902c560863078632b03f08fc121835eb03b1864b1b581987d26062c0dc2190ae2217c42e879d0f465c5eb8b8196b0331a84beed7dd0ae1605e2e785feb02b0e0cb70567f88a25f9a325c64b2cfd604e1848360b023225c446882d0fbe12acb87834c8a3f224428f86992a89603e130817d261a1a541b256f382ce08941b596f29bef0274071811d03f204640658df6b01b09841b296c1061259e26fbc6bb02ce0dec11188ad2ff609444468899293e1f7c4028df70695602e276852ab0131a6434b47c38f860c12c03c09d04c205f4b6083652ffe0c249868dbf2cf2117408c57ef8a965fbac02c4350862149ac01c6b10b4d60060be83652ffe4c342308dbeafff090c21a86950b4d5e360a6978d032d324e1c18c9304c22192bfec4412fcd5fee1b88dfa8a3f1af40b5873f0e8221043f0851eafeb5f9c276845f08ca5fd4295510186564402bfcd7bf10be224429c97f78d721b8abfac1fb02395fce120823f2d815cfe2a1973eafe30894bdf885f10821e7429c86b902d21484aa18197088a00c403d417b82f614b228fc51f29ea138417f8696afdf13b49c357ed8aea5fae42f88911bf55fa6322864d00c217fabf3c54309da149ab9fc4ed261946f68de973ea8ab051ca2a548bac6e0a7405c948aafcb03c410a57df8d421d64bef54ef82e653babf1cbd705d629f2bf0c4df01360462befc56f2fbb217c42e889110e21b843919396afb702e414e57d997b20ba460457538f6258dc96151bd857646f23d8c7b12ea55f5e6338c6d18825cac62457d58e0a071c38b97d3a8ee077a8ded1bd05464522be6d7cd17a55f461f0837b111532c6658957aade30decb78579b8d425e6abe7caf505d22beabe6c2e918055f2e5eb82e9180d5f261bc837b17b91ec615182bb2389094e12987b0a813519ca044ff18a8614227bfc2a31efd3f767f88fdcaf8f5af4b1b90daaf8b28f41748a44ab97572c37057c3875a0a6abe0c36707061b8435d8a40a69305349a4419b86f21d6429c819aaf7f14e43ac8574979b008400d80f094db2f3453682e914e52f3617a82eb17995ef60be836480c317bc03057bb94f20bac5e9534987d24d22bdcca6f05d62f1abdbcbd905d629faa4ac2190e9e14e46589494af6b026cb7d57b385da2bd2bd8c2f914755ebe0b5851eaf570f94bd5555dad4a0fa4aae57adadee527abd5c6a12ee15ea625f8c0eaef314e43ac972b173e066e1f2819a83b70f140e38adb2ef2077a0cdc2250aea21743d1814d280a066c0f780f903b54f469e88478af4f0bb417c8a80af4b5dbc53d8c27185a2de41f280c70eb214e4a228c20af4743741538fdeaf430be453a579f85f229e2b41c225044229e287ed6832296415c19590fcaf3b0bb45e357478a6a306a72dce5b2e8d5e6e38a87230dc15e664389494af2f5e5c7e682a31fc95e5e15c82a721955e5656b82eb18c55e4e53382eb17112a3617682f915192a0e17682f915055e4617c82ed15115c3eb878e94af1f059c3ab95472f1b1e7c44b8dfaaf17293c17a8b48af130dec1b78cc8af0f0adc15e8fdaaf0b0f8cb71548f897a0894a47578384060d92a1cc1672d2d0f4e10f83d328715e0655682f519715dfe65c8c7519865c261ec9708a87f1d84a1f8854aefb2d8c577944516bd5dee6718b4919ba1d64bb4576d8d721482447c871111d5da611294b8ae5b1d742ba56eb8eba15ba855d0ab2ed152e6aaa8539297101862db8060adcf12549f656dbadb6))) (q (ReplayFast.packedGroup 6 0x231c46d809d1859231e0cd88c711ad236eaa0819a918f1cdcb7083670462108c07185a30b42192432687490e8e550403a809d010e02441ce88c72eee0854b60950702ca59e4aa184bb281d231e2d185a12dfe5d7c16d802b28fe0fd20f5c19b05ee07ac4638b072aae2d2a463c2f711b607ac3a0864911ae066c32296cd0c9e334c4638cbb097a038c5d58aa10eba0bdc3a096f30a6214d4bfa8cd891b707ac0cd864f11b612ec25e9341013a304246dc73703365b840f588db11952a9e15d82a320e1236e39b8231084660541e28225186218a4aa48c2283d707ac46d8b1f11ae066c07182f703d62a9c46d864f168612f45998ae905ee1d743a0821f2fda14c429997f516892a9e0f5875d05ee193c112853911b62a9c25e8cb506e637ec44b88630ae12a9e46d81eb163e0bdc0f588db044a5efc29c875d278e31bc65e81e990ba21c442f889107ce07a246dc1eb03361cdcb7088cbaaae0e720f5c2f70336235c324874103d6232c4638afa9197193c39b981504625b8457e8af708460d9c25e83c516125f7c299973f15fd07ae0cd88d70c921d040f588c7813a20ae26d84ab81c6047408c81fb301907ae0f585390eba0bdc46b864f29fe2f741bc84ab16e51a8e15f82b7057a444c88684951f9912ae112814d280a05a4b9f8bfe83d7066c39b8061302a1914c0b41e98c525e6a0cdc6450c9e07ac0cd953917862b740638b6904522a849a48d14833707ac0f488d70c8a1cdc3a0819b149e0bd45a4933b083e07ec1e28aef018e11ccb268b5e88e714c4299980b16b1066e0cd81eb11ae1914239978106e620ac55d973509530dcc29c82250eb220a41ec87ff10a911ce29c822503361d640f581e90c8a11cc5338a9f155a0dcc0a688db2b9511ce39b841f078a14e4322864f2e3a11cc9e384bf01fa2eccb268cee88e732fc25f86a2833707ac322819b149e0bd45828c931691066e32284732e6a0de40cd44738c8a324cbd241eb83d2235c322864f0e6e1d0417c847321825bd4a9c933b192607ec5288aaf154207ac298980b159911ce17c864f08e6291c25e8a39147e5eac529447388e61914b8e84731196235a239c2f905ee11ccbd88c93148911ce17c82f711ae193c31a84a908e60de454a44a98c8a324cbb78379095107a6322864f06ce07a4255953915ba2da45508bc307ca0534a898d1490571d64322864f059a18d417a82292e862d24bbd97bf0a72217cc17882a89571d640f488c706ce19142558a4f155a2a7c112853911bf20a442f857091b71a8456f482982ce1aecb9344ab8eb207a4463836711ae191432786350e8208a446d8b3916a612fc06a84ab0a662d64bf384412d2112ae06a84bf0eb218d43a0984710be216c28f882916b25ff425548db84520d9c322864f11b6324425f80ff197e1aec0b391b90d4233e246dc53904521d641b386452f7e217c4488dfb0d475de463a41e9918e0d9c46b86450c9e1cdc3a082f90eba07a4860953914a22abcb94822503d614c456684ed0a5607ec2118479078a21744388ad32a762b820f5c75d2de629a20f4c75d05f20bdc463836711ae193c166863503d2291455288db156a237c112853902ce491425e97bf2972501402a885f10b600c43f0851f105201ecb4b970f09561dec09380d683d31d7417c88c70d460d9c46b864f0e82232c51f8a41148e12f40f485310a662924276852b02ca07ac23c856f843e28e20f5c73f0e82217c3f0969705fe1a5c34c8a4b14a653ec51c41e994820d9c0f48a490a3e217c2b741e994821aec3278a47147e0d9c16686350a1607a4be086a114a507a644b88630aea07ac0f4981091970be432788cb154e14e4112875d05f25ca4bdf972b10be2aa444897f691970be4327874109da150c29588cb154f12f45538a9707fa2982465c1650a7208943ae9729280a5cac0a68a5a918f1a8c3228c932d5e1a8c46b8c9306ce1914327863508e65e2c0cdc6452e6a14e40cd8abb07b25b8a0cdc6450c9e0bd4ba1819b175111ce3ac867305ee0be452288db156a2a5446f82250a7212f4bdf885f10b6210444888292e7e11cc55b46a3873a19141b384a9160a193c322836709525dbcb7a8a7b2f52066c5bc44a98c8a5dbcb7a875911ae19cc327863505f25e84bd888c7119612f411285392f7e217c42d8841112220a4b9f8a7708e71ae40b494c92fe21484aa29543280a04a43bd8443088a1a8c018883501ae161c3b584eb08e612a246bc64500c21cdcc2d88d72fe602749c98c352a2e5facb708df730b20bdc1b889d6b0b324441b989c89bef1cdcc2d88d72a2e5facb708759013a30d403097f327261914327873f1bed545e030985b11ae5fcc9c9809d0c8a5504a8b57eb86ce616c46b809d186a0184bf993930c8a193c39f87592aae37debf589ef13ae248429c84db1bed5fe626d846cafd71d6417b89e51222272425e82250a725facbdf4c3580c2235cbf99393002e19141308c9330b2545c61a92dd050d30d664986450c9e0d9c61a551793e20bdc5174c358eb2545c4f789211382283429c83d90d721b8c61a8854aa2f1d6417b89e51222279c25e82252ff1235e322864f00c21cdca8b88d72726618cc30986505f2275c1b98920b0cb23641b988c0b0c319143279860b0c728bc17c88fab0c361844eb88f712422804c1589c0b0c30be446c88e71182) (q (ReplayFast.packedGroup 6 0x2f9cc0a8571303631d442f885b02921aec0b387e111221ecc37095552d2e1c04381869f04a51f4639b823108460f14b70836711ad1e0e17581950282018439b87410f061f441b383792e92107cc0f97b911aa0fd43ec93ca8fa314e43ac822505d601843e88aa32f72234c46a93cb0ae2217c42d88910fde559454987d91bf62a423ecc7370e820e0c184933b03f60d823e8c5390eb20f94c1c47838a721d641128adf2e6e0de4c0c43fd86e630ca0cbd047055241720a7c14107fa2e1c0a08195032e0ff439b80f308161f6417e87d10f062dfc5c696e106ce03cc35085390eb208945c086bb02ce572c37091b9029e223403d87df00aa55523ecc141032a065c1fe8b8900c21cdcc0a82310846190431f8931125e0fd43e7c5a709ba54a4a04982487fb1cdc0cb823108460f14b70840b032a05043ec88c704320f141b380f3032a0504030874107ea0e7417e87cf023e236c4ca899718ce310c61d874f029a1a84ae595850a620ff246dc3a304321d6429c88d712fe260461993cb02ce15c4c0d867310be0524182977491af14e43ac9838918f190410c87370462108cb70836700c21d04c0a83f5118e26544cb8c6718764f2c3a7814d0d420c24ac28c5b119713740be940906c9231e1e287590a72231cc1c8c40918f14e4c148bc68fb30d9c6318c6b0a7260ec61e4197832a05040cb836706f20dcc39b841f267607ec030973718661d04c0f8361130260fc1fa4197832a05043ec819717122e1c52b864317022e14c158b7e8f6b20a43da41978fb201840cb88c70bf62f4a463c539118e2a3cc148a80918f190c4638c59097e5f5a463c5390eb2190c10c8635305230cc4bf8981187215c49e584bf01aa217c28f97692e1e5a423ecc7d91712018439b8741126224bc5b793cb07064cec20f81fb30260fd23ecc0610432065c3ec8995132e319c61d93cb0e9e1a840a695852e7e316a3ecc2190a72018439b87410fb20e0c99d841f303e07ec1fa8361075a0c24b4f93cb25ba009406797968fb31d64bdc981917b1065e6318c6b0a7260a4b9b41958282065417687370e82065c5eb96cf18ca5b84550823108460f141b38c6d133e26745c5983b0a6214d40f48c5c8f3f472415182a722ae4dfc82144ab8c320a6a0cbc141032a0bb417b8197189e31543299751013a0bb417b853909b604640618b8307d659346264197832a0bb43a08231032e14c429c8537132a2f4c4cb83fd98b607a604e819b89b6614a0cbc737032a5b841b3875705da065c5e98c67302a310c61d86bb02ce1a843ec8b86832f1cdc0ca96e1033660541b382f905da18d40f48c3318825e3c0cb8b7e83d31cdc0ca96e1033660541b382ed03d231241fe8b8c83d3089439b96e106ce1d5c0f4857083371cdcb7082ed17b22dbc11283670eae5e720caca8d2f2214e411282f905da2a3c0ca83792f4d065617c82ed14ae1d5cc0c97a6828319140a0819b16c6066c0ca814105ee2d1a239ccdd05ea2b5a0cdc19b032a050432280611a1e288c5108d1119ba1d3c9c983e107f60bd41bd822315ae309c20887fb0c8a193c67885690e9e192431a8741013a136c2558cc30d761ecc3828d0483370bdc0ca814100c2066cbf9864530421d0466f8ba713d6300c670875707d64e4c3148ba70432338466f8c8507ee0de40a686a1214a5614929928b19aa0e6c282980e83370be417b819502822ae20cac19b032a0504aab8b02833719140cd819502822d8a0cdc19502820be45264195828219140ca8d0f02820654614955705f206540a08ad8832b05040ca86450336329c5de814d04320184bf98a2327261cdcb7083671a221d3c350958519fa5cfc4654195832a066c0a08645194d07ae15d82b91f8506560f5819b0282191464983790c9e0b3431a8bbd19e2344456b8cc3043205343a786a101aa1aec0b395852ab2225cc08879f01fe06520f5c19b0282191461341dba0be0aec85a419b8e6e066cb7088cb0336050439b98152dc20d9cbf9806112e24e4c5bb821917ca05343ab8c2b0d425614b9f8c1683370be40a0819b11e207aa0cdc6450336324cb8e81410eae0be439b874115562a745328219029a11cc2988ac909da14ac0fd842303b62b42239d5cb0d422b6a0f5c2f902820184479939283375e7c0a0c6450c921d0446b819b01c607ac0a08b69118e2d24582809d09b612ac08e8b3903f60dc42398aef07be5b8a463c64503d605040cd9541013a2c120a0c1eb0336235c32286490c9a01843a088c70282338cb66809d11b65e2426d811901862f0c1ef885510061ea4b3b8d0a91b70274112980709562a8468084bb06ea0f6429a94ba90570aec254c2a92199050646381eb0336235c32280610e7e1d1c39b84a900ea0274043809128924ff41d0814111b64a9c07185a30b421cfc415949f00560c340e58aa987ee0efa46dc4bb0b461d0498580cb01c6046cbcb82db10c920ae32280613042032c351d5532aa1050629c875902825284351977f02d25bc4b9f8cd6895314e446381eb0336235c322864900c21d04254882b097612ac08c8f7707364dfc1438251114632e45cf9785199520ae29c864510563ddc9e3977e905719243a0882a895314e446381eb0336038c46b85a30c8a1d049fe83a117ce3014b8484a909762fd408e811910ca033406582672615231e0f5819b0c8a) (ReplayFast.packedGroup 6 0x8b426d811d0416038406f88db0a6254740dc48db86e220ae1ec88550ffe22443b097fa8dc31d044f78cd72fde4e4a2a3c3292495053e0a08547029d173e952833522a5151e04c9430829f151c0a080990e6e523462796fb0e6e0504a4685fb1896173c328860f00c2050437085fb0e6e523462884bd09b6053a380d84f071205c41b081b7026e119c08e8119009255b22a3c141059a1cdca4685fb05da151cb9846e18c32522a2a3c14101325bec2fd82ed0e6e0504a468ce5059a5cbc1f396d100c2608404c822d0e02236c2a3859b0c3214c435a95770dc252f41fb882a91bf152c9a245478282026411680610c32183c2a39577297a1ec246dc2cd0e8219442eb94ee8e031cdc0a0948d0bf60bb46718cd70a660b3403085cf0ca2186430785510f62524c14087b0811f136c04741e9afde2ada0a4c2bb235d05060a081490e0207a43dad7b3160907a60a481410e0207a45b482ed163507a6030870130421cdc3da814902825b6cb7083670e8207a425d88df0b36186435a88db0cb20bb43708b0b0d422c720f4d6db046207a458c8b0b163a2c5cbd58ae483d30bb40f448df80c21c04c1087b502920504b6d82312a52053c46d82ed162e066425e8b1091b71cdc3da814902821c04b6d96e106ce08c43a081e9923e24845968b6316d62bbcc1485310a6607a45ac4701829217ec58187b5029205042fd97cf046218fc26e95290c82502458387372dc20d9ca6380610e820e74c00806107ea609448a853315c62bdcc148b0883370fac7b2419583f2328a0a7c08f237905260a781410e025d440ca81491859053e380814f05d206540a0819b2e5e5aec6728ce31752337429c982883371cdc3da823108460f14b7083670e0206543a081491a2a2f0c5168a2f1542343cc1d85310a6a02740cd8d008e031c043da814100c21cdc2fd97cb2dc2531c1b3839d16f62a840a6897712f24f2c320874118620fd461483092c0660d460d48d7affe1422465c4352ead231e0be97ff06c921061bc8bdc8f0746ac88e82a521a9023e96e937f011e0462380c14f05d21c040a48bad029e0ba438081490f051f4628084f52d1d1e0e5d38b910a7208941f383790e051c060a782e902921e0c10c870119c232140a6879d19b51c060a782e90f061d6429c87d10e0260e464547018a721d6410c82e9307615c442e88710e02320a3e8c5390432053c174837906e6322c3a082e906ce1f443ac806102821e0c31f873f07a615c442e88710e0227a49e583f7163e5ac463d47d1b03e271a3c1c3e507d6322a0a7c783028206545c48783032a0504635819502821e0c634814f18c6314429c837b2f091e0e42087b50fa205040308c6d1716267c4ce93cb0e6e5b84118874118ca26744cf836715420534b018c5d0f065cfc1ce484182921f460a087d10bf65f2a3ecc1fb30611f463e8814110821f645c6484182822e1a3ecc7d1028214e45c1837b07c25b8a3e8c1410fa2313c63383df043230ec0a6879d18bd1f460a087d10bf65f623e8c5390eb208641f5857110ba219c43888050e025f4462647b5918e1ed41758a53147229343da88c705d629443a782ed149e190c523856900c222fc46093cb147610040a088410c6a1d0410f83d314861f6451f8a412e9260a435d85310a662924276852b149605940e387051b390f4eab287d10fea0b043d483d2918f05043da8b17147a0be458c8b1d15ca190c58884bf07d6031cb52885d0f4659dc58a4841af8a0bac17a8b0e8fa30fac3e7d56525a255ea3dac141032a1e7c0a4975d0bf65f8a3cfca6d0bf62a12370c0610f3d094e0a682190e9e1a84ae5419981ca0274b6c4149833205040a7814904a61cdcb7086e130651e7638281c728ed1e0e04e854303351b8639b96e106ce531c118864100c21d04c0a896f12e24f2c615874f17ca1a841fa8b77061208640a695851196305a129c2eb0bf629e20ccc149032a050439b9795184e08c4b70981506ce330c65381951a221a843a78a2314420504bca8741177a08640a695cb2b0a14c40f48cfc829305240a78195033218fc3208253298e0fd40a08195033218fc32082530e6e5b8403086e130651c0e35087592fb91b8639b82310c8218fcc0a892b125a1f3a129c2eb00c21cdc31a82530dc20d9c381838314d60bac52c85390eb208942b182eb0802297452d87070d761ed2381c2eb14a91b861fa841e84a714e43ac822505d6230c52c8a55118a169c1bc87d911be296a0ccc73703325b841b385390eb208945cb8b79302a237c5cf419985d6299a0a4c5390eb2053c20081950282018439b878304625b84211836707ea052431f86430fa2094c1ce86e10b42066464a8c7901ba059c652869f838e4c120ccc73f0eb214e41fa869f078a08942b8885f10ba1e743f087a310e21c040cc81c32ebe072cb3892cd01865b220ccc539044a1cfc0cc8703078506663a48747053a02d406f8215022a059403a81988e070bfca1c8c728e031d64b2682c12a1d1b8639f86430d3e18fc37093ca8d3f10041208243134a1a7c4d646e18802009401489a7135e0a74189869f82ce0374c1383c284a719041b385390eb2089439f8741070625744ad93cb0ae20c2442f9835108222445f08a253012558a0a4c7370462108c1fa83a3078a5b841b385390eb208942b184010c6a1f444df89bb195e))))) (q (q (q (ReplayFast.packedGroup 6 0x169a507c2c7219528263ac85709237246c507892292374b1c48d853714114b1e29c853312294b169629349258e0ab480151c5a8c645ba159d1c505920acc1628fc6a38b47147e782af1fcd471616391c4918f231c986543783460852a19cc29182e14dc581543188a25402679c53719e54c5eb188808a18316c401f9316a07f430481f542f81c60452a16c5d904d921fe43f84148cc31d74a178660a80b4ff4583853315fd4ff629c9746a79f2c1429a8c188cb71d7432d8478a78f1764b655381845650ea9add113203a0ab48d05349a58a0abc96351c5856a0b248664f59a38a3d62860d0c121b20ad47ed51c5856a0b1c7b3503fa38a40fc156915296232c449cf4cd5962206e243fc87f19a94cf66018bf306e230a2990c0af2b694c5ea1b843e8ee701743b9530ba5ae4f3a982c1292bf54b4648189690a6a25ba966c03527194ace9ad85b30b6a4812954c67927194a9e1579066a48b46441579220a37319e435651ab834e10b25e7c2e9179d462e7c88f69055e3dea8b3d219055e463a7accf4b055e3d2259ac37116693a367ac8e8d1ee943061579470a12b015484a46e185b61b8284ac5af1f8541c682d818b22213f0e0199321048d3e76256933c9eff222401a972295bb090c56e4f41807e4e32776c5b12ba938c602b805522cd37de2da96de9bbf16b40e04d01aeb60aec81b82b92eb532a687582c71ffd2d666548b5899fb465415790f299e3462415790e49987439c157918a99534aa48c982ab21e1194630c865093db330c4f64b59a30e47e415790e295d30dcc65a49ed95d227b259bd66f19520dec59b4b4596b22d12677c1c72ce9338e2da95d0882b1d7c20a4b5996b20decc2c4cdbadd63366a16865e99af1d74a194cd58ebe1972668c0cb29b1332e0fd820b022d3316218846c99872ba4111821d15d932fe0a18508997b1c140e3855c99775f4c38c4ca9acde33125a2cb4512490ea6101820b01824b5a0f7d69703de0ea25d5c5331755329680b80f91f392afe55f83e91529097602e825c99471d3c29c8570992b0de429c983a879f0f3c1e88bac99070fa43ce41e5829a079263dc339215d2b7656e802a8207040c23c47f78eb21ae429987f698f3152c6544abd98f231ec55e8379148931ee1ba837714a131e65508a9506f628fa639c7b30e1e1b72637c6bb06e22eaa227c05d089d2abe5578e3106f60dcc5524aaf957a29441b78aae98d71d4cb484c5f98be0f741f18a5898bf29ac1ed8aa298b7316c5404c5dab120bec1798c3698b72a7c1788a9498b343f45504c558e8259fc3254c5183023bb2039c45500e5313e33d962696b361641b8890e968b27c41b789d896271d243a3874106ca0854a848add8e921d1c09d92da8aab07342aa4ad386c209e41b249c78eb61042320d7610c822b745b146418a7214dc67e451f938e190428f8ad315bb14cc5ac4641938e1904ba28adc938f271c28f8ad30a662d141788b128a3f14e429b851e938f190456e8535138d31362eb845a98974174195910298931a2c1894c4381ca12ca61ec7590eb6337261ac329212930ce2da95d497571d6cb9e4ba38b5a57425c6cb3906e22d225c2d7891bbd2e0e277852a95d308ac10f822515d12e06010831496675bbc6434b1183f65ba256ecb6916960bc458d4ad396c62d1c1788b16959b5a1c985417bb00a05ea565cacb25662a841bd890c959726ac4f8837912212b264d589f10d4227d2516c3c707b60f745d14a2583f660da4f6cb4704322e9a46bc68b11ad271e62e82f119b1147e28f8c5a83cb0f6cc2594cd03c9193609b864d2ad926fe2d695d4926308741ed94cf309519362d083128c83343c66f82f118c9147e67e82f119a9053e345938082831cdc0a0814f0a3e190449886450c9a58b4117842326760e140d1963b0e020b84073951b0e6e1914b16933b2eaa0184c108fdc9263190428f814f02821cdc536822f2676068c4988043019e236e3a48747016702cc05882148c83053cbf486408e031d243a382db05ba5b1a320c14f0a3e5b5c39f87490e8e1d04030814114da24c4988822f0c7e092432097e32f761544380853311b655dcc0297ef0b4e008c98c4931829e018439b81410a3e29b411782492dae108c31f87490e7e1d1c3a0893102e626ec9888fdc93771d243a384ab2fb64c5a498c14f0a3e5b5c0a08a6d045e018439b933b0492108c31f97e30e921cfc3a3874111b64c447ee84ab2fb60ecc10a81a512625d4a4d6c00f002203c24d2c13f075e0c3a498c5332f75236e53b82eb17a120ae7bf8f748a3f01840a7851f302d1c06ba986190f611b8630c829c8a3f05040a780610c7e190432297b50e826134c2841e9817a08520a7c0610bf61cdc0a0948d029e27b4542985d27261d047a081e905ea0bdc56e8aad153e11cc28f85332fde2b2a28fc37105ee20ac23941e980c217ec39b8141291a053c4f68a8530ba4e4c3a08f410c9e1b8417c90c1156a2a9455c8a950a3e14cc0f4451f86da12f43ac87010a3e217cb75470185f21d040f446e180c217ec39b8141291a053c4f68a8530ba4e4c3a08f4119c63374bc0973515761c0429986e08e030db43ac864f19a2611c42f851f0dc1053e0a080992862053c17482f70282026411685fb0e6e52343a097311332266c38082f705d217ec63481410132311461e899b1332) (ReplayFast.packedGroup 6 0x363e19181d9171d35fe7268ef11cd60b041548d8f1afd39367358ea31a660a947264ec3804200440b1425984b21edc00487c104ad3a8ead38ec69d0b088c1138a4c9cb300ec21c4e538472390e053876a9c7f031c45a4e178b7652f23b9c2370ee5381e8d58cb2948729045218301147d1fbe020803f20951c1e5828b79029a2f9a0f7c36d06021aec383874f0d425dcc3ef87ef03dd380610f94fc882b15d499984149bd707ec99d46b38d66600a6edc2312a59375e34493869b3f010c6cf40a38ac6028c2b4856519d9372ea7287169a5f08c420e40a383ea028c25d84fb0a0234ba6d9c393045e10826c8d5a5082107961ba81e49a5f11446d94cfb8866364263cc45118f21d0425840a39a5e15a42b285670ac612ec0518cfb19da1b7c6d9c5290a4e082c3a084b69b4b52a420840a38ac6159450a856919da159c67d84351a5e028c25d86df18aa12dc105969f26e21d0436484b11b2311f42d34d6f88c212c26aec6430f8d34be2a181f49143039425b48318ba21b242d340038ad21594001472d90622062390c03b2c2e031236fc5690aca159c2b18cfb08a233b234dc82f1045028e05185b71de616ec70082bb1cd916a6228846c83eb15942b3856319f5040640b880f086d000e40c876d104a202423b8003087d03162b485652df5028e36f80a30b6e16ec0808809102a03146ae8d2f0efe354424682c71a490316405882f101220542b48563018a1dfc26380fb03ea35bc2468e0683eb03cc40488150efe16a401a8ec329320abc19f81f51b2213f46b441f583ea12346e544c5867e52620fad319016e02d472941ed8d36161a0d7c4fd1b2104062d488891aba34bc020936a818b385cb1380ff1d09028e36f85a90ad2159c062805100ce10dc404876d106a112470e8eff09fa028a062c5a92bfa20d470e8ddb0b52028c02280c5030206bc21b880f1092159c2b1853d09fa3caa062c5f50141028e05185bb0ad2158c0628da52626202c41784c50cb237aa062c0a31c861964a4c833f1b65028e03a85a90e5a15a42b281ed03ea1c8470b80411d86589c6598e431012204c40a879b0eda16dc7978ef90146375c17c865d10fa1e3408088a1018a0ab4161857308ee396476c8ea31c7e3c62051c5910b1e15a42b28045027200ac05184771e3202dc05f8d9b055a396277cc5690ace014403384491e0d376e07985a91bb53b0e21f94271c3b15942b3867909c9385e2db85bb1c2d376e2b48563098e203421b4d9f816e00aa6b1c5650ace19e49b5942709c92256424881a906702c405b87c68eff15a42b2860508e91cae03d878510651b7e77c877f1bb615a42b385632bb63c2c79e88071012203c405876d109220bc29e853b098a131c0c0818d1ac65b640798ec30e5a1cac39082850dbe028444a8043008e21e46cf8e1d01fa0b1c32e4f0babb63b0c3bf8ddb007e15a42b385632dde32cc9b5843f1c3a3d0c2bb846108d60a047858d632766111c6cf881901f65ba2b77c5690ace20243b6846108d65bbaaedc77f1bb6576cb848f3cabb7159c2b18807031e576ab87c8490a795c263bf8ddb0ad2159c230846b1e16358c02b8449103e1e14ae056fb815211dab79c5650ace04a4273477f8efe3be2b78c13900555bbe6b18f0b2dd7015c22456278ad2158cb1356d98ad2159c028806708923c2ab13ccb3101a131a3bfce890efe38742b485631966390c405882f05f2131a721c5690ac6589a3bfd6811ac6013401a96d90efe01ec02a8e4304ee4d5a3bfc5690ac61dfcb74c831098d5b6607f8e8886071a0c181408381064e7ab68c60508f55b3e017807aad9b4bd4b4085bb297a0a040de56cb87c6521ab64c75d08f15b1e26184c1191d50fe115943ead8312acadc87c6833308c40cc56bb880e1b1c3a556b1af460ae41518ff2a55b4ab41395051a0a20cfc194908aad3f1b342965697886a13bc9ee5515876a5452828d051065643e2b18c64525f258c417156878d1e0c42b3fd71f25f159be17192e901d609c2b2bc01901ce09c497c46918d221a343a5452f8d921d2c348852eac63039c14f562799662034262561585024bd2b01c5d504e12036418880c9d7b1a1c342874a995b086c1f58cac9d773af475d82148d871b0c36085a68f1f089c06a875f0c6e13043c755df8d7214dc37155cb871a51b2adac6c508a24dc410584b6882b0bec20a558982d214dcbb655858eca5b822bac75d0ae955ee22895368e531d5c261857510be218444888790dba1ca433145758452130c2ba55659f620cac7e55563aed64322040c6c50a5901fe040800100fd555e309848298bb176c3a54c5b98ba316aaa8d57f00564f7403282e6aa8b089c209554382e206daa94d529190e0be454a552985ee5ccaa8bc5890b2618caa89c21b07d6031c7b2550987ba1d54ad2953eaa0f184431954ff8e7e1ccc33854ef86ca0d7ca6cc171074105762da965682af05740028156a99f16dc2c9861126c617faa64c75d043e577aa5dc129024e48faa5cc20304160302963c431258d52863ae875319c9527e018843ea80704eca01546989ba51a2962cfdd25894f1e30c93c69bbf188c6ef54938d92602a61ec757187950e61b99438a9171b24bf35477806a4beaa38c6c92fdd404636890108bbf177cba744a58ad2129264ec565193951262159614a60714cc98152c78bae)) (q (ReplayFast.packedGroup 6 0xbe48018629140a035426081050f1621849b78a2aace7031c5008a3307d6286410d81c703c21e8c42e96731445066e3a8862903351e9e3d39676ad57274c6df8a0aace323ccbc888f70ece00942ce9671053e50ac0fe83f5084559c646297952ce22174462843511de071cbc888f70ece087c2d0858f11fe1d4c38296a52d5612ec298931f0c4617dc65d86b5028e1422b38c8c52f2223dcbca88ef038e009400b80cf043e163c3d1887103be59c447f87530e0a1c6438b8623058e0b04bcc88d525ba0cac96283ad21bd5e66a1390e305024d5abc8c8c5043e5dcc473875d097a11e442e88712f225e561f288d4af2323bca9d88fea6070534981578faf1e289c3ae8a2eaf1f1d5c3ac8a22af13150c3695787897e130c500578186e65cac49a46618c6e1982bbfc53512015dee0b98528aef31524bbbc6c5300950ee21884350d761ae44e48dbf13cd258e47089eb12c6188c4fa893d0ea6544c4f4496392c6009400b8433019e136424c496393de238417c89ef2ee6279447089630bfa27ac3ae82290c6e13044f897770a96279c299943a8a9710c421a81730a9614a2bbbc9f113d61d7431b84c112224de4b8d57738c9e5dcabbac70513d15dce218843301de12e2bb6c64309615dae1789440aed3133c2585761870e107abadc3870d8e0d840fd8424a9c30e34a7057578d425ac2ba9d78722415d3e96994f6ae5f5cbc53c574d845e1d9c1c2933aae8f4294891833f25154416882833b1ab14416882905f064a412a882c323067a4412ba2c2310849203640684c8ae870ddcb71573d870a4f22b9ac21f27a1414610f941c854318741da82a09d3f414474f4bed86ea0dac5f657339f360f8cbcc87fcae63183c308874aaa8f14e40b383732a8d5cbe17a8c02ae530bd457d572792c223241778956992b02ccbf248c787d2325222bc4570da2231a1e7c3cf1999424e859905b0652424ab91c335065a4a22a62c2d9298a587ab8fc73526755c3e9c985a70c2a4ba2b84c60f0c2a513ab7dcc0305ee309aae1c58b2b855bc6a8a84190e955bbe60784bf184d5ba676c96d982864c32b60c2bb2d79535e1999498a4bb05dca6b448181d212025a6d10d0576497259ed6932a350f465a683d1167959ae27794d6988f0dac62355c789de0512adcc737289d50ce2778508a80b5014a1955b7853a0a6430e83beab1709fcac555a38d8e0d92a6bc6c50a55530e0309820a7eb18549fa54a58862115cb9f85a695af5d3456b54498a722c129ffc67b0609074e539837114e104960e9812502b54fde01f8127031e57729fad61f053602e4173448189021f1a898d6932aa1425e01f80db81b63582844c813100d3cee01f93f696a712fc5a94c4d8c86313279bc0e305cd135e072864309ae1f1a2a6c1730d8a15342954f29843e11e278ac6152cf13c2e0b892f69e074fd40ab489b878a226c15b96bc9137226c87882c320053b6636897bc9da7476419390849d3f3c2c8984e5783265722710c0551c49384e76c93de9ba717b43614db3ae1e206a6cac271273601a4974413182621eba6c7c32906760cfc8444d599ab20c9c19c923a9ab3429c19090969a4709841734ba18d8e572a5b0c38f2ae928b63b28db28b97087cb6494d70ab9171e14c80e92d810fe61fc809f013629ba1fcca3f013a2bda103c2071afd0e96ad18a2d079e2e82103c3f9040e3a7cae38e210a11081e1038f372b4e3b4c6998e57074a0fe46e985c7080a363c76943f9840e3cdca5583f88b8f081c79b83f918fa36521fcd5a71c263b4c1038f3708120fe46ca952f0556395a1fcc2c31c25081e2e382071e760fe4af58e1287f30fe41578e568b8f0fe49ff8e5687f3569c7698da905923652103c5ad08521014203840916c2395cadc8f150c0a36a46ca803b087602a44048813101e20543cd886d08f637fc1038dd307f20cac19e8e9f1da60c442cd97c287f320d430283c9046e348c1fc82551d3e38847948679025213a48dc85572892161c35581590d72562438885c72b6d095608f82370cf6049c2c3876b04aa59aa103c3c9046e348c1fc82c71c260134ad98e9f0cf6161c2e685cb0b8e3c0c2328d5900aa003409781c9040e1aac356874f0e1e529443442078b76083410881ff040e0c7c12582811d752d861578e1316c24dfc9ffc2b51b292d862c585bb1c26101420482af0536395a5a5c56b29852bc6b6c8af105ee2d2a578cb6d2dd22944b778af10e0a2d82578caa104622db45b293ff15e20f9c07187532d4a1c6425d88a902361ea4061967716c15bbe578885d10e25ba45288aa116da2d943a983e927fe543c5b053ff8c4618a49ff8b68add30be4b6ccb690bf62c1ab5ac6290cc1589e5c28b68ac2f16d4b5455fd8b7a4b72aedc0452de156961ff81670f2154b610183bea9cb1d540e38da28abf11e4a6b855ea9530bac0698104a84f1d9c20f537189b2220a999c32b21e54b6e13c9540a483545c9f551ab8ece5b8266cc4c319b24dba854c34507393d0e31b8c6a83df0f440f741e9853202e40f44f3d85e618e43ae857509864de2181c12f06053caeb5a82149e1709148289241064e42a2783c5930b1617fa77fc49d1c0d3be62cb858f0bfd3bc62cc85910bfd3b6698692d29d8f54042ef901086870ddc1ee86a106853a8e203817525b61b1c1b04e6b8e7e0efa726c09f0379) (q (ReplayFast.packedGroup 6 0x19ec95147b7848e0fe411d8415004a16742138597086210cc21a938d253a4a8c94d812f06060c141a283a32c760a7c8c191c70deb0174057800c848f0fe412389e9086a444492b926124ca0104341938c8b4b16941fc824713d24444a4c92568b4b0fe43798aa087f3091c17f85a10b1e1694193832907f2141c12c909a87f31054014801713ba0fe485945a593d2091c88884150052005c1bf91550656416c1fcc1ad02c50dfe2d0858f04b31bcc35a424793d2091c12c831d0636416c283915484b309643eb89e9082a10d4877921d0b6a1ef43db811f06060d141a385a522d909664f480250b3a10d41fc8259020a0dfc14e87e7023e0c0c8a682a3237d09661fc87d7082a102c17482590dea09f44bc85f730bd09664f48431086a09648a689ef226d09662da804104b21ef237ac9e9086a430c8bf85b506061bd43de43f9868a0d1c3f483f902091fa64f480250b3a4ae414e90c3054645721fcc36f05ea0fe420a47d7882a1f5c1a2834722f6169613e85a48faf10d49488431251a105418187d725be1fa412e837f22f6102c13e89790bee617c90047d58b6219ec3ea8302848f091c18f895c93e31b1c1af4247863e10542188435048e4a34948827d22f60d1c4f7c9ef0605091e18f867b13d210542d882470d562204443811f0f7e0c0c1a387bd04fa430a123c9e9082a10c421a9299229a010413e824722fe1edc1a387c104b927be3eb92df04b9069e24e96a9034e37fa4f5c5b10b564a4a4f4c58f002e4b724f3c4211689272606a89c9135f26bcbb9898093cb1d949b649dda4620ca4932469f8ea61a7a4e4c0d301ba235421289ae92cf041414e49598eca107a432c27704e11fde2d688888e530ca49c646dd8c7218dc5019773133d15d698e843e882b10c44ac85fb0bfa331425d843509b61334bc784151446280447b8a2f308e08a442f88910aea5fec4eb8dbf141a1fdc1bb89c08aeb17ec66284db11ee17f4bc784cd1402288cc2388610f16216c3e6810513360bac6628c3f05aa0ad42489220882b25642fe85fb198a5e3c26684db0976259c36e8415020a23444c68575132d1056218895912ce48247c78057240217f42fd8cc52f1e133426d84bb0e52105447388f3137e18dc1158cd68e53280c51386372701105636e843112b2259c9048f8f00ae480466284cd082a27f443283712b7d10561138035082a1ca41bd85b11ae521964fe899713a656fc130836706f6219495d891c8dbb10c44ac896724123e3c02b92010bfa17ec662978f09b612ec31c866310ee22444ee88fb2baa27242d886dc93bb18e4219920f086a487473f8e7d1e7a289c50b855725ca1adc35c98051415259e66284db12ce0be417688d093931adc35c980511d5259e17b810492b3331425d84db09b213344b888cd12ea259c3ae82292e5a3cf431b886112b221e408282fb0cc526ae39e87330df915d62ba863726f109762e6825c9313345c21c49639d2a345c659493d93ba36fc50949118c464d22212c4310866109228bc51713e92386267851c8a2f145c49e454b8a1e157228ec43108665db228bc9eb0a96145c4f8874f287604144c484010ac6087c28e857110c65dd4434454b820a262421884330c6a18e431e89ef2ed2279228ec5330a72279c2a589108a2f258c0828989080227ac2b18753043e5de44f389e9038e1c1428e8c9d10fa23844f2863d10d2143c28b93090ab9238608284310866133462184b111c217dc31a89ef2562130c331451d838e5de44f3821f0ac604144c484010ae21a7c42d816902d6213c48889c90aba1b1cae5851d27b61ecc2fc863913dd258e0828989086210cc06980dd11c22794212c4d118850416082842512c626aa564c21f19462174438875308665c9406184990c46543a4b1c105084a27d449e977313ca16842c7843108660fa44f58963097a27bc2fb8ac90d6a0fdc93d849d24e9258e0828425127a27a40e389f513d61d4c1f4821f27a253ec0a3814d0d322b24488855327751096a34842501325502212c23128d2324c212944f12c6038c20492db083a0eccadc52dba8d2038c21292db05cd56e60148231003e4cec39a87392b720852b38c3852e3e0eb420e5469884a007c07182e70b2e09c4ba294691df124e651989c1144628bc49088c71299109607182310e6e108c49c87010c8a1d04014801f084a324ca4695b982fe60142338dda884b08c439b96e10e8200a400f8ef91ed6109437d980502fd24e632280e30812007c170893905ca5d1477c493984621cdcb7080e31271258e11880250b3a0fd414f95b9084524e613c8d3e8cb718dc25e865a820b258c082967112715e066c78d58ace324b4b389799129a5dcc49f84c12f360e441c7895112025e044a4579bace25e644a69773127e130449a979b12a95e7606792c4af37252421a979b2676556c20e873512a20f141b697812fbe24042988533270e2502bcdc949045e2404bc085fd12a15e66b389773127e252449684bf2afa2404bc085f912a124e6082893912c55e561ab8270927324b46498938820b04144b157918a7214d4501977913ed51e60b383ff28f25442b8fc22f070a05c4b8f8360ace7158c2b489fc820b59c4bb9810512e2259c4b6c0c7097e25f41f596a510ba1e8cb3b896c820b17ecb3880c7004a005c067821b2ee6163c2ce86332ce6) (ReplayFast.packedGroup 6 0x14e421884350a52082c21998050e8212e448989190d6e05943de834b0fbe1fec3f1821f038e4f8c3e489088fcf00e429898050d6e10c421a8dbf2eee072439a852903f61a940b287bd06961f7c3fd87e3041610cc3a084b9123a285c4fe89490432071c3e493e3132d1f2608283df138d1ef62988431086a0724bbb8dbf121e276429c89d28d4b0d9c4f340398a6200e4bbb81c90e360d0e2d0858f0685036e36386fc807314c42d0858f01b61b5401c83438d6a4eea01cc0db007225042998948807300e400b802902c6141c06d85a1003e165c1a1840b020a1ef413983130f920e3c3f386a512d51f9e01c80db0d4225f23e4c5a100520c4c21884350f921b6c8b99229200e48ac91790f500ba1734b0b850d2e0d1f262d08029062648d4352836d13991ef600b802902c6051c1e28531070a4cacb8f87bd1426281c3ce821b12d60264475438da22a468c156901e8687051c1e2851706ee1d6c10e84110ffe200c3ee87a90686221c50f40db878a00a400b80db06ce1fa40a381630fde145c3e4838d12a21f9c40187a9110e286a3f3c855144d1f2600b802902c61fbc28b814706ce168496787c9072a1f9c4b548bb910e281a3f3c7e729ea257a3f3c517078a1f8c3d487e7125a221e10e81c703bd1f261e28a1112a227643e4821d29ea1f8c3ef87a90ff6078c15c840e8fdf0e3c1c989788fd3036c29885a10b1e09649dd47e7878a145c50389cf29ea1f7c3fd8855142d1f5e38287550e2d1f5648c8535142d1ede2d0858f0b3a165c48a8a0714261c14a8440db80720f1429885a10052163c2ce85970f6e036c18987bd1422245436387d529c208bc1fb47d5940e284c3828941038e10cc0a385070dfa1d34505821f2e6a32ec25d94ca8f7b16840148315075a10c43eb85070f7a1f9c3ea82ad202a0ccc7dd47d5a33a0ccc83647bd886610d428687bd0fd244ac82c913d1fb2435c15a87d5100d1fa621a83331f7e0ab483747d78b4200a418a83ad086a1f5c3f4850d207a454415691c28fd310c481a913b055a46ea3ebc4310fae1f9c19a9015055a46723f3c43121a23f4c15390e68faf10cc21a850d0f7a0cd4895913d1fb2435c2d882b52d521f568a78809102a4c8424e849122891ef621a910f20320ab48cf40db807210c421a80db0f7a1f2428386a5066a1f52352c431086a4924286924281b714c401c8a110b3a165c3db858f0b42245406d850727b22734218843514263dac28b8369246a48a4803922b245e1a94b1196a881b7282c9dd8a130d324f644e68941043e036c3118f6b0a2e0da4b9947bd886210d43de87c906661f56915850d245d1f26218843521fe143487d47b7807214c42d0858f03021c6c9dd86b5052214d429887b68f7b10c421a90910a1a42323dbc7b7029a25223dbc5a103021c6c9dd858f0d6a1a641e28949142e28ac10c97d50e4f17dc3a88a228e3700a400b8162852317f44b540db886612644a08a0b140e12eca7d40398a6200e406d829106ff00a400b8163039226c2148c3c50b4200a400b82912c5224d418989b50e4e071c2b381470a620dfc04d88d5043627240ef87a109c61dd4288871a8e4f0fec200810513011c6e2188435018e40ca271c84f0ace143428a872686ff071c9958cc51372145c25d87612e690a462988029002e10d414884e302c624d40c081ad198a0dfc28690ff201e3e5c2da80571c7d0dfe218837f09b62352271c2910862138c28690fb2456490c02086db2551138e21a87b686ff031c8064291886210d491f850d2479072621884352ef5036e01c85312775036624892c480bf0bd40638da280730f142d080290b1e1a6428386b5138a00e41898315075a26d4382805f06ce0e341c3890d0a2e1d541118d9080bf271421989b50e0a0e8c2989777136222ec1e284270862036c286851109c607241bf910b1fa6414c89990d10076063c05482b50c1a3584486871b0f2606f45d088a90f921dac03a825100be0364148437f8a625ddc4d8850d086216d41bf90151f76063c21e437f8a625ddc4d8837f121a14d44dc437fa9c208b446a80c712690726218902f224e0ab48d940db886a26d41e280db236a40c4156912a81b7271438284350bee27049c480db1152443c7ec90590ff2063c01d84390aba204c0e48dc281b717dc2c7859d086a036c7f68633055e40ea06dc58f0b3a10d42fb82ad058e18cc8e0403986fe10d43de87d50a1a036c87c900b211648a401c94bb1ac2063c3c9883509d215ecacc40db8f7a1fbc06d94992095036e09487d701b643d23ebc5b5087a063c80382b923951f56218923d21f6423491587ef0b6a4fe49bd8d608f7b10d491f87b7a93243fa37ac3f921dd16963d8924521dd0fe61fc8fef057246421fcc2a3055a4002123c3f9047627a420a8025084e165c2188433086a169412387bd0dea44b489f914d226e455409785b10faa1aac1a288812c76430c2e685871d5a183486c46f5886a16943de824707f208ec20a80250b3a109c2cb843108661bd4946928f25224a5409785b30d56220408f8303060a0d141d1963b053e45ec8db85cd2c391bd62da8041086a1ef412383f904761054012859d084e165c21884330f6e4a349479291252a04bc3558881110e047c1818305068a0e8cb1d829f22f61bd48db47b7886a1ef421f88091026047c3db47bd8d06)))) (q (q (ReplayFast.packedGroup 6 0x14e44a44131886214c4c028741086610d4294820b09721ef41ff86b703925ddc09881652f1e07545138a1b140628dc51786dd0ac61c1425e82b390d2218c79441d5843210c421984b907fe14e41b98a1713fa288c5158565038e18dc38293cd0f6603743fd87c9132d05960e48431086a14a426c816508d904c62188433123a249448c89132ce624a43ac821f0e0a04c423684990c46196c49081658bf61f649d541318976136479489212a9e216a02dc53100b60f140b28a11026225020b2ca0b0a6200e402d81650a2e08ac50983c505fe26c450381d5063e0cacac1880312821ea467741d5940e284c3db95bb27b20da44e6416594260f142d0858f0b3a165c7b589150e3626c49dd8699128208943a9814d2faa281a02dca1300b628444a0853103aa282a098ca0b0262281a02dc9410072016c28b8a1305fe16842c7859d0b2e0f8c4d88165139a4f6448a814d2a7e533445d41658eaa0f8c1b48fc510061ff450387a910e21c14443832b0e2d03261f19511299a54fa02dc7651426032402d81f908420e444b540c98ea6282a02dc9410816284c082899100720bfc012859d053a0fac1dd82b30f9e277a01cc16500b6250402d895500b600e40f980c912920d0c1bfc53312a107cebbf8948819307cc4af803b0d4a02a44a4853312a210e44a28a2d1012204c3828517102a1e1c11580c905ea5104a5684bf1bfd0d0e516851707ba24d2177c46d013e3be202dc05b05de00e429986d5086210d4515837f0686141c4dc86a1250a143493a43438a620d0a1bfc53307d226e2177c05b02ca14c45058a1303ab281c09883e9136104c6509821f0daa10d40988509028e1e741bf41318b42598202dc16500b6281c02d8039142e04c44af80250b3a10d40ea850d1fb20f7c1558105053a3fb20eac0250b3a10c47e982ab07be259c7f4413185de04c41618431086610d4899850d227904c60ec8431026214340ea85070586414a0eac50d08620754161912683ab02a4218803b08722024407881510da11ec2bc858303aa0b0c89d41d5a71a0fa43534131886210d4209850702620b0c89a413183b2075410f851507d610d409882c3225504c60548567084e10d401d84391012203c40a886d08f611dc2bc85830b0a111425386a70ed63cc4098441383b210d4161905885df10c421a86a5015207cc01d84391012203c40a883510da11ecb6884770af2160c304860b05de49c4941849d092249f2177c21f0ace143428784eb1d9604a409681df21421e8428387b324ea1d4c35341f3886210d4935850d24d1016e0b28039086210cc0e3805b05de289c50589fd2ee6265c20081f3145a145c10e867d11c2288c3af82f10fd2104c25d84e301a212ca3f4c21d2ee6265c20081c708661d7c178947d0826188c27180d30932134447941f38a6207ca33ec3e314550bbe02d81c702ca00e433e87e913ee0bbc1f18a1285df5dcc4c8843108660bbc47584d71886283425d976a85df5dcc4c882ef290e510450684bb0a391fa601c8165038e016c33e85350fd21fbc45e8913131a2344473822d013650ba468c76100bd22f6bb9842511a2521c470899a8fdf0f6c4d747e98fd20f7c29a8531086210cc45e80d105d2510425d84b312261fbc473495f886210d4811850d205122f63b083fb043e071c27182e90825138e2b28431086a200c3fd81f709c6144493847e9843e034c17787e7140a0f7c26694870a3a28ca3f3c3fb193a200ca5a467d843e14c42188433020a145c33e85350d7e24944cf8a03084a08bc20087e701a61fa42108737099a12c23f4c367070a54844ec46bf945a07cc489467d8a2e14c450889f7145a07ce21284cd01af10c423685fd2755016e0e3856502ca00e42d0858f0b3a165c06b821f03e6041428b87e90e4e28445098991145a1c143a99447080218f406e891510b6219cb48884f0eea1eccad2855d00b6172433e86bf10361132393c5350e4e1d9c2fb93e512491c9e29a87e9043e071c45e87e701aa257c516892912121c143a9863d0abe1c9cb48495f843e071c4cf8a2f2f1e28dc200863d0e0a152c28885ca917b14c421889e5124a136c3f7c09b08d91fa625e84bf0fc614d43f394c7145e28b449047e791f628b446047e3941a531c47541f38a6207cc5088a130aae12f42fb8a0c8aaf0f8c3b0821f038e4f4423c814710ba4eec43886990fad07ce3b083fb043e071c2b28431086a0f7c35281f30e4e49c428885570eea1f8c049472789c6127404941f38d4a10c421a81f3094e155c93841f383e61d841fd821f038e159421886a50fc6129c9e8943f2232535c93440d7838e109c2188a27141622f451587050e4e0fec10e83e30d4a1f9c3d487f9193a077c0f0855d094e00dc094911924d2035c40496168fcf0f8c3aa8803115252d438c86232d81152e2b281f70f5e21a4428854a8fc71a942188435093a127c250927103ee143c43447278e0a071c2b281050a2e265c51684010c7a037448e816904324f8c3d788510aba143c39388688d4b10c4219843524de143493b4165807214c42188433086a36fcc0285292eee072435b87350e8205940fd820b09721a943de834b0fc61f7c3fd87e7124a286c50189510432071c9f1899f020a3f1451b47e7807210c421a8dbf0a625ddc0e498050e6a14a40fd86a50fce14e448085310392) (q (ReplayFast.packedGroup 6 0x411482c855905a21de2148c22514550756012859d0816041414e858f002e4b7406c89c5146e040c494837903aa1d9cb7080cf03bb5e5c17741d5804a16742058105053a268c2c78a330c660bb40e4d18521c20abc8f4410381b216842c786b5146e040c20581dc8207271401c851706ee154420a829107b20fdc92840d983aa036428b81031542243411197d11006218c4dc803927ad040e0ea80d90a2e1d5456582b3020624944a8816580725c5a081c03902060594b908899100a215448e41658b42163c2ce8597086210d435c86bb122a36fc48741038d421d5401c87bb0e46542206cc2b3007205941b382fb01b2289c550983b12a103662c7801725ba0acc0b2836705f600942ce840b020a0a7401c8103126a26d44dc964d1592030c06c41038e9e05941b381d5056600e4350837f0c461c7445288912e421c8c08181c886ff163c00b92dd02ca168435a80250b3a102c082829d258a124c1bf84190826109c338814119f9104e91291c90546455a1bfc025002e163c96e82b30b3a102c082829d258a033c0ea802902c6168435a9747298e109a17dc1d5007224944868901305224720b2c5a10b1e1ad400b81d50052058c2ce840b020a0acc96e82fb0c66109c0b28925121a1a8493390b50666455a0b2c1650b42163c35a841306fd109e0ea86291271104e2098981138226d4212c2ed0c72229ca87441386f25b721bfc1651542254450d8a2f0432053438281c70c5232ea17dc1d50bf60bea1a1c75328890bee4ae892d12f225c4463890485df461487082ad1fed0b5e31992c483ab0754159c3e707d624d2148c435036a06b428441d583aa163c2d086b503bb07742a893ba83bb145c11780250b3a041414e80390b1e140c20a8107035a5a9c31941d583aa077401c82e9132e2604ba1899e83bb07540a082f50072077455089b911aa2574b7180e31a460dc44d341dd80720774b71837706d225e447d89d903e7038c69141dd8eaa00e451388f312e207241bb80e31e6e348cb9082512e02274a0eac039276e289c4dc8a1703920ddc35087d7111e5c820e4c431086a1ae435d96aa8337526494941658ea21d3c5174131886210d40b481671279042631e8d9c820f00e44f485a4820700e470094fd044a240206bc21f0ea65f5201cc0390a6204c406b81030826124c21882ee820704c408381030a66042451785fd12e9042606b81310072030c2988431092611b403a809b013e3be40cd8165021223120cdcf6b0a2e0f7ca4388cc82cb035c09881650bfa3dacc2f4165820e0dfc08140d78262041c081819b0a6a14c401c81c901ae10940b281d50a2e559c48241d5820e040c29a8921097a08acb648867100a51440f940d78926035a0cdc1311446247408381030072030c0f982191456066c3ea41c98a6614d4492416593fa5e4448941318bee17ec083810312e214cc4bc41078a6210d40e4977700721684014858f0d6a608c28441039282282c10f8107020a264428b8039086210cc5098131020603cc3f18493188627dc1768629097a1982081c1070a2e282c0988a130ea6250410f8105132200e406185a10b1e16742cb88eb01a6548c2498a0d0a3a281c3b389f7038e4f9425f891503ba063408141318072009400b80cf078a041c0828991084a27dc06e85171282282c10f8563007214c42d0858f0b3a165c218849308da026c48a85391422281cba281c7136251e44e641078072030c4d88291142225041bb875b1262071c503403993d200e202dd5d7087100e602d8039020e14cc29a84d90a3a17dc2fd8a03124a5f8447d896d12a1041e01c805b0a6210c421984d9093211b42fb8623144e28ac29b874f123a026c4a48a172a2623ca01cc10700b6159c01c82ff0a6210c42198a230a6614d4517892127b228cc4a68a1913ae1d4c10f81c70e0a0ffc0b58131093211b4311809b11ee05940ea978682cb1c1410f85350a66142c2988557283a041428b83c50e4e1afa098c21f0976136c26696a511ee2804a11885a820f0acc0838491004a167414e92c4820f04c4159899700b600e417f84330932041c08c809d12e1041e31181650a6210c421988f305e6034c2368075020e13044fe84b30962081410587410e7e0b5c439865d0ea228aa16bca1701a60bcc20081650ace1f349ba82d7051209441e1836513c2274c38486bd0f6625c42fe978e820f197c43e878d020e086c4a442b38262016c2989773020a27f41598427068623cc17d878f00ea3312213c91d0a6e289c209c5fd12e10d0e116937285670acc26d88f2856712ec082875f07f65dcc4fe81650ace089c17d80d50cc621f4439882d2cf6516c289851525ca1dd42ad8a1682cb18dc31c89fd2ee6265a098c05b00720bfc21985330a6a04c40b2822926de130c42d82b319b2188c24c95bd0c722edc1a184132ee624fa1a1d4c90c720d0c209977313f1104e266898c868718e431a872f0e4a159c29884310866071c2e585110eea034425c8a05131a155c08242b385f60bcc082851712123dac4cf41658eba14d42998567086210cc46088fb27b2236447f88c511de0ffc0b586bd043e1c140e3816511ce13340eac4b30962034431a854a82cb1d7425e8637056504c602d85350a6210c4219842509b611b424c809b0c46244c0f9821f0cb5016e298805b2eee072409889511202) (ReplayFast.packedGroup 6 0xb5c0f094c712e50f36121823f04820ef41dd873d2f050b5e2c8859f03c2531c31982310b46090c120956716c2108c39986b5077a0f3416b8233086626f216bc5910b3e0784a638633146208ce014823d04820bb45ac41e189c608cc16b842103c224da119c2d70a1e509c271849f046626f224fc50f0b46090c11e85910632256435a42338ea200a431c88d3136e034c11484c3083e1d94550823316c2242a119c373046600a4200824304820ef41dd849f1365143e16b84e3071e0e442c885a30d6a143a219c243004e08f400a816308661a846c7894f12460534827450f8a1e24cc0f0c3eb03c1143e1218027047a00540b1910503c1138e4e1895307ca0782210c243047e0e0c1af835d0e6a07ec210449f8dfe070c2b293cc85af0b5c0f04413848608fcb9e42d792f60fac49541e1804600540678412805300a401180152fe6033c01481e1047a16442cf824105ad0f361e689a907aa270a1e6c3e7079a278a23dc243047e3b642d185910b3e16649e489f11235111639b841183fa4cea1d3c23d0046090400a979c84675c6c42f87e110ce216c2b183ff2e561aeca1c95a513520e9c3d941e1847e0904992416b82d623c20efc4c3098227ea0b5c4bd11c903267ff805f855a43aa014c99502d6261c49781df13421d544c981c700be233c38280c903c216442cf82330c4618cc38c8cbb00521374455811912ae201404c8411031e241a119c0c9047a090496240c9819207860b5898704562652064c9a113261c142b2816b130e1d54061844503be0fec121823d004608cc120801508f618943158629133224bc1f980cf038e0324a7283a303c2372c15482bb0f4a1e843d189572192224442787fd0bf21234a128411133a135cae686db0dae262c31d8c7288f705ac4c387550186077c7b2892e888b077c11e82410293104c24b8b59088a0a8c0a44445847a090421ac4a92245104e11e824108261054218cfcf054e433220ac2a305723f9a209c23d048254c20efc16b130e0f644bf40c982d6261c10e84130ffa21c440187f90f521ffc3f0841507c608fc0e387050fae4e5c06481df0aba2674483832b09c22e842a6898329ea263a20ac16b130e08fc1ba837706d2241c4ce8ba11305104e0b5898707ba090c11f888b2a7e0d9c1b489072792260a0b5c97f082a260c209899d02d626140f789a0882710544c18413120e10c41b5897e8863255cab388cf0bf2266417c8391082a260c0b58985048654144bf4415882a090c11f842786be0d7439a8dea8827090c11f84132e7a260a209cf6b082605ac4c285a3048608f4120899d084e25fc180836d246a465c87a937d055e48ca209c413125d10561c1895688272684013801508261054483816302d62614218839112ad10c6121823f13e2260c4bf836b0602053484344159ed6104e4ce86a112fd05ae1218241125e168c2c8897f02d60eec1de89a103f20814104873307d2108420a843108661ad42098393029a241a219c243047a35648924413848609040b583bb03f20ef4399842113421054497897f07d2104c4c9443188060054b768427871e255a20ac92f12fe0fa41218027047a0054350899d0726241c0b1814d1b1e413a0b5c97f048609044978993038e009c11e8015078a26840b5890702c654440a687a91152105434c82b3132a1d4ca8782a9055e412220ac993125e104e06b899482d725fc4ca89a1078a24bc4c984130d321a844ce8553072605ac20a441393421d4c497821f13261c141e281c71c02104c06b8dcb0a6226740a380c70726233c04d81bc8827264c10f85a30b221b543ac8533131e109c1e289a10d6a5f540a38412884f25fc4c985a3048608f42c889a10d6a0fa491d9125064e5f520b5c7e50f56090c11f82410eca26ac4f886fd077a260c35b86c5078a263c4bf8cef02d6543220ac9930e0a1d4c10f88671156215c23c93550e2e21ec2988699082a26749cb897e882b11bc25d89930aca090c11f82410eca26ac4f886fd0786260c35b8741040a0ffc39887c7093e262a209c531048608fc76c89830a1213844c9892f13421c140e3821f0aba215c42787ab100a227c2098987082a25fc3a9821f048608f41f493972a220784b3a87190e2e2674163890706560e4c87a44158ea625fc1f49675066e1c5a209cf9b06d225fa1e7c5390e050dfe18383c285f729f453b853314f10bbe2ea827d27490a461df83bb0c3a58da012c22b097a18dc012406b802e2894116946b037201ac06f951c848f151404041d5abbe20fcac44131965a18a45984107999a0f3c1eb8c8a820b087410d88dc8073062c0c78f8e804b1d7c9bb401783aa005c36a8039048e27a409886530b1e00942ce86330522041417b8107053e43bc91091d5058a0eb48fb4291807227a4012859d053a1692098c13112ea17dc00b41d58a9e005a0b2cf591d1904c62fe801682131b1c1b14103806a35ca06cc401021100a63a983e127ae506ca87401f88ce19c200bc0d9138a28dc081892906f2005c28b875b02ca255200bc58f002e4b7406c89c5146e040c49483790b421ad4014801f004a16742cb840b020a0a740ea82ef07060c4c139871b052204c4159814d12a90ace8239069065241ca098c40b020a268c0988039143e15944aa83e5029a390415682b285df03644be42b3880200e4219843520aa))) (q (ReplayFast.packedGroup 6 0xb545aa8533169d0b5629a8cea847b339c5a885f719e5089e07480ed0fad078609b982283bf04a427441058a4e05dc29440dd8b721bccb2a40158e320052011c0c72a4900564ad871901ba0784082801d0046005426981df0142089c31582d7119203ec06785a2844f1c6430541df8e32182c38c896f0e321dcc082822712ee0b540ef822f2676090c11e841312f61a84879922303623b4a209c71901ba0784269864305aa19c42998969091631e2113c77302920f14121823f1db24f24209817106ce0d9435b822711ba1c2447c4227847e090c0b883650d6e4f241b384131db21dcc38c8149078a25844b7897712d2089c5d542d58ee61c640f08105048608fc39a876705aa53bc0ef4789a9b20d923b9c5f703c11c662fd81e08d3b0cfc843463d8d8a1bf2315c243047a18968e8921b065243aa2d1c243047a0eee7e48ff5065240121d3d2050652473a0efc3992592077a16bc243047a0aca0efc243047a05ae8f590e10652472a082c02902d60414175802905da23d2082c16b020a17e4305416b82d6077a0f0c5910b3e18cc1d341df83be03742c8859f0c6613341dd41df83be168c2c885fd0d69077e0b589731192130c4b7416b8bee04162d185910d69037606e810502d607842fd80dd03be0412159cf692a163e020f0c9ff097e28820efc96f097e2592082c8d31186041447e816b11ea00a42d18243004e08f42c8823f0482005446485f92afa23e435a88bf02c61a840a6862520ca0aca082c8dd11fa23940a483c50052230c08281e105ae23b43fd86a503be4d920b5c16b01b91896121823d029a052e84290750652412206ec0dd0052052c4a380c7043652a450a8a290f12071c0a8c7a31959052e0118015019e00a406e8149078a08f4120822902960bac4a18953122255220a5c2290052052c06394a90f162184b528a1c829708a40a483c50052031c3d394a881bb05241e280290802230c47288b911e2087c2b480dd0c7a23b40e388fd11a65a943a995490e0a31aca7d885b0abe5cd431586250f661a7438c847102a2052c2e4877285ab00a41669726819303248c741df8f9a0ad416a416b83be05aa46bc5b70c652356037968891a317c42f385a6919f02fc30f829c919b449419590f6918b03b401548c18786085416c94068abf071c10f855e8d931304aff45278a4e5404364831290a31c1422684490b8a1274435885128b122f6000800902b122ee09484ea91671ce439b82510792085495781710f1e5a4c13948b18e0a1ecc42d93549157175411f8726915318742d348a7806235b244fc5d718b9223e9738e94910f0f9c9cb4017802e5c3a439c01729f121a600b8dd290af005caed46b3802e1aca42ac0171b3d20c600b8830907f005caa846c3802e1b0a416c017261520a600b8adc8fff005c66843a9802e0ea22aac0170aa91fbe00b8c548c97005c32547d1802e1f423f4c0172d1d1f9600b968a8fc7005cab647d7802e54723eac01726591f3e00b93928f93005ca9e47bd802e53b2044c01701111eee00b88b08f6f005c9e547ab802e4b2a3d2c01725d51e7600b92d88f1f005c96b402b802e00aa2d3c0170b4d1e36546975c8f0f1e1c1518fea8f0f43541538fd68e3b1c749604779aad62a823bad6a301811d7e7d9833f1fe51d6eab28fde8e5f005c048913102351c9e00b93070c3a1aca391c2db1fb91c7615c82bb20851c6e99990de8e33090c11e823f067e42ea384c8e911e208ac5d5470388525aa401d94348e0316b445a46ff93a2272c25e89d48dbb090c11f95a28a3b087c28e45178b1a145a0d3c5ad034d1b5e1e291048d7f08bcb3846a587c6539233ec5492b69144e38085128a23168c288466387ee05221bfc1cb06fd15162a2966a8cc31d94bb0465d8ece4c7a041c16f010519361158e848c771d84a50460bad5a00a2304c0b52a29120632384808b97028c6e645a1814639e22cec0a31dc916660518d528b2f028c71b458f81463ad22c2c0a31c1515760518d8a8ab7028c791455981463c3a2abc0a31e35154e0518f1e8a97005c166802927b901662b280588a3b1d4c65845178b2a235a28ac36d1051079611181e48a2718644dd45118d962b32287c2430c99094e1b6825289c70fa4c1d43d38ea60f4a24fc7532ab910ce31b948e88430facbb8440f8432328a039c0ed00e50f361b7958084b3168c2c88258877708f4120838ba2ce43aa169c0e50f8d0b467f182ab1f9108ce3ac88b283c300a417482eb11b9052612081e1047a05220f0c23303c20f841f5893a846707844f9823307be254a119c97b0052168c121823d0b2209044e182d113c60a2c8cc90cd06020ca44ed91b104661ad2168c02903c227cc1748241230e0e2c1b381e113e600a4174824304820eec4a9821d081e1fec4018a1d0aca0f344ed81c3077a1bfc200823f05a20e5451a875b0d761ecc169916285a307844f98953043a270c0148401004e08fc00a892702c6059c0a681f705a2418a1c5c02903c227cc17482430482108414589e307760f3450e81c313b6254c2b2821d13860da41c58803081d10860f089f3048608fc120915b2332466c1a389db04664f2451a837b124d0e2e0148401048608fc1208369244e45d48cd834905a207da16bc7552a8a52d44614233848608fc1c589f083c30b5c2c8859f03c2531c319823285af) (q (ReplayFast.packedGroup 6 0x37d417f84651d621434aaf880f10924e4429d814d08d217dc5d78eb685ff16d46a288c9293e203c42493912ae258f2125c5fd25e90406080832706560bfc06b8213041e0804104874304960d847628df50b82140475d87a71c5609dcae788648f4f035cb408d4509f63ae402a87a712163ac23d3c0d72d023514af58d7d122a3abc22f800f1d6e57f407d89bf1d7d092e0809615064e051c17f878b0a0213ec3d38e111c06092c6b8892908ca3814b318817101e3962494cd710de614040a38213041e15ac1008d31037206346f6811501f2249e5268a490a662942125ce03007e13ec70884971c3216b421f8809102620d43c296631c0a119448a8d3100a2229a080c0d7020236f4b0a8da7049635ac6da849705763762125c2b91b69040606b824b124e035c283824b126a13f4a688e112c4204046b889391c0616c401d893b122a24a4702493b801e53ca49cd4d11ae213f47088181035a34c40178e0328ee202440988350f0a598cb0d8e0500aa117c03c80fb1c190406a6884971c3216ac0808181035a380c69884fd1c2200d4a3b8809102620d43c296631d66586a080c4fd1c22608c00d8e03122a38140809662926b3b14a688e1e925336dcb31424b8652141c4948507092e3d1415d8e8a81af24d427d80d70b765a041258d3d1cf610bc49c8e610d16141c6da832f006204a449e8e691aee053c3788e81127e0d9c107874306c6388c188823700aa38941d6877b1c86392249cc24b126a0c742838db484971ce41008367267624d406b96810426083c3a18939036e24f408a824b06c22cec37889411baa34ac6b5893b032603e41b48a409283083c1b3874306c224d406b9681063a24c46a080f9031629041b48a448497035c2dd824b127f09dc124424b926a1a2c10080d72d0224e41078367036e1ce499d85bb0e860d8c59d8313002617f4125493d926a57ac06b493b9a5608041078367036e1ce499d82130ad635ac08a80f9157a2ae455b8a450de214d446c49398a0e24d61b38743041e24d4128836301ae16ecb40873904024bd4a5e81b7267617f459d493581ae16ec97a94bd04ee391419b8daa9223140c0df490f801e09ba44ace110a1a586a06bc0d71276140c06b893b1222387c44a961b09fa38444878367041e1ce42b582010e8624d437e850d0db6306c49c81bf1a62064c5ad4939808a027cb14491181ae24ec48784fd112a0d9c39c856b04020cd47998e452c22140c49a850d1df616d4020843f1026203c3c288491cae35940229629030214fc1bb827d26762ffa487c90f12223a9a06bc501112a16e427d8367041e15ac100874312720d8406b8147066606ec70a8e112c36063c49f40d781ae141c6d340d78ad615b41b38743041e24e41b193df09f61a64196893d0a0e37546e88dc90a1a305c60e8c1501ae2dd249ec3670e86083c49c83610b7217f4b2a4939912a16e427d8367041e15ac100856d0a0e06ec49c93df05de25046ea8dd11b4e3724695831b0a1a064c49e8db892832254283893905de0d9c100820f037616e427d856b06660c7470a8e112c3637c4464893f8a1a24f6b2a85fd15fd24e66d583331bc122561b3820f0e8609441b18939127613ec49e889506660c6c6ea8dd11b721a2c189801b1b8e24542da80411b9215d4479489586ce1d0c107825106c624e449e893b09f638547088da7031e0c746f8868b0626006c2dc89152caa381436a8894927b140449dc93b1c3e0cdc6d3493b86660cd46ee49398a060d9c3a185070e7224d437e83670e86083c12883630a0e243c27e89391c22387c36d893b06ce1ce410095e29277083c1008181037e1194702889591e622549c84939866a0cb47538edb2a060eb472e893785463a2a49acf3f066a3852498d5eb1af124be19593e6925b049c18e8158924b3b144928ddc925716ec13b824c9253368415c8e8a924f385c6fa4921a626202408f8127124124960c58d649247062cafd49218cf65adc2d893132bf6203c1b99594923b5a04701491b923600fc01a8d2a9237371c0188d4c923338447528da6922b15ac2b6890c90cb17544324913807e5772488c3351be1243e18f831b1c3d24362e9845a9217143447995af2b2524262da831b292d2366109820f0402082446c49079d2e0c9c6e34905808a058a480cd650652350247fc4d908d923e62da832711f2350474d80572e0a398247ed4991df523ee1a7839c91f337241938e9891ef00fc78148f59ab634d46ab88f38a1a4c8a478c50d262d23be74a8e3a91db15aca0248eb8ada32423d1c56b0f164d743d18dd091d33b8cafb8e4e91cf16cc194949691c319e433d88e11c21239630286071c1257dc6f248e1abca37c246ec31300264b7246ccebb1ab6062c6ea48d38bd6169a464c18d031e3512461d2e30cbd22fe06a86370c524eba45ccd991c2a0ae4740485b9d3a143474c47fb8df60e823e6c2b51bc91f0e76a8e1506763cfa3d3cea1064e38523d1cf33067e38423c5c78b1bba369c1948db88f1759a475383271c3d1dce2348ee68e3330ac3508c288d7b19e433d8eeb2bca3a5a315c0e509aa5182290c6bd29ea18ac29086830f863a52384c22318dd18ae35e97ae8c17312c19f8c348b4718bc31885a68a4f004400c80bd014206cca1b4413808653a216bc4030ece1a4216ac3672356224a11ec23d0bee) (ReplayFast.packedGroup 6 0x24ec08089151c090406006825700d624ec08089151d320784b148d8700220b1c1568f091c1e3942006c06b0a3e1e9c06b825704960404095800d1d3a1e8c6ab893b03c258a40198eeb1b260044aaf8809126a1f0447782cd055a594c72a409381ae359419f8d2a801b00342e088f30f4e147c035812b0126092c080819112760a3e74b89351c65064600685c10f4e147c035812b0126055606b8efb067e371a096c3411b9d024e06b850911e6092c0808147127605540498d41126a23d2049c50d0082557c40488350cf213a40048449025a1394407884910da204c3c288f30b6a095c1e2824b02020a3c0c88479126a09ec68e80930daa23b2049c44d0b9217142b0809288f311342e485c50ac2346c23c80938a761a9c38287530f66214404944798ad61a84340428f8a1a15ac5ab8aeb00f24e4425f86d92e69055606b824b02023a9c49a8e44801b04ac035851f0eda20240068cb308f1003640d8849102e207c3c2879b0b8214340958235085601ac28f80d70ad615b43c5828f1bba3594094818d0062055402b800d09d2139c5ab8b4f00f24e44238867f097e1d642af428f9036205c286825704961d1c109833f0b6619e469584e902420a3c6d5834f04f60c3cb22939a851f015c40f8777103a08d421585cd0f5a096c30082cd051e5f0c6d74479903e1ddc40e82350856035c12b824b020224ec77d8d4d1d2e16cc33c8057126a38cc2e687ad04b61804166828f2f86393a095ce030b82147c69887a71c2214340808df101ae387c470806b049651dc404876d106a23cc0ef8de11b4e24ec49a406b8b82147c3d380d7030201ac09585c31c3e38447018d310b6200d421f88091026203c3b688350f0a212447984788b87083c10081b903021c5c6a68eeb00ae00cc2e19713103d170e286825704961d1c10988f3089a38cc2e1834f04f609b4b2295028e2f16d4020820f040206e421f88090eda095c125874704261c5c47a834f2a064b3c1d6859504f64ba413647178b6a010421f88130f0a0604ae4412b8a3e01ac22081810b821e9c06b81010ac23a9c6f88d1d1d3a240474b885b0cf200cc02b94771012204c407876d106a1e14424812a80d7147c0c080d702021c5c3ee806b12023a5cab8886e8fbb3bec6b295712c2101ae12181810fba3b7c10782010372245422f801900d64c64452d60f1b051f762d9824b0fba2294ab88915126a38d2452c9151a9d1f76020843f10261e1412b80190fba229469382ad058e34dc7078d5e914b0144020807c8fbb0144020849700fa357c15d8d3c8e2f147c0c080d71c3e380c6988d672c35170628f8e150b8206046ad8eef0e2e55c471e47179dde356c01997152abd17060808ea10b82375409b98231171147e38b851f01ae092c3ee878b1b4e11944858dc91b5601742e68dc700825c1caaf47dd8f4e035c1258101008a06b40b1962902423a9c6f88e9d1d2e19e42d996668e2f1e9c12581010e2e01140d696291d42119442d47178a3e375406b87a30a1a11946e4434181ae0d0228fc0d70a3d170606b8f3f067e385228fc1470f4e14221a0cf27067e383206bc24b01ba1a6408080d704ae0f142e083410fba229428f850704961404109820f040237c475089312b1657ac0dc8d411cc204540c680f914a6292c52687050ea61c5a47cc5bd2c19170612580dd0b8204046bc82b91cc1170628f850704961404080856b0ada124c06e85c11a823a84483818d11f255c471345c18a3e00f4283824b0a0213ec08086f30b72119406e86b51d323a7475089072cbe19cc28685b51d81147e283824b020203746dc425784ae092c2e0851f01ba592a28fc2570a0e147c232824b08d617043d381011b4e37546e48dd11b72371c02085b5087e20243b688f3121636aa28fc2570b82092c080851f01ba37c228fc2570a0e24fc298824b04ae1bcc3a38213041e1ce42b58201037250142fd827b08460b9c28f8e69067236d249fc2570a02141c76a83391ba924f62808eee84af095c2e08e1f1db61f0e15b8e8a84af17043e18dfd067e370412b85031da9095e3e181011d2617046fe833f1b82092c49e82569217019449a42578f863b243e18d47121617046fe85b3049651dc404876d04ae09ec7178e6911e60154b828ecd08be3b3a12bc7c30b8237f46a3947710121f042d981011d26092c49f8345069e38bc02a82572baa0bac734493f8f86351ca3b88130f0a24fc0c09605049524fe2e08dfd006615ac2b689391c5e4f7cae48ecc927300cc75947c38b820cec701833d1b4e04046f8824b127e20243b689391bc209ec2ea834f126a4e9400787c2927f04046f8824b28ee34c449ec045035a58a249cc5c106760cf449c890b127e1f0c232893c927f003c48a893d91e6381249cd6211b4d24d613d8e908f870cec2e0890b1c060cf46d381011be21e9c28187c32c5224a66989477101e21244098785101220d43b6803503023acc23ccd190cf21584b0d889500ae04ae9c884e9089214f403c86d9025604b406a84bf0452504423c490b8b821e9c7088f3306763b423d3c4e109f613f43d145c1ac2a092e06b824b1d8a1704755833b067a37d470b8dbc8b831ce4100933b07ed0bfe010829e8497035c0808e8f0b72595406b856b02023a3c9ae8eb90a0e36f41048213041e08042808ebb0ada1b54757803f0496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c221853a825b01ac09685f708ca11a476f8ee702b60554006856b0ada2c9429a8c8c82b701ac006856d0136055447596c7152d04b6035800d08ca11a476f8ee702aa04b40acc00d0ad615b46464155893a3b8cafb848b091a393c77a82b51b05045e2e6858680bb24f402e8d83091a3b8c27d8eeb00d600342b5856d08ca3b7c2868c8d093a1dca02ec4fb1dd601ac006856b0a0e24f46e3805d02aa11943798edf1d5e143408b415580ba24f400696351541045e0c78b2680bb13ec77585071b8e04a401b8501022e10bc035800d041e08040c081bb02b2562c3c98e03106a08d43b58051127a13ec775806b08ca3b7cb31805d051d045e05480a711d10406235806b860a055408b810100d60034a4c85031b8e3bec0c5815a82ab01ac00681550202045c035800d0326526477d815b820201ac00694990b6655cc3dc80572c250556a4c8eee822f01ac0069499127a13ec080806b006600342839499001a3bac08b8dc70f021e5c6b041179c42395cb09406b80d605546d3850700d6045c6988e150202003470f88e10db6056a0aac11700d634c470a814702aa13ecaf282091c3d05560358d310202045c70a81931c0600c40a3800d1c22246409493f32c561e4c2bd88952cc9045e03581170a06369a08bc06b1a620404006818b0a02387c27a8e03260a3842080c06b02aa380c03581551a62060c0808d7108c2381402b85031b4e10a40178d19001a084c100856d0a0213d470f8e110b62238497d812927e63d044048813101e394c0c488350f3621b46f281df09d64c3c8dc95f708ce071c382874f1c12383408b80a9094a03ec471876a88e303ec45a415582562294080c10100d60552226c0d71be105560aa84931c190556095815482030404246806b1c1212340958ee2820301ac0808e031cde0aec24b8ef4820301ac0068101293234c2080c06b0202060c226847101fe04ac6f644718df61184298856b0ada04ac7028057093a2b045618ac5092e1ae43ac86e31c32225c3808863044a15c2226c4bb2c65060e0c1806b1c2a04ac777418383060c166a6806b025634c212bc6830609060e080818304ae01ac006820f0ad60804550956b030206e40a384fd0a0e387c79987dd088214342368c9719322e4c3e184bb0eb2071cb9a42578202060c0068aa10ad655ac10782010372095c2d981810f7211c42268be088e3003413d94991c651136006810103060d06550853317c9095e27e814700d606444948e02849b11b42e985fe841337c46d38e03031a035a0eac58d0bfd064670884fd1b4d060e36a800d0de6060c01981910b6604ac35e95968323003447e418380d6003470f88e102b74b34701415589263b9a096c533154104ae0069498820301ac6fa800d29323aba035c12b2c2a04040358ec50426083c100820909fa579427a8dbd1d1e3aec75788c901ad04ae09687432c2a1ce4080806b1d7204ac0c8412dac2a01ac75c812b0ad604b41048213041e080475d800d2ad504ae080961500d63b1433c800d0a063abc6de891b0b624e3497d81291012203c21e883510da077c356874f025611040ea412b801a0404b0a806b1d8a19e475785b11a8a140c48d92fb101e21b43568dbd0252204c3cd815b101220d445d938d0e9e071c0ef86b9087a060c0c4880b105e3ac42988d1f0ac2119c3718eb7112e218c0fb857101ee128c263406b849a153c126812d02aa58543a3820f0e7208043a185bb08ce01ac9d9933b0ce2224c9e1836280d7040412684f50a0604ac096825700d600341098201022e56340068d6b1b063684aa5892284af00346e78f271e3a4c14773412b849a140c03581012c2a062c4928dc708c216c46e480572baa119c0958dce849b0554b0a85bb04ae0d0412688d886830554096800d15ed095eb0a8101025a05543a187390dfa23b20c8c6fd001a2a82035c1011aca0554b0a800d04261ce4100856d032213d4281891b1a9a355c69585b1025219e499d8467087a01ac08e8d5506f629cc601824b897e2ff20c8c7432c2a1ce408086fd001a3594acd8d5a82ab585439c8201267604b40809615041e1ce43a181910dfa05520c8c54f025a5854107874302ab2c7c13b8362825b5854107820112224eb2080c4fb2c2a00342808507020235146958d4d1aae425c6ad41018a02141c48d84fb2c2a0034109820f040208240808eb91d5e3aec6de88c92bf104062808507123613ec0808dd11dd63cb40968e212b8258fa096c78521110406280850712365854100820f03760034080812d00aa58ac6ea88d90252350a096d6150402083c28385010376246c080812d085e00346ea88d91c7a04a421e805702b215f42bd85770b5a1e4c79c876d106a1dac245844b117611c478b412d8402083c283850103760404006856b0ada064c0968dab27be37242868b26825b003484b41018a0e00346e3893d031635843ca877d108e3884b0996352721035e2d8892e812718bc338406b801a35349c68d64801b092cb0a800d0a06003423580931bda34c4035805701ae387c70185b12baa03fc07c8e0d092635c2049c101001a0cfc0aa85b308d601ac049805708ce04b4b828db4825703fc6da410181ae1e2c12b89371cba0eb41fa406b801a0404230806a820300342308e0480d7035c6e4833f1e19003600687a701ae1422006c00d00d6) (ReplayFast.packedGroup 6 0x10c04c80850aaa0a4414b8b1e91932324466889e91ab003c024954304e5233644d80b5057e0adc206931920ba0cbc54a82eb186d232644d80b5057e0adc44f95752632546c82e8f75065e062c51f82eb1615230653694272dad22ee44f840d1a5e5ae244fc89f056e0a9415f82bd2196444ca978fcc9173137cba848ab96e60ba45b748a9af965f24be748a589ba16ecc20489fa20e0a8c15d82b92336494ca979012912b071c3828dca8f87087ca7d86591ec91c6e3e1871a91030ccc19b90f290df0ccc8754867a53e451c15d921687fb2a841fe8b0a852f0c1c14b802a90b743cc95f922490a33404425cca9243110965858131166210945944847a1d63ffc16191f2903b0bd417c8c86903707fc108811a900b17942d147eb86660cdc8aa47dd8e6a1d0433847d5827605fa3e6cb85171a589a1b7ccd306de33023e1c33f1da51ef6661920a8f735a04a9581dc8f5b1a8c3d647b3840a4be23d6d55323d11e9e065802a8e8b1d1439d86fc81531acc05440938c7e024a1c5d1bd07151e1ea4180c30f0e43ac156918e8f4b0cfc85147a3851e0c4a3cbc61b09051e568779081064e47523c5c4030ece0b7a3bec339067642123bbd093067e0c9c9264773a1c20cbc824474b827a00aa3a3c18b1efd05d60ba81448e8707f4a484739880e05c4080472b9f4e03ec9404727af0223348274717906205ea374d3b50c2a126235ec1c70ea20faca87945728491a9e1d6931a8d2301b403481008bb312f4526414382861a546f1437d80fe0df43f5878084f3448c13c8327121648e213cc129007e10fc404811f087a060413c8345069e0c0c91c43b98b6a597213cd123028e58ec2ec859500ca09e41358ed70d225d1c193839d0dde48e429782011bc60ee4009944f01411a46936949922451a3e19596b68ae715cc9bd92fa8d030114035467f8baa0bbc33587c90b4e1b2c08b40ef81de3d7a2e4c5390eb25274980954686ab100c1ab8355098e171605e81008b87044c11c45c188065d6c182828f115115fe2bf85c10326063482645c19eda063c7ad457fa0e23dca2bed2c917b6561c550400d801a230216bc00d05ad15b600688d488270034209456b801a22aa2b0c00d113d149e00685268abf0034393452f801a5a1a28fc00d298913ae0068c9489d30034b9844c7801a5bc2253c00d1e55129600686e883d300340f444a3801a3a8a23cc00d0a5d1136006966c88870034b3f40b3801a02ca217c00d0d2110b60068ebc885700349564421801a533a182c00d2d750676006819c85bf0034b4c428f801a1a3a11cc00d0fa904f6006813c842b00343de4213801a53aa107c00d2981018e00680628413003416f4201801a4e8a0efc00d26c5069e0069306832300349884189801a4ca20aac00d25dd04d600687a48257003409a4117801a1d2a080c00d042902a636186fc80d70034b764067893a015c39584c880bb003430c872680b31654346836515a6519a006c06b00ba05540068465025601640338e05034e3824afb87cc80b304ac0358117020204ac0358059001a119402e81550076122c0338e051c2a064470484390a1a02a424e88090eda2054223857f0859056636d938c822f5a0470c400d822e04ac02c805d00d600342d685b10312369c0ac8dd8831301ac0c48283276650347a24189892e3862006c06b08ca1234021805902aa0174006874703120bbc0ad834503be38147048da7032210dc24e8809023e205418193211be2379409b80b5107d077e035827d26990626035846503be06240338e0483bf019c6f04189891a019c0aa805d1c1210dc0c1d31d2c49045e035812b2d0235c202cc059100e017202cc05900d6045cb4088130f3620243b6812b00ba00fc0a3806b001a387c27d8e11123206040c1846b1c29060e03584651c0a15aca0288f304fa378208bc05910261e6c095805d007e00340338e1f09f61bc43798e111c2a35846fa4067ad0201aa02cc06b2d0204ac033805900ba16c4404842900d623840c18e1911ca062413e8de1046e045a0c4c06b08d6003402e812b11c23d0436a86990ad6515470a8e11280a57940c0844c83070034095876d02aa01ac2b6848b1c121274b128de104fa2f7a033c06700d501660808d2100ba1a64407886d1026202408f803f001a3c14a2a8f012bca3a6433d80d700b256c47a0415985064eca0aac15500d604042348f20825704ac02e415580d611a40ac81550a1a3c740ac815500ba003427d84fd2bca3c9c74d8dcf0cf6035c29b8f4082b301ac2328efd08d201aa0aac15902aa01ac3a3821308d23c440c195f725d2056a0c1c05d02b205547888e39091612349918f251b1a1db4404843a82b7019413e945e82ab0554035800d0ad62a840c1956a82ab129c035800d0ad605540ad8183813e2f820adc531001a1ce42b585610e86326459382251726327c0e396a510ce2014ad28c7102b61bf42fb86990842326a0adc00d0ad60d9c1c38fc519010556006856b192d04b62618c0c80bb01ac02e846b1ddd0176035805d011604b448a8ede825b04b403584691dce1274771848b091a3bd46c182c7123904b6096800d0ada323a02ec12d001a15b4647806b0ee601ac02e8edf00cf019c48a405d825a127477195f70916393c77a856b001a017477d86bd047216ac303956b08561aac44088850b0e)) (q (ReplayFast.packedGroup 6 0x448c2f2975109523dbc089827b217e015445cc0f311711fde03385e52ea2528ca9784a9059e0a947b380f30226433cba8827b2a5e42dc02a88c8859f019c2f294a32a5e044c13d80f309523dbc85f90cd059e17e688b825b80aa00d403d877b0f0a1f04409825b0aee22222f2c79f0bf217dc3b38141289617e42fb81410f3e019c2f2849708611796a5f81f90c2a179425c93f48bf31e7c254806702265b5c13d85fd16c21e342fc87f7057e3dd48628055225e00d4470914908ce117c8a9913911ea0bac17c8c630a722c6247ac05500f62b5c3bd82ed22f9238607f88c9806a579a3fbc5f92dae044c13d84a900ce3dbc85f912300aa232488e845f222e44643fb89bf10120bac8be48c981fe22e64df91168bf35b5c2fe878d0282044c3cf8b610bea09ec25480672c1a10c424a87830bf20a9485b8f6700aa03fc0f6c6332b8607b477690dc8bf33dbc85f90cd01fe0b3c5458a89147a12f429c8a872242123c6b744a980ce044c14284a9054a0afc15e87db117217e411894c708461be478392412f8d17e603384a9057a1f6c45c809b057e11a4089828508ca11ac2fc88f52f9e042c2fb97cb2f9a14e48a988e1228d12a6089828500ce37e445c88c90462531c21186f924823c1cb5e91232c6e12a2464c0671bf222e40898285119122e6089828500ce29b4b6b88b9297e5af421881fd0a4e54aa47ec2a5057e436a47aca85013a5d42477d4a527bd2386a9780672ea23d7c24788e911820a94868849d21a5230688d849d223110c621882a5057a3f1a2fcc09d08ca019cba885f9275223a446082a5057a3f1c7eb8fd3119e233624e8fd49183019c88e8fcf22320a9c24e90cd119e446a0f6d117054a433a033c2bb056e044c03388cd11c20a141c8827b0bf6230422f849524da49cc7d291790b6a015c2e681ed01e657520f6c2a305760adc8d796370c021e340f695c3251507b62da8429046a51dca4c81ed10112306470811304f60a1403388cd05760adc45d952f24fe3e948bc803301fe230245dc2a3056e1e0c7be80ff117523860898067119a100c15d82a3056e238424a91af303a58dc2c9858b0c3a077c26c85fe91c3044c03388cd08062384a97981d2c6e164c2c5861d03be220c2ff48e180ce233415182bb056e125c8d748cd85720aec15b8415205654ac30a85b7017a0a6cb0684b98b6e05242f187670cce12e245cc0432dae35eca5f48a98462046a033c06709b6136454245f9917229b2033c2bb056e044c2fc88a900ce09ec2fd8a8501e622eca978fa522f200cc460c05500f61e144098cb324d922ee15182b711763df2033c1130bf222a415d82b714da5d4407985f72f96019c467952f24f2135c7d2927f11d21274be6927308c249b494385b50a723dfa033c65301e60aec15182b7235e1e0c7be803300ce22ee8ad8ce32349019e07985df234e123c03391a891530a8c15b828514da23bc45d45f985720aec15b8415205654ac30a80bd053622a408c8a6d0bf22a12454c2b7082a0a144778a6c913f0d3c71645f98cce15522f2c5d5029254ac30a85b7003202f414d85a7256a1c2c1df45c380860194466411391c2044c44f88c101e6170c2f28f6f1152528ca9791230bf2119c88b91210b5a064c7bf45f98b86044c47088c1115217942fd94a32a5e448c7b788cf223603cc88e8a250cb217e42309119222e00d403348a98bca238446781130b86446c4608d2f113e5d4426f84d7223a046451288e92a5e607424e8671223217dc39a84610bbe5f2c9cf83632789179647088cf0226170c88d88c11a5e0274ba8846509be135c88c911d093a23a22e1c8c11a5e2384089889f057623bc45482870bf638a4a51952f11ea0434233926d0bca535c03685c3214923d615d8fa501e628942f2846124e637dc93645e59f4a34bc9cf85e5250d22a608988e1118234bc47782bb119e227cba884df09ae046451288e92a5e49e493f849d0bee49cc230939f115123be15c82bb119e0274ba8846509be135c47488eb2a5e49e4939849d24fd23ae8129023093a409a474cbcf17f923064708113113e230447488eb1ede17d42fd85fd150a55d4b0696bd224658dc05a859b2632413c0c586b5026223b619b912491d723a446088e1012e17d42fd86f72c1a5af2474c8c111c2044c44f82bb057217d42fd960d205602d498c90a529ae49b2466d637016a164c466829891cb526481045f982263dbc697889f0bf24482470c8e1022643341538fcf0552125c89148e3851e169a470c11305760a8c8d78497082923663e483c091935d442fb97cb013611acbe788ab224122eeba885f72f96026c23597cf235a22ae29c97cc8bf34e7c2f2c1932db5103605980ce82270af415282b702263f1c15f849721b5044e2f28d2f081a044c2fc88aa822717942068d2f0226185414d952b017a05042aa88abafb20fac45545e5918210342fc88c1081a044c30a829b2a5602f40a08555829217942db866b0973083c2d3440d82260df630a88d68227044c45d88c08227226c05a82992c6e164cc0e889f056e0afc467840d0bfa23240798d2f0aaa0a1c7ba8113001e0124139905d068a0cbc0c5837c82270afc15b91411136103446680e104ca01c425c91391a7e044c1169149093a334c65a8373168523360a4802b04e6072c18382908aab02d414c96370292) (q (ReplayFast.packedGroup 6 0xadc28f932527aa1bda28fc6452d26010c0a4830d28860444087809b08ca54dc2fc8415229219c489c914108d61cd424e915302f608f220ac6452d26010c41f84090292147c3ce82ee861b191459e42b788d2046c021806702920adcb7b841501c6021cbd6802b03960524bd682e70e7e01841df830d0f9d1056033811b056e5bdca8d42b788960afc08d81ed00ce1cbc04e809b08ca54dc15b8415229244e42fc9141093a303c17b8afd17fa11ac17791532a0219849fe8c0c8e5f046c15b867f816a546a15bc44b057e0a940f682b721b5112e234811b008607b40338149223a112c89182a9219a02d433f86450ce2119423587352a6e05ec235912108ca02d4a8d809b047a57d4460467f83da19fc85f844b2246019c1668465222e5c4488c472d9d2a446233fc11b03da112c89182a9219a02d488e86590086019c204814900ca0b64015846508d60bbca8d953722324484a80810f027a57d488f88c119d117e605a95f2889707b488e811b00ce102416681490b6e119488c848f2236112c85f82b70c8a2cf4b8494430cfe3c52225c88f2c490ade2db811b0086019c13e82b708635c2431942b780ca58b40509575070a545c138411b8236136c15b411b83da5af42db82b700ce038c08d822d023210c430a84090292119423595372ea6112c15e8fd71fa60df432293d505de19fca809399119a08f2225d5370b6e18542048149223a0df432293d505de19fca809399118208f21e6d6b907be0f845be42b783da0adcb5e85b7086218541e642b783da0adc15e8fd103da0adc15e96bd0b6e10c430a8067081205242258f49006a17e4322866b0bc6169c339842d085e0a3c7ef8fd91f9616c4097832525f62024407811f10da4ffc1ea86ac889707b4b5e85b7086218540338409029217e4322866b0bf6178c225867f0b4e4e9416c8065053e0a3c36580110a4e521405045f983da5af42db960d0861179639684c8856f07b415b90bf00ce3f3c16685e508d2117c7b7911900aa03e4b6796391d2917960f68fcf223a03f415b90bf00ce0b342f285f91edd17960f68067056e42fc7e782cd08ca446488b8e950f8a204472c444b8b6e052432292f90cd61cbcb1842b783da10c4b5e86150b6e0adc1e6c66d0c650ade0f683cd1ede17940f6911d1f9e00bc07c96bd0862019c88c953700ae01ec3bd87850eda204c15b85772d52445a15bd11908960adc46045e583da5af4218806705b60b642f2848b0f8d17960f696bd086218542db81490baa169c03382db081218cc2aac4610cd617ec2178e12879b11a413e846503da3f3c88e80fd00ce54dc21896bd056e230453a42b7817e555a13cc76727c907b603382b7057607b41e6827924da45e407982cd0b6a1554ae88fa484f3019c1e682bb056e0a8c0f691af057240ac93680f304f23e942f285b508be1e0a2f2c2791f4a16d416d80e30bca12343e345e581e617943c1d6df24e5179605a8461250e01c40798149019a3dfc0158193031a494c852827b0272384a13cc5b505b6038c05a840900860194087883f047204f4852827925050f3615d82b7054607b48d782b92056019c16683cd22f21794936804108be49cc74a87c51022557a2f2d27f24da45e416685b50aaa3e9402a97048aab11944b19272879b49b405a83cd293109e6a4c82790666494a1e6c0cf2632004c852974706660c9c929965924710bf61e68aac83db019c0a481ed0c2a0bf432285551e2a16dc33585e525f21cbe102820f0bc6169a2f2c66d0cd616dc05a8f150c8a185420481490baa19fc3e485a70322083c3658195019e003c2fd82708ba7495419f90988aab019c17e864503da185415c82b7029217949ea963125f253dc149820503fa52fc2db866b0cda155410785a70ba6555c4758a7505ea2ff22f2c06705fa19140f6861505720adc20481490b6e19ac2ea85a7085a0a3c80485e48e0304dc3d145e585720adc47244a98f4a4a0220ac0b505b6038c20481490086043c397851f0f3a545c97b42fd86fa07b615182b7082a019c16681ed0ca619142fd85f7288650ac336969303fa1e0ca5f91a50b6a32cc40987d32a363df407f82fd14fa3dfc1bd81810742466a0f6c5b700ce07b4c10944e83db0adc20a82a3234a12543c182a3056e105424791a90b6a32cc404876d03da3df407f88bb2baa3dfc2ea805100ae469c23091ad0326466c13d8def2c5a4facbad92d283db0a8c15b8465234e58948ad82ef04fa1754b16866127d5044e0a488d880cf019c08984a90bca07b4a6385fb09be04640ca87f70e020a9415f90db2292233c05a82992282135c14888e9093a44e444f88e08e0317940f694c70bf6137c2fb87f72f9a12a40ca81192f9603cc03381131ede448c88e82a9219a233c05a829909ae0a4447488c108c2227c88b9121217e14e402a87008fef17940f684a909be0b3e24b811883db179407984a900ce044c3fb823108461be40f696bd059e0a9415f8f7521b658dc783827b218a570c02a91571dda44ba167c06703da5af408987f70bca08c421186f909523dbc89182a9219a58dc783827b217e015445c8f6e83db044c3fb85e50462108c37c80f30952019c2db9241059e583413d82a51ece42dc02a81ec8fef1794254806702265d4413d87f711ea0afc26d88e19eea431402a914911c244ba47ac0670fee) (ReplayFast.packedGroup 6 0x31124bac2f905da42f24b8cc41187630e4314843292db500c1e1496badc21cd4c0f836107ea0c1c3f1496997962f645b7851d17a5259e6318b8918c231a4b928b1892cb1cf41d88364905720ac15d974a92c338a40fe896092c7406c160926292c35f6c2c9842a92bf1b3c08b494588120b8c974806912892576a8b94c32cdd2566034827092af026cbb78f6b2dea02540a0811b059a00a401683ad05260eccc2a883f0f1e1a843eb814509f61c724aac6a10e390d560a0802d01c608c404882e706aa5b8439983f5001b09a4166802908120eb414983b30f3a003208dc0190235254e88a90f5065641324a8cb2d12222a821aac41706a91bbe88986ef2139253e1fb802c929b0b340148409022e0b9c36785dd04e125265378be516e22f8c3a99512918f5dbc4a396f5118e25024a3ca3b05f22c1239cc2d90e711d8e32282cd005210243b186c3022d092e1258a72928b0804138494392865cbc52a978514e5250e60482f514fd250653c82f9184d24fe1ab8116820b4c9c082493d828a00aa49bc0fd01fe3d241518f4a92631844497c70b0b4d046e007811a8d9b2d2c36685a68eef424c3bb910122a924a62cd829e8e5b32dc3968cde924f50549ef49258d2e04f4276817e92470b34014840905260ed40158117028a13bc27886d2923b513c39b96e0923751fc1e189198e1a169a48ac22f11d60fd22b0c4090ac24d4a488cb97194e5c94650444b88963d8c0c78fae920f3f047a3818f1ead227e1b6837711710f3689488fd065648cc160900685fb10d4b5783cd05fa227c45c490192020b0415249019f823d3a47ecfb70582427244fc4730a72227a47acfb7054e41aa367c6cf0d96169a475c2cd0052102414983b30f1e0402474c64105f223966288926916f22dc51f4197954e065a470c42d2f11186e30d8116913f55543ef888d187a37ea239c47305ee227a46cd25b0576442a466d26305764442377c327246507ae0f58fb105824172373c6e70dde045a464c0cd00550ae680b82b9221923069fa82e2905320a409e86969177407c15c911487f30fe47ed82a721b122e655282f9197122de17c8b2c913f0be455c488f8a5e05123afc2a305721d7a17ec02d078a0bd417b82fc903b3a7c72d96df21551fee08b83c3051e1b4a3fbcaf115421f4c17c8d151a1e138c5e147d395c22b642718a688f8b0ecc05e961e8f4b0ecc0804709805a0f1417a82f70e122ab2396c373168d148e0ff821102390f4e05c80f08097233c24c402d805a012c97a42a997f62f545bc8c2707a630ba152d09d1f3e0634931408f828a148c369404b8e5a00b40258b610b760a042fd85fd1a5e107420f814103f207ec0fe87350e660b9c1b1937f25ba0044009808f2e3a0a92047d69d053a0efc2cd831280971cb401685bb2d020a042fd85fd0282023c3cf804b05ce0b8c0fe820b297a06dc3c182bf05511e0e21a96af157a0de440e408f805a16ec047404b80964d0a2fcc5f9204d0a4605a829105311d1e26d81948e5b00b4330c27725e917e607e80f91f450afe2df960c857b1774bca42b798be1982154c2b7057e0af480e42a585520a9415e8fe4886b10d417b978a8897064c0c590b0886b291417c8b48879b1f3417c8aae86b709441e4828f06b613a42d342b7a0260b0492942a9a0260a9c8cd425b89b661020f6c5bf3082027463e81188237006c41f40678b5a2034444402d84b60aa426c82a900ce191422586710e6a197421a85fb0baa046cb498653056e07b42fc9319019e1e0c007802d04e20d141e68f6f2246445c88e80ff0b5a4dac3a3880b220e20bcb868def099243dc24d95f3118211849ef852b2242063445b84fb224917e615480670c8a112c3388735086a046cb498653056e07b40a480f3019a28943968f6f2246445c88e803526d6202c41784c9093617e4460807108c24f7c5c1802a8e5b019c22582a90cba147e2fd83cc886b07b447e84348a37052407180170c8a510c0ca820f1e290aa6154825b88960adc0f68067059a096c15f8f6f222e42fc02a85ad137e222407f8809223a1f0422f872c84b744bc7ba90c5006a096c07f914908be44e44c48e948553019c28f80e309b651ac15b934101e607b43e282a90f06146c7b79123222e16b43a3910704f61fec39791208a370adc07981ed057e3dd4897851b0e5e454a28dc1ed057e03cc15b8f7508c244e402b88c885531f14033851f09b60adc08d80cb019a03cc0f681490a363dbc88e9123222e00d49b582a90cb2202440590cd106a20bc264849b0f4a11b403893df0056142c09c8137223e564c87b47a5893611842fc88c08a370afc7ba912f006a1e943e9846d00e24f7c015850b027204dc8a791030a36564a3e9c2bf08c244e402b95d50b6214148ab47c58a3e019c07194c306fa4ba23c1c1ed20ba0afc827451f8a3e124c08d451f889607b43c182bf02360a9486d851f0ded1e9624684b48f07147c225811b03da448c15486f72199147e22582b7023607b4033800f0092147c15282bf2292436c7ba905d225e03fc397915308c244e43c195370bf11e0e8a484b52282127453083eb158d1cbe0c6880726b201fa330cabf14bd147e7b7911d222e413c89180ff0b5a22243a38809220e047c2ea827b126a09c499c90f7068a1a3c892444b892e046a15bc11b03da019c021844b057e)))) (q (q (ReplayFast.packedGroup 6 0x37c04884650c5e501438b89030a7225da10bd7cf11565f2a06cc1110cda046403a87d9103616dc04c802d04821d7c4ce86150322085c11886cf10625f3cbe597cd05aa08cc06c41e38bee0444bf081e285ef08b40888099022a5f6c97a8fdc83c713740a08111013204643ec88830ce25a040ad873503c60d8c16a86a28223136c088809905ee51ac4c7809b01be289411683490fae044404d8621845a574a17bc4970222253c7b589ba85530bdcb7d411185525fcc07184090222026401680cd0196253c11886210de61bac32c873f00c21f3c26d8349105200aa32cc409098e513a310c0e3081205041ce82e7289e0d5c26342f78a1e0bdc9e7450f95f614d45ff44258e1a1c2c4684355880602d41aa42a9805a0aa41fa42ed8b6e2662154c493005a044404c82a92ea20bb437580cb084a0334ba286fb0de608c44c785e70be20d2401581cb123607849938508884b100c1aad81d098d0bb615480991e0e58dcba8823102220e74016898f019a032c26d87ff06920bb41fa4349810e5202176d45f005625941bf42a9892e0aa2174c35307850aa626e82a9110617dc0a042a9822202640f3c5f70741078e04c83a082230264016894f080608c48d596e12b0a1cdc783811103c6038c48e82e72d260a7c2ea8f0b0f49078e04c894f0222026c8d595851e0e5b843998735005a58dc26d93ed032a03843a1945f009251b41fa850f078504464a791ab0132561478392412dc21cdc1188403269a00b408880e3123a0b9cb49829f0baa4f0c1d983ad0b72040434892f704720d544109341280a119c3bb82a515ed04464a791ab013256147839241269a58dc15181e30222119c41585a503261ed20f1c94f2b0a02648d592411e0e58dc9a696e10e6a263c0f1804308ca11ac2d2875b2809078e4a79585013246ac920934d1e0e58dc15196e10e66065441587b501a2064c0f083c3055103665e882e917fd03469a68197054626bc0c7846b0f610266a518621129e00b402480d101320e3c0718915123902663108049129e03441c780993092538c14384db0462100c9f681950fc610ac09b971e81a300b43108049129e559c0a082310806078440e8747050a09ec1c1806b3046032c0688205021a039401388050bd617d424b802d3046009c0f080d912360fd206cc02d08320d9c0f094e30186051c0a08403098e1adc4e0850308da110436f81e301b2079c1a482ed0ea22c721a4c6e316d1079e01683c503ce0bb42128b1d162a2c5c5728b1b0d421f0a0f3cb6315de2cb45b58b6916be087c35097d481b300b41e281e712a203641a48d0f0ea634520f3c02d078a0bb40f38b8b18ae31b46328219097a3d0a0f3c53918762e1c0f38c6681b3259c4a883491786342c6648cf71a2a08640e3870502ce03621a4c539177a341468882191905078e01683c510ce078c1a4854796c65df43ac8b6886930bb432c8b0d163a2c5458b8ae523023cd492583490d3d078e01683c50a8e25440f186e3178651ec66446e38eb21d3c688454785da19644b891530a8e4a920f1c1e31786606c68741e38dc6225c43187a903c62ef41128a08900b20144414747929e1884024881d03c2538c11884032dc21cd404e874730920a1c21587ff06c12076118840301c601aa37fc9070582112a310d4a3129e188404c838f30920334065882c8c43125c310460b9d3e207430585b522ad18ae2d885b51bbe455a310c02d07ea253cab3896b05020e0c0a0827b1e6e17ec31088c9005a106414283670462100c2f585f508ce18ac0ca86fe92330f0c38589188dff119c8de85310186050401686ff0762150c3fd46ff805a0f141e1870b0e1a169c01486ff123e0bb40b389512832252a4e0c5b9085a1ad2464c02d083205042018609016a131cb1b82df0b365e22310c02d07ea136c016894f0bf625ac14282812ace05041188195023a232441581970f62063406685eb0bea247c3f1947f1236169c1d8848d0c41247e01482ed123d23264a7823112d60a1408e80e1080628940598195005a559c0a0827b1e6e0e0c20c82410c12131cb1b83ad05be166c36995c7119126ee0a084dd110525ae4a7896b1926559c0a08f3705de55024b5c09d09b600b44a7823129c60a1c2018195144a047421580cd12d526e607087d68857175421549b7885a10bc28449b593460fba0aec18b02b915fe6d489b4854b15fc15d844b054926d6304981d094926c6a3f802a935f20ac151818b032d1af631486bc93531d0439b86fc90af215c3cc813c934f5b6441049a3880a045c497c189125d20f6627883d2b252016a97880507ea268638583c2933f1e940f4499daa561f1469980df0201266e1bf87e2933313a4319498786da2c323afc61d130d1d6e065817a854f5ac43af875b054e558a4cbc02d1fba1a8c1d6836b2eb625e2151c99723420a8c8894997857634b24cad52b0c2a5f6c29344ebaec613aa4c9c0432ec6104a4c8d501280925a602592c485530aa44b482ed0c522f624c7c02905da25ca4b4c02d078a0aa41768968931b10b49be459f8b3e1644319498b94e20dac51d4989829a320a4c3c3b5053511fe23f87c6879f08941e7498586f223f24c1c299053600442c592dc92f32a0c4bc4981aeca0be41768a8e92ff5ce417c82ed147925f6bd3973692eb25d4b9b9739029a5e4a4bccaad05d6) (q (ReplayFast.packedGroup 6 0xb9c07395150416102400a92c311d2098420c84c7169620c4374845f09fa14a2130c0992d5e11cc29c8434811f17ec04c81db046609eca7b828104e617ac0a082e701ce082c171802d2dfe0a142048015009e21cc14a84671a0254e41308c930832131c16f829f0a5e166c04742df805a08cc20c81db192609ec2f5814105ce03ac10582e32dfe0eb449142618bf602640ed94f70bea00540168473086a126461e93990576098214ac099002a076c119827b02820a041398285009e21cc0f585fb0bea17ac97982e7041600b4b7f8409258623a40c696e9086a106414a9697111d09ce0ed8141046609ec13982e7041607f404c80e7263215446d642a3875a0c442cd967884e700b41fa802d03b6102416f85eb0466050413d82e305ce039c263841919260c04470846108ce14c435b80992632030ca7b828505020d9c2fd83ad04e60a8c42982f91cb642ac74f90fd01fe015c4df860a85f3026401683c512220be454e430183b60b7c64985eb081200b4119814104f60b8c17380e7098e026498c85f5052a59e42cd86d30832124c11982850282076c204846d0a4a2704284429583b610240168233028209ec17184190132005414a89b70b4d0b7e2fa802d0132076c0a0823304f60b9c10582e329ee17ec00a96af08e610d461e826107da0aee14a83ad05531b3c1b242618a72026438488b9293a172444b88632e3603fc55a84bd157508ce0a081db0bf6026400a834904c208cc154827d05ce07f407384652676025c235809f0e6a05ec47492c285530d241198fdd04c2076c016828705b20aa42a881bd02c22452154c3490466076c3518261192617ec04c971c846708cc04f809907fa08ca139d53918b108ce0a081db01322cf404c81db04c2324c1a485fb2e3a0aa4139846708c22d3446c823301fe015c01a807b0f0a204c9b58cb322250a8e04c802d078a0b7c17c854684e70d242fd809903b60984649971d05520a8c14385d502825a4c98c82a5119a09cc45b88e904660f34b3c859b06221bbc15d90f514860c0417c8b3e879b17d415181db013200540168295075a169c377948b057616b422f910d01fe3dfa130c3cd013e0d2421886a3013217ecb5781db050e098444f952888630f3404f83cd01320ff60a081db2d264c649f743cd813217ec23996af0692076c21a82fd0f0614e4143846b11990bf604c825104c20bf21a4c14103b617ec04c802d0b765a0413b94bd05ce0b8c0fe820b01ce1d0c4a78c9326761cd417b971d069210c41d683fd079a22da218c5bb053e164c2cd84670dd10ff6016809903b65a0413b894f05ee17ec64985bb297a050417387432e3a0b8c10581fd26761cd41a4853111fa1d3416683f50fee150c1d183ad07fa059c456949d112e223442187df2872049c1e680990a42326c17c8a9887fb0ff41e6c50107990ff604c8a9105f231d21a4c099005a04444b188b711d214ac35384fb079909ce04c8b3905f229020edc5fd03b60a14b4085fb069209cc3514349813217ec0ed82852d02010c37b82a304e7027c0f4c0990f1a0ff44bf41db813217ec5428403005a076c1c88f6b12fe07a413992f31fba1a8c3af8193258612944be8997095509ce0f485fb01322a140ed8f6b12fe556c0fd85f3072209dca5e810912f225f44ba836b11f907a62fd8099150a076c7b5897f0be60e442f4802d26fe0a1c0f482a50afe26ba0f4cf6b2632078400c975b04e5076e04c85fb150a00b40ed81e90502106404c897d0f1a05045428403130227044aa41e983b602642fd8a85080600b41a4822f08620a1c7ee84df09de06840f486bf076610aa277d3b12a8610aa26fc22f08064cac9c1842a886317ec04c8a8506925234399873503b616ec13b94bd28da4ec44bc85bb013226043c6802d12fa4b741fa86a106da0044894814f2b8651921a4c1db013217ec3c6897f06921a8c1fec37912f90d262fd809903b61e342dd94bd013225fc4be89751309076e04c85fb150a0d24140838f2daa076c4ba819683b70264b6a897d0f1a58dc2c5859b0d6a25d44c086a103b50d2604c85fb150a00541a4822f291a0bdc2ea88d52ec622cc05893190e850d2604c85fb069225fc17b827707fa140c4d743fd813225fc3c686f72c6e01242c5859b12ea26044be86b50d420de484f4349813217ec5428403069225fc117932b2706538c06c434981320bdc13b82a5263202d441582a303261ec217bc2872d2a4dfa16fca4b1472593452642a99eda0aec7cf4233a4b20aec884421781325d2417581e387fa078c1bc8c4683c7261c58d41118dfe240206cc42b050d026604c80d9022216dc920811508625d4208ac5b7080656143b286eb1331044606c8111013204540f1968108ca085c071846908d6026c3ec88a92586020415442178222078cb408fdd022a036404c802d2ea21d7c20182312b0a1d9416f81df0c325afcb72411581b2044404c8f07042e08b404d811501c60bda10bc0d901323c1c0a0811103c65a04234846508d63f74961821701c60b9c2ea89912749085e06c811101325d44bed88a883c70444a0040d981b2044401684df281e0fda06cc5f702225f8404c811103c619b408c84650b6e61043ec846b012203641fc8217115208cc4b787e3280a0b5627785288467078c33681110132046423585b7308203641fc82171152) (ReplayFast.packedGroup 6 0x85c2f180ef28564c9407582bd04c3268c1fa40ef8bf6085c2fb80992fc658540d2894f0806018400f86670cd65ee4119842d01dd08ce04c97b92fc60694030801f26fa03be07796b0842f17ec0d2894f00c2007c3358099267607f4a1582eb0bee5f8c0f5979706f25ee20d2c94f0806007c33385b70132005401687c50c2a069410b84170426110c05c961f2a2a0eb43c585a705ae0ae413081ad028a08ca130c02d0132005400f894f034a100c10b87c5082e110c05c95150f160ae433385b70c2a169c16b961f075a084cb0a8061057606c40a28260857700b404c8015003e253c0d28403042e1f1420b8443017254543c586670b6e1854263883126a60b9215cc01f0cce253c04c80150b6e18540168403042e06943e28417088602e4a8a961f0ec6084c16c82bb3065085e0d2801f0c2a253c20186670cd616dc04c80152d4e07ec0fe92f90baa169c147827305de085a139c6cf06c1085e4a781a52d4e08bc0168099002a007c0fe92f90baa07ec2db86150b4e17ec2fb866b0cce100c16f8479280a10b4147825100c219b4311827327a6580c4d1805112761adc10b82b921fa25245f542b981fa03fc7a48e5b29323d4a10bc0612556007c336865301325d2445d82b9042e396c74f85b125f622d440587d3105e214c265421781322bdc5508a9111462a720d2c01f0c2a00b43e2894f0806199c33685b701320054a9597db0ebe233c00c802103221e2c3e388690d9e20c422d8217082e04040bf81a5034611b210bc94f0806007c333866b131a00442db92dd00c2026499d822f042e22ec2fd97b901de5f8a17ac6cf29090b96336846c85bf16dc2f186150b4e17ec20486670cd619b416f807105b215544a683b528290b7e20488c125f224c45a585608583082c0fe874308d606ea130c04f0a9508ce20480950366152c22141eb8bf64bd2088c20d03fe1e64b0a9681036d023e98c819f0165018624b801f803e154401681eb011e007c04c962d1ed63c1c08880611fba03440a0822f2dae102400a823304c2084c08080b901d61f5a130c06102224b0c0f5808f0132007cb168f6b2dea1a8c36d93f10e3908ce01681eb011e007c04c962d1ed63c1c08880611fba03440a0822f2dae102400a8233042606e4080895701720a7a119c22f267606f40dd9569012a05b40b882e480c307ac047801f013258b47b581412dae1544b499319045e01841c282130372010c17786f705c5084e10592f105cd07ae00f894f0ece3dac0a0944a81df1a84bdb40d1817a5bf2030c0cf008606f200fc0d1081200b407782c1082e08cc1c3801f011e4bd437d92c3013209844a3821325e606340f58fdd002a1bac17a82dd0e465bfc49d84a700c21f3c16f8d0108be522a17ac409098e004400c802105cb580c4394213811e0264130823301de0b04bb78387005a105c00f80d125ea251c20482ef2dfe084c0f5814d2ecd0b7e00f808f01a203bc11992f504c20b0437d92c301320e1c4a3818d01fe07ac49d960329ee5cea160c08f01a24bd4130801f01320b0423592f308ce1184680953701fe5cea160c0ef04661d9499d81fd011e098406892f5003e1a8c04c8947002a4b0c0c9818f25e607ac9e085f10bce02a432482e68467007c0888099011e0b0423592f30466119c68080ff01a21184a9b973a84670b04077823301a10b06088801f011e02649618261128e5bd429c808f01322502139c29f2c621754b2b426181de0a540684111811e4bd2077c08f013258b42fb801f01de023c088846b25e614c413084671a0203fc139411181de023c00f92c302220e843d6411181de034404c808f2c5a1914130801f1126064c0c7951f25e64efc0f540ef81a20264047962d04c2007cb0a85bb2d0252f4088853108ce1184077808f01325cbc13982f505be092c7aa82c11f550b7e07c80ff202e062c7de4273811e026453e8a7306f6250a068c08f01325b5c2fb8099011e5b5c5368767028219c497a8467011e0264536801f01a21eb4b6b8767028219c4961845f032f26441ce40d1803e026404796d714da1d9c0a0867108d24bcc17581932eb1007e0478099005a4d3400f82df0812034437d96d504e616940cb82f9082e0e1c4c9882b031a251c152d42b264a03acb014273805a026437586f30812005430481df00c2191432487cf05ba58b4b3c86f7082e0e1c1d6800f124a144a068c01f01a2153c13940d1811e026400f82df05f21d9499d8301128e07f42048019016a5bdc06882e503c25d6a139c08f0132007c16f82f90eca4cec180894708124d3498c827305490c060fe8765002a17b42f0864528564be42e086f7001e580a17cc01f011e02642fb962c85bf007c04780990bee5b5a119c4670cb9007e047894f003e026414a82de803f0264047823302825b5c4a78767003d0bae04c8af505d628ea119c08f0466026416fd767118e6152119c02d02820b7c119841928950b7e04783a104670504047934d013208cc2049693263209cc1528261128e0a5626c865c84e721644c94261ae52026451d4233811e0264b6b937114d9023e2fe808e83b716ecb408277297a1d0c1734111ac2a16ecb4094bd0221023e0a081db046609ec17381fd0416039c075808f0aa2026400a87d71b59023e0478503011e17ec04c81db046609ec14082730bea17ac016814105c6))) (q (ReplayFast.packedGroup 6 0x8c44ce866b2dc2206cb5181190cce17ec08b809b07ea0ba41ce4561803e3fec87282ad23111556037817308b504ae095813d0a11151e00f94632171148657e8c1109af0dec5fe44c984924d5c2c4890e801b17dc0064235866a5262006c5fb0a424d3400f800d21e208d423084650bf600342f785e309ba007c26485df25a6510c32e94ff1f2206542a3801f0bf6480c91080f309ae384c27e872f21051326079801f001a08d423292031f22338c8b743f3893a132434d9320846b007c006920b003e0034901801f001a137490c80f30ca617ec290934d21e232cc405882f099212742e19210801b08d42fd800d0bbe1374232819529fe510c9a092d30bde178c1f98547a7324ed41848aa887e708d42fd800d0bbe1484322969300e2118411f85e309ae116c70980cd1195003611a800d09ba510c2fd85e30bc214849a68067803e0fdc5ac400da75257d426e82350a4202d4370800d0bf64d3400f90eb110609441e4823f0ca603cc2f98f690bda041c1f9400d801a08d42fd944328be01440ad8521269a03cc15c89bf07f900369d495f501e6194c00f82c5001a08d41f9854700ce137429080b50dc2220c1fb4067a3de47c403391ec8a8f3e2c7c485c11f0d0fce26e8521016a1b8444193a904a20f2411f801f05de026c23585ed2a020fcc8fb91ef0bd247c2006c4dd046a16bc079800d003e47f47c696df240d003626e8521016a1b8444185fb269a010c087815b05de53fc2a3800d07e508d611a85fb0a424d342bf855501e6007c2b090b8846b08d42e1c48d0a4108d629085fb269a15fc2aa823525c2007c86383fd08ca170a2bfc5550bf614849a680f30afe0abc2aa801f0ba211947bd45d1803e14842aa82af22b208d432985fb269a03cc00f87bd0bca12348c645558aaa08d412085211b5202d49ea95a1303a233c2f685fb269a007c2e8860121ca118429093d5303a137444185fb269a182a306c53910a5182e2d6888910261e1401a85fb003e03cc85c90ef00aa388445a90e103020e82300d3d5119e17ec9a6801f0ca603cc2f9d0e521ce019c87445d18bf617422f2d625093a17922aac5210aaa0b149ea84dd303a220c00f80f30be62e8c1fb91ec8be70fdc8b1455589ba148411a93d5303a220c1208da9016a568446785ed0bf64d341fb85548bdb135c26e88830a4217ec00f8043021e042c232809b08d6021c3ee817b0056072c080879d073e224c8f391e123be17a624e823c846b17ec290934d09ba0e2c26e85210bf64d349ea95a12c6e180411a801f01e63e342f48055137e47f22f4c01f22d108d605a82410186007c021810f0216119404390eb23fa45a49038547005608d465985af085217341d688571012161c8e886832429170e00f90b90f7a170c87445e1846250222e8d34d003e3da22e4c60d0b8702bc24e8d292c49170624e880d196515fe157801f22b215865d182b9803e0ae22aac01f1ed23e441628f848a8f007c1d2d0eb23e60b1490c4107820e0e92297c4070b4e1b3c147983c80cf1274033452189ba0464b4092c505761f64290852f0ece0fda297d31f0ce2056c3a0863f2f860d92290c4dd02325a0496282ef27aa012a277c2492589137e8ed90e1058a47a2265c3571345131e57b8afb06ee2c1a239cbeb16120de46184435a6b610d415a8a0e886b3f341578fe488633fdc8f482c923b51056c128b1285730ae490143fd803e462a1fcc5d10da50f3605e829f053a072c322883e820f0f7c0834395a0f20cfc8fd4349803e438c8b18f8519c647b2180d221058a43ba17ec4150b850be600f8e47055637a2175c01f21d60aac8c742e587b20f941f38bac85bf007c42342d1803e0b7c16882c30562431a168c01f05a1085e699821685bf007ca9842bb803e226c8718ff9058e47e215cc01f19e10a9e3068efe854b43bca4c920084c74384a4c91dc8393007c0e44217803e391ca9a8d7483d3007c37a41dba3123fec15a9202834b007c9a74141803e504a077c03f2091026641e91fe80c30d8413987350e824b52016d0df21da20f4879401f8132007c01680612dae58b492080ef02820e1c4ae414181de018404c802d003e4904b1696d70eca4cec0fe94c325d10186016801f00c206942fe827d0b6e05020d2c061013e085a073c22114c90186016801f0b6e026400a806103d20694a46838f0e6e076cb06828725d2098c07387d70e8506960f48061005a007c2db82a504f60e540a0c14103490a962fe81e901de3224030802d01320504b5781db25d2039c3a193192a52227cbcb41e980c200b404c8a85071e07a4143855109bd08ce059931883d301842a896cc80c300b400f85b70bfa050410b806104f60696b0682e280c307a410b8c930bfa0694016809901de0184b8e9796842f17f40d28061005a02644be801f0b6e58343c6964f2eae26020f4c5fd028200b404c8a8501de0bf417141a5805a007c04c961504ee52ac07785fd02820b8c0f494e312ea23d2077c01f06fa00b600f80990cd6199c030894f080606940779681005a55f41178f6b2e9a4cec17781ad264a5ee4119828f085a0a9a077c1a5129e00b4abe974d054a00b40d28061003e19b44a7957d25ea1e1c49b866b045e4cec7b584030cce0264bdc8233051e10b415381b107f251c417d402d834a007c333866b0b6e026400a802d0bf6) (q (ReplayFast.packedGroup 6 0xc9c8e847ffa1d652648fe47df867a43ca3d5cc912d8e2a5c25e8a9c821311ac08446f597ca2f7c25e8be6898f21bc83f4183898e060c10bc37b3085060e4208c06822b14d45f04109803e1f7cb408465030612643ff82170ec604542db87633042085c3ec87ff08ca020496887ff02121b1c37286f482131f7c10b8f370ffe179c2db846518861f6440d876302121bd437684e902691bd61cb87ff0bce085c04880870b6e1194b4087df0ec618cc30a87ab0afe1c6c37a8335063620148ec41098b6e04241b286f902b2238a1cac39521c50f7e1f583df19151f7e10b87ff0ec617c424c87df0c65201609b8cbe8307485c87792012412483c8b681831965176652785d9148d085e9b082168fff1d8c9208498842f085c24c463da0fe0cfc90d42178fee1dd43b192410b6e085c31e86e50dda26623fbc775120918f610b85b72c1a541cc10863305a2077c2cd83f72c861d9431e46658ec604b228ec4070d8e13a20a5c51d029517a633285e88fbf164cb8494668f8b101c4af47c3ae9e54da3c5c0410f151ba62c9858b0dd11e0e582878318091ef623288a08543045c79b82a08f734c74a5947b5abea12620eac59503a91ec6ace86ab0cf2474a2e4ce471ce2172473a47aba9aa18ccb0686132e12519c030c0610e351e962c6863289a313448f9479d9766299c25f8bbc825b5cecb77973b0d9204b23ccc64b096d1e367fd803720f51e2e01d8fc889a33ffc83f81d909a11e0e1bd8c2c8eef438ca4c91ec89a347f48e8921b0ae641fa169c4d105a51dd600993a68ec71364025475f806656aa14bc241052d1c7638e885a8eb7007c3de47578656248200bc60f002d1bfe00f8b988d2b0a1437f42d985b225822b9c03f0ae5016634a80588eab55fc439474d803e2d6228bc59b0a2d1d1e00f967c8e47183c3d542cb803e0b2a1d8c69307611b8e3ab86e28e2f087c9aa45a38e1a168a2a2c4c1287905de0bb85448e1b003400a460fafe60052275c3ad0b1a162c5c0829e88af025c046809d002a00aa100c2510401110e2b394f088430864a3c42a78812110a11ec4572a01065e26a85a882b3183c210411b896a177a030d4990ac1012e00680112a36018400684650bc617dc235804b0cce19aca6a8011002a168c04983a102360a740cb81e88237100c235811a80c30034008951b001a11942f1846b0096199c33594d5002200541538403267607ec0fe8f5f0b46024c3398479085a0a3c03082ef25f20a7424581e9047a007c3dc87870ac24e742758041066a0562153c00d08ca178c2fb846b0096199c2db866b29aa004400a85a30126122c386829d0f3e14bc44982a68e1b102408dc11b014201144db44eba1ce42e438b90e8854f43847fb91dd23be478c8c291e1014e0a9a134c82104d25ffa186c3390676427a088c8cf258900460089394809700340258723022206cc0d1870d2a350446088830d0e46012c04a9681001a509c53686f716b10446186815b0e46030c232804b01160254b4085ef0bc617dc00680150e8e06b40d981a302221c34275802b0c864bf42588767119e11f42d3947f07dd1d1e00687dd019e51b438580b50afa0722186c723001a0c32180c01f060247da391d6810576012c045800d0e460fdc2018767045e4bf4338933b0c7e068c07881012ebe1c22078c0bb01e11d0e8729203058e3fea39dc01f2092420c1638fb480970034025872d80864e82025d68105765a04962804b0e4719741fb471ba1ce43a485c90eb0e2f17248634715a2de482c479921e8e1b236c059873b0ce11c2e3b393e08a4f02e429346e98b361ba2384c48309311bfe37d93348dc308644c443db87b61b841ee83e317290d761b0981f0f3909ce139823f06b91bd601587e30ee91bbe6018c2906f62c0a370cc8507d22e9a1edcbc119c20f6c65546cd885e14aa35fcb370e591a8e09f81008d3f00840e6962e8d371d546d2451b8a364e1a341c6cd022d019612883c900ca0654348451d828e1c6a1ebc3d70a39194e203866b0c5e168c367828f06c9146e39e86cc87630ec418844dd8bde169a0bac4f50a0605d21f9c3b108990d261fb91da85fb09441368201879208020c4c5930b361b4c0c442e98aaa06e2089c7550e2a529ca9f400d8bf62294006866d05fa065433585b709ba0ba4a6385e30a3654bc0898107001a137417485b705fa19b433585e30a3654bc2fd801f0ca603cc8c391f307e6177c1a442fd85fa510c0ad84dd001a010c33682e9298e052400f80870bc61194247851f0196168c4d881068a3f461c8f9916323de17248f842fd89ba043c174800d2a5e0bf49ea43f3891e47bc1f991f089bb60b426e82e9298e147a26ec4dd2d461f64174801f23e6003431882d10c2a085c0a497e10cd6199c2f1846b08ca169c8fb93a923de083c23c823d273212748f8465985ca2e441f08b9a85573aa472582ab1be5182e3a9941e8c035524600450f8a1e300a2f9cc1d161214d461545ed8ffe332a2f4c4792d3e169a16ac17705a90dc65f7837117f9179680285e1a1e60ab48ca45d187860fd2174c5f705d1170e87591fd20fe535c8f143a7874e4392174c00d092e0ba22e0cfc321c916be20281008aff46148f1916123c217248ef42e9afc20ba4006866d02320fdca07815b0cd65b843ec85fb07ea25941ce42e9801a19b43ec83f7281e) (ReplayFast.packedGroup 6 0x17dc6138b03022a1bb437285f1133230ac115c6291f3e0634283909c822b17dc2f8822b0eca1bf436086c525a21b0c08a8b03160a0d2c0c38b088697130c25e8a3b0c022bf20c3c65f10fa218cb528ae2822b08ac3b286fd0d8a061c08a8be4830f4bd43a289a9135608ac3b283050d22061c2f886fd0d8a4b4436186c10bee17cc1a585351832104426184bd14ee180460544118cbe21f443196a516e90d2e11587650dfa1b142f985f125a21b0c35b89ab13520c1400f85f725ea309c5f98c170ea20ffc2b384110cbe21dc3f0834b08fa1334606863725ca1c1460f447da4be0ca488644118bee1044ac2812c882312ec3b2847d08221f1a300c47d05a508ae2fb860115ee2c0c5828afb0ec20f641158727161118064d4801f0bee18045f28be717ba14d4997802517c220045ef88790cfa12ec32f8bea8c03007c2fb8701044a180460296c5265e200c3d4870716f233bc6104601935218ec2878c0907ce18a4300865b17f9180633e84bb0c0118ee2fb863b003e0f6401287270be6304c266867c8e4f007c99787fd10e218a4597887e8e03007c6018c2718560f64111869a8d233db47d08329067e3e543808f6085a7192c16946498d22517a23dc05d0391109600f932f0ffa21c41f0954c84d317c423d90111d8e20844d3930d04d257bc3248425034d020696992f701011b7600f83d9276d1a6e314887f0e4a1a6a36bc3ad207d197e00f86290cbd1af6b6a92c28d474da431485cf282e112a34ac01f23cd1a0618f90de8ccb19941b595608ccb2fd43148bf88c3f038cbed461ba84e060a09fc13f0781185eb919121066245522e9c5d3220d151619a90e289bf007c26f451fa56e476a254c64b0961128e5df8a6909862f0a229cc29098629f2209c59b0f490e7e19d8c7a848f12a488e412b8c2e04ac56d84c119e904ae25e84c3158d043e2a49500810f1b5c393405f88a633ea025c5d909862d4a008c011021e04ac008934d08d2012c232846b01860e7c37686f32676017c331808680bf1024202820d1afe081c3ed975107de091ca4c805f1ccd021e09585e7073e1acc37686f326761b94008846908ca010c209805d0c361cb404380cb07ee00ac09d84a325da0bbc083801f0a3d0e7e0958011269a11a4025846b0a8a19941cf8243003e187c284814b09c226f449989b30d7a270a2a3c54722dd19962018407072e1d121cfc0110a8a042c043846b00861992095c0110256043e087872c825711a4025839f0255104e102810b08250e7e2018409080e5d441cf412b80221514085808708d2012c77881d508d6010c065802b281604aa2a2c72d00210e7e1cf85448ccb04ac3d3461f8216043c34041cb8396246a1b9caa117b60dcc57b461795be344425f8cf88b8741e48fd832b239916be3ef9048827704ec3514545880e224c73244f3ac5a4be4536436995f20da457d413d8a1204f427944ef8a6a127e24f8ae289073124345813f027616bc18844639016438483b833f23d50c2e1b58bf6842b41dc8f5832b2395024619c80908213439c876966321bd00462348010817f4b141d682ba81230c9c8e6405f8be60f742874011803e024400881091ffe02fca0788cf231e017c15a921880bf535402f40bf842a4d8405f42158022535410a8775120a170a10ac011042a48647ff9361058e43aa10ac01123fa3ffc01d94d521d616d4231801123fa535487585b50212184c3118fff007602442378763242e10fc404880f0eda21b42db8465240e0c2c36a83870de60854177916923a223cc99392148617485c1ce93c3047a45a447286412966230c2a24091803e4d84185801121d63ffc048801123fa43ac7ff82ad231e1d8c11a88f924350c2e9b0801123fa43ac2da91e307420e5c36a8fff00761a54379843f1012203c3b6886d042a47444859169242e1194903950111e64d7490a4215a3fa16d490d83292b3902fe008884a81230b1c90c401188d602441858109017e1b7400a846500221d942f3933b03fa12dc30b86b31351004604880bf26c21194a9b810902221d8c0ea86dd08ca1dd4008801508064fac3f284b7040a07f4105821527724df4b2140bf81220c2c08487630cca561445480df1e0e120a048c01f0f2e13bc05f80e50fb21c7c048830b02121ef49ab861f08fa179c35992d125851ef63cb830b030647a4b4095528c3f26a43de40bf803e0424277809126ae1e5c05f861f258902fe40d81090f2e02fc384481b861604240c1881b23d24d84aa9481ba9aa57d40ee47b98f7232ca3fbd0e120ee0c9c8e5479789160422185c10906161fdc3cb8765046222a406f840310352076c22842c90371f64b5189170dd6120c30dc6170c351fde9b0830b0f2e0e1c33287c3103604223cbc30b080604243b184651e0e1e5cb5187d9046222a448b80df09051e5e3b1846b073a54040ea87750fee502cb2146dd81ca22a2185c397074213bc3ec86dd0122021c2f884650d8e0c2a277c4652d0204243b1812d2a6e206a185c4ef114254dcb4d864b02b600ac185836489df04241d083970df21e5c05fc0bf0be2122c277481b891604423cbc7972d1a0c12406d07d241a0cf48f7478d8f1a00fc01d8fb49017220482483352109111625984450961118e21f88090f82118c90387ff1016153c1ce480ba1d60d14405825d22d1202e9e0834f20fe))))) (q (q (q (ReplayFast.packedGroup 6 0x55d49a381bd282e08e446797c329125b5c9f8849908be4acc9618341074e0eec3c5843f09fa20243b688350e2a0b1c084444b83fa50820e9c1d314f9092e9db824a86830d045f04433ad66517a1f6c2bb017e0fb2216c57d0f59109695b851f0a8a47ea208c29307e9103e34f83f48073479c01c908087c312dc076945e87b303343d3436da71632948f1436b8d9e0d8a1b4ca3b14fa0dec539434ba9323da2185c5d51b290c169ae850885a716fc4cc405b80b614fa155c01f240647b41648ffa84d3481483d8ef7239d08ae0c9818f1eb9088e0048912840f3e447b482c71e9901e601a8078833718a45b6417791a2186430e81a682cb177c236411b9a2614dc67f4113924e177a087c6af0af61aa206ac11b27bd017631487512a25009601280d500ba136457b8695001a28ec97a801f21de485cb428333040d009602e8025021e17bc2f181830ece003400a94050226045476386d1261a208432289a32635043e02e84d901aa0174012801f001a501451d8b030b522bf425f91e281ab007c02e800d25ea0354087819b02ee0de4537816500725a14103d6d5210105de02e92f501aa043c0cd802502ee30a20cdc01f001a19b401c86bd210105de0068a7d1542007c0b284bf1822190c0c18767040e270497a9223066a43ba0b2c01f242d043e34a80d580ba178c2f7800d002a009406a81830ece5014089811520225404763817d261a2084b9f985706b6117c32e40d580ba4bd40b2810f004a0034a02811302ee14e438c800d14f2163c2f7801f08da114460680d503362084b2a91ea833730ac3a7800d2d062fcc1ff81672ab2225c60f81f7038e2dda0c3c6670b4619ac732842d23d505de53e8c29097e16a46084165803e00343368c772daa1eb2087c01f23c50176012805d02ca5a840878be515ee5a842398aa116e218a41128759003e103c1f5860b10c21c94a39410f804a059402e8177160e11cc1f386290d42061ca6d964f250e454c199831b021e42c20c3d2a52512104c0c390b328ba1faa0c3d4ab22aa0c6c926960b03c20eb482082ad238d05de012816500ba11cc92093f10d45059602e869481031354abd405d804a044ca02805d03060454a188ec7202254049e1845f268204b40b280810b724bd423992410c524a8419a914882cb30a41bc8b02822b0454583836d15f104561bc830a82272a845f2853915ed0176012805c81035124616405d83aa4bd492093f1010201746168c3107ce18a4929926722260ca419f9233213a04dc18a83ad03c210d202ec539160a2c24350805c8103309c38c8c2b00bb18a49334025804a01745f292f50be217dc04086ed0dca2f9c103801f17d6266408a4081803e02045ee8beb07c24eda040c95b0eca1bf436186c117ce2bdc5f5862908662f7c040819b22a502065f3895b0c26133416984b514de3cf45e3405d80ba00942fb85f10102059436381130dda081c4cc817716061b7457d4177803e0dd460281151811044e02e8081004a4bd4089416597da0da2089c3f70c2d0206012805d01021b943b28207003e17dc2f8899902262c1458481158c524882089c2070dca17c42fb87651332179c97a8113303e04542af85a4822b1b94c0f82070be217dc3b2899925ea5d6c34588d10c321692089c66522a6112c18d92bd2495043e92595f103c21b5a040c7650bee17c497a89ab13521bf418286c1003e19942e786330b3e184c0408b03160a0d2c66d408186d62fcc5fa843317de133416984b513163cf45e4405d8d2a00962fb92f5004a01740408be515ee564429a819317c250c408786f508be3dc4a4c8fa88103007c2f385f70be20204376811312062c0c5828afb07b25134400887901521ac4584834b0cbd044e5f68375080e09a42874081803e17dc0408b03160a2bec1ec944d0ffa21c4584953b160102062fb8bed03260dd42878c05180650c40878bfd08be12f47d48fad046a3dc202ec0250bce17dc2f884030eca01745f2895b15ee2f9c29a819317c21b1405481770dfa166c274826917d602045ed83130c523e641a38f7880bb1d9420180250bce17dc2f892f502261a64372899900ba2c0c5828b090822045426184bd1476065c57e41158c52127a02ec5e70bee064c08a853502ca09a402e8c1882cb19942258f75257a0c6c7cc405d83264b4402e85f2822b064c2f385f712de309c615805d8c52112c7ba831b0d663e6402e81e102c9044e3b289ab13521bf418286c10d8a4b442f986c302262c0c582834b030d044e1b58bf30a6a2fc2012c5f70be24bd408a86990dca1bb40128be517ce2fac314842517ba100c4cc911329324962012c2230226045434c85f7004a2c1457d8425161100961118113022a1a642fb8025180a30bcadd8c20804b044c11181150d32007c23d822b18120094609897b044a17c43f7863a84571bb437285f70be24bd4115960d13320fdc155447b8a1e10942f942238bee088c58284030226045437686e50bce17c497a86d51612266431491131f3e10442858269010245dc49c8781109214fa208c62912061a6457f86b10d660d2c27742238806045437686e50bce17dc2f892f5133210444b982228823100c08a86e50be217dc37689990bce4bd4115897b044711ec3594113822a1a642fb8b03184e10446018c2b04460f6400f862902261c9443f44118806) (q (ReplayFast.packedGroup 6 0xcf483b460d82760c3a305c72b2059181e32587c68c03418419f90b88bf33dec7f180fb231d15fe2bf839885c31c8c170820513410f4e00a852707a61d2a2f9c52d0f5517a607484b68b9f4124a4c907a8b8b1014187447f805603a423f45158a2a2aea04ec09d013600422d4c4190ed115c69af8f8687af1cdc21141ef83de094e54e8aa314b20f5c54941ef8b9e16a41298a6b14b607bc52e45458a02140c12342d78ef211443d540fd81fa0b5a28ac5451571128e2b6890c84a760a4567930314a508862e786e304a6087cc1485711562171452940a38146128c37185e90be62bb45ce8bc1177a2e1c5dc822107fe1aec28a8639249d17ce26182290ae22bbc2e28b9e8bd31b8c1298a5b14d628e45338a6314ae08941ff86bb0bd117c63718a99153e2a4451f8a9d15462a0454d86b907fe08642f4c639116117665ca8a5909862e5a2e7c7d314a1094e1298a4c864b0c948519281065648da2e2c51510bd16a656d8aab03de2aca129cadb14ca094c55545878646024486f457f8d9e1352192c325211e0cf4923432586460c9485742a9ab860aa41cd456f820e0f422afd1cd20f247b406b91fa8a9b152c97443dd8fc652221e8d1631f0a55c48f643c787a20f1c1ee8b408a8b12f42618ab48a7f23bc96945378982333a297c5d916a213045b1452d82561a84a9c451f89865864643451b8dc61d4c3ae8d1481d303a446244ef897a298226ac7890731127e2a6930d073105ce0b9852b0e6a127a1e5cb2116620f2c591449f8e7a1d04341439f8f3a29942608bb0848f091c1cf914b067a415a23ecaa1164a0dec63f447b986e314c1bc8b0e889b100c2048a6d1cc910b600c961e86e30dc460840238452008a175c55100cd00962fd802481fb17e407e80ff1ea10b5e7fc91f301f63e12012d2f500490976367946c804b0094143850300cd00969f78024849702e42e241cdafb6267a0d0c1a10465061e09b844c804b17dc2fd8024814f3ed407d907e804b029c01281830bc619ac2db8667001a005499d81fb0ca60452088d067056a3ed2053c025085a17ec2f7847b00ce118405382491136214400f800d0932044432e94f704961bba053c01f004a4d2c05387dd004a1d6c15c83fd006a04541a2835f03c210e440488130f821e1412e95c120c1029e0c187670cba534a012c4d905d618c4317842d001a0054333866b0bf6178c01285a308c207341e2849f264a14bc26a836d08fa135400f85a30cce19ac201828f05ae47747c191611fee461471881872396479411b80a70b6204bc38144d5891e007c2bf449f85d61364333866b0bf6178c318800d002a4fd44d186b7092e0db40068a7d1476183453c41cd801a509c24f81cd264a29b47fb91db056246120e6d3f5041e08140e692f92a55127ea13800d091e127c9928a6d0afd127e9fa952f0f66083a23eca730c9a29cc53e8c6f14e111ee2fd847a85d717ec175847b88ce019a175c2eb06da007c8ee8f8322c22e8c8f442eb88f600342fd934d05d6007c0e48263016a4c641f783ad0fed0bae2fd82ea88f717ec0338767267607f497c801f23ba3e0c8b08035046e47a42d68429001a00542f7846708c219c48f191df0f6e4dac2e6867310121db42c396250c0e4784467918486eb11f41ba847b168d0dd61bc837519bd11f65508c8506f62caa23dc37716c9086e10d8a4c88e708a42b744318b5a18b49b5442d8a6217ec033441196ba2d9c2998b6c86e74ee42d388310d99045608a8372845719143aa417b8a5a52e40bd403998ee08ac01c4341818e3fe217dc01f08610bae00f84df23b647a49a682c91fed05be0b986830bd21d046eb92c6815311f49164067804a112c17d80672dce5222033c02500ce05bc17d82eb1ed606f405483408717184c46b42eb85f605bc0338025037a0bac7b5834186fa505c21642eb85f6009422596e702de009403382fb1ed658b409681bd2852505c24a82eb07ee47ca17dc025037a505c17d92c50682009422596f9004a019c1a080a9837a005498c85e70be2133424088330e6e02a21a0c02508965c2c0b7812d004a0bec0de941707fa07242d2838b057200d422f875b2ade395a17dc025037a019c20894291ed6505c1fb82ba82df17dc033c16f2482019a0b7c067068205bc01281bd282e112ca1582fb1d8e11cc216c3f705a10bee006816f06820094225942b14da019c336842d05f611ce225800d0cce19b424787c72bda10ce486846c885b009403386670cd616dc0b99345277207fc00680150b4618bc2394067868205bc01281bd282e019a1f6c4d90fb90d060128341082249041f644118482112c0de9489273e012405a878e87db0d040b78025037a50a42168f070482505c1f682bb279205840af843304ce10440154341848200942f185ef0682101c0b8847b0c2a19ac33385a7051e09ca23dc341004a06f4006942902de505c26c80250fba0fb4a424341803e009400681bd28520d04216866d02de0bee2be91e71f063fdc8f180fb05f510b60b78025037a505c2164341801a00940de844b268a07fca14847b09b20d0223dc5ef0bc6090430a866b0cce169c239c42f0a350d060b9871f0f6905be01281bd045e4cacaba81bf267605bc399876703aa3bc41a0840f881e1f5a1a0c025045e4cec3b3873708964cac0df816f2c060b9c20192411e0e) (ReplayFast.packedGroup 6 0x1e1c16b852d0775078e0be804f0a86154405185a903c60946a8b841308060e0c36982ec845720140bc41f587be19620f1c17d2c9e07320ecce312ba907360be804f07ee07d20e5c451095106d628a9741098614da0c4c26508b505f62fd804e812341e404890e282f317143d140af86963e1a027c04f0bee1bac37c80af08d211942db88d71332583430984032c5a0fca057c04f0de61bac37c80ae82e7526487940af8bee16dc46b841313325834309851d0806102420283c91afe1e7c11b84291d0e34ec7238e7500aa51dc01a80af1012204c3b587bf02420c5c72f812706b636c4a558de8822750ac4ac82e2809f013c92040c98e823b641b281791899013e02780152b860e6a027c04f019200440d181b3022600541cc86310bc6199c0f1832481930324027811307ea18c43178011070a1d9c201841d002a05f499389a5075a0ec40b985e30cce0c520bec0fd0c6218bc00880950116068c3b38403002a178c33385a30f9210bc0be8527079a24f20bec3c303965d7c0154113809e004413c81b3034602541cc8407081a013c06480fd002209e41cc80950c5e18c4089834f047a0c12089c01104f20e640d994d5002a15fc16882f3079a1ce207ec1ad0021032602781b50021013e20e80fd0b6e178c33381d908da044c0be804f02e20c92027c41d01fa178c0ec846d022605f4a2e8399080608bc027819f046611b4333866b0bc616dc0c0801502c2057c1fa87c9019211643418b4b0c2a103a064c0150456199c33587a308da51740c481cd04ca2434028801f256603240f4856104a2094c23882b304b9094e2fc80fb2a6509467a695711fc1013e11784030cce0054a379385037215b40b685551aba123c027847e822710740ec846d0cce178c2db80fd002a09e41cc8171064a199c33585e30b6e0944265811283c7199c33585b703c60e141ab89b483c7199c138939b061600641ff961e83b3154407e417da5a60e141fb40fd802a16dc2f1866b0cce0e7407e825102fa0c9207ec39d0cce19ac2f185b7002a03f431786cf04c103f61ce83a10cce178c2db94bf03f60c941d094bf03f219ac1ce945d0cce178c2db841d002a109c1a785a70972044c23685310a0619cc311808704a6125c07e801f03c607649598437101e21b435683eb07aa2e3a128c5b704a25c3421383c90b4e0dcc2308478884f09441e4861509d20d5c185441d89b249021ddc5e107750ffe1ce8271001e006c07588eb0a990fce1e485c91ced0dee59a8b4284bb0dec5504243848609721edc74125d10f3e37993f0873f3eb481c80f924350e6e2de86f3281619ac333868713821f14201839886f72a742998a98863303e47de42f592763132121c24305e90236046960b06310dbe00f8742848f091c1b742df8ea20b7a011c01f00450db61bc83ce857f1ccc15f41cb804e072a1adc5b30ebd03b607694e685b3081416c42dd8c320b721a0c015001a25ca192c70d0ca50c5620287fa84ab0cac12a42f39a662652121c24306b50b7e26088be85a70ffc221421d843a1f9a15fc73f07e5028e05181f5002216dc248824c84cb133413242b787d607ba13ac56d08d90996110847e83b3076487241f58916124424b82650b7e09dc1408275083e10740fa8413057e541c39a81fb06c652f409f801f0c2e0ada13ac0a304ca09d42df8623297a537c00f828104ee00e45968a3f07a233641ed427584ca16fca5e828105e5099624b837d05a1091e1bd8ae8844311542f441f5883e107439b957883df1e741cf84c30f3a13bc1cf41e3803e11ca0ecd1ed05863fea00bd5170826005a051d2410a06028a09fc313027e0c42051c4970922122c13281e3070614c42a181f501462a840ec87ab0bb212d42f8801f05a60fac1a041d98826188c0ec82df0b7e09d415f8722814709940f1848b0922104c1c18247014612d4095852d003e0f9c8fd40a383c609941c184910826091c298849706ce028c11081ef29be0f9407e41ef83c609941c184910a62125c1b3846b03dd091e2a283250b7e23720f7c247014608841f280c70c163ee419f8fce83c7125c248848b04ca14c431185432a2e104c0f1841f083a1cdc0fe87c70f5607642db801683b3007c83f8fff23e607640f742d3988232bc5518f3d195507be5ca8b9708f62dfa0f1c4132a2e125c24884030c4602342df92dd29be0afc3199821001e004c30b841f083a1cd40fc81fb03fa52dc9748315262a109c0f1836d03dd0ade3d584d084cb125c248826505a60a0400f82b70bb20f7c3bb42d38ed209941cd82e5003e101c8fd85c320f20cfc1a982d321c5099629886230916124424b82f3003e174c3d584b504ca147c8ed45d39542478c7ff8abd018e18da179c01f0c2d0ade7ff91f3056e031c32c426598b62a841ba8abd04ca18b411486390986335a0f1c1e31eee0bccba4451f856e147c1ed447b8c72089466b4473a1e647ec1619004866318048b84225844a11ca16ec2dd2fb50b2e3e582ca865b1654365983c861b1f3c974426588f62a82046c08d065a0994476904e84cb0cc4197905e811b174c1869115067a4132039c08d04ca05e4039463b92620f0230bc63b0c2d0cb6199832d066a429a1d4c3a9037d18ee31d9085065e47ea31dc331066e41e223dc47b06f62c2a31bcb9106f62b9a316cc8706f62cb230bd1db23d6))) (q (ReplayFast.packedGroup 6 0x24e2fd800d027e083c2f1800d0cda19ac33385b7002a024a107c2430bc60034335866702f2019c00882ef0c5e168c38584f314da0814b1883f7041d090e006813f0486178c2fb82690cd6199c033968108ca0044177870b0b4610bc2be90e123be47748f3916123ca23c465942438bc60034336866b0cce16dc00a81790127019c0088093048506ee0fe820b037509d6b01842d061509a62fb85fb080e100c00683990806101c2be844c82bb0ccc0ae4267863a4fda019c5b300665762132c5bd2a0e6084373964e835703ec67141a18356020c0d04223803e476203cc22300f109860c688f684bb09fc013408fadaa06a40474253872a1df42d74251aa2a0b7408b424d899e190c22884b1291617bc2f18cfa847b16342c49640845b003402c422b84f60af2113c5fd0437004403341e78bfa019a042c083010a0042086c08328ea004408c406b83ce08c420180830a06004449d806b01ca089c086821b0865089e04180112801086e04181e709fa4c341ce925d02c5079e02480452801078e96280bf05fe0c3a0ecc30f06220084494415982b2235a0d6d30d0a560f6c71640fd850a03f20c4c32b2d8505e6006813e811708140454139980a5864613402da9ee193c49f40278bfa009c26d82ce804f136c08c81790092065413d94d1010658a401381d905221d32013c1790106136c08c98230272009c0249629032a09eca6880f307ee0e0c9989341083217d42f5815507ea0e8c48c81ad0a16007c01682b3074e10dcaea880900aa06220ecc0e31e6e39acbd641bf8c3a0a720bcc21b02f1066600f877682f3528c0bc814904f6033426d85eb0332079c99887e308da50cc99b419989b60a0413d846103ce06649a0815501e6007c3a683a5037e076440688cf07ca0f9c0f1849d1769079e07981f5003e06fe8fc91ed22c62e8c7c241798436528c1fb84190706559c13d828107ea136c998817908da4d0428481bf264e0d5400f85a50296079a0bcc4db268211840aa80f30a8606b40bc421b892e528a04cd0ef2102488c19f82a4805b00b4a4c91cf013248120f3c3a301e6007c05785cf0062173c397818d04d107660578e3103b217020f1c1e322860cf482a41e386760ce4856409baa2e583404d41cf8bae3e72037c06f02fd070608287d4806f00bc01b8f5c837f14942ed868d0da506c61d6860c835b037c14e82dd0b26166c36982a0831320d40f141878bce19440ef41558c560702074c23f00e200aa04dc1490c75020e04d855101060524074822d09b628949f68523037202cc4dc4145a0f2438c8f683b92399020e04d8155028a03a411683f708061544041844b037e4e0c0338239291a247417b873312da0fd20bcc2b907fa5b7c3ad4155813605149f74079806a55bc03c414581d20034b8180df01c2042c086814503621f5c2c883f7071e0e4c126414581d25c0c085820b0c4103a604d80e882870dfc1fa40e981d2154458840e98136050c074815f02c20e4c1c7800d1de20f720a1c0e902be058433183dc81e316c43b840e9845a154466a40bda4065264878408b8416051407440878432086a02cc08b010e04fc00a80bd00b22014ad9814302f206a40b081ad07e20ebc0aa82270a96136413a80f082f3050c2fd81e68287021c02c95b30116201405e8767082e17dc0a1819f035a0e1418989a502f2524c32184d9094611b20a1c4170ece56cc15f96290bf60e7447d835306a2045c31f86430c8a26b4be1841507e901660458087027e00542fb814309b217ec0f385e30bde06b402c822b08d9050e09f808b0bee02f4043801508061d9c20b84d90bf619c497e85e30bde18fc3f487b709da09440b081ad08da116c00c856d2ec61c2205ec08b02862014043813f09b217ec00a85f7017a079c0b081ad08da06a4ad994d10bc613f424f8187189a06220c3c0190ada073c1db874c817b09e42fd865d02ca1d9cad985ef0bc60e741a981870c7e08f400880bd08d9061e4d18186817b1d9c17a867080b306b4236815f02c206a40cf85fb0732178c3ee805909aa1cdc2ef82670f7615343eb80bd054d050e04584d9010e04fc2fd814303ce06b423685f70bde178c00a84fd04570e643ee94ff09aa1a5c2ef8e1304ce169c24087d68287022c26c813f0bf617dc32e81650ece17ec13c80110ce20e74064846c8117140c043c5f70bf608ac2f7824901160e64129950103ce0604284846528de0fdc043814309e60f440fac2e503e9094e11585ef0116079c28483f7049206049ae8087810e007c0fa855e82cb056c0b240598bde178c3ee83990ce24c7c31f87b72ffe01640b284d4811704fc3b384d9045619742018509002a17dc33892fd0bf6178c2f792f50c7e5ffc3db84ed09e209441178253011602540d183d30056236c962425385d211b2128c39d002211b49ef80c8845713642a8854f027e1f742fd83a10cba1d9c00a85ef29fe56a408b87b7073a1f4418492f507ea12ac3a640bb817604020f1d15f2b2645aa0b9c17324090416a808104827f04fc142804e827f013c2fe813e839b0be4733417d864241d209fc17d2c9e05f4027827b0bea07341c4838f07ee104cb068723150a541c09f83bd030215ba0e6c04f0922078c0be84130bea583400a87e5050211b405185a9039a100c1c182511332149400f846d08a208ac7f896d503d2) (q (ReplayFast.packedGroup 6 0x10fc2bc85ad08ea0b642ad4005818a20dc3b7800505a30be42ce40c5800a5bcc16d8dc4800b15a42b2856705a2139c272800501890b462b48567106e205c3b7880f088e11242bb9646818b00242bd8575089100be2b285630ad233b4266803b005e141c2e5402f807600bc27d8556805f0b4401796f31072205c412880f0876156c06282fe805f1674168845f1dba00bc2ce42f985320be2017c02f05f311a46a5402f805e015c14c881f0f0a571473642d185a235a416dc50700750b462ae84671b2e1574234845f1a4a36142b38563031a36cc14c42b18efe3b820d7c5690ace158c29e884510921db440782da80770be401d82d10562124c2428d9b1b0236243bf8827102a205c40493131ad238740d742f98b3a0ac4168855b0b5600ec2ae830b0b0a010417c843e861700ec2ae82b105a2156c70b85cb26260be640488150efe12342ac403b85f20ac4168855b0616155c01d84f50aa500ee2d5859d007610fc4078849058e16142b385630a7614f436d858f2d0253442cc818d0b950c2e2ce803b1ac50c1e2b48567089d0be62b485650ac6133467642d185620b4417c84910b62157439082ff8916156217cc2d10ad2159c2ce8d8108d2117c6a58edd00ae112440c8825090e031477042e98ad2159c41188150ede0b7640482dbac8e112216cc48f0ab10b4624a801f0b410ac600f8e88853315a42b396ea852f17f40df40e988c203a408ec46b004901ae035811c851f007cb5a4279850e019a111c95304f20b3c193822284f30ca434e40ad815a09e20e8c0ad03a104f6056813c849702b4125425d815a09720acc0ad02b1009e0568026805b02b401641b1815a06c206cc0ad01b104ee056813a851b02b440e428b815a2702134c0ad09d1099605684a6816702b4059425f815a10ba0cec0ad0339091e056828e80c702b403141df815a077a0d3c0ad034d06460568190826b02b409a4117815a045a080c0ad0201090e04e93c08483071c37f4237815a0b6c2b54177815a09040bb420d9ed60fda0ffcf910316420a0dfc0ad05a106e639e892e836f1544726401380260c1c1ae4187815a09920bac05f0c0d0486716930d27bd042ea9b88cf048503a6321953707c1038613b93c281bf007c83c4059815a016205dc0c716f101aea7180ad001a01ac30f80e30216039416e80df037e02ec070828704d2570c01340e1801a038c072810b00d60b7430f80df037e02ec13d82d901d20384410890d040a090406687e302ea0ba2074c0e300d6187c06f82d90532038407440bb815a162c2c985ff030e02ea074c0cd052d01ae056810b07fa03a407181fd040a19240ff8055046e1d3400f8083001a03cc15c8429006a03340db806b19c6169487890c70df611849b58ef10eb620243f185cd0f8204843b5828d2152097a035c0ad01c607f41028649003e03cc39781b900d60fda0ffc01f0a8d06e68248ce320c106de00f806708c238c40db40e9819a042c1fe80e101ca038c06f81fd040a03cc15c80ad003e06dc02b80550eb6118448685a5037242e413d842b134e03a20dcc01f0b6a3dfc0c981c904f647120dbc9bf2baa16d487841a1848e0dec5aa40ad803e02b4ad384050812399c72394af1b523a0c1648d74815b569c05681a1003e399c6d881b91cca0cbc106840503fe1024b408d3b036e062c14541a18512569c0d040adab4e007c0568e67056235d20dcc28103710bd60418b1e837308340ff840708065344b40839707321bec0dc4153824e054a176c31f2b3909560c595e081f7400c07d9218820b0414182423b85020f3a07cc0f901fe40da0e8c66f0cd227020e2c5b11a91062600680831609014e33d803101e24c4c7a087110e1e2024409879b00a5029601f84290cf6049c176843b2bf63cec388870f1012203c10c81d1023e21b434781892b3a059ca5886bb0fe61fd43f887e103ee21ac1a680a50c060952055c03f01e1014e2b980d70432047c0c481c50d1e049c11d803f085222bc17c83ab05ea014c055876a85f31fcc448949c85ef0e7c07d80ff20090bd6ad2889929390bce7c2818d23ed0bbe04e80a081e303c497d42ed8b561ab49f4843a85172c841458b0a8423062c03f40b9842202e2159c0e50565023e056808e849b00d471042218e1a093200ec01d04410ba604e97f8832f02740cb4239815a08e2043c21f010d0b96006837c85c709c42ca823f0b120c3413542a9acaa0aa214dc5f711ad0a5611f853e8443003c1104233878a161a0b7c0ad046502ee252806680b3092c14e404f852a17bc3859615009e1d9c1178403001a136433892fd29fe18fc02c816f0346025420680ba82df154400a816f08da003c00c856d053a5d8c9624295809e0a5213cc29b053e084c12540bb809e1d9c338863f25fa09e411784030e125d7c05d416f8aa205bc219404faafa1c2c006804e85af17d446942d1894a077c03342cf803e421215fc31b04450af61e383ca839b03ecae841a1803e07320b1c0492c9202b40d08162856702b40fe820b04650a9e8b18f8500aa3e148fc91ed054316b4081429197d2027c46f890c84ff0a1400840ad818602b46bf827f29c61f6c00f8e8711ce397a13fc24f003e36a4ad381cc84a31d2439b87410cce0bb205cc0b904a109a605c82dd037e077a121c4b105ba12ca107c09d2801036e3b2838701b5) (ReplayFast.packedGroup 6 0x1a941f19441276e12fc07a8c11043a088460d4081985a30c46038b7b07c630a4b658a7d010602045eb82f1276e51042989405097a065c6084081985a2dec6038c3118525b2c53e808307c6007c9db9441280a12f40408c10830b218c38b96a50ff21ea410c8cef038e21ec0c284a1035d077e1f5821f0c520a3c392905080d701ac08c41c18bf60bfc97f41b79666085c596837716d106c603680248343186430e81de82d705ac15f868121e505fe2f184dc82e30afc054416d833e06a408040858d7e068425e87cc80c700640078859010a5d8c03140018656000209fc60f02c21f5c0af824a82534d34af5825c80a30144198410f8bbe50b425b40c5803e0282045c4a909661a24345808a809b05c4a3b4047808e01340de40a1827e41fc0509217021e03140c0818f00220a148f140c5827e47f409480c523c6131ca4d40c5825243ac062921b027e47f483f83b901ba4742094d681021f028490b813f20fe3e340c691fd021e04a4062921b29b6043e0509217027e41fc7c6818d23fa031490d90eb0772474406e91e3098e5262062c13f018a5a048fe80a1242e3e34a3b88130f0a043c8b4824d2c2a478a087c0a1242e3e34a3b880f109221b440987ed0b7604fc83f818d01ae47442d8827726964d5c2648119001e24d443291e3037a0c541a286db066e28fc5968381021e1504b658260827f05b490d81b11f1a04fc050921723fa51dc409878529a2478c126817e83635a0409f416d849e04fe27e921521d6028490b813f23c605b4283921b0cf216cc36d86ab110a20440db416d866a141c90d413f8ffe03f4050846d027e09ec9a885070c4904fe8fe90eb0b6a3e348b480552baa03cc09f40a182da41fc27c80a082db11ac7c6816d0316478cb0a90eb028e06c431e87fe836313dc050416d814213dc2358f8d0062486c0d888130f0a11840b641b7996647f20d8d2fb23f902860508501243504a613b812881431a6428180a120fd061e11e93c2827f04fc168417f925645a20b6c16d1f1905c64098785049904a6ab891688143486c23591fd025258540504129a3fa48540948f8d04aa478a0b6d5c9240d056609f813b813a003409d8187004d04ee0068158826707d41a44089a1e20ca48eb406d862a517a025c04b0a5d00a601481eb026500a69788029011209dc174402980524bc40b685b702761bc4070806c8277198409d92f1003e0b620b6c46b08ce19840b684610216289401492f1003e1eac8f1416da5e2072209dc92b02674bc4044c02900db007c131402980da4bc40148277044600a42fe92f104ee04cc04185fb036e593c3d69429039101b6978802904ee080c0fd827d026605c406c816d00da08fc187855101120a4c14881dd03921254236413380da07ec105813302760d640bf92f1005209dc101827d062617ec11b81c10bfa117c512851702760c4c349830f090608e4c1181b103b908e605183c104721eb211bc46103f6082c09d948b062504ce11b8029026609dc2fd92f10bfa593c3d64237805209dc9788223803e05aa099c02904ee4bc411181330485088ec11802904ee4bc41214029a5ea4bc4014801f21c100a612285d500da09c41ac92f1005208dc11140298baa0914036827106b24bc40148243803e1fda11bc5d51e16090ca0b806d04e20d64978831a805301b4a2f92f10416175428285b9062a17fc11b86b100524ba218dc01f00ce14140b542bf866a0afa18cc01f1f050c5e3e0811f0b025462125c24b0a990c562fd806705d20c543b38093001a0fdc15d867f0e990c5604993fa86233dac008430d803e41da185c0dd04590c1e33d80410e5107de9b381f685ff134c049817901d10bf62a1943085f31d1c1f388752a990ba6b40806685bb0b94a2742db826e386a166c22f02e2596a09ac027050d038e00680e501c604d2157c00d002a133c23f40ff859a4b0a07dc01f244a0abc8ca40f981f203ea053c0a701fe0c6216cc46304c5055e21d88130f3614648768157063a1a9c86f42d1811e2142103c01f040d0b36a1485a4836b1eaca9c837703690806100826e8563003400a87b680530b3401487ce8533412484182c501bd014e8eb90f1064e420a000c00100a5029600080a48467000421041f780021eba0d7c00103ed05f6000879081df0004398403d807a03bc872403d808200f483d4091812208cc0be9048818b41fc8fe80a1898a43aa028c14b069e118a01dc2fd0bba09c42168944805f007c2f240078c8a0cb4a16802480031b7c00040058f361e1445e88a68003000400f8e72800708bcabb4001800a000415888230ede0b42000c02f000a122406280010eda20240038819104a15a42b280030af211d2003d6011e3100060178005091215a42b28567053211242238007000215dc21f8809102a11dc2348d50800b0314002802f0ad2159c2ce85530ab616b401d8043013a10dc0d7880903021db418384490b2e014413e80a0818b00bc2b485650ace1254247859d0ab203142bc857708ea20ec22340c58ad215942b3800305d211240038476807716742cc85ad2da60a62002c0050076031401782d909123c4a16cc00500763ba4062802f05b2125479742d98ad2159c2d6877f0006205416e42b1805e125424482b11de500ee27b803a818b11ac2ce8599006a0a6440c876d104a202401785690aca)))) (q (q (ReplayFast.packedGroup 6 0x3741df838f2c2a0604083801f0289025626681708123021c02986f327e20a2c1c78768810f014c02783f7013501be02783f680a701bc02981590a020c04029809b047501be02986f302b201bc13f83a104f6021c04882bd003e0a9a048c6f30121021e379806f010e0246ae186f3074209ec02981490b720b5c343868b2a5a0aa2043c6f300de0e8413d828104fe014c0ac8501020e007c8f68f8521c6458c179874d0576338c06f80f3285101be02986f302b2140406e940b2b861a24343868501364fc414080872f1a14ac10181fb00de0efcc2280ad0e99021e379805301364fc413d828128161a1cae180dd02b21de43a68091010e0efc0fc820508461cdc173829c81233b0c00f8090810f0564379805301364fc4140874d2b860a7a037c1fb07ae084a029c6f30b7202541e785eb04b21ad4ae183f70d0a106402984db01c6376a029c5b90de61ad434383f708321a1408b801f012a0f3c1c18501082e0fd4ae1827b050a5854b2a83c502b21a6404380a108da141c04b80c101865924064845129ee12bc03786410ef2239408080530986070c3148cc7178260741fe80f704662d9a064c12b0f56012c0f7953901b61b841b686291a09030624c81cf095a0b841498708810f16e437986b50d0e0fdc20c8685022e007c31a8095079e0e0c280841707ea09ec14296152caa056434c845f099a522c14696ff05c202e4043893b04c9021e25d8097092619043bc88e5010e0be4ade8b6681534a9c82440978f2a0a9204ac6f30b7259542fd839d0742004420c85fb0a020a2c0e8864508da059406440878e76081c0c692c280d354e43d581ef009605341bc830c805300a41b04061810e0894073402f8f8609ac034810e802f0564030933b0eca1d9ca8b802f002e39349f54061845e005e10d8061005e023424880bb0bfa024c00b80a30b6e5834a838251071611b400f80a10072012c3e38451040a0c142e840178b6e06f4117844b27064caca5e801701b1018608980610022013c117809501d90186030933b03fa0302030c02f1c9a12442458113011a005424b87350ece104c05d88d70b6e5a04232827d012e1ba40ba872304162f341b183130152018202ec05d1a0d025e3b384130916124439a8097011a005401784970176235c23280a30dd2106c0bd813c818312442458113092e107c99d81f90126235c23284130c221ba413480c108ae0b540a183f8822717f4188402f82b2141c248848b092e04e40468227043600bc022811308ca024c46b968104fa1ba403096290151018600f806082271194222402f8272086c2838227011a005427e84910916125c31185b70bf611b4b0698212a2e104ca55828702264cec39a81850396007c0ee856103d200bc32088e5046a1b6c66c938f1f91061623680710b6e10cc090852b0416005a089c07103f607f4089958e827305847b5804f045e03b604180150916125c24888d724821ba404f83a881b704ac15b812b009654e40f7874f010e3d94a4a8d0515a20b7c67640bb8bf617f4b274023984e008c0408c2f16f21d4c09c8a7b04522f9c1f486a1184202ec44a4023985e309c09c8a7b01b6008c5bc40db830a007c6138c2f0ea604e453d8229068212ec096854f18421c145bc80bb07d61a940e39677112a30143d08699109e036c65e887b17ea13842378509093203b425a82b30092592423f8bd528a618d406982d3183106163118c27185e1d4c09c8a7b16f2544c610413989b604e46028231010600440bcc08d00d504e62058083003e309c0c281390f06153c0bc4185831214c429c808102f306240c0801f043605e460c8367184e4cbc4018549032e303c61383fb03122de461783e3030a30820bcc3670312309c29a961882eb162c2cd8613095104ee2fb85fb01d24bf43b383a0813758540bc800d057613640ba809b2bda24d204dc74d057604ec0068015013605fa0bac74d057604ecb3c9637001a53fc1df82050cfe4be424684b50bf617bc11682950a0223fa09dc74d0576007c2fd800d0b2618fc185813b09b219c43b3942901220a64af6827104de0d1444e8107239a47b48718cb31012047c181868f23ea13ec8fd413b85761d340d080b50bf604ecadb81f9297e13643ee84d482771d341f692f903fa52fc0d085fb09a9026e00680150bf616542cd858d2c6e59e497c85f701c208140fe83bf297e0c241cc408d827602341fa808d04a2003404e85b72a0e0a5c92082dd0b3e136c0f682e5032a046406683f70462376c4cd80d8811b003404e85b709b602340ca809a811b094400688d702ea136c0f6800d082602346978107033105d6308859b034e4df2023c04729b905c60ba8798815302a4296804b2a720de41c640a9815205c4b8c41a9871612c432388d68337066c5b4416f810606a40cf816e8123024406e8252824f049c1a38316837317ec9a64041806a01047b441ad81f643ca0a8c643055d038639981b88043585417440138042004a00ec5bb01c1006e00d801c822706b429440f58c8a044a040cc29003e077c60380f50101008e01196a503e2054442e41df98622dec00f81df185a003453e80c72a4e085a0efcc3116f60fac3a9821f03be18a425d8453097a08c4608809d252e030c7b28c2281eb30c45bd80f51845086600f84db0141085e60881af8ece070207ac00d14fa) (q (ReplayFast.packedGroup 6 0x1e14404876d00ae040c0c08441031a395c84191e929a243c405e8089067604dc8fc9823258a1a9c16d8714801f015c01a80530a0247a491081931cae040c3bd87850aee1db4409959f100e143484184ff243d001e0648007009e00ec26c800f0932006cafa80070aa217ec051831502ca51b40a085f7008e006c2fd933d023612fc1b8400789b2003c01d8499003657d42fd8007008e17dc033802f045a07ac21a40078bf600bc11685ef09b21d9c04982b10bf60044040841f004a001c1fa8309003100be029810e8033003c2fd803b04da09ac017859300321c22007c00f0bf600440078043012a17ec037934d00761d32007c0c9001d00a687890e30e2643ca007c5f7001e17ec175400f804a00a40074067820e1bbc25f8520805317ec033811708ce03a4a2f400f837200942fd85d501ea00a4137800f007602540e440298bf600ec18a846701460204014934d039257a426f40f5804a17542fd939b2c0603d4007809481d302040c140e5837a002c2fe80e481bf0174180818f09bd0316b40831880e70eb40ec898309d6092464983ee80cb01945d384bf09862e9400d8ba8807f01cc5cb8f3d16fd000601f8000814b014c08a403f807e037a030c18100c1028e01d87dc812300ec47c408180761972036c5ab0149017600f8298808f136406240179a26343c02e8080801b007c01d849706fa005c006846701410036006803b2c9e005c25d8047025a11840d4404782b247ac9029195200a39644098785055a43cc2df94ab2c0e0b3c7c982f70421005e006803b2c9e056400b84910142011c8f59205232a40140958e590936202440a848b2642484a023c017001a00ecb27815903ea0fdc09991ed014608d402390e2801b17f400f803b02b201b4033846908ca0284048829b001a0392048c03b248101b601d854f2481006e269801a808b12eca9b80e4803701b400d8045019211941608f5e80db17ec00d8045019203a40de401b8bee17ec00d81af0741006e2f780910bee190c00d85fb002217ec0368024812300ec09d40458a0602440e087670bee190c00d85fb008a0e840d8409182c2190c00d815f02a1011602282ee80d3119c048400b801601a2006c00d02e901860058060825b002c2f9412b801606d2045c00d011504a6005867e81ff002c07f411f8016058a047c00b011d028e00580a28097002c025411d8016592202fc00d00bd046e00581d28233002ca144117801657b2083c00b06d10406005812a81e7002c3d540e7801607ba072c00b0259033e0059762819b002c36440cb801a2152060c00b2da902b60059318813b002ca9c409580161bda046c00b019d02160058a4e8057003401540838016294a040c00b15b101ce0058a5880d7002c53f40658016297a020c00b14cd009e0058a6a802b002c56d401380162b52006c0150017002c04e80270082083c00680c318562df46048241184900360058159013a136c006823100d50036009800d0c52008a009c00d0046002c1b3820f0186004c144808313da07d4032875100e62dcc7b28c0080e7007c10780c300160d9c165932e80cb300c06e82cb1115004e009804189b602741188178802700340118751041e030c041801318062c0c5bb81e517c9004e00f820f001a008c005812902b20d9c04180130a62586457d8b7309c618a405e4013841e002c094801302b21692009c00d0046086425e81f5010627b4006802300160d9c298869b0a1e065c5fe400b80820404005809d09b601cc11896e10232612405680c100ca1cd41ec801307e901ce1fb8041810201cc69782f5008101ce04680850016039c0728149013a136c03981010bea17b404a859b06d609cc95a85c70e99021602080850202002c6978219013a136c041800d02320334065851101020dd40db940b003e12f4212847c810b002c69780410432020c00685fd010902062fe800a8083023400f809d09b601ac11881328017041c04e806708c2002c26d810b0a0202340aa801f0081002e04e8067011a136c03582310102002a020c4db013a046410c80f305721d6c1fe8041087e015c2468809186620548638dbb21d1002e041801f013a019c28084db0232021c046815508c2086400680f323ba47a426f90e11f0647ac0e491df008210fc84a86091012458408f93c7037e3c1c246967923c20e8c1d68605093a381c8e5800b27fd02062a7800d0046086404180810dde12f426b8afc822b140413c4113803e3e12087c501043504361c88022820f16ec12d410189b616ec9bf810c81c3064c15040d9803e076a049c6710077024c2a881590cd618bc006801502fe199c12380930a0217ec00f8631023a178c0f5816b2566097c2fb846b00761cf4070827507ea186c014403b8bf6007c33586670c5e18c4006801502b206443e2803b022a0e8c8e58f8323ba479444493bd01b103b690594b322dd039e32781f281c7420c7ae89bf20f5037e19181c4804f014c01340dd8c5230aa06dc4111a06046a06cc12f04ad01b62ea806d0bfd0326029822c8183065499f80d8815b027409a8053050d029619580a48137130c050402980520d7a002c18d0a7a00144264097842a0cdc18f907481231184085408788c607840b54053812e014c37980870b720244c0b838f07ed025e048873f00a6140437980870b72605c1428507270a) (ReplayFast.packedGroup 6 0x8400d801f001e5a04230878d055616b4016801d087e204c3c295c10081007600f8ffd059247ba00cc01b0a025a0402c801f0f1a006400e801f034a01cc026401d803e008400e800f00b60364039805480b7007400d8461003e38c40c582a080ab062c00f8ffb239e459409380550ef61e4c03b80c702a501360268f8680b35a0400f8f5d0042006c00e906100aa119c7ae80a701c501367c087571f25010600e846708c2029c718807a804f01043148026804b140c00d40218a9e006e010804d001a006c106804d004a008400f800f0e3a16ac1b7878b00b210fc407886d00b61eb417680ef006d016e00f8059010200841b7878b004a4b0c00d8181258a01341c783850832025c0498aa101a2078c0a5805b02da142c1fc80b880b3008400d8081045e007c1b780250e3a4b0c0c092c5001e013436d9553071e0e1404980d103c600dc06b873b033e05b4289805901d604fa040c3f7009b0084026402580420094026c00d05750096029850700420094040800d037a1cec3d6801f001e02040c0836f007a16b421f88130f3601341f780bf125a00da026cf6b013e02f201bc01f01d9009601092c3012207a2010c01f2c2a5a04012824f037a008480080832101009670b96812c2a007c0de80390042400434a9223210200dc00689eb066e48040128f02805b007c062402181025a0429880812c2a16ec0108277003e02ec040802d297a0132062cf4d0592044a026c2cf1eba41ec186804d20c102ee040802d003e093ca6d8fb5001a003cb0480371eba41ec2d6843f10261e1400f961504ee0c347109060810314c4040402d8a6200b4040c00d003500b600680bb005a007c040800e817702ec01681470a62007c0c7818d018a0564baa800f0ae234e40d28f93056a0b24036811300e63e0205dc02d0a62020ea6d8147003e585405d9681001e00e4040c081018e019e579862900cd00b600f8531001a006cb0a8ff7031e003c01690050db6089c06a402d803e14c4006801b2c2a3fdca6d802d063a3fd42fe814e805b007c006800f0a62006cb0a8ff7031e025200dc01b0575009600f80c7010200b200dc01f001e0dbc96292c300361eb40128fc901e21cec0c78157018e02060418629010103c600f80251f920dbc00792c30876203c436801b0f5a16b4283871d0db60bb486f80ef817e0fd2012c01b0f5a0dbca6b873b003e003c163949912120cd47fa80250e39006e13f801f06de1e2c00792c300a61c749b588130f7e202441a92c5040e006c39d8509000203ba00dc01f001e0dbc103878b0b5a4b1427e801b07ee24ec76183f50832105ca8a83b301e203cc16395ad1fe903ce7e481092172117c0e680a081e309ec978822b04120802077c6a701db437c1638ff481d31b6c06a40e5867a049438980f102fa19dc33a80ee800f001c072403f800e00fa00bc007002d039e003810c8017001c0054023800e008a06ac00703350076003801c8097001c02540cd800e146a064c007020102f600393f08147001c079409d800e039a04bc00703a9025600381308127001c7834089800e1902042c00701390206003808480ff001c5de407d800e341203ac00716c50106003804080e3001c653406f800e3372033c00715dd017e0038b5e80a3001c5e2404f800e2f0a023c00716d501160038ce48077001c6864035800e3282018c0071775006601896150c2e538c039802d0032188ca098337022100c600c9615012d0066018814b04a6118c879803502b2003c1638019200900d6003803108c6056400790f30296481401a846b0df63e4c23384610142483401d917117461ee426080228077001c0c340358062118c0ac90f304a6052c90282cf244600d47c9818d2ae21c7407d8051054500d6232810480634bd4b408f93240a0b3c140827723d645c40c58055001a0a84007402d801a003a00cc15901f60a8c1d68046801f480c00792250a0e0062007c00f1f22006401680fd23d100b6016823521e100b600796811f21009605f95f08037001c04782bb258a02fc1f781d92c160e0c1c381d4801f006c22f800e8037480c01a8075003210e440987bf1c2e43c400d91e90066242491291d70a0a16e40f396548037006404780072406028400c9003003647a4b0a805321e2489415681ab0586464c8b791f904f60b6c8eb83070daa25a41fa85a9025a1f0c1da802c803703e490180350872204c3c2800f08c248840c9807e801f003c9054019803258548788053244a480c2629082803300ec00c9221210601147c891e9031600c4901802510261e14ae4807d00fe482c0048255244a1174af580f8803301147c8908323d200c400c916f1c421e14409801a8033001c00c920b210647a490194d721e2007436a9083008a3e440c5845f2406099c8eb80710a6200c402d850b121a0c1428b85b909f6017c90f80d502ba09dc8784019808a00647c84045a10601140088285050647a487894d724050116003809f0046480c841846508d202844038809019a01143b6815b01d9011e1c183ee807743c4901908329ae47a2012d20321064c4c28092248037201c901400f80ae480c01a8075001e48942d881032baa10fc0c088130f7e0064910801b23d207fc0198e1721e1006e901961521e21314a4c90830112119c09b982301f100669018035001e48942d8843f1026))) (q (ReplayFast.packedGroup 5 0x28406484b5021658dc228859b00d2590a005c019000a007c00882530016003c389877680230014010400b800a007c007801923f60b1487940058002007c00780030032002c0028087256600440f0811909fa047c2d281ad03920ae436d960127d21ec2008c001003e002c00c8003000a021c0078011044e0b642e781730132063c0744011803e000400c8493014212340058003000a021c23083f7088a028a002c00109260014000801f01420f14061800f000612340088067002a011c0098b66802b18a403a834300bd004600f80110c52005403f807d0d4a01bc07380170dc201c200ac06106ce007cb0c935510ba21c400a80650062039c382804f110e00fc25a809c802b1d4c1e284e3288a00d2008c367078a007c06484b50022586400980450076014407380cd2889004e32b84c3004e5114009401180c22f0400a8d0918ce071c20080d303ee059c0b48cc705fa33fa002c0010926004400f80010bfa000c13f8531001e0284236801b0c5202242858451010a000c0258539011e006400f809d00fa1b8405780050b9d006e06d84510191004600f800f0002008c314806b0926026c06e400b8016124c000400b803e003c001800b0142000406085010032014c01785b90bfa00e4b2a846d012a1e54003845101b618a4044400b803e028400180010086004402985b908ca17f4060848d0116002a000c00108d6006a000c01900360004281873a80030064103836f0036007c007801d006e0004280871c803b006407782ba8007154400f801b001a003c00c8003008600a40318033023a00ac05a82b90b5a007401e802d087e204c3df81c9019606ec020809f003e003c2d6806300320b8cb28846908ca1c6a020c2cd07ed00ce00d80030086068c0d980b3011900b600c801f0151000e020801d0052006c0de811d005a3dac20c948d0006025cb21402d87ee00a600e8551005200b40194041803a00ce02981bc8053006400682bb0926007c00e8551001a003c00c8ddf007a00b40508253060201740c08033058a379c872802921e63da4a4f95fb11ee01e486080ab1026048c0eb80f70db2160c3cd80e50caa10c2019c01f003a00641298776805b006400682bb004b04a43a6402180320aec08c874c803b0064012816f0232047c02480cf015a02c40ce800d03920ff407f80b70302007c0078019057216b407088891efe015c4048813101e1d6c40a87bf1092117c0508507035a1b6c019854121d2431c25f93208033385c00c801f003a58548ee401d801a585400f800f29c6007400c8e63061a47ac7fb82fb02820ad4039806d23950076af585010035006600694e30032) (q (ReplayFast.packedGroup 2 0x58dc2cd84fb092611b405281770242114404440138a02002a008c00100320014012400980020064002874d0252002c00c8005003e003c001850100a6137c008805d01be011c313801321c61dcc7b490e5087a00241504013800a007c00782c529ae47b2005c00b003200143a68001023a004400f8493091a) (ReplayFast.packedGroup 1 0x1a000c00280210002004c008801f0016124c24680a1096a014c003400380320014000801306021d34008801f001e000c00486290016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39149 : (runProg 6 (evenMask 217) (s39149,get4 s39149 0) p39149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h86 h88 h90 h100 h102 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z6954 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),Z4640,(R (R Z7526 u88 88) u98 98),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5263 u20 20) u109 109),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z6195 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3842,(R Z7090 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R u116 Z1011 116),(R Z4799 u90 90),Z7717,(R u116 Z1011 116)⟩,⟨Z1913,(R Z5536 u90 90),Z1913,Z1913⟩,⟨(R u49 Z2930 49),(R Z6384 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z374,(R Z4052 u78 78),Z7222,Z374⟩,⟨Z1236,(R (R Z4932 u20 20) u109 109),Z1236,Z1236⟩,⟨(R u110 (R u106 Z2174 106) 110),Z5860,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u63 Z3125 63),Z6580,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z565,(R Z4316 u90 90),Z7390,Z565⟩,⟨Z1417,(R Z5089 u78 78),Z1417,Z1417⟩,⟨(R u49 Z2515 49),(R Z6063 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R Z6793 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z6982 u98 98),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z4710 u112 112),(R Z7559 u88 88),(R u15 Z763 15)⟩,⟨Z1655,(R (R Z5304 u20 20) u109 109),Z1655,Z1655⟩,⟨Z2750,(R Z6238 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z188,Z3874,Z7119,Z188⟩,⟨Z1075,(R Z4824 u90 90),Z7832,Z1075⟩,⟨Z1981,(R (R Z5578 u90 90) u109 109),Z1981,Z1981⟩,⟨Z2978,Z6432,Z2978,Z2978⟩⟩,⟨⟨Z406,Z4112,Z7243,Z406⟩,⟨Z1293,(R Z4967 u90 90),Z1293,Z1293⟩,⟨Z2214,Z5918,Z2214,Z2214⟩,⟨(R u63 Z3235 63),Z6636,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z595,(R Z4366 u126 126),Z7432,Z595⟩,⟨(R Z1446 u90 90),(R Z5127 u78 78),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2537 113),Z6100,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z6828,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7030,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4738,(R Z7596 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R (R Z5430 u90 90) u126 126),Z1765,Z1765⟩,⟨(R u127 Z2837 127),Z6290,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3976,Z7181,Z244⟩,⟨(R u22 Z1092 22),Z4877,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2040,Z5630,Z2040,Z2040⟩,⟨(R u127 Z3045 127),Z6490,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4168 u78 78),Z7270,(R u65 Z450 65)⟩,⟨Z1310,(R Z5001 u126 126),Z1310,Z1310⟩,⟨(R (R Z2268 u36 36) u42 42),Z5980,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3257 127),Z6710,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z617,(R Z4412 u90 90),Z7477,Z617⟩,⟨Z1497,(R (R (R Z5189 u78 78) u112 112) u126 126),Z1497,Z1497⟩,⟨(R u113 Z2576 113),Z6128,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3498,Z6896,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R Z7054 u88 88),(R u65 Z115 65)⟩,⟨Z948,(R Z4760 u78 78),Z7673,Z948⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5500 u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2883,(R Z6352 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z331 79),Z4008,(R Z7203 u88 88),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R Z4903 u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2083,(R (R Z5749 u112 112) u126 126),Z2083,Z2083⟩,⟨Z3094,(R Z6539 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z500 106),(R Z4210 u20 20),(R Z7308 u88 88),(R u106 Z500 106)⟩,⟨Z1390,(R Z5049 u109 109),Z1390,Z1390⟩,⟨Z2401,Z6026,Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z6736,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4500 u112 112),(R Z7504 u88 88),(R Z695 u46 46)⟩,⟨(R u22 Z1515 22),(R (R Z5229 u20 20) u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u116 Z2678 116),Z6172,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3575,(R Z6918 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z6960,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R Z4678 u112 112),(R Z7534 u88 88),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5267 u20 20) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2712 49),Z6204,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z175,Z3854,Z7096,Z175⟩,⟨Z1023,(R Z4809 u112 112),Z7726,Z1023⟩,⟨(R u102 Z1954 102),(R Z5540 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2946 113),(R Z6399 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z379,Z4064,(R Z7228 u98 98),Z379⟩,⟨Z1274,(R (R Z4936 u20 20) u126 126),Z1274,Z1274⟩,⟨(R u106 (R Z2186 u98 98) 106),(R (R (R Z5865 u109 109) u112 112) u126 126),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u63 Z3140 63),Z6596,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z576,Z4328,(R (R Z7401 u88 88) u98 98),Z576⟩,⟨Z1428,(R Z5099 u78 78),Z1428,Z1428⟩,⟨(R u113 Z2525 113),Z6071,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R Z6797 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z6986,(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R (R Z4718 u112 112) u126 126),(R Z7568 u98 98),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5308 u20 20) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u22 Z2768 22),Z6246,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R Z7136 u98 98),(R u1 Z201 1)⟩,⟨(R u22 Z1080 22),Z4832,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2001,(R (R Z5582 u90 90) u112 112),Z2001,Z2001⟩,⟨(R Z2988 u42 42),Z6450,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u126 126),(R Z7250 u98 98),(R u1 Z415 1)⟩,⟨Z1297,(R (R Z4974 u90 90) u109 109),Z1297,Z1297⟩,⟨Z2237,Z5958,Z2237,Z2237⟩,⟨(R u63 Z3241 63),Z6654,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z603,(R Z4374 u90 90),Z7436,Z603⟩,⟨Z1470,(R Z5145 u78 78),Z1470,Z1470⟩,⟨Z2541,Z6106,Z2541,Z2541⟩,⟨Z3456,(R Z6841 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R Z7039 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4745,Z7622,(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1787 u36 36),(R Z5442 u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6296 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3982 u20 20),Z7189,(R Z269 u38 38)⟩,⟨(R u22 Z1096 22),(R Z4890 u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5650,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),(R Z6496 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z460,(R (R Z4176 u78 78) u112 112),Z7276,Z460⟩,⟨Z1355,Z5009,Z1355,Z1355⟩,⟨(R u100 Z2276 100),(R Z5990 u98 98),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3261 127),Z6714,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4428,Z7488,(R u15 Z631 15)⟩,⟨Z1503,(R Z5209 u20 20),Z1503,Z1503⟩,⟨(R u49 Z2608 49),Z6136,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3517,(R Z6903 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7069,(R u65 Z126 65)⟩,⟨Z961,(R Z4766 u78 78),(R Z7688 u98 98),Z961⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5506,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2891 116),(R Z6360 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4026,(R Z7207 u88 88),(R u79 Z341 79)⟩,⟨(R u22 Z1184 22),(R Z4910 u78 78),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2107 u42 42),Z5825,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u116 Z3105 116),(R Z6547 u98 98),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4230 u20 20),(R Z7313 u88 88),(R u15 Z519 15)⟩,⟨Z1395,Z5054,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6031,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z6750 u88 88),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4536 u109 109),(R Z7510 u88 88),(R u15 Z727 15)⟩,⟨Z1519,(R (R Z5233 u20 20) u90 90),Z1519,Z1519⟩,⟨(R u116 Z2682 116),(R Z6178 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3582,Z6937,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z6969,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4688,(R Z7544 u88 88),(R u79 Z754 79)⟩,⟨Z1629,(R Z5290 u20 20),Z1629,Z1629⟩,⟨(R u113 Z2731 113),Z6212,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3860,Z7101,(R u100 Z180 100)⟩,⟨Z1049,(R Z4813 u90 90),(R Z7754 u98 98),Z1049⟩,⟨(R u110 (R u102 Z1964 102) 110),(R Z5563 u90 90),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u113 Z2955 113),Z6406,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z392,Z4080,Z7233,Z392⟩,⟨(R Z1283 u90 90),Z4958,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2193,(R (R Z5870 u112 112) u126 126),Z2193,Z2193⟩,⟨Z3188,Z6604,Z3188,Z3188⟩⟩,⟨⟨Z583,Z4348,(R Z7406 u88 88),Z583⟩,⟨Z1438,(R (R Z5104 u78 78) u90 90),Z1438,Z1438⟩,⟨(R u113 Z2529 113),Z6079,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3403,(R Z6804 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R Z6995 u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z4726 u126 126),Z7573,(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5312 u20 20) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2791 102),(R Z6254 u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,Z7165,(R u65 Z221 65)⟩,⟨(R u22 Z1084 22),(R Z4837 u126 126),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2024,(R (R Z5586 u90 90) u126 126),Z2024,Z2024⟩,⟨(R u106 Z2994 106),Z6460,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z429,(R Z4132 u78 78),(R Z7256 u98 98),Z429⟩,⟨Z1301,(R (R Z4978 u90 90) u126 126),Z1301,Z1301⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,⟨(R u63 Z3247 63),Z6669,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z607,(R Z4400 u90 90),Z7443,Z607⟩,⟨Z1480,(R (R Z5168 u78 78) u112 112),Z1480,Z1480⟩,⟨(R u49 Z2549 49),(R Z6114 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,Z6884,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7043 u98 98),Z88⟩,⟨Z917,Z4749,Z7638,Z917⟩,⟨(R u100 Z1796 100),Z5461,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2855,Z6316,Z2855,Z2855⟩⟩,⟨⟨Z300,Z3992,Z7193,Z300⟩,⟨Z1141,(R (R Z4894 u109 109) u112 112),Z1141,Z1141⟩,⟨(R u102 Z2060 102),Z5729,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3063 127),Z6512,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z476,(R Z4184 u78 78),Z7282,Z476⟩,⟨Z1370,(R Z5032 u112 112),Z1370,Z1370⟩,⟨(R u106 (R u100 Z2283 100) 106),Z5999,(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨(R u63 Z3266 63),Z6720,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z676,(R Z4454 u112 112),(R Z7494 u88 88),Z676⟩,⟨Z1507,(R Z5216 u20 20),Z1507,Z1507⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6148,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3550,(R Z6907 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7080,(R u65 Z130 65)⟩,⟨Z967,(R Z4771 u20 20),Z7699,Z967⟩,⟨Z1886,(R Z5515 u90 90),Z1886,Z1886⟩,⟨(R Z2909 u88 88),(R Z6366 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z349,(R Z4034 u112 112),(R Z7213 u88 88),Z349⟩,⟨Z1191,(R Z4919 u78 78),Z1191,Z1191⟩,⟨(R u106 Z2119 106),(R Z5832 u112 112),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u116 Z3111 116),(R Z6562 u98 98),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4240 u20 20) u112 112),(R Z7319 u88 88),(R u79 Z544 79)⟩,⟨Z1401,(R (R (R Z5059 u20 20) u78 78) u90 90),Z1401,Z1401⟩,⟨(R Z2477 u46 46),Z6036,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3324,Z6757,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),Z4548,(R Z7514 u88 88),(R u15 Z732 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R Z5241 u20 20),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6184,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3591,Z6944,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z6976,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z4700 u109 109),(R Z7550 u88 88),(R u15 Z759 15)⟩,⟨Z1645,(R Z5300 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2739 113),Z6228,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z184,Z3864,Z7107,Z184⟩,⟨(R Z1070 u86 86),(R Z4820 u90 90),Z7782,(R Z1070 u86 86)⟩,⟨(R u102 (R Z1973 u98 98) 102),(R (R Z5573 u90 90) u112 112),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨(R Z402 u88 88),(R Z4104 u109 109),Z7239,(R Z402 u88 88)⟩,⟨Z1289,Z4963,Z1289,Z1289⟩,⟨Z2203,Z5886,Z2203,Z2203⟩,⟨(R Z3201 u46 46),Z6623,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z590,Z4358,Z7412,Z590⟩,⟨(R Z1442 u90 90),(R (R Z5113 u78 78) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2533 113),Z6084,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z6816,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,Z7021,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4733 u78 78),Z7586,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5423 u90 90),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2815 63),Z6268,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3895,(R Z7174 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1088 22),(R Z4855 u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2029,Z5605,Z2029,Z2029⟩,⟨(R u63 Z3024 63),Z6472,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4140 u78 78),Z7263,(R u65 Z441 65)⟩,⟨Z1305,Z4988,Z1305,Z1305⟩,⟨Z2261,(R Z5973 u88 88),Z2261,Z2261⟩,⟨(R u127 Z3251 127),Z6684,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z613,(R (R Z4408 u90 90) u112 112),(R Z7451 u98 98),Z613⟩,⟨Z1491,(R (R (R Z5183 u78 78) u109 109) u112 112),Z1491,Z1491⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6120,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3489,Z6890,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7047,(R u1 Z100 1)⟩,⟨(R Z939 u20 20),(R (R Z4754 u78 78) u90 90),(R Z7650 u98 98),(R Z939 u20 20)⟩,⟨(R u100 Z1800 100),(R Z5487 u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2875,Z6343,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z317 15),Z4000,Z7197,(R u15 Z317 15)⟩,⟨Z1167,(R Z4899 u112 112),Z1167,Z1167⟩,⟨(R u102 (R u100 Z2068 100) 102),Z5741,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z3083,Z6527,Z3083,Z3083⟩⟩,⟨⟨(R Z483 u42 42),(R Z4196 u20 20),(R Z7293 u88 88),(R Z483 u42 42)⟩,⟨Z1381,Z5044,Z1381,Z1381⟩,⟨Z2313,Z6010,Z2313,Z2313⟩,⟨(R u63 Z3270 63),Z6729,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,Z4464,(R Z7500 u88 88),Z688⟩,⟨(R u22 Z1511 22),(R (R Z5221 u20 20) u126 126),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2633 113),Z6164,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3560,Z6911,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,(R Z7084 u88 88),(R Z163 u36 36)⟩,⟨Z1004,(R (R Z4780 u20 20) u112 112),Z7710,Z1004⟩,⟨(R Z1894 u38 38),(R (R Z5520 u90 90) u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6375 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z365,Z4042,(R Z7217 u98 98),Z365⟩,⟨(R u22 Z1198 22),(R Z4924 u20 20),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u106 Z2166 106),(R Z5836 u126 126),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u116 Z3115 116),(R Z6567 u98 98),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4248 u20 20),Z7351,(R u79 Z555 79)⟩,⟨Z1410,(R (R Z5070 u20 20) u78 78),Z1410,Z1410⟩,⟨(R u49 Z2510 49),Z6052,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3347,Z6777,Z3347,Z3347⟩⟩,⟨⟨(R u79 Z742 79),(R Z4632 u109 109),(R Z7520 u88 88),(R u79 Z742 79)⟩,⟨Z1553,(R (R Z5246 u20 20) u126 126),Z1553,Z1553⟩,⟨(R u116 Z2691 116),Z6190,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3613,(R Z6948 u88 88),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z6957 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4644,(R (R Z7529 u88 88) u98 98),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5264 u20 20) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2701 49),(R Z6196 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z172,Z3847,(R Z7093 u88 88),Z172⟩,⟨(R u116 Z1012 116),Z4800,Z7721,(R u116 Z1012 116)⟩,⟨(R Z1923 u109 109),(R (R Z5537 u90 90) u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u49 Z2932 49),(R Z6394 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z375,(R Z4054 u20 20),Z7225,Z375⟩,⟨Z1259,(R (R Z4933 u20 20) u112 112),Z1259,Z1259⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5862 u126 126),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u63 Z3126 63),Z6582,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z567,Z4318,Z7391,Z567⟩,⟨Z1425,(R Z5091 u78 78),Z1425,Z1425⟩,⟨(R u49 Z2518 49),(R Z6064 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z6794 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,Z6983,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R Z4712 u112 112),(R Z7560 u88 88),(R u15 Z764 15)⟩,⟨(R Z1656 u88 88),(R (R Z5305 u20 20) u109 109),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2753,(R Z6240 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z194,Z3875,Z7121,Z194⟩,⟨(R u22 Z1077 22),(R (R Z4825 u90 90) u126 126),Z7836,(R u22 Z1077 22)⟩,⟨Z1984,(R (R Z5579 u90 90) u109 109),Z1984,Z1984⟩,⟨Z2980,Z6443,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z408 1),Z4114,Z7246,(R u1 Z408 1)⟩,⟨Z1294,(R Z4968 u90 90),Z1294,Z1294⟩,⟨Z2218,Z5935,Z2218,Z2218⟩,⟨(R u63 Z3237 63),Z6647,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z599,(R Z4368 u126 126),Z7433,Z599⟩,⟨Z1447,(R (R Z5137 u78 78) u126 126),Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z6102,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z6832,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7036,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4739,Z7604,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1782,(R Z5439 u112 112),Z1782,Z1782⟩,⟨(R u127 Z2840 127),Z6291,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,(R Z3978 u78 78),Z7183,Z247⟩,⟨(R u22 Z1093 22),(R Z4879 u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2050,(R Z5647 u112 112),Z2050,Z2050⟩,⟨(R u127 Z3049 127),Z6491,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4170 u78 78) u109 109),Z7271,(R u65 Z452 65)⟩,⟨Z1311,Z5004,Z1311,Z1311⟩,⟨(R u106 (R u100 Z2270 100) 106),Z5982,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨(R u127 Z3258 127),Z6711,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R (R Z4418 u90 90) u126 126),Z7478,Z618⟩,⟨Z1499,(R Z5190 u78 78),Z1499,Z1499⟩,⟨Z2594,(R Z6130 u98 98),Z2594,Z2594⟩,⟨Z3500,Z6899,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,Z7057,(R u65 Z116 65)⟩,⟨Z949,(R (R Z4763 u78 78) u109 109),Z7680,Z949⟩,⟨(R u100 Z1853 100),(R Z5503 u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2884 u52 52),(R Z6353 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z334 79),Z4017,(R Z7204 u88 88),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R (R Z4904 u20 20) u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2096,Z5750,Z2096,Z2096⟩,⟨(R Z3096 u52 52),(R Z6540 u98 98),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4212 u20 20),(R Z7309 u88 88),(R (R Z506 u78 78) u90 90)⟩,⟨Z1392,(R Z5051 u112 112),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6027,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),Z6746,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4510 u126 126),(R Z7505 u88 88),(R Z696 u46 46)⟩,⟨Z1516,(R (R (R Z5230 u20 20) u90 90) u109 109),Z1516,Z1516⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6174,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3578,(R Z6932 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z6961 u98 98),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4680 u112 112),(R Z7537 u88 88),(R u79 Z751 79)⟩,⟨Z1606,(R Z5286 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2717 49),Z6207,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3855,(R Z7097 u98 98),(R u100 Z176 100)⟩,⟨(R u22 Z1025 22),Z4810,Z7732,(R u22 Z1025 22)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z5541 u90 90) u126 126),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u113 Z2947 113),(R Z6400 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z380,(R Z4066 u90 90),Z7229,Z380⟩,⟨Z1277,(R Z4952 u90 90),Z1277,Z1277⟩,⟨Z2189,(R Z5866 u109 109),Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z6599,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4338,(R Z7402 u88 88),Z579⟩,⟨Z1429,(R Z5100 u78 78),Z1429,Z1429⟩,⟨(R u113 Z2526 113),Z6075,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z6798 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z6990,(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R (R Z4720 u112 112) u126 126),Z7569,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5309 u20 20) u112 112) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u22 Z2771 22),Z6248,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3879,Z7144,(R u1 Z206 1)⟩,⟨(R u22 Z1081 22),(R Z4834 u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2002,(R (R (R Z5583 u90 90) u112 112) u126 126),Z2002,Z2002⟩,⟨(R Z2989 u42 42),Z6452,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4122 u20 20) u78 78),(R Z7251 u98 98),(R u1 Z421 1)⟩,⟨Z1298,(R (R Z4975 u90 90) u112 112),Z1298,Z1298⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨(R u63 Z3242 63),Z6655,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z604,(R Z4380 u90 90),Z7437,Z604⟩,⟨Z1471,(R Z5146 u78 78),Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z6108,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z6867,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3730,Z7040,(R u65 Z67 65)⟩,⟨(R Z913 u86 86),(R Z4746 u109 109),Z7625,(R Z913 u86 86)⟩,⟨(R Z1788 u36 36),Z5456,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2849 127),Z6302,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z3983 u20 20),Z7190,(R u102 Z277 102)⟩,⟨(R u22 Z1100 22),Z4891,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5651 u126 126),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3057 127),Z6497,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z465,(R Z4178 u78 78),Z7277,Z465⟩,⟨Z1364,Z5010,Z1364,Z1364⟩,⟨(R u100 Z2277 100),(R Z5991 u98 98),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3263 127),Z6716,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4438,(R Z7489 u88 88),(R u79 Z656 79)⟩,⟨Z1504,(R Z5210 u20 20),Z1504,Z1504⟩,⟨(R u49 Z2609 49),Z6139,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3531,Z6904,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z7070,(R u65 Z127 65)⟩,⟨Z964,(R (R Z4767 u78 78) u126 126),(R Z7691 u98 98),Z964⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5507 u126 126),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2896 116),(R (R Z6362 u88 88) u98 98),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R Z7208 u88 88),(R u79 Z343 79)⟩,⟨(R u22 Z1185 22),(R Z4915 u78 78),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R Z2108 u42 42),Z5826,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u116 Z3106 116),(R Z6548 u98 98),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4232 u20 20),(R Z7314 u88 88),(R u15 Z531 15)⟩,⟨Z1397,(R Z5055 u126 126),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6032,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,Z6751,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),(R Z4540 u112 112),(R Z7511 u88 88),(R u15 Z728 15)⟩,⟨(R u22 Z1520 22),(R (R (R Z5234 u20 20) u90 90) u126 126),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6179 u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3585,Z6939,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z6971,(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z4692 u126 126),(R Z7545 u88 88),(R u79 Z755 79)⟩,⟨Z1630,(R (R Z5291 u20 20) u126 126),Z1630,Z1630⟩,⟨(R u113 Z2732 113),Z6214,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z181,Z3861,Z7102,Z181⟩,⟨Z1063,(R Z4814 u90 90),(R Z7761 u98 98),Z1063⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z5564 u90 90),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u113 Z2956 113),Z6408,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z394,Z4092,Z7236,Z394⟩,⟨(R Z1285 u90 90),Z4960,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2197,(R (R Z5871 u112 112) u126 126),Z2197,Z2197⟩,⟨Z3195,Z6607,Z3195,Z3195⟩⟩,⟨⟨Z585,(R Z4350 u109 109),(R Z7409 u88 88),Z585⟩,⟨Z1439,(R (R Z5109 u78 78) u90 90),Z1439,Z1439⟩,⟨(R u113 Z2530 113),Z6080,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z6805 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,Z7003,(R u1 Z38 1)⟩,⟨Z811,(R Z4728 u126 126),Z7576,Z811⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5418 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6256 u98 98),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,Z7166,(R u65 Z225 65)⟩,⟨(R u22 Z1085 22),(R Z4845 u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2025,Z5587,Z2025,Z2025⟩,⟨(R u106 Z3005 106),Z6466,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4134 u78 78) u90 90),Z7257,(R u65 Z434 65)⟩,⟨Z1302,Z4980,Z1302,Z1302⟩,⟨Z2248,Z5966,Z2248,Z2248⟩,⟨(R u127 Z3248 127),Z6672,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z608,(R (R Z4402 u90 90) u109 109),(R Z7444 u98 98),Z608⟩,⟨Z1481,(R Z5169 u78 78),Z1481,Z1481⟩,⟨(R u49 Z2550 49),(R Z6115 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z6886,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7044,(R u1 Z89 1)⟩,⟨Z935,(R Z4750 u126 126),Z7641,Z935⟩,⟨(R u100 Z1797 100),Z5462,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2859,Z6319,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),(R Z3994 u90 90),Z7194,(R u15 Z308 15)⟩,⟨Z1142,(R Z4896 u109 109),Z1142,Z1142⟩,⟨(R u100 Z2062 100),Z5730,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3068,Z6514,Z3068,Z3068⟩⟩,⟨⟨Z480,(R (R Z4186 u78 78) u126 126),Z7285,Z480⟩,⟨Z1371,Z5033,Z1371,Z1371⟩,⟨(R u106 Z2284 106),Z6003,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u63 Z3267 63),(R Z6721 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z677,(R Z4456 u112 112),(R Z7495 u88 88),Z677⟩,⟨(R u22 Z1508 22),(R (R Z5218 u20 20) u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6150,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3551,Z6908,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z7081,Z139⟩,⟨Z969,(R Z4773 u20 20),Z7703,Z969⟩,⟨Z1891,(R (R Z5516 u90 90) u109 109),Z1891,Z1891⟩,⟨Z2912,(R Z6367 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z353,(R Z4036 u112 112),(R Z7214 u88 88),Z353⟩,⟨Z1192,(R (R Z4920 u78 78) u126 126),Z1192,Z1192⟩,⟨(R Z2135 u109 109),(R Z5833 u112 112),(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨(R u116 Z3112 116),(R Z6563 u98 98),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4242 u20 20),Z7320,(R u79 Z545 79)⟩,⟨Z1404,(R (R Z5062 u20 20) u78 78),Z1404,Z1404⟩,⟨(R Z2478 u46 46),Z6042,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3325,Z6759,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),(R Z4550 u126 126),(R Z7515 u88 88),(R u15 Z735 15)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R Z5243 u20 20) u112 112),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R u116 Z2688 116),Z6186,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3593,Z6945,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z6977,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R Z4704 u109 109),(R Z7551 u88 88),(R u15 Z760 15)⟩,⟨Z1648,(R Z5301 u20 20),Z1648,Z1648⟩,⟨(R u113 Z2743 113),Z6230,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3866,Z7113,(R u100 Z185 100)⟩,⟨(R Z1071 u86 86),(R (R Z4821 u90 90) u109 109),Z7790,(R Z1071 u86 86)⟩,⟨Z1977,(R Z5574 u90 90),Z1977,Z1977⟩,⟨Z2969,Z6424,Z2969,Z2969⟩⟩,⟨⟨(R Z403 u88 88),(R Z4106 u112 112),Z7240,(R Z403 u88 88)⟩,⟨Z1290,Z4964,Z1290,Z1290⟩,⟨Z2204,Z5890,Z2204,Z2204⟩,⟨(R Z3202 u46 46),Z6631,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z591,Z4360,Z7423,Z591⟩,⟨(R Z1443 u90 90),(R (R (R Z5114 u78 78) u90 90) u126 126),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2534 113),Z6095,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z6817,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,Z7025,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4734 u20 20),Z7587,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5427 u90 90) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2823 63),Z6272,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3918 u90 90),Z7175,(R u65 Z233 65)⟩,⟨(R u22 Z1089 22),Z4856,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2030,Z5606,Z2030,Z2030⟩,⟨(R u63 Z3025 63),Z6474,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4146 u78 78),Z7264,(R u65 Z446 65)⟩,⟨Z1306,Z4989,Z1306,Z1306⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5974 u88 88),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3252 127),Z6686,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z614,(R Z4409 u90 90),Z7460,Z614⟩,⟨Z1494,(R (R Z5184 u78 78) u109 109),Z1494,Z1494⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6122,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3493,Z6892,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,Z7048,(R u1 Z103 1)⟩,⟨(R Z940 u20 20),(R Z4755 u78 78),Z7658,(R Z940 u20 20)⟩,⟨Z1817,(R Z5495 u112 112),Z1817,Z1817⟩,⟨(R Z2880 u52 52),Z6346,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z318 15),Z4005,Z7200,(R u15 Z318 15)⟩,⟨Z1168,(R (R Z4900 u112 112) u126 126),Z1168,Z1168⟩,⟨(R u102 (R u100 Z2069 100) 102),(R (R Z5743 u109 109) u112 112),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3087,Z6532,Z3087,Z3087⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4198 u20 20) u90 90),Z7296,(R Z484 u42 42)⟩,⟨Z1382,Z5045,Z1382,Z1382⟩,⟨Z2315,Z6012,Z2315,Z2315⟩,⟨(R u63 Z3271 63),Z6731,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,(R Z4466 u126 126),(R Z7501 u88 88),Z692⟩,⟨Z1512,(R (R Z5222 u20 20) u90 90),Z1512,Z1512⟩,⟨(R u113 Z2634 113),Z6167,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3561,Z6912,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3830,(R (R Z7085 u88 88) u98 98),(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 Z1005 116),(R Z4781 u20 20),Z7711,(R u116 Z1005 116)⟩,⟨(R Z1896 u38 38),(R Z5521 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6380 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z366,Z4044,Z7218,Z366⟩,⟨Z1202,(R Z4926 u20 20),Z1202,Z1202⟩,⟨(R u110 (R u106 Z2168 106) 110),(R (R Z5853 u109 109) u112 112),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u116 Z3117 116),(R Z6568 u98 98),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4250 u20 20) u126 126),(R Z7357 u98 98),(R u79 Z556 79)⟩,⟨Z1413,(R (R Z5071 u20 20) u78 78),Z1413,Z1413⟩,⟨(R u49 Z2511 49),Z6054,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R Z6779 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R Z4634 u112 112),(R Z7521 u88 88),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5255 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6191,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3614,(R (R Z6949 u88 88) u98 98),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z6958 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4648 u126 126),(R (R Z7530 u88 88) u98 98),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5265 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),Z6200,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z173,Z3848,(R Z7094 u88 88),Z173⟩,⟨(R u116 Z1016 116),Z4802,Z7722,(R u116 Z1016 116)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z5538 u90 90) u112 112),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u113 Z2940 113),(R Z6395 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z377,(R Z4056 u20 20),Z7226,Z377⟩,⟨Z1260,(R Z4934 u20 20),Z1260,Z1260⟩,⟨(R u106 Z2178 106),(R (R Z5863 u109 109) u112 112),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3127 63),Z6584,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z569,Z4322,(R Z7399 u88 88),Z569⟩,⟨Z1426,(R Z5094 u78 78),Z1426,Z1426⟩,⟨(R u49 Z2520 49),Z6067,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3359,(R Z6795 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z6984,(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z4714 u112 112),(R Z7566 u88 88),(R u15 Z765 15)⟩,⟨(R Z1657 u88 88),(R (R (R Z5306 u20 20) u109 109) u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u22 Z2762 22),Z6242,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,Z7126,(R u1 Z195 1)⟩,⟨(R u22 Z1078 22),Z4827,Z7848,(R u22 Z1078 22)⟩,⟨Z1989,(R (R (R Z5580 u90 90) u109 109) u126 126),Z1989,Z1989⟩,⟨Z2983,Z6446,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z411 1),Z4116,Z7247,(R u1 Z411 1)⟩,⟨Z1295,(R Z4971 u90 90),Z1295,Z1295⟩,⟨Z2229,Z5955,Z2229,Z2229⟩,⟨(R u63 Z3238 63),Z6648,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z601,(R Z4370 u90 90),(R Z7434 u98 98),Z601⟩,⟨Z1452,(R Z5140 u78 78),Z1452,Z1452⟩,⟨(R u113 Z2539 113),Z6103,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3454,Z6837,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,Z7037,(R u65 Z63 65)⟩,⟨Z864,Z4740,Z7616,Z864⟩,⟨Z1783,Z5440,Z1783,Z1783⟩,⟨(R u127 Z2841 127),Z6292,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u22 Z250 22),(R Z3980 u78 78),Z7186,(R u22 Z250 22)⟩,⟨(R u22 Z1094 22),Z4881,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5648 u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),Z6492,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,(R (R Z4172 u78 78) u109 109),Z7272,Z455⟩,⟨Z1341,Z5006,Z1341,Z1341⟩,⟨(R u106 Z2271 106),Z5984,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3259 127),Z6712,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4420 u90 90) u126 126),Z7481,(R u15 Z621 15)⟩,⟨Z1500,(R (R Z5191 u78 78) u126 126),Z1500,Z1500⟩,⟨(R u49 Z2606 49),(R Z6131 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3505,Z6901,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z7067,(R u65 Z117 65)⟩,⟨Z951,(R (R Z4764 u78 78) u112 112),Z7681,Z951⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5504 u112 112),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2885 u52 52),(R Z6354 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u79 Z335 79),Z4018,(R (R Z7205 u88 88) u98 98),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R Z4906 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2104 u42 42),(R Z5751 u126 126),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u116 Z3099 116),(R Z6543 u98 98),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z512,(R Z4222 u20 20),(R (R Z7310 u88 88) u98 98),Z512⟩,⟨Z1393,(R Z5052 u112 112),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6028,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),Z6747,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4524,(R Z7506 u88 88),(R Z697 u46 46)⟩,⟨(R u22 Z1517 22),(R (R (R Z5231 u20 20) u90 90) u112 112),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u116 Z2680 116),Z6176,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3579,Z6934,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z6962,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),Z4684,(R Z7538 u88 88),(R u79 Z752 79)⟩,⟨Z1617,(R (R Z5288 u20 20) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2719 49),Z6208,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3858,Z7098,(R u100 Z177 100)⟩,⟨(R u22 Z1026 22),Z4811,(R Z7736 u98 98),(R u22 Z1026 22)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5560 u90 90),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u113 Z2952 113),Z6402,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z383,(R Z4068 u90 90),Z7231,Z383⟩,⟨Z1280,Z4953,Z1280,Z1280⟩,⟨Z2191,(R (R Z5867 u109 109) u126 126),Z2191,Z2191⟩,⟨(R u127 Z3165 127),Z6600,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,Z4340,(R Z7403 u88 88),Z580⟩,⟨Z1430,(R (R Z5101 u78 78) u126 126),Z1430,Z1430⟩,⟨(R u113 Z2527 113),Z6076,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z6799 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z6991,Z35⟩,⟨(R u79 Z789 79),Z4722,Z7571,(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5310 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2774 u38 38),Z6250,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3880,Z7151,(R u1 Z207 1)⟩,⟨(R u22 Z1082 22),Z4835,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2015,(R Z5584 u90 90),Z2015,Z2015⟩,⟨(R Z2990 u42 42),(R Z6454 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4124 u20 20) u78 78),(R Z7252 u98 98),(R u1 Z424 1)⟩,⟨Z1299,(R Z4976 u90 90),Z1299,Z1299⟩,⟨Z2240,Z5962,Z2240,Z2240⟩,⟨(R u63 Z3244 63),Z6656,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z605,(R Z4390 u90 90),Z7439,Z605⟩,⟨Z1478,(R (R Z5147 u78 78) u126 126),Z1478,Z1478⟩,⟨(R u49 Z2547 49),Z6110,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z6868,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3732,Z7041,(R u65 Z69 65)⟩,⟨(R Z914 u90 90),(R Z4747 u112 112),Z7626,(R Z914 u90 90)⟩,⟨(R Z1789 u36 36),(R Z5459 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6310 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z3984 u20 20),Z7191,(R u102 Z286 102)⟩,⟨Z1129,Z4892,Z1129,Z1129⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z5662 u126 126),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3061 127),Z6500,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,(R Z4180 u78 78),Z7278,Z471⟩,⟨Z1366,(R Z5011 u126 126),Z1366,Z1366⟩,⟨Z2278,(R Z5992 u98 98),Z2278,Z2278⟩,⟨Z3264,(R Z6717 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R Z7490 u88 88),(R u79 Z658 79)⟩,⟨(R u22 Z1505 22),(R Z5211 u20 20),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2610 49),Z6143,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,Z6905,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,Z7073,(R u65 Z128 65)⟩,⟨Z965,(R Z4769 u20 20),(R Z7695 u98 98),Z965⟩,⟨(R u100 (R Z1866 u98 98) 100),(R Z5508 u126 126),(R u100 (R Z1866 u98 98) 100),(R u100 (R Z1866 u98 98) 100)⟩,⟨(R u116 Z2897 116),(R (R Z6363 u88 88) u98 98),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4030 u109 109),(R Z7209 u88 88),(R u79 Z344 79)⟩,⟨(R u22 Z1186 22),(R (R Z4917 u78 78) u112 112),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u106 Z2112 106),(R (R Z5828 u109 109) u112 112),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u116 Z3108 116),(R Z6550 u98 98),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4236 u20 20) u109 109),(R Z7315 u88 88),(R u79 Z539 79)⟩,⟨Z1398,(R Z5056 u126 126),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6034,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,Z6752,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),Z4542,(R (R Z7512 u88 88) u98 98),(R u15 Z730 15)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R Z5236 u20 20),(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u116 Z2684 116),(R Z6180 u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3587,Z6940,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z6973,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R (R Z4694 u109 109) u112 112),(R Z7546 u88 88),(R u79 Z757 79)⟩,⟨Z1631,(R (R Z5298 u20 20) u109 109),Z1631,Z1631⟩,⟨(R u113 Z2733 113),Z6216,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3862,Z7105,(R u100 Z182 100)⟩,⟨Z1064,(R Z4815 u90 90),(R Z7762 u98 98),Z1064⟩,⟨(R u102 Z1966 102),(R (R Z5565 u90 90) u126 126),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2958 113),(R Z6410 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4098,Z7237,(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),(R Z4961 u109 109),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2198,(R Z5872 u126 126),Z2198,Z2198⟩,⟨Z3199,Z6610,Z3199,Z3199⟩⟩,⟨⟨Z586,(R Z4354 u112 112),(R Z7410 u88 88),Z586⟩,⟨Z1440,(R (R (R Z5111 u78 78) u90 90) u112 112),Z1440,Z1440⟩,⟨(R u113 Z2531 113),Z6082,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3413,Z6806,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,Z7008,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4730 u126 126),Z7577,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5419 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,Z6260,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3885,Z7172,(R u65 Z226 65)⟩,⟨(R u22 Z1086 22),Z4851,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2027,Z5600,Z2027,Z2027⟩,⟨(R (R Z3013 u90 90) u126 126),Z6467,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4136 u78 78) u90 90),Z7259,(R u65 Z437 65)⟩,⟨Z1303,Z4983,Z1303,Z1303⟩,⟨Z2249,Z5968,Z2249,Z2249⟩,⟨(R u127 Z3249 127),Z6681,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z611,(R (R Z4404 u90 90) u109 109),(R Z7447 u98 98),Z611⟩,⟨Z1482,(R (R Z5171 u78 78) u126 126),Z1482,Z1482⟩,⟨(R u49 Z2551 49),(R Z6116 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R Z6887 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7045,(R u1 Z91 1)⟩,⟨Z937,(R (R Z4751 u20 20) u78 78),Z7642,Z937⟩,⟨(R u100 Z1798 100),(R Z5463 u126 126),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2862,Z6328,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z309 15),(R Z3996 u90 90),Z7195,(R u15 Z309 15)⟩,⟨Z1153,(R (R Z4897 u109 109) u126 126),Z1153,Z1153⟩,⟨(R u100 Z2063 100),(R Z5739 u112 112),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3071,Z6516,Z3071,Z3071⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4188 u78 78) u126 126),Z7286,(R Z481 u42 42)⟩,⟨Z1375,Z5034,Z1375,Z1375⟩,⟨(R u100 Z2288 100),Z6004,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3268 63),Z6724,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z679,Z4458,(R Z7496 u88 88),Z679⟩,⟨(R u22 Z1509 22),(R Z5219 u20 20),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6152,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3553,Z6909,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R Z7082 u88 88),Z141⟩,⟨Z998,(R Z4776 u20 20),Z7704,Z998⟩,⟨(R Z1892 u38 38),(R Z5518 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2914 49),(R Z6370 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z357,Z4038,Z7215,Z357⟩,⟨(R u22 Z1196 22),(R Z4922 u20 20),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R Z5834 u112 112) u126 126),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3113,(R Z6564 u98 98),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z550 79),(R Z4244 u20 20),Z7332,(R u79 Z550 79)⟩,⟨Z1406,(R (R Z5067 u20 20) u78 78),Z1406,Z1406⟩,⟨Z2479,(R Z6046 u88 88),Z2479,Z2479⟩,⟨Z3327,Z6762,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z739 15),(R Z4552 u126 126),(R Z7516 u88 88),(R u15 Z739 15)⟩,⟨(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R Z5244 u20 20),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6188,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3595,(R Z6946 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,Z6980,(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R (R Z4706 u109 109) u126 126),(R Z7552 u88 88),(R u15 Z761 15)⟩,⟨(R Z1653 u88 88),(R (R Z5302 u20 20) u126 126),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2744 113),Z6231,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3868,Z7116,(R u100 Z186 100)⟩,⟨(R Z1072 u86 86),(R (R Z4822 u90 90) u112 112),Z7811,(R Z1072 u86 86)⟩,⟨Z1978,(R Z5575 u90 90),Z1978,Z1978⟩,⟨Z2972,Z6428,Z2972,Z2972⟩⟩,⟨⟨(R Z404 u88 88),(R Z4108 u112 112),Z7241,(R Z404 u88 88)⟩,⟨Z1291,(R Z4965 u126 126),Z1291,Z1291⟩,⟨Z2205,Z5902,Z2205,Z2205⟩,⟨(R Z3203 u46 46),Z6632,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z593,Z4362,Z7425,Z593⟩,⟨(R Z1444 u90 90),(R (R Z5123 u78 78) u112 112),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2535 113),Z6098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,Z6822,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3704,Z7026,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4736,(R Z7588 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5428 u90 90),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2826 63),Z6276,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3958 u112 112),Z7176,(R u65 Z237 65)⟩,⟨(R u22 Z1090 22),Z4857,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2038,(R Z5607 u126 126),Z2038,Z2038⟩,⟨(R u63 Z3037 63),Z6476,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4148 u78 78),Z7266,(R u65 Z447 65)⟩,⟨Z1307,Z4991,Z1307,Z1307⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5976 u88 88),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3253 127),Z6687,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z615,(R Z4410 u90 90),Z7472,Z615⟩,⟨Z1495,(R (R Z5187 u78 78) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2572 113),Z6124,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3495,Z6894,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7051,(R u1 Z104 1)⟩,⟨(R Z941 u20 20),(R Z4756 u78 78),Z7671,(R Z941 u20 20)⟩,⟨(R u100 Z1849 100),Z5497,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2881 u52 52),Z6348,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u15 Z320 15),Z4006,Z7201,(R u15 Z320 15)⟩,⟨Z1171,Z4901,Z1171,Z1171⟩,⟨(R u102 Z2072 102),(R Z5747 u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3092 u52 52),(R Z6535 u98 98),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4200 u20 20) u90 90),Z7302,(R Z485 u42 42)⟩,⟨Z1388,(R Z5046 u126 126),Z1388,Z1388⟩,⟨(R Z2318 u46 46),Z6023,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3272 63),(R Z6734 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4468 u126 126),(R (R Z7502 u88 88) u98 98),(R Z693 u46 46)⟩,⟨Z1513,(R (R Z5224 u20 20) u90 90),Z1513,Z1513⟩,⟨(R u113 Z2635 113),Z6168,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3566,Z6915,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3831,(R Z7086 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R u116 Z1006 116),(R Z4782 u20 20),Z7712,(R u116 Z1006 116)⟩,⟨(R u102 Z1900 102),(R (R Z5531 u90 90) u126 126),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2926 49),(R Z6381 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z369,(R Z4046 u126 126),Z7220,Z369⟩,⟨(R Z1207 u20 20),(R Z4929 u20 20),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5857 u112 112),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3120,Z6576,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4252 u20 20) u126 126),Z7381,(R u79 Z557 79)⟩,⟨(R Z1415 u20 20),(R (R (R Z5072 u20 20) u78 78) u126 126),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u49 Z2513 49),Z6056,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3352,Z6782,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R Z4636 u112 112),(R (R Z7524 u88 88) u98 98),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5260 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6192,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3615,(R Z6950 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z6959,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R Z4676 u109 109),(R Z7532 u88 88),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5266 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),Z6203,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3849,Z7095,(R u100 Z174 100)⟩,⟨(R Z1017 u88 88),Z4805,Z7725,(R Z1017 u88 88)⟩,⟨(R u102 Z1953 102),(R Z5539 u90 90),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2943 113),(R Z6398 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z378,Z4062,Z7227,Z378⟩,⟨Z1273,(R Z4935 u20 20),Z1273,Z1273⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z5864 u109 109) u112 112),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3128 63),Z6595,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z574,Z4326,(R Z7400 u88 88),Z574⟩,⟨Z1427,(R (R Z5098 u78 78) u112 112),Z1427,Z1427⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R (R Z6796 u88 88) u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,Z6985,(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R Z4716 u112 112),Z7567,(R u15 Z766 15)⟩,⟨Z1659,(R (R Z5307 u20 20) u112 112),Z1659,Z1659⟩,⟨(R u22 Z2766 22),Z6244,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,Z7127,(R u1 Z200 1)⟩,⟨(R u22 Z1079 22),Z4830,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1990,(R (R Z5581 u90 90) u112 112),Z1990,Z1990⟩,⟨(R Z2986 u42 42),Z6448,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4118 u126 126),(R Z7248 u98 98),(R u1 Z414 1)⟩,⟨Z1296,(R Z4973 u90 90),Z1296,Z1296⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨(R u63 Z3240 63),Z6652,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z602,(R Z4372 u90 90),Z7435,Z602⟩,⟨Z1466,(R (R Z5144 u78 78) u112 112),Z1466,Z1466⟩,⟨(R u113 Z2540 113),Z6104,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,Z6838,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,Z7038,(R u65 Z64 65)⟩,⟨(R Z888 u20 20),Z4743,Z7617,(R Z888 u20 20)⟩,⟨(R Z1786 u36 36),Z5441,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2846 127),(R Z6294 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u22 Z261 22),(R Z3981 u20 20),(R Z7188 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1095 22),(R Z4882 u126 126),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5649 u112 112) u126 126),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3051 127),(R Z6494 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R (R Z4174 u78 78) u112 112),Z7273,Z459⟩,⟨Z1343,(R Z5008 u112 112),Z1343,Z1343⟩,⟨(R u106 Z2272 106),Z5988,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3260 127),Z6713,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4426,Z7482,(R u15 Z622 15)⟩,⟨Z1501,(R (R Z5208 u20 20) u90 90),Z1501,Z1501⟩,⟨(R u49 Z2607 49),(R Z6132 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3506,Z6902,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7068 u88 88),(R u65 Z118 65)⟩,⟨Z960,(R Z4765 u78 78),Z7687,Z960⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5505 u112 112) u126 126),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2886 116),(R Z6358 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4020,(R Z7206 u88 88),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R (R Z4907 u78 78) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2105 u42 42),(R Z5824 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3101,(R Z6544 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),(R Z4224 u20 20),(R Z7311 u88 88),(R u15 Z518 15)⟩,⟨Z1394,(R (R Z5053 u112 112) u126 126),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6030,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),Z6749,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4532,(R Z7507 u88 88),(R u15 Z726 15)⟩,⟨(R u22 Z1518 22),(R (R Z5232 u20 20) u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6177 u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3581,Z6935,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z6965,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4686,(R Z7541 u88 88),(R u79 Z753 79)⟩,⟨Z1627,(R Z5289 u20 20),Z1627,Z1627⟩,⟨(R u113 Z2727 113),Z6210,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z179,Z3859,Z7100,Z179⟩,⟨(R u22 Z1027 22),(R Z4812 u126 126),(R Z7743 u98 98),(R u22 Z1027 22)⟩,⟨(R u102 Z1960 102),(R (R Z5562 u90 90) u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2953 113),Z6404,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z390,Z4072,Z7232,Z390⟩,⟨(R Z1282 u90 90),Z4955,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2192,(R Z5869 u112 112),Z2192,Z2192⟩,⟨Z3182,Z6603,Z3182,Z3182⟩⟩,⟨⟨Z581,Z4346,(R Z7404 u88 88),Z581⟩,⟨Z1437,(R (R Z5103 u78 78) u90 90),Z1437,Z1437⟩,⟨(R u113 Z2528 113),Z6078,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R Z6801 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R Z6992 u98 98),(R u1 Z36 1)⟩,⟨(R u79 Z790 79),Z4724,Z7572,(R u79 Z790 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5311 u20 20) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2782 102),Z6252,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,Z7157,(R u1 Z213 1)⟩,⟨(R u22 Z1083 22),Z4836,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2022,(R (R Z5585 u90 90) u126 126),Z2022,Z2022⟩,⟨(R Z2991 u42 42),(R Z6456 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4130 u78 78),(R Z7255 u98 98),(R u1 Z426 1)⟩,⟨Z1300,(R Z4977 u90 90),Z1300,Z1300⟩,⟨Z2241,Z5963,Z2241,Z2241⟩,⟨(R u63 Z3245 63),Z6667,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z606,(R Z4392 u90 90),Z7442,Z606⟩,⟨Z1479,(R Z5166 u78 78),Z1479,Z1479⟩,⟨(R u49 Z2548 49),Z6112,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,Z6876,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3733,Z7042,(R Z87 u98 98)⟩,⟨(R (R Z915 u86 86) u90 90),Z4748,Z7632,(R (R Z915 u86 86) u90 90)⟩,⟨Z1791,(R Z5460 u112 112),Z1791,Z1791⟩,⟨(R u127 Z2852 127),(R Z6312 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3990,(R Z7192 u98 98),(R (R Z294 u78 78) u86 86)⟩,⟨Z1130,(R Z4893 u126 126),Z1130,Z1130⟩,⟨(R u102 Z2059 102),(R Z5728 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3062 127),Z6508,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z473,(R Z4182 u78 78),Z7281,Z473⟩,⟨Z1369,Z5030,Z1369,Z1369⟩,⟨(R u106 (R u100 Z2282 100) 106),Z5996,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨(R u63 Z3265 63),Z6719,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z4452 u109 109),(R (R Z7491 u88 88) u98 98),(R (R Z669 u78 78) u109 109)⟩,⟨Z1506,(R Z5214 u20 20),Z1506,Z1506⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6144,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3545,Z6906,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,Z7076,(R u65 Z129 65)⟩,⟨Z966,(R (R Z4770 u20 20) u90 90),Z7697,Z966⟩,⟨Z1871,(R Z5510 u90 90),Z1871,Z1871⟩,⟨(R u116 Z2902 116),(R (R Z6364 u88 88) u98 98),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4032 u109 109),(R Z7210 u88 88),(R u79 Z346 79)⟩,⟨Z1190,(R Z4918 u78 78),Z1190,Z1190⟩,⟨(R u106 Z2113 106),(R Z5829 u109 109),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3110,(R Z6552 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4238 u20 20) u112 112),(R Z7318 u88 88),(R u79 Z543 79)⟩,⟨Z1400,(R (R Z5058 u20 20) u78 78),Z1400,Z1400⟩,⟨(R Z2475 u46 46),Z6035,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨Z3320,Z6753,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),Z4544,(R Z7513 u88 88),(R u15 Z731 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z5239 u20 20),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6182,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3589,Z6941,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z6975,(R u65 Z23 65)⟩,⟨Z758,(R (R Z4696 u109 109) u112 112),(R Z7547 u88 88),Z758⟩,⟨Z1644,(R (R Z5299 u20 20) u112 112),Z1644,Z1644⟩,⟨(R u113 Z2738 113),Z6227,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3863,Z7106,(R u100 Z183 100)⟩,⟨Z1069,(R Z4818 u90 90),(R Z7768 u98 98),Z1069⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z5572 u90 90) u109 109),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2961,(R Z6412 u98 98),Z2961,Z2961⟩⟩,⟨⟨Z401,Z4100,(R Z7238 u98 98),Z401⟩,⟨Z1287,(R Z4962 u112 112),Z1287,Z1287⟩,⟨Z2199,Z5879,Z2199,Z2199⟩,⟨(R Z3200 u46 46),Z6612,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z588,(R Z4356 u112 112),Z7411,Z588⟩,⟨(R Z1441 u90 90),(R (R Z5112 u78 78) u90 90),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2532 113),Z6083,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z6812,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,Z7020,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4732 u126 126),Z7581,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5420 u90 90),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2814 63),Z6267,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,Z7173,(R u65 Z227 65)⟩,⟨(R u22 Z1087 22),Z4853,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2028,(R Z5604 u112 112),Z2028,Z2028⟩,⟨Z3018,Z6468,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R Z4138 u78 78),Z7260,(R u65 Z440 65)⟩,⟨Z1304,(R Z4987 u112 112),Z1304,Z1304⟩,⟨Z2252,Z5972,Z2252,Z2252⟩,⟨(R u127 Z3250 127),Z6682,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z612,(R (R Z4406 u90 90) u112 112),(R Z7448 u98 98),Z612⟩,⟨Z1490,(R Z5180 u78 78),Z1490,Z1490⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6118,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3488,Z6889,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7046,(R u1 Z92 1)⟩,⟨(R Z938 u20 20),(R Z4753 u78 78),(R Z7647 u98 98),(R Z938 u20 20)⟩,⟨(R u100 Z1799 100),Z5486,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2873,Z6330,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z315 15),Z3998,Z7196,(R u15 Z315 15)⟩,⟨Z1154,(R Z4898 u112 112),Z1154,Z1154⟩,⟨Z2066,Z5740,Z2066,Z2066⟩,⟨Z3075,Z6526,Z3075,Z3075⟩⟩,⟨⟨(R Z482 u42 42),(R Z4194 u20 20),Z7292,(R Z482 u42 42)⟩,⟨Z1376,(R Z5043 u112 112),Z1376,Z1376⟩,⟨Z2312,Z6008,Z2312,Z2312⟩,⟨(R u63 Z3269 63),Z6726,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z683,Z4460,(R Z7499 u88 88),Z683⟩,⟨Z1510,(R Z5220 u20 20),Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6163,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,Z6910,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3828,(R Z7083 u88 88),(R Z162 u20 20)⟩,⟨(R u116 Z1000 116),(R Z4778 u20 20),Z7706,(R u116 Z1000 116)⟩,⟨(R Z1893 u38 38),(R Z5519 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2917 49),(R Z6374 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z360,Z4040,Z7216,Z360⟩,⟨(R u22 Z1197 22),(R (R Z4923 u20 20) u90 90),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u106 Z2165 106),Z5835,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u116 Z3114 116),(R Z6566 u98 98),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4246 u20 20),Z7341,(R u79 Z551 79)⟩,⟨Z1407,(R (R (R Z5069 u20 20) u78 78) u112 112),Z1407,Z1407⟩,⟨(R u49 Z2509 49),(R Z6048 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z6763,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),Z4628,(R Z7517 u88 88),(R u15 Z741 15)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),(R Z5245 u20 20),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6189,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3596,(R Z6947 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,Z6981,(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R (R Z4708 u109 109) u126 126),(R Z7555 u88 88),(R u15 Z762 15)⟩,⟨(R Z1654 u88 88),(R (R (R Z5303 u20 20) u109 109) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2745 113),Z6232,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3873,Z7117,(R u100 Z187 100)⟩,⟨(R Z1074 u86 86),(R Z4823 u90 90),Z7825,(R Z1074 u86 86)⟩,⟨Z1980,(R (R Z5576 u90 90) u126 126),Z1980,Z1980⟩,⟨Z2976,Z6430,Z2976,Z2976⟩⟩,⟨⟨(R Z405 u88 88),Z4110,Z7242,(R Z405 u88 88)⟩,⟨Z1292,(R Z4966 u90 90),Z1292,Z1292⟩,⟨Z2212,Z5906,Z2212,Z2212⟩,⟨(R u63 Z3234 63),Z6635,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z594,Z4364,Z7428,Z594⟩,⟨Z1445,(R Z5124 u78 78),Z1445,Z1445⟩,⟨(R u113 Z2536 113),Z6099,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z6827,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7029,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4737 u90 90),(R Z7591 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5429 u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2834 127),Z6286,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3974,Z7177,(R u65 Z239 65)⟩,⟨(R u22 Z1091 22),(R Z4858 u126 126),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2039,Z5629,Z2039,Z2039⟩,⟨Z3042,Z6488,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z449 65),(R Z4160 u78 78),Z7267,(R u65 Z449 65)⟩,⟨Z1308,Z4999,Z1308,Z1308⟩,⟨(R (R Z2266 u36 36) u42 42),Z5978,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3254 127),Z6688,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z616,(R Z4411 u90 90),Z7474,Z616⟩,⟨Z1496,(R (R Z5188 u78 78) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2574 113),Z6126,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3496,Z6895,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z113,Z3760,Z7052,Z113⟩,⟨Z943,(R Z4757 u78 78),Z7672,Z943⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5499 u109 109) u112 112),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2882 u52 52),(R Z6350 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u79 Z328 79),Z4007,(R Z7202 u88 88),(R u79 Z328 79)⟩,⟨Z1174,(R Z4902 u126 126),Z1174,Z1174⟩,⟨(R u100 Z2075 100),(R Z5748 u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z3093 u52 52),(R Z6536 u98 98),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4204 u20 20),(R Z7307 u88 88),(R u106 Z489 106)⟩,⟨Z1389,(R Z5048 u109 109),Z1389,Z1389⟩,⟨(R Z2319 u46 46),Z6024,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3273 63),Z6735,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4492,(R Z7503 u88 88),(R Z694 u46 46)⟩,⟨(R u22 Z1514 22),(R (R Z5227 u20 20) u90 90),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2636 113),Z6170,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,Z6916,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3832,(R Z7088 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z1010,(R (R Z4783 u20 20) u126 126),Z7716,Z1010⟩,⟨(R u102 Z1901 102),(R Z5534 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2929 49),(R Z6383 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z372,(R Z4048 u126 126),Z7221,Z372⟩,⟨Z1235,(R Z4931 u20 20),Z1235,Z1235⟩,⟨(R u106 Z2172 106),(R (R Z5859 u112 112) u126 126),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3124,Z6579,Z3124,Z3124⟩⟩,⟨⟨Z562,(R Z4314 u90 90),Z7383,Z562⟩,⟨(R Z1416 u20 20),(R (R Z5088 u78 78) u90 90),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2514 49),(R Z6062 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,Z6791,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z745 79),Z4638,(R (R Z7525 u88 88) u98 98),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5262 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 Z2695 116),(R Z6194 u98 98),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3616,(R Z6952 u88 88),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39149 ok39149)
