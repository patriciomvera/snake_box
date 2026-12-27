import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s16247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864783495485456424) (lf 57349) (lf 57349)) (node (lf 127554691580068) (lf 8560090972305744085012) (lf 127554691580068) (lf 127554691580068)) (lf 942187) (lf 3506497)) (node (node (lf 756683911430455428) (lf 122606552866852) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1107989974220161190) (lf 1062977062656868400) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 109412288176133265261412394) (lf 3309941)) (node (node (lf 10134659219) (lf 1004410480183771174) (lf 10134659219) (lf 10134659219)) (lf 14027382981) (lf 2007157) (lf 927847087293972544)) (node (node (lf 1826967) (lf 1062977070374420584) (lf 1826967) (lf 1826967)) (lf 1089990970752647314) (lf 8658034785) (lf 85769960259608))) (node (node (node (lf 1204363) (lf 11677728814) (lf 1204363) (lf 1204363)) (node (lf 1351821) (lf 990882084149395492) (lf 1351821) (lf 1351821)) (lf 7047258181) (lf 3359055)) (node (node (lf 15944059559941) (lf 1004423672310235144) (lf 15944059559941) (lf 15944059559941)) (lf 991257) (lf 16175177963) (lf 3539327)) (node (node (lf 5838659603) (lf 107756703440944) (lf 5838659603) (lf 5838659603)) (lf 15638077577) (lf 8121147509) (lf 113260637192270)) (node (node (lf 105563922071696) (lf 747672308155727880) (lf 105563922071696) (lf 105563922071696)) (lf 16443285653) (lf 3211529) (lf 100063611633688))) (node (node (node (lf 9463472261) (lf 12885688384) (lf 9463472261) (lf 9463472261)) (node (lf 26941189333009) (lf 1098969576328527910) (lf 26941189333009) (lf 26941189333009)) (lf 7986815079) (lf 3277149)) (node (node (lf 13892722831) (lf 1062972117002059788) (lf 13892722831) (lf 13892722831)) (lf 2072733) (lf 8855513644349823500462) (lf 89619862323216)) (node (node (lf 12550627475) (lf 1004411581708681284) (lf 12550627475) (lf 12550627475)) (lf 61028331806795) (lf 68727732019293) (lf 85771570872336)) (node (node (lf 88859811120685952419553314) (lf 9002677717688710758412) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 138003407790235) (lf 3424537) (lf 14630469656))) (node (node (node (lf 10134560903) (lf 138553095848026) (lf 10134560903) (lf 10134560903)) (node (lf 417813) (lf 1062957271447273520) (lf 417813) (lf 417813)) (lf 13282160193960349040680) (lf 3228009)) (node (node (lf 88520417976457) (lf 1004393987374891044) (lf 88520417976457) (lf 88520417976457)) (lf 1630403) (lf 1085498367919587536) (lf 89620667432988)) (node (node (lf 10537312397) (lf 1004418179181199434) (lf 10537312397) (lf 10537312397)) (lf 1513271053890756686) (lf 2105591) (lf 9664659472)) (node (node (lf 7046766631) (lf 6125057704176870785044) (lf 7046766631) (lf 7046766631)) (lf 778331) (lf 3326247) (lf 92369446043676)))) (node (node (node (node (lf 155659) (lf 131952670539816) (lf 155659) (lf 155659)) (node (lf 32438747488267) (lf 9002947938064399990804) (lf 32438747488267) (lf 32438747488267)) (lf 1892581) (lf 3195205)) (node (node (lf 5033271307) (lf 122609640030271) (lf 5033271307) (lf 5033271307)) (node (lf 532535) (lf 9002902918560800620594) (lf 532535) (lf 532535)) (lf 16040943819) (lf 3449251)) (node (node (lf 12013723795) (lf 1004418176765280294) (lf 12013723795) (lf 12013723795)) (lf 1712327) (lf 13724936103172250681444) (lf 1080969474624847936)) (node (node (lf 2214830105) (lf 7231754255613330292744) (lf 2214830105) (lf 2214830105)) (lf 1728661) (lf 17249050865) (lf 837765192095219736))) (node (node (node (lf 1597587) (lf 927837187193028654) (lf 1597587) (lf 1597587)) (node (lf 129753781928076) (lf 7674647265562168016932) (lf 129753781928076) (lf 129753781928076)) (lf 7315693605) (lf 3539279)) (node (node (lf 9731940491) (lf 1004384090159480844) (lf 9731940491) (lf 9731940491)) (lf 8120508441) (lf 1135039063399416036) (lf 10939531331)) (node (node (lf 13745439023113) (lf 122609640030256) (lf 13745439023113) (lf 13745439023113)) (lf 58829979639883) (lf 13872528070710259515496) (lf 10939727968)) (node (node (lf 352291) (lf 882780298319101960) (lf 352291) (lf 352291)) (lf 12618104422856248672326) (lf 3326217) (lf 981886979388424216))) (node (node (node (lf 11074117765) (lf 105561170116672) (lf 11074117765) (lf 11074117765)) (node (lf 62125695688721) (lf 891806189405732906) (lf 62125695688721) (lf 62125695688721)) (lf 7986798663) (lf 3440993)) (node (node (lf 1187857) (lf 1004396185324437524) (lf 1187857) (lf 1187857)) (lf 516143) (lf 62129722695761) (lf 105557411520536)) (node (node (lf 1286173) (lf 1004423676336767044) (lf 1286173) (lf 1286173)) (lf 100949364644900102929465358) (lf 14020102025499227619420) (lf 756683908678221840)) (node (node (lf 127005875314855) (lf 801717702841729036) (lf 127005875314855) (lf 127005875314855)) (lf 9224371956382669815962) (lf 3359007) (lf 16912449560))) (node (node (node (lf 11208417415) (lf 16107110512) (lf 11208417415) (lf 11208417415)) (node (lf 7852154901) (lf 1044943972181000240) (lf 7852154901) (lf 7852154901)) (lf 16175145191) (lf 3178861)) (node (node (lf 7674566190327676371080) (lf 1004410480049553444) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 178125514752004) (lf 1990771) (lf 864783498371137576)) (node (node (lf 221207) (lf 1099000918181838922) (lf 221207) (lf 221207)) (lf 14027448465) (lf 2056431) (lf 79172891050000)) (node (node (lf 57727649128485) (lf 9002749779680795328532) (lf 57727649128485) (lf 57727649128485)) (lf 1827023) (lf 3326251) (lf 864776898415689756)))) (node (node (node (node (lf 1138821) (lf 8855364989270316662824) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 6567788577942053109796) (lf 12550791339) (lf 12550791339)) (lf 1925351) (lf 3342661)) (node (node (lf 5033517067) (lf 1004384089891045384) (lf 5033517067) (lf 5033517067)) (node (lf 4362526745) (lf 8117504248913009967172) (lf 4362526745) (lf 4362526745)) (lf 68727060930667) (lf 3391869)) (node (node (lf 1946329107) (lf 1099000915765919782) (lf 1946329107) (lf 1946329107)) (lf 1712325) (lf 8121147479) (lf 14631067738)) (node (node (lf 2214797329) (lf 7231790284410349322248) (lf 2214797329) (lf 2214797329)) (lf 1810629) (lf 3187075) (lf 1080959575597105176))) (node (node (node (lf 2483101701) (lf 1135002771931463726) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122137102) (lf 8560226089090658467876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16443580645) (lf 3277139)) (node (node (lf 3154255887) (lf 122604942131212) (lf 3154255887) (lf 3154255887)) (lf 11585104751532957843482) (lf 7449960527) (lf 819744752043212816)) (node (node (lf 10330320810210796666888) (lf 134148203733040) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12175328513094792527882) (lf 8389615675) (lf 819734300642705424)) (node (node (lf 1400995) (lf 1062924286098276360) (lf 1400995) (lf 1400995)) (lf 67626206978131) (lf 3326221) (lf 1135009369000722456))) (node (node (node (lf 2617319431) (lf 13825212494) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 9002812842170206535722) (lf 1466419) (lf 1466419)) (lf 15638257831) (lf 3539297)) (node (node (lf 44531361882121) (lf 1004411578487455764) (lf 44531361882121) (lf 44531361882121)) (lf 1564847) (lf 62129454063665) (lf 1335320)) (node (node (lf 18143888187405) (lf 1004413780866187334) (lf 18143888187405) (lf 18143888187405)) (lf 8781650092566125297862) (lf 17249050861) (lf 783705508053106704)) (node (node (lf 8486322021408760414342) (lf 1044912086343614476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 68725718605853) (lf 3522847) (lf 119854821228568))) (node (node (node (lf 9740061023700435124228) (lf 981897974907617358) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7852040213) (lf 1044946171204288560) (lf 7852040213) (lf 7852040213)) (lf 1925227) (lf 3342701)) (node (node (lf 936836693155217544) (lf 1004418176631062564) (lf 936836693155217544) (lf 936836693155217544)) (lf 1630279) (lf 7986896947) (lf 100066497658934)) (node (node (lf 1319055) (lf 1099000918584492112) (lf 1319055) (lf 1319055)) (lf 63228026216531) (lf 1958111) (lf 819740897712504856)) (node (node (lf 3288670217) (lf 882786895388868628) (lf 3288670217) (lf 3288670217)) (lf 12987084341976450695200) (lf 3326265) (lf 138548935098396)))) (node (node (node (node (lf 1138823) (lf 819750797746552878) (lf 1138823) (lf 1138823)) (node (lf 15906201765) (lf 801730896981262372) (lf 15906201765) (lf 15906201765)) (lf 1990819) (lf 3244363)) (node (node (lf 13624500363) (lf 1004410478170505224) (lf 13624500363) (lf 13624500363)) (lf 532505) (lf 1639371844329750628) (lf 3383707)) (node (node (lf 85771907383428) (lf 1004423674591936554) (lf 85771907383428) (lf 85771907383428)) (lf 1613961) (lf 7986798679) (lf 1335416)) (node (node (lf 6510092321) (lf 6567779555349635563528) (lf 6510092321) (lf 6510092321)) (lf 1613973) (lf 3293443) (lf 864791188308672536))) (node (node (node (lf 4630618117) (lf 12483231802) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 801731996492890150) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16443547813) (lf 3539287)) (node (node (lf 5301985295) (lf 1004413776973873164) (lf 5301985295) (lf 5301985295)) (lf 1532061) (lf 16175194319) (lf 927831143100301328)) (node (node (lf 3959644179) (lf 1004423675128807474) (lf 3959644179) (lf 3959644179)) (lf 1053955576127045770) (lf 16846315739) (lf 79171279847440)) (node (node (lf 11342749829) (lf 9002947931467330224136) (lf 11342749829) (lf 11342749829)) (lf 67626072694859) (lf 3490065) (lf 1080969471201902616))) (node (node (node (lf 2617434119) (lf 786518) (lf 2617434119) (lf 2617434119)) (node (lf 102816619585683) (lf 936856480001851440) (lf 102816619585683) (lf 102816619585683)) (lf 1908841) (lf 3309923)) (node (node (lf 82209907429036952849072140) (lf 1004423673115541524) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 565315) (lf 132507192107217) (lf 864780749122306076)) (node (node (lf 10478164982626875818004) (lf 1044957722384859206) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 62128917192783) (lf 9445872513900345131228) (lf 864770301345923088)) (node (node (lf 3288670247) (lf 8117450174931155845132) (lf 3288670247) (lf 3288670247)) (lf 16980353181) (lf 3326245) (lf 138546787385368))) (node (node (node (lf 9731907719) (lf 1080983765390327898) (lf 9731907719) (lf 9731907719)) (node (lf 65424633159703) (lf 1062963868517138480) (lf 65424633159703) (lf 65424633159703)) (lf 7315742763) (lf 3482023)) (node (node (lf 5570207763) (lf 1099000915631702052) (lf 5570207763) (lf 5570207763)) (lf 12027736550504854511682) (lf 16577880243) (lf 102265520914490)) (node (node (lf 1269903) (lf 1099000918718709842) (lf 1269903) (lf 1269903)) (lf 12470404365078690807826) (lf 8658067577) (lf 927827290380009496)) (node (node (lf 92919941079177) (lf 1044916484390125588) (lf 92919941079177) (lf 92919941079177)) (lf 876645) (lf 3350935) (lf 100066832859176))))) (node (node (node (node (node (lf 90119) (lf 113260972589096) (lf 90119) (lf 90119)) (node (lf 1044928033423917192) (lf 9002893894868871446548) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 876579) (lf 3522881)) (node (node (lf 1138699) (lf 122606687084582) (lf 1138699) (lf 1138699)) (node (lf 1107989974220161174) (lf 1099005860212703280) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16040960235) (lf 3252619)) (node (node (lf 10403094675) (lf 1004411579695415334) (lf 10403094675) (lf 10403094675)) (lf 1630405) (lf 8389566579) (lf 105564055715904)) (node (node (lf 1826959) (lf 1099005867393450088) (lf 1826959) (lf 1826959)) (lf 1810643) (lf 8657969249) (lf 1134992876326060056))) (node (node (node (lf 1335435) (lf 131953073193006) (lf 1335435) (lf 1335435)) (node (lf 1941669) (lf 1044925280483147812) (lf 1941669) (lf 1941669)) (lf 7047258149) (lf 3408207)) (node (node (lf 9887580933094851559428) (lf 1044957718224109576) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 4362412057) (lf 16980484331) (lf 92369916026920)) (node (node (lf 12282159251) (lf 122608700391472) (lf 12282159251) (lf 12282159251)) (lf 1908873) (lf 70926621122665) (lf 1080977171206242382)) (node (node (lf 1335331) (lf 8560036922513145774088) (lf 1335331) (lf 1335331)) (lf 1098999269451923604) (lf 3227913) (lf 1135007169977434136))) (node (node (node (lf 10000343173) (lf 12885884992) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688745) (lf 9002812839971183280166) (lf 62125695688745) (lf 62125695688745)) (lf 7047274567) (lf 3318163)) (node (node (lf 13892706443) (lf 1099000914021089292) (lf 13892706443) (lf 13892706443)) (lf 138551351525532) (lf 1974385) (lf 1134996725959720976)) (node (node (lf 14698111123) (lf 1004413780731969604) (lf 14698111123) (lf 14698111123)) (lf 61028331806791) (lf 70926889558109) (lf 702640714760290320)) (node (node (lf 88859811084653856798556166) (lf 738667307924226060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8191345281055680184474) (lf 3391773) (lf 786456))) (node (node (node (lf 11208302727) (lf 16107044960) (lf 11208302727) (lf 11208302727)) (node (lf 958515) (lf 1098986069003108400) (lf 958515) (lf 958515)) (lf 13282196222757368004648) (lf 3309929)) (node (node (lf 114908697043081) (lf 1004396186398179364) (lf 114908697043081) (lf 114908697043081)) (lf 1663171) (lf 1153054011731837136) (lf 89620667629596)) (node (node (lf 8117288054694580748428) (lf 1004423676739420234) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1513262256791076880) (lf 2105583) (lf 138548129792016)) (node (node (lf 57727112241161) (lf 738671705970737172) (lf 57727112241161) (lf 57727112241161)) (lf 778327) (lf 3162411) (lf 8855220867485170778140)))) (node (node (node (node (lf 286739) (lf 11275272232) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 9003056024455457079316) (lf 58827831894059) (lf 58827831894059)) (lf 1925349) (lf 3227973)) (node (node (lf 2885804043) (lf 122610311200831) (lf 2885804043) (lf 2885804043)) (node (lf 450601) (lf 9002947954557074407474) (lf 450601) (lf 450601)) (lf 16846250187) (lf 3187075)) (node (node (lf 12013756563) (lf 1004423674323501094) (lf 12013756563) (lf 12013756563)) (lf 14027382921) (lf 138554908754148) (lf 105564055994432)) (node (node (lf 2214830097) (lf 6051198663690790535176) (lf 2214830097) (lf 2214830097)) (lf 14832787605) (lf 17249050817) (lf 864786790262095896))) (node (node (node (lf 7158066364012550996100) (lf 1080959575597514798) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 8560090981101837107236) (lf 1433647) (lf 1433647)) (lf 7852564549) (lf 3211601)) (node (node (lf 9731940485) (lf 1004392886252634124) (lf 9731940485) (lf 9731940485)) (lf 11511308769138040963096) (lf 1957999) (lf 89619861536784)) (node (node (lf 18143619751945) (lf 122610311200816) (lf 18143619751945) (lf 18143619751945)) (lf 50033081278475) (lf 2056315) (lf 138549404860512)) (node (node (lf 417827) (lf 936823494652854280) (lf 417827) (lf 417827)) (lf 12618104422856248672278) (lf 3178765) (lf 102261024309272))) (node (node (node (lf 11074183301) (lf 1080969471739166784) (lf 11074183301) (lf 11074183301)) (node (lf 62125695639569) (lf 936842186350526506) (lf 62125695639569) (lf 62125695639569)) (lf 7986798631) (lf 3473761)) (node (node (lf 9346855575561) (lf 122605479002132) (lf 9346855575561) (lf 9346855575561)) (lf 1581247) (lf 62129722695729) (lf 105564055535640)) (node (node (lf 15944730714125) (lf 1044957722250641476) (lf 15944730714125) (lf 15944730714125)) (lf 100949364644900102929432590) (lf 14020102025499227553884) (lf 8855193839290336739344)) (node (node (lf 6715398561535624495238) (lf 882782497342357516) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1810525) (lf 3440927) (lf 113256140750872))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (node (lf 303125) (lf 1062958370958917680) (lf 303125) (lf 303125)) (lf 15638257833) (lf 3195245)) (node (node (lf 936828446616682632) (lf 1004411579561197604) (lf 936828446616682632) (lf 936828446616682632)) (lf 1459221259480481796) (lf 7852679251) (lf 1080956280485314600)) (node (node (lf 86441664369572614215221262) (lf 1004418179583852624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 16174948497) (lf 2056415) (lf 1080943083460100112)) (node (node (lf 2751766537) (lf 765693303735009300) (lf 2751766537) (lf 2751766537)) (lf 70925010313297) (lf 3359023) (lf 119857237147676)))) (node (node (node (node (lf 1204357) (lf 8855419032465845207080) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 7674593222366639472676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1990887) (lf 3162439)) (node (node (lf 13624254603) (lf 1004392885984198664) (lf 13624254603) (lf 13624254603)) (node (lf 8120705079) (lf 9002947964452679057476) (lf 8120705079) (lf 8120705079)) (lf 68727060930661) (lf 3416479)) (node (node (lf 1946361877) (lf 1004410480452206634) (lf 1946361877) (lf 1946361877)) (lf 15638077637) (lf 8121147447) (lf 786467)) (node (node (lf 6509830169) (lf 9002677715489687502856) (lf 6509830169) (lf 6509830169)) (lf 2007261) (lf 3219847) (lf 95665565057048))) (node (node (node (lf 4630585349) (lf 864791192066850870) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943849737030778894) (lf 9002947946860493013028) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 15638241445) (lf 3342675)) (node (node (lf 5301739535) (lf 1004400582834143244) (lf 5301739535) (lf 5301739535)) (lf 12550824107) (lf 7449731119) (lf 837759150552727568)) (node (node (lf 1946378259) (lf 134155384815664) (lf 1946378259) (lf 1946378259)) (lf 12175328519691862294538) (lf 8255332443) (lf 837748699420622864)) (node (node (lf 1466531) (lf 1098953083654111240) (lf 1466531) (lf 1466531)) (lf 51133398278171) (lf 3375377) (lf 12885426200))) (node (node (node (lf 4764803079) (lf 131955220676686) (lf 4764803079) (lf 4764803079)) (node (lf 3959873587) (lf 936846584397054000) (lf 3959873587) (lf 3959873587)) (lf 16040911015) (lf 3162467)) (node (node (lf 44532435656717) (lf 1004413777510744084) (lf 44532435656717) (lf 44532435656717)) (lf 1581121) (lf 111225898279995991998988336) (lf 1597464)) (node (node (lf 51129505521677) (lf 1004417079401119814) (lf 51129505521677) (lf 51129505521677)) (lf 8191291231262545068174) (lf 16980549869) (lf 819734305072136208)) (node (node (lf 8486322024707295297670) (lf 1062926485121531916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 68725987057693) (lf 3195173) (lf 1135026961187029016))) (node (node (node (lf 9740061028098481635332) (lf 8855419053356566134862) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1499191) (lf 945870276460675120) (lf 1499191) (lf 1499191)) (lf 7449976939) (lf 3285391)) (node (node (lf 1204243) (lf 1004423674189283364) (lf 1204243) (lf 1204243)) (lf 56630687948871) (lf 8255332435) (lf 1080963977066709046)) (node (node (lf 1564833) (lf 1004423677276291154) (lf 1564833) (lf 1564833)) (lf 50033618214931) (lf 1827007) (lf 837755296490422296)) (node (node (lf 7046832169) (lf 891794094777827348) (lf 7046832169) (lf 7046832169)) (lf 106390194929471084095471648) (lf 3359035) (lf 927827290917290012)))) (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (node (lf 1400973) (lf 882795691481890852) (lf 1400973) (lf 1400973)) (lf 8929278100447367282850) (lf 3260747)) (node (node (lf 7453250302387237781643) (lf 1004411577682149384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 991297) (lf 1639378441600868458) (lf 3408255)) (node (node (lf 1237015) (lf 1044957720505810986) (lf 1237015) (lf 1237015)) (lf 15637979273) (lf 16577880247) (lf 1597560)) (node (node (lf 10805813393) (lf 8560027915313891016712) (lf 10805813393) (lf 10805813393)) (lf 2007189) (lf 3318163) (lf 12214255640))) (node (node (node (lf 2483200005) (lf 1080966173204283450) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664227982) (lf 936839987327270950) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15369543845) (lf 3359067)) (node (node (lf 9731956875) (lf 1004418175020449804) (lf 9731956875) (lf 9731956875)) (lf 2072763) (lf 16175194287) (lf 981874338628845584)) (node (node (lf 6107389979) (lf 1044957721042681906) (lf 6107389979) (lf 6107389979)) (lf 1053962173196812426) (lf 16846119099) (lf 1080943082922508304)) (node (node (lf 15369314469) (lf 8707908112678497615880) (lf 15369314469) (lf 15369314469)) (lf 50033349713947) (lf 3522833) (lf 105561169854488))) (node (node (node (lf 4764917767) (lf 14630518874) (lf 4764917767) (lf 4764917767)) (node (lf 1089971177395601554) (lf 945863679390810160) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 66528037642343) (lf 3342691)) (node (node (lf 82209907429036952849072136) (lf 1044957719029415956) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 581699) (lf 141303419347177) (lf 10940022812)) (node (node (lf 10478164982626875817996) (lf 1062972120894373958) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 53331750412305) (lf 1007735) (lf 113259361976336)) (node (node (lf 26940786663433) (lf 8707800028486463782924) (lf 26940786663433) (lf 26940786663433)) (lf 138553297944732) (lf 3162407) (lf 131949449314328))) (node (node (node (lf 11342520455) (lf 131949449314400) (lf 11342520455) (lf 11342520455)) (node (lf 100617327796375) (lf 1098992666072973360) (lf 100617327796375) (lf 100617327796375)) (lf 7449960523) (lf 3506545)) (node (node (lf 5570224147) (lf 1004396186532397094) (lf 5570224147) (lf 5570224147)) (lf 12027736546106338197510) (lf 16846315699) (lf 102265521111098)) (node (node (lf 1564827) (lf 1044957723861254236) (lf 1564827) (lf 1564827)) (lf 12470512451469747699730) (lf 8658067569) (lf 981870486713761816)) (node (node (lf 128104447402149) (lf 1062930883168043028) (lf 128104447402149) (lf 128104447402149)) (lf 942181) (lf 3375425) (lf 819747499211669544))))) (node (node (node (node (node (lf 155655) (lf 119858042454056) (lf 155655) (lf 155655)) (node (lf 127554691580040) (lf 9002902902068126203924) (lf 127554691580040) (lf 127554691580040)) (lf 942115) (lf 3547567)) (node (node (lf 1812045835) (lf 122608700391487) (lf 1812045835) (lf 1812045835)) (node (lf 1107989974220062870) (lf 1099008059235991600) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16846266603) (lf 3375481)) (node (node (lf 12013707411) (lf 1004413778718703654) (lf 12013707411) (lf 12013707411)) (lf 15637995717) (lf 8389599349) (lf 981890282822516800)) (node (node (lf 8191210140627507527822) (lf 1099008066416705644) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1728709) (lf 8657969217) (lf 11274616856))) (node (node (node (lf 1597579) (lf 11677925422) (lf 1597579) (lf 1597579)) (node (lf 15906152589) (lf 1062939679261065252) (lf 15906152589) (lf 15906152589)) (lf 7852630117) (lf 3457359)) (node (node (lf 1206973497100812292) (lf 1062972116733624328) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 8120705065) (lf 16175177957) (lf 105564055560256)) (node (node (lf 12282159239) (lf 122608834625584) (lf 12282159239) (lf 12282159239)) (lf 1044949476048404616) (lf 8658034805) (lf 1135020366734786638)) (node (node (lf 303139) (lf 765686706665242632) (lf 303139) (lf 303139)) (lf 65426781003847) (lf 3260681) (lf 12482723864))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622097) (lf 8560226090190170095654) (lf 35737416622097) (lf 35737416622097)) (lf 7047274535) (lf 3375457)) (node (node (lf 13892706439) (lf 1004392886789505044) (lf 13892706439) (lf 13892706439)) (lf 532543) (lf 62129856946281) (lf 89620666875928)) (node (node (lf 14698111115) (lf 1004417079266902084) (lf 14698111115) (lf 14698111115)) (lf 61028197556295) (lf 70926889492573) (lf 92368640737296)) (node (node (lf 88859811120682653817520134) (lf 8117306059743079727116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9224371956933029675162) (lf 3490077) (lf 16107044888))) (node (node (node (lf 13355786375) (lf 983136) (lf 13355786375) (lf 13355786375)) (node (lf 3422855189) (lf 936857579513495600) (lf 3422855189) (lf 3422855189)) (lf 13282196226605860044840) (lf 3342697)) (node (node (lf 114909770817677) (lf 122606552743972) (lf 114909770817677) (lf 114909770817677)) (lf 1728707) (lf 1153054011731804368) (lf 1134996726765027356)) (node (node (lf 270363) (lf 1044957722653294666) (lf 270363) (lf 270363)) (lf 1513271053890756624) (lf 2105567) (lf 8043708236831480463376)) (node (node (lf 3288670245) (lf 7674584206371291693076) (lf 3288670245) (lf 3288670245)) (lf 778319) (lf 3195179) (lf 783712105122873372)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549740404776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 9003074038853966594068) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1990885) (lf 3260741)) (node (node (lf 2885902347) (lf 127558314950719) (lf 2885902347) (lf 2885902347)) (node (lf 450585) (lf 9003056040948131495986) (lf 450585) (lf 450585)) (lf 15772246187) (lf 3219847)) (node (node (lf 14161436819) (lf 1044957720237375526) (lf 14161436819) (lf 14161436819)) (lf 1908935) (lf 2023543) (lf 1135012670153392192)) (node (node (lf 4362346525) (lf 666607514862911496) (lf 4362346525) (lf 4362346525)) (lf 16443400389) (lf 17248952513) (lf 11677319192))) (node (node (node (lf 872488965) (lf 95665565466670) (lf 872488965) (lf 872488965)) (node (lf 26941189349415) (lf 9002812838871671652388) (lf 26941189349415) (lf 26941189349415)) (lf 6778560549) (lf 3162451)) (node (node (lf 10537279629) (lf 1004393985764278284) (lf 10537279629) (lf 10537279629)) (lf 1531963) (lf 7584211023) (lf 734172510832263184)) (node (node (lf 1677893641) (lf 127550328660016) (lf 1677893641) (lf 1677893641)) (lf 12175328519692063694914) (lf 8389615731) (lf 702640708586242064)) (node (node (lf 1351843) (lf 990866690986606600) (lf 1351843) (lf 1351843)) (lf 12618104422856248573974) (lf 3244301) (lf 1080966172666970136))) (node (node (node (lf 13221798021) (lf 1135012667536113728) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446929) (lf 1044928579018031146) (lf 62126769446929) (lf 62126769446929)) (lf 6912794663) (lf 3490145)) (node (node (lf 18143082815497) (lf 1004400583371014164) (lf 18143082815497) (lf 18143082815497)) (lf 1564859) (lf 70926084186193) (lf 105557613084696)) (node (node (lf 51129237069845) (lf 1062972120760156228) (lf 51129237069845) (lf 51129237069845)) (lf 100949364644899552838074382) (lf 14020102025498824900700) (lf 95667175669776)) (node (node (lf 8486322024707362447522) (lf 891789696731316236) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 68725987057755) (lf 3473695) (lf 1135020364117164056))) (node (node (node (lf 1122313) (lf 16912449656) (lf 1122313) (lf 1122313)) (node (lf 958501) (lf 1098987168514752560) (lf 958501) (lf 958501)) (lf 16175145129) (lf 3244397)) (node (node (lf 936836693155233932) (lf 1004413778584485924) (lf 936836693155233932) (lf 936836693155233932)) (lf 1459221259480481796) (lf 7852679219) (lf 11678277678)) (node (node (lf 1319067) (lf 1004423677142073424) (lf 1319067) (lf 1319067)) (lf 131955422773392) (lf 2023663) (lf 1134986279257047056)) (node (node (lf 7046766629) (lf 9002776801278559600660) (lf 7046766629) (lf 7046766629)) (lf 53332555735073) (lf 3506479) (lf 10469769244)))) (node (node (node (node (lf 1335429) (lf 1080956277062631464) (lf 1335429) (lf 1335429)) (node (lf 1400997) (lf 8560036937906308562980) (lf 1400997) (lf 1400997)) (lf 1990891) (lf 3293511)) (node (node (lf 13624270987) (lf 1004393985495842824) (lf 13624270987) (lf 13624270987)) (node (lf 8120623129) (lf 9003002014245277368400) (lf 8120623129) (lf 8120623129)) (lf 13429788193594314408036) (lf 3539325)) (node (node (lf 1946329093) (lf 1004413778987139114) (lf 1946329093) (lf 1946329093)) (lf 14027366537) (lf 7986896983) (lf 1335392)) (node (node (lf 4362346513) (lf 6125057697579801018376) (lf 4362346513) (lf 4362346513)) (lf 1810581) (lf 3227907) (lf 1135002771930857496))) (node (node (node (lf 1409392645) (lf 12214796342) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 8707908128071660404772) (lf 855780147877691534) (lf 855780147877691534)) (lf 16443613413) (lf 3424599)) (node (node (lf 5301723147) (lf 1004410478438940684) (lf 5301723147) (lf 5301723147)) (lf 9224227823600260169882) (lf 16175194347) (lf 864780748316999696)) (node (node (lf 3959660571) (lf 1004410480989077554) (lf 3959660571) (lf 3959660571)) (lf 1053962173398212802) (lf 8255266907) (lf 864770297587499024)) (node (node (lf 1351717) (lf 9002812823478508863496) (lf 1351717) (lf 1351717)) (lf 67626206978123) (lf 3408145) (lf 927847081589604376))) (node (node (node (lf 2617368583) (lf 13825409102) (lf 2617368583) (lf 2617368583)) (node (lf 3959840787) (lf 1098976173398310960) (lf 3959840787) (lf 3959840787)) (lf 16577781927) (lf 3195235)) (node (node (lf 44533509398541) (lf 1004417076045676564) (lf 44533509398541) (lf 44533509398541)) (lf 11806492703664705503264) (lf 111225898279995991730552880) (lf 131952334995480)) (node (node (lf 51129237020685) (lf 1004418178912763974) (lf 51129237020685) (lf 51129237020685)) (lf 8781650092566125265038) (lf 16980549853) (lf 837748703581650960)) (node (node (lf 1384489) (lf 1098955282677366796) (lf 1384489) (lf 1384489)) (lf 1567320846489067610) (lf 3227941) (lf 131948912312344))) (node (node (node (lf 9740061028098951421958) (lf 981897976518230094) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3691405351) (lf 990906273405468720) (lf 3691405351) (lf 3691405351)) (lf 8255283307) (lf 3375473)) (node (node (lf 1543675923) (lf 1044957720103157796) (lf 1543675923) (lf 1543675923)) (lf 47834057990151) (lf 7718199347) (lf 864793393975787578)) (node (node (lf 1826977) (lf 1044957723190165586) (lf 1826977) (lf 1826977)) (lf 63227757748243) (lf 9445859000902036996286) (lf 864776894657298456)) (node (node (lf 57727649128457) (lf 936830091722620948) (lf 57727649128457) (lf 57727649128457)) (lf 12987084341976450596896) (lf 3391803) (lf 1080949680529866780)))) (node (node (node (node (lf 1335431) (lf 837765196256067630) (lf 1335431) (lf 1335431)) (node (lf 1941675) (lf 891802890870849572) (lf 1941675) (lf 1941675)) (lf 7315726437) (lf 3293515)) (node (node (lf 1155085) (lf 1004413776705437704) (lf 1155085) (lf 1155085)) (lf 335897) (lf 1639378441399517284) (lf 3441023)) (node (node (lf 3691192343) (lf 1062972119015325738) (lf 3691192343) (lf 3691192343)) (lf 1908945) (lf 16577781943) (lf 16912449571)) (node (node (lf 12953329821) (lf 8707601867903835865096) (lf 12953329821) (lf 12953329821)) (lf 14832672917) (lf 3326211) (lf 100062001020952))) (node (node (node (lf 4630683653) (lf 113262583201856) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1044926379994775590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1892455) (lf 3391835)) (node (node (lf 9731956871) (lf 1004423672578670604) (lf 9731956871) (lf 9731956871)) (lf 1581213) (lf 16040943823) (lf 89619862126608)) (node (node (lf 10537361555) (lf 1062972119552196658) (lf 10537361555) (lf 10537361555)) (lf 8634058124478159274122) (lf 2072701) (lf 79172890460176)) (node (node (lf 1026913085091496068) (lf 9003056017858387312648) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 104576584825608357357961242) (lf 3277077) (lf 1135012667535654936))) (node (node (node (lf 4765048839) (lf 131956025983066) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376418857106) (lf 990899676335603760) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 13282196226605860044900) (lf 3178857)) (node (node (lf 79724190736521) (lf 1062972117538930708) (lf 79724190736521) (lf 79724190736521)) (lf 614467) (lf 9445818464107210014928) (lf 927831143905607708)) (node (node (lf 10478164980977407000588) (lf 1099000917913403462) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 62127843434513) (lf 115457138689183988937637950) (lf 9664462864)) (node (node (lf 57727649128487) (lf 9002947933666353479692) (lf 57727649128487) (lf 57727649128487)) (lf 1826911) (lf 3211559) (lf 1135039055815114776))) (node (node (node (lf 11342520453) (lf 1135039055815180400) (lf 11342520453) (lf 11342520453)) (node (lf 135801968418983) (lf 1044950569250865200) (lf 135801968418983) (lf 135801968418983)) (lf 8255266891) (lf 3539313)) (node (node (lf 5570256915) (lf 122606686961702) (lf 5570256915) (lf 5570256915)) (lf 12027736550504384708614) (lf 16309182643) (lf 12886237248)) (node (node (lf 1826971) (lf 1062972122370768988) (lf 1826971) (lf 1826971)) (lf 12470512453668770955282) (lf 8658067553) (lf 85768349646872)) (node (node (lf 128104447385737) (lf 1098959680723877908) (lf 128104447385737) (lf 128104447385737)) (lf 876647) (lf 3408193) (lf 102265856147496))))) (node (node (node (node (node (lf 286727) (lf 11275075624) (lf 286727) (lf 286727)) (node (lf 127554691563656) (lf 8117504222524730900500) (lf 127554691563656) (lf 127554691563656)) (lf 106994141370981130044981282) (lf 3178821)) (node (node (lf 2885787659) (lf 122609103093823) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 9002893911361545863218) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906726091) (lf 3424633)) (node (node (lf 14161191059) (lf 1004417077253636134) (lf 14161191059) (lf 14161191059)) (lf 13356277897) (lf 8389566565) (lf 105564055797824)) (node (node (lf 1318945) (lf 630578717843881992) (lf 1318945) (lf 1318945)) (lf 2007251) (lf 8657838145) (lf 819750793317302296))) (node (node (node (lf 1335443) (lf 138550143057966) (lf 1335443) (lf 1335443)) (node (lf 1941645) (lf 1098968476816900132) (lf 1941645) (lf 1941645)) (lf 7315693637) (lf 3490127)) (node (node (lf 1206980094170578948) (lf 1099000913752653832) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 8120705049) (lf 16980517101) (lf 113260637044803)) (node (node (lf 100065692762246) (lf 122609505796144) (lf 100065692762246) (lf 100065692762246)) (lf 1663051) (lf 8121131113) (lf 1135026963804553306)) (node (node (lf 319523) (lf 801715503818473480) (lf 319523) (lf 319523)) (lf 47834326425623) (lf 3293449) (lf 927843783054671896))) (node (node (node (lf 10000375941) (lf 927847084408291392) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446959) (lf 882798990016774186) (lf 62126769446959) (lf 62126769446959)) (lf 7449927751) (lf 3408225)) (node (node (lf 13892968591) (lf 1004393986301149204) (lf 13892968591) (lf 13892968591)) (lf 516155) (lf 62129856946257) (lf 102265520603160)) (node (node (lf 14698373275) (lf 1004418178778546244) (lf 14698373275) (lf 14698373275)) (lf 43435743043599) (lf 68727329366109) (lf 7600815242275805528080)) (node (node (lf 100617059377319) (lf 765688905688498188) (lf 100617059377319) (lf 100617059377319)) (lf 9224371956933029609626) (lf 3522845) (lf 983064))) (node (node (node (lf 11208351879) (lf 16912449632) (lf 11208351879) (lf 11208351879)) (node (lf 7852154917) (lf 990900775847247920) (lf 7852154917) (lf 7852154917)) (lf 13282196226605860028456) (lf 3391851)) (node (node (lf 720655664502898824) (lf 1004400584444756004) (lf 720655664502898824) (lf 720655664502898824)) (lf 178127595151426) (lf 1153054011597586640) (lf 783718705078321192)) (node (node (lf 270351) (lf 1062972121162809418) (lf 270351) (lf 270351)) (lf 16174948559) (lf 2056439) (lf 8855364976076177129488)) (node (node (lf 26940786647049) (lf 8560027921910960783380) (lf 26940786647049) (lf 26940786647049)) (lf 1827035) (lf 3309867) (lf 105563585773596)))) (node (node (node (node (lf 1106053) (lf 927833888658145320) (lf 1106053) (lf 1106053)) (node (lf 10994736881380117200906) (lf 747687701318516772) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1876131) (lf 3293509)) (node (node (lf 5033385995) (lf 1004379691844468744) (lf 5033385995) (lf 5033385995)) (node (lf 991287) (lf 9003074055346641010738) (lf 991287) (lf 991287)) (lf 1941613) (lf 3375485)) (node (node (lf 1220629) (lf 1062972118746890278) (lf 1220629) (lf 1220629)) (lf 1630345) (lf 8121147507) (lf 13825761358)) (node (node (lf 6509830173) (lf 6567707497755597504520) (lf 6509830173) (lf 6509830173)) (lf 16443400341) (lf 3162371) (lf 95663954444312))) (node (node (node (lf 1409359877) (lf 1080959576134516782) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122169870) (lf 8117504231320823922724) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15906709733) (lf 3227987)) (node (node (lf 702640716170477700) (lf 1004396184787566604) (lf 702640716170477700) (lf 702640716170477700)) (lf 11585104751532957909018) (lf 7584210991) (lf 756694357259911184)) (node (node (lf 2214797321) (lf 129757338239024) (lf 2214797321) (lf 2214797321)) (lf 12175256455500754599946) (lf 8389615707) (lf 783705503086870544)) (node (node (lf 1368227) (lf 1044909887320358920) (lf 1368227) (lf 1368227)) (lf 51133398278219) (lf 3293453) (lf 102262634922008))) (node (node (node (lf 1543577607) (lf 119860592590926) (lf 1543577607) (lf 1543577607)) (node (lf 11216124835161333678120) (lf 1098971775351783466) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 16040927463) (lf 3514795)) (node (node (lf 26939175837705) (lf 1004410478975811604) (lf 26939175837705) (lf 26939175837705)) (lf 1564855) (lf 62129722499121) (lf 286744)) (node (node (lf 51129237069837) (lf 1099000917779185732) (lf 51129237069837) (lf 51129237069837)) (lf 131405666967755) (lf 16980599021) (lf 8855220860888101011472)) (node (node (lf 8486285992611741450374) (lf 936825693676109836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 53332555816989) (lf 3490079) (lf 119853210615832))) (node (node (node (lf 9739988966106397196292) (lf 113256140816462) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 958485) (lf 936859778536783920) (lf 958485) (lf 958485)) (lf 1080992019110461608) (lf 3309933)) (node (node (lf 936836693155233928) (lf 1004417077119418404) (lf 936836693155233928) (lf 936836693155233928)) (lf 1459221259480481796) (lf 7986896979) (lf 864791194952532022)) (node (node (lf 1319063) (lf 1044957723055947856) (lf 1319063) (lf 1319063)) (lf 1728595) (lf 2023647) (lf 783712100156669976)) (node (node (lf 57727112224777) (lf 801722100888240148) (lf 57727112224777) (lf 57727112224777)) (lf 12986944728738600452128) (lf 3211569) (lf 10469965852)))) (node (node (node (node (lf 1597573) (lf 1080956277599633448) (lf 1597573) (lf 1597573)) (node (lf 11476967565) (lf 9002758795676143108132) (lf 11476967565) (lf 11476967565)) (lf 1925283) (lf 3162443)) (node (node (lf 13624369291) (lf 122604673695752) (lf 13624369291) (lf 13624369291)) (lf 532521) (lf 13429788193594314408036) (lf 3359103)) (node (node (lf 10182728842672787832836) (lf 1004418177033715754) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1908933) (lf 7986896951) (lf 16107462768)) (node (node (lf 6509830161) (lf 738665108900970504) (lf 6509830161) (lf 6509830161)) (lf 2007237) (lf 3285391) (lf 837769590141796376))) (node (node (node (lf 2483134469) (lf 1080963974181027894) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 9003056033251550101540) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15906676901) (lf 3490135)) (node (node (lf 5301723143) (lf 1004411577950584844) (lf 5301723143) (lf 5301723143)) (lf 1581243) (lf 16175194343) (lf 10939924496)) (node (node (lf 6107144219) (lf 1004411580500721714) (lf 6107144219) (lf 6107144219)) (lf 981897982089117834) (lf 8255135803) (lf 9663873040)) (node (node (lf 10773348921001831055364) (lf 9002893888271801679880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 51133398212635) (lf 3457297) (lf 105559559241752))) (node (node (node (lf 4764852231) (lf 14630469718) (lf 4764852231) (lf 4764852231)) (node (lf 7718002739) (lf 891820483057057840) (lf 7718002739) (lf 7718002739)) (lf 15503777959) (lf 3228003)) (node (node (lf 44533509398537) (lf 1004418175557320724) (lf 44533509398537) (lf 44533509398537)) (lf 140750441922720) (lf 132507192107241) (lf 837759151358033948)) (node (node (lf 10477894764999764770828) (lf 1004423676470984774) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1712209) (lf 16980484317) (lf 105562780467216)) (node (node (lf 2751782949) (lf 9002812825677532119052) (lf 2751782949) (lf 2751782949)) (lf 1567305453124927516) (lf 3309861) (lf 8053850136))) (node (node (node (lf 9740061028098951421956) (lf 1080983764853325914) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 65424633258023) (lf 1044949469739221040) (lf 65424633258023) (lf 65424633258023)) (lf 7315742795) (lf 3457393)) (node (node (lf 3422724115) (lf 1062972118612672548) (lf 3422724115) (lf 3422724115)) (lf 56630687883271) (lf 16443662515) (lf 12483584058)) (node (node (lf 1269911) (lf 1062972121699680338) (lf 1269911) (lf 1269911)) (lf 12470512453668972421186) (lf 2105473) (lf 10469212184)) (node (node (lf 7046766601) (lf 990873288056373268) (lf 7046766601) (lf 7046766601)) (lf 843877) (lf 3506491) (lf 7084369471799921393704)))) (node (node (node (node (lf 1597575) (lf 864786794020339758) (lf 1597575) (lf 1597575)) (node (lf 15906201741) (lf 936838887815643172) (lf 15906201741) (lf 15906201741)) (lf 7852597349) (lf 3342667)) (node (node (lf 15944059559947) (lf 1004418174752014344) (lf 15944059559947) (lf 15944059559947)) (lf 991273) (lf 1639378441600868452) (lf 3506559)) (node (node (lf 5838675991) (lf 1099000916034355242) (lf 5838675991) (lf 5838675991)) (lf 1712265) (lf 66528440393833) (lf 16912769148)) (node (node (lf 12953329809) (lf 9002749773083725561864) (lf 12953329809) (lf 12953329809)) (lf 16443482261) (lf 3350935) (lf 1080963973643681816))) (node (node (node (lf 4630814725) (lf 119859653066816) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622121) (lf 1062940778772693030) (lf 35737416622121) (lf 35737416622121)) (lf 7449944167) (lf 3490139)) (node (node (lf 11745239183) (lf 1044957718492545036) (lf 11745239183) (lf 11745239183)) (lf 2072769) (lf 16040714415) (lf 1080953530431176720)) (node (node (lf 10537361547) (lf 1099000916571226162) (lf 10537361547) (lf 10537361547)) (lf 44535523139655) (lf 68727732084829) (lf 1134986279256260624)) (node (node (lf 1368103) (lf 666609713886167052) (lf 1368103) (lf 1368103)) (lf 104576584825608357357895706) (lf 3326229) (lf 13825064984))) (node (node (node (lf 9597689991) (lf 14630715482) (lf 9597689991) (lf 9597689991)) (node (lf 417829) (lf 1044942872669356080) (lf 417829) (lf 417829)) (lf 108807751488355205487820840) (lf 3211625)) (node (node (lf 114908697059469) (lf 1099000914557960212) (lf 114908697059469) (lf 114908697059469)) (lf 680003) (lf 1153054011731837160) (lf 981874339434151964)) (node (node (lf 10478164982626875768844) (lf 1004417079669555274) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 62128917192721) (lf 2105595) (lf 131951059927056)) (node (node (lf 2751782921) (lf 8560280119092047478796) (lf 2751782921) (lf 2751782921)) (lf 794719) (lf 3309863) (lf 138546787581976))) (node (node (node (lf 11342585993) (lf 122605479125012) (lf 11342585993) (lf 11342585993)) (node (lf 855784546461073558) (lf 1044956066809086000) (lf 855784546461073558) (lf 855784546461073558)) (lf 7181262891) (lf 3277173)) (node (node (lf 5570453523) (lf 1004400584578973734) (lf 5570453523) (lf 5570453523)) (lf 1035941177349128326) (lf 9224480056519836713138) (lf 13087801408)) (node (node (lf 1237135) (lf 1099000919389798492) (lf 1237135) (lf 1237135)) (lf 16309248211) (lf 8658067521) (lf 1080949679992307736)) (node (node (lf 92919873962120) (lf 7674647256766074994708) (lf 92919873962120) (lf 92919873962120)) (lf 942183) (lf 3473729) (lf 105564391079976))))))
set_option maxRecDepth 524288 in
private def p16247 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19ea572c4bb0bc12b7625f85e0959f12cc1184abb8a5e0ef255cc54b156319fc3234a9f95b6200654d80da8d4310ec2e7469f8bd2174234ec04b0d3710cc0de46998cae1912030c19d05ad017e02f806103091a5e2cc85ce8d2705ac32d469180320202346c4b909b91a2e2be83d307e11a2625d8236821b043427e825c8d070b645584679883e2a7a11cc1af047109de0d3827680df0b64037465f884a2aea327c03315e1112e164844a893f0b6456e43e187c22b3a0b9c173093d190e16d865e8c7f108c55c422f859208ba107c1a9041d08360d4820c8c0b065440043f387be0fca17cc2db05f10bf616d82fc838b069c0e241c1834e07020e1c1a7038508c6164823086630b741984233859208ca173c2d905cd0dee16f837a85f70b6c17d437785be0dda1bcc2df06f10efe1f083be86930f941a445cb8c0a172a301c6050c0516ee30285ba82d7193c0b545c58c9e1712313c64f0c4d17e6327863e8b73193c2dc400d8bf200322ecc5f90bb116c62fc85b08b5317e42d445998c8616622d7c6430b5d19de33c86768c4b19e431246358d1218d2240c693090119fe34986908c7b1a4c31e45f58d2617d232bc6990cad167634c859c8c771a6431d46218d3218822f9c6990be519ce339867e8c8319cc32046198d0618622d6c6830b5918ae346862a8bdf1a342f746538d16194a2c7c68b0b1d18b6345862c8abb1a842ae46678d36157232dc69f0ab9196634e855c8caf1a5c2ae44818cce1202203c657080d195632a84068ca7194c20345d18cb6101a2e7c659080d05ae2e7816a8b9b17340b545cb8ba205aa2e4c5cb02d516762e4816a801b167400645998b3200322cac5950019163e2c7800c8b87063c1ef83f30c8e1a4c2e1813502b21a4429885490c8a1a642f98269055f0b1c15742b1858e0ac21dec3e107790ea61f183a887570f8c1d543ad87c60eb21a6c3e506990d2e1f2834a865f0b74197433385ba0cca196c2dd06590df616f837c87e30f7c1f843ef87be0fba56fc1f915f92b6e0cb8ae48bc711fc2f14ac7833e2b9a171c2e315b5185e27e8ade8a730b8c29c43c985b2185a09dc2c702750dfe16d8ac686ab0f9c1bf423785a208da11ec2d1047906f60d681bc867b0b8c19e433785c60cda19ac2e306690d4e1f4835286a30fa41a842cd87d20d52140c2cf05010a161678284850f0b3c14342b5859a0ad20e8c1af03a1074e0d781d287030b941c041cb835e072a13fc2cf04fd0a0e167828284bb06cc12e42138362084a19cc2e306710cee171833a878f0f9c1e443c587ce0f121e1c3e707850bfe1f383c685c30b8417f4b0988722b82026c1ad00992c1e18880ea8b831a242e0423983960744229823895d72bac1764b058826142a31bc64f0c6d2c0e25d84de85ff01ac22b82fe85db0b641764aff826a0562328c18f0ca205642e3c6050b8d12de0cc8afe87eb0f7c1fa44b5896e12d420d46878d121a1a580c0630086020257fc3df0b0e0fc456582c495fb011403180808bd317e42f44afb8036020222ac45508a615d2550c249103d17ae33185a78c86169a0e6c1af08a20732278caa10bd5112e058823084ef112c2788277080e07142cf865a95f315e4282854884770b4411d4af78842118a174c2d905d12bd60d48087041d2bce146828f0f8d2bc621082ec95df06b414181d290d7012c08c485d90ba21ac1e688628c1f15ec2a442eb80720baa2f1c1a90122083a177c42708f20b640d480870072083c2f182ee8877190c307404d887601340de4aed8872142a575c6110b7f17e42df4ae9895e0b2412480b1045d2b9e05f80ec95cb0f7c2c1835f07e52b8e16c82eb884e0baa078c2e107d20bfa075c0f102e203aa570c1ad009606f256fc10d070101be01982eb00de16862d0860895bb00cc1754adb81260cda56cc35f06b21d6a56bc6990bd52b563238ad38d26170a568c19f017e03ba0e7c1af039d0b5e16582d6959f04dc1df4acd895e090c26a453981260cea1bfc53906fe0f12565c6010c9b193c3264537833e03ba09dc53702760aba564c0bf033e039a42bc3af10ad2ad62038ab509392b1e226805d05f92b160db8ac380e22b062e985a18d1a168255fc66d0ba92af60f781b69577151c24e4ab983d206da55bc407156b19a43458652956711e424c4ab185d62abe24e8aad8c1619b6341866c8bc7178c3458606955305540534617885600f417745bd8ce616f2273c0a70c2e1a2c2d5449f82e205bc11d856d0509126e1718aa887f3127c1fc849a89c313842b184e6955711dc24e4aa9891a026419c4aa787fa1182552c103020206122f0c2d10471096e0d9825a8b3f167c2f046158c861852551c55d09aa1a5c550c6990ce9184e34586168b23164430946318d16178a30ec4790c3917c62cf85f08b2f165c318465f88860bea2c9c5930cbd2a7e23183ff0a111876334849c8bbb1a342ee423585a208d22cdc59b0c39176e34585da953b11142314a9b8c9616de33c85b690670494091802a900302c412280da8ff7138c21784e485ab17cc34c868e858b0b1416a47f78fee0a6c14482970ff51fde3fb8833051620023fbc28f053e1fda3ccca9b153a0a841478798953b2a6c419828d0f752a6e14d828905321e8212dc10509ee096a54cc41f0a4e14220dbc1a5036d2a5e033806903091d46123824d0ea1) (q (ReplayFast.packedGroup 6 0x14241f785ad11b50fbe1d7854707de2592159c98307ce0aca078c98307ce03c4159c97505ca185c49d8389056503c64c1842b05da181c31684eb06fa03e446d80f10b5b0e544bd40f182b6260c21582ed0c1a19cc27580f10b5a2602078c42b0a8e0a84284406580ca03c23e7c4e706651d9619f884e8aaf034419f876487030f9c1f48337066a008420a838081330f9c1f48099091a0cf22aac4f704b90fbe5e6898087b315541ed4347874e0e941a383450d250ace13488da82b70f9c3e7815b0a7a0f6c0a4839507220e0c1c988db129625d44c1803d085603e4575811682b71f0c3e787c907b21ddc0c783e70f8204dc2ab8bef13020f2c2aa8983072a0e441f788db12961914323803d15c617cc56982690c0e056c49d813b0c621e945ea82b312352fbe2b8856506ae13745f787c317eb0d643e24bef87d21efa05bc0b5016e163a2abc7c90aae1f3e5f787ce97e70b8c4b24bf187ce2faa5f7c2c112f60f9c3bb87c3079e1f023e7c97b0f9e1f0c1e687c88f9f0f9c3e0477b8ef62fbc3e783d30fa52fbe1e783d10fb12abe1f383e905c60cd419b8bcd117e11c42088019130203c44ac82db084e2abc175422f817208ba2d6c26d044623d22d1c5ad0b452fb62c1835f15b62b9e57384d4820f0f9c27484eb1176041c1c04be397c622fa5f5c2e50c2d2fa621b8b0c97c72f8c11188ab03d222c25f1cbe308420bb430885d9044606dc4554be787d22ed45be8be5916e0b844564be3807e088c4554bcd87ce0fa454ec487066917f621083e9171222dc1708a9d115915fe2bf852f0bf91e0e0d781ad04011dee3bd87830ef92e965a48460933307d45d2498f81122f324c5c98f04ce09a44c5498f931e09c44cc4be181f205541d78b9106fa18b42d54ab786f6001417e461f956e2f622f4c47f010e0ccc30f85e90b62176410680a5048206da5efc48706712f7620e8bc9167a06da5edc1f5144d021616f80fd010a163a5ecc4c909312f5e221805305f52f5623c8af496d711145b54bd38886118a07fc0ff09ea0df202ac1a7011601540064bd180260084057424f845a093a5e7c4790cbd2f361d783329797110c029846100e20d7417d4abf957e12625e4c443099211825e3c0a707a22aaa5e2c4d108c12f0e22184608b5f16bc3374b41814e2d0455545af8b5e2eba3b3c4e501da134406a87669783179c2d78b908d3f0924126878a8b4300cc17685a100e1178e23f869f0bc52efe0fb80330c2218242d4859300e60a5457b4bbd859e0b2c3cc4bbb8a4e2e225dcc0330b522ede30882ec89e31044254444b84922d9c278844a976b014c0394bb3895210542854bb180a604b40394baf810e02925d6c60705d92eae2eb843b093d2ea62ec81b6974f123404c8212974b132c2304ba38c6e196a5d0c4790ca52e7e06a875e95832b040db4b9d87ca02e40b54b9b890e14e25ccc019015d2e5e048847f06652e5620e8b93899612625c8c087014d2e3e21386828bab16b42ea4b8d88862e2e02982fc9713110c57b4b87808a2e1621c81bc85a30b3c1688b8380c6072a5b3c4af16cd2cde16385310cad1a562c28195049a1a5227dc03f05ce2cdc0db4237836206bc11b44f989f613e22a5c5310a952e0605c8b3e96ff15842b684de96b30f34297857d031e2d645664b5d832e02cc5ae83f496fb014401980730b420ba25adc57d16b502f605d80bd00552dee09a8531055d2de62be83cd07e504fe0cb835b027d2dde1e9815a946b047c28883aa93772a044dd81e714692ac60f58a228a9b2ac42a64b75879a217a5b9c31d040d1e0e1e68782957314bc55c4b718f920f4c3bb48478eb20d6c4234b6f897e031c1664b4b96960bb2587c199161d2db63b0886506be21a25a1c65716852a6e54d80d88b9b173406c4b6b80a207125b4c23502fe0a1a5b3c24909a52d9612487e496a714c409a82af16a605625b1c26713652d8643283d30fdd2d7e2be85c296bb0d24312c6250c952d6e1f88b599562152255cc57d1571006e00d811896af172c3144b558286061211dc2d70ac2158c11d4b538b8a17da2e4c5c10b91170e1e985c28b3b0b1c2f9859d055e046c5a8c25105052cee1a5834908862cec199423b838e08ec0bf828495bb031c56e4b4f814a2d362d88610826704440994b4b88c62d262c98608968f2ac41f84b4582f203ba565c199159518f631e8646827f02cc06c413d827a04fc01545cd8b6e1732311c63d0c452d0e33a84d2968316c43384b3f89660d2227cc4f90ae908be259822e967b164c2e94b3b8b36173a566c3d30afa0fca125c64b0cee16dc3228ad7049602c42578acd0896078c06d4b398b1a13922fec2c50a9619fc2fe46598c4e196a31ac6590c6a0eb259bc5d90c212cd656b85b2966702e41a54b318a760f1a597c46d09c904ce0998158965b089c0754b2b894a106a055c0ab015200aa594c35f049a2b2a585c4ad16152c4e12280b10d2b0b1458980d8842308442f045c78b8e1a52593c07f01d52c9623684e0964703040774b2180c6073a55ccab907e52c7e22881ce963b12b41a44b1b861e03ba578caf109a52c6633d84d4962f2c3c300864d07e92c562c282c4962716e43004b11817e1782587c58705892c3602281bc9597161c1628acb07e52c2e05983488cfb04d40ad46038c0619f257ec0450d352bc61fa8ae78c9a) (ReplayFast.packedGroup 6 0x1424291865b063e05ac1f6895e880b149c432432f88020ff455b42f586e60bd42c742f980720f3c1974057861e2544036888707ba0fa417c82fb074e015c18f895f10a21efc1f685c902610ffe01c842105da18442d886070c5a0f9c1f4837d001203cc427804307ce0c7c4af811910b60524197c35b014504861ea80f1001600e402a842105da181c316861308020ff4044847708fe0ebc197837d000a04844c2891f043223e41ff88a7061e0c7c4ae833f12e10ffe30485930c2216a401c81ef05e20a8403942f1884207bc231412181e20f54005803900aa108417683af0c12164c1fe812108c60f9c14e87d08243149c02a400b871201544a1894f128e107c27583af07fe0bc41d6800b08ee11fc090894d12260864474400b875e0b744c7861b0b36165c2e7800b06f90eb61f4844508860dde48082e112810bc64a183e707d20c3c18f89410eca2512090c88500aa147c291803709d6107c44c81ef02422ea4319412188f60f7423e865b0c6e19341d7808907ce0fa41bb837d000a048407e83ad05e20c941ab840507ea0d1c438440582a603342d180a287ff253c1c4894700aa22141ee83ff11d20694202847708fe253410e8912880b0ebc275841f05ba263c30d859b0ce6165c2e7850906ee0df421f8441088614fc2a181210c690ffe044841f075e13ac16e888507ba10141bb837d001604841ff898f0c36166c33985cf0a1210fc22084430a7e150c31a44058c5e186419983ff88ee088c4a643fb876e0ed434943d787d22444170895c87ab03c402a897f07aa0e644a4841f05da18242c9852707ad0fae1f485a108c20324261836c87af01541d8841f08c60f5c45081f512550f5e4b183e9063e0c3c4b68957067e21521eac039073225221d8c3e9088a110c1c6c90b05c2255a1b8c31f11410d8e3098bac86c300e405385b1176d03c602a839b11b2234c07888dd06c20e34467842100720bb430885d90446232c31f88c486c3236446b83af044623142118037043a23242f488ca868707a446540f18112015420e84770686235c1c688cf00720bb430386110c16184c2d8866d01e10d0e23b8055131e184c3348477083a0d065c988ca865b13dc17bc10504b903c61998089178d01560788341065a24ec4a5834311ea10b402a88bf00720d8417b82ec86c30e4c078434381e20e4c1a1836111b624ec4a58055117e00e416c80f112f60e1c4ba82f705d60bb44c083fb179a08644b28be112350bde02a836112f6236c49d894b117e00e430885b105ee029c48d80890eb50d861cd80f0868703c419683418736236a196c055117e03c40aa839312f50bde02a88bf1276252c01c81551721056e5c88b4d15c50156078839312f60e1c4ba82f312ca0ebc02a896f05e625940ad830912b10bce1f383e905c5056e078838712ea24ec4a5839b11b600f41c9897b05d2181c31680f906fa101416c861110ae022c17a800d09e60fec200815b111a0f74048808f12360bcc10f898085e7182c336860d0c8205341eb83d5031215141a3414d832616b41a3408b87ce0fa442740559276252c078839b11b600f41c9897b05d2181c3168613070e25d407c8055011625941d7833f06fa1004196408b9276252c078839b11b600f41c9897b05d20154304862b0c0e18b4308815b10ae047c1c3897501f20b6444683dd0132246c0d48341029a0ffc17b82f306fa00341d9808b0b96064c0c88362829b0d0449d894b07ce2e6c4c084270132246c23c81a90ae20d5c2b284dd01e20e1c4ba88570736236c01e839312f60ba402a83a50c1a1904303815b023e03e416c8501111a0f741f483710ca613cc1a1836107ae21c40c4814d016e172a1b0c3dd07ce0fa41f586570d0a14a443c835910e90d0e1f383e906860ec21a0c93b12960f9c5cd8981084e026448d8479035215c41ab856509ba03c41c3897510ae0e6c46d803d072625ec1748055074a1824315860d0c82181c31680f905b222341ee83e906820dc432984f306c20fac3a0855d0763131c439436187ba0f9c1ea88770a8a131c2ae4341874a0ffc22382f306fa0ec42ae83eb099a0d8202ac6110c0e056c42b811f01e20e4c4bd838712ea0fa44ac82e1121a069c1a083af06e2259428c80550c720eb21a0c3e912b20b8448681a70c1a1904303862d0c2618440ad8857023e24ec4a580f10736236c01e839312f60e1c4ba80f905b222341ee837d080213cc27783ad0c7218dc02a8965065a0ccc05b8341011e196c2e583eb03120f5a02ac3e905c224340d3815b10ae047c49d894b01e20e6c46d803d070e25d407c82d9111a0f7404c891b061e0154451812b00a2172c046800c86e3215c078839312f60e1c4ba893b12960b641f383af06e2259404c8b9b1236260423c84270ca5215e1f383e917e603c41c9897b070e25d41f3885692770e5c07845a38b4601c23adc09912c91d061a183eb0ab916b62c1857d092903c6078894b0e820e444bd838512ea0c444b783e707d20b8c4b283af07ce0fa42d6884e8e8303c44a5831901e2252c451839112f622fc0c1817502fa0e6446d816302aa0c444b780e901a21d022d6c33f060625621f7c0e9056703443ad40f181e200fc47a8039044222fa078c98304de0fbc46d8983056603c4282839512f60ebc557896487df260c15984eb01e210ac176860d0ce6))) (q (q (ReplayFast.packedGroup 6 0x9d40e040b7842a178205ac223000a01542b8856509be02d411088bc816b02d405b84cb0442230205bc3e710b902d611088b0814f001411088a8800b00145e6800501320154078841d014e015c46481a908f202d41c183930722235c46f88cf05be054a05ac0a7000a026446480f100aa236423c8057083a02d446f8387072e235c46782df05d6182c3368340816b11e40d4811d0a8e233c1c288d705be0412053c0f1016e001405a80550132238c1ca88f3014e0e6447440a788f2021c20e82d90072047447c838911e20bac17786070c22182c156862d0b6219b419680a7093a239c1e880fe816b03c40028395016903f65a48af6816b0e6402a841d013203f405a891912260b641c4891705d6183430486730b26048427580d28243026402a891f05e22c240ea8af681a7151c28440b583520e6402a841d01320e2409082f10356251c16f80d30cd202d449141ab80aa0e641c4812105e210740d584e9073625e427a82ef127e0ab417b42f180aa111422182c787360f5a0d5c2d908f206a40a7412188f206a420e812105b204741d8897302a713ac0a7c6a105d5048623c81a9083a251c1d68121129103f61cc8055083a02641c4839b01fa244c4a383ad1292253c0d4847902430b7c2a3810589d62ad207ec099064e03f4293891e81fb00e4090810508f2021c01c841d07ba0f9c1f4868301fa0bb42a285410a1e181c308860b0c6216c43368bd5041a2e445d78bd909320b1c1e883d3016213144388659167d0416082897e824300e41c4811d12e613ac07e411d85b22f3c55682ea820b11e420e868301fa14f42748aec81fb11e40d4841d05b20bb4303860b0ca619b422d849881e3015446e80f108420e644a640f180aa001446e838112ee026448e80fd07ce0fa419a84710732253401c8bad035203c207ec3e9088a110c04540fb80420462078c2df0c62194c57a84f509d60ab449e832d130903a630885b1175d034e23c86310ca62f5427a84eb055a24d4196894e816f00145e68005013206d404e8228816b25344898479172500260828118800b00141ca80088147108c55e408b92b60b84487405b888a110c006c8e105c223aa004c00511a6002400688d5067e235404e80550ae2060c2b2817507d21d9c465400d801a233c01c805508420bb430485930c1a19cc30885b10112015c1f383e907260e0c46f88d709d6149c22e8509098614f41b683db01920524051400d8622235419f88d5001a0c64448400d813a060c0ba83e900da0fba004c00511a20e44467805500120c3c4484009807210841f488d105c2231c02b81e300a20bb430385db0169001602a80f1000a2364469800911be2364467841f00720bb43038613011202740ba817d02c60034199847711ba016c1b783a280b70f9c46b82e50c2e233413382231189003602b841f00720bb430686730c2216c4303859101120b7443f83dd07ce0ebc1da88d705ca185c46681ab09da003428f85230ca611ec194865b0c6e022c1d483ab00b60bea045c3e910de0f3c3f9405787d2111422188c705c22342006c4ed0a120f44053400b8fde0f3c4324009870a235c1d7831111aa02740c1817507ce0fa4181831911a222440748556800b0e641ea80f100aa15ac2b2838900160b642108039000a00244b0896909d60bb4303800d0ca606940d488ed122a08642ac89670a8e1c72006c3e9088a110c48282e112a1002601c805508420b641c483dd07d20224045888912f2003432780090c0e184430485910bb6184c2d485b10b260ccc1988153076a02dc02b895505c22424222805116d6070c5be846308c2144c257811d0a460fea02bc44300a60d1402b82fc816f07d4494408b80720d8c4c7400d80aa10841c4889f061e0bb44aa86070c26022c198400587aa03c4005803900aa10841c483e707d20ff4200800512c225e4044847708f611f44bb82ed0c1a19cc006889f061e255418f896b067e213c42883cd1531022e19f831f12d500361c4800d019e24a202bc46300e6147c2918ba314690036004803908420bb430885b102a618242c9888907ba028c0a7822311e207bc17885a10a3e148c0278692801300e421082ed0c2216c417a400588020ff41ea80f1001600e402a842107ba0fa417686070c2218b42d88121110e25a402b889d001a0df4004800501f603f404584b1016e241417080d302a6059c17ac0cb0149059e5ab834882a700e40a980cd0145034e1ab8324816f181c2ed81e3016b2efc5b5400d910e00e421082ed0c12164c30385db0b220ff41ee83e90a6a0ecc0068bd712a20b84482805103c62dac0e18b7d08c616842308513095e047429180cb019a1a4a006c3b30a6a221c01c842105da182431586070c22100c16c83dd016a059c42c8373001a02dc04380d2801b0fa41b982f5001a254402882e11209034e258888707ba219428f85230cb6199c313816b09020d2406984c906c9059e316840101f60dec08f87c2816b12c41d9853500721084176860d0ce618442d886070c5a164420083cd0a12147c29186570cb6191431380b5069a0e941d3832e816b059c05a82f907e90e96313816b07da0d2202bc0f1024225a444383d5001600e402a842105da183433986070c5a1644201840107fa0b641ee83ff0a6a0ecc187895100ae12c41978373074a0e9c05b8405079a) (ReplayFast.packedGroup 6 0x28020a9c26704ca282a0a6c1fd15f9048612480b106be2a6c56d410781660d74256834a820b0f9c5aa40ff895a2fb205ac18f02b1020e19f885280af116407f839700ae020c13588e8811713dc2854083872e1164078808300ae0e1c003800d128e03e417a8899005e04b45d885a50b7a045c11088b502aa0e4c4a4408380ae001c041808b05ea22640fa892281170754026408380ae07b41cb88e880af116407f808b010602d402b842100b600f407c82ed0c2218242df859304d6118c08281068117020c05a8057001a1084003805b08b203c417a803d01f20bb430886090b7e16a42c98bb108c6223c1c9808b02aa041e15081168107001c0f981f7010607b405a8057084211644558005006a03e417686110b7e041414e8116820b0f9c0a483d91156055447940b580ae0e1c45d8459000a00d4006842105da18442d48007016a07b40fb88f105ea227a05ac0351762227c13582f511e1015e0068057016a00f421082ed0c12164c1c3800700b60414083889f05ea0c7c47881ab12d5041e21082ed0c12164c30885a90c0e164402d805303ea2f2c1f5896a820b0e1c49440b588b203fa02bc45901fe02d402b81070242041447b4121807a003421082ed0c0e18b430980f9016a04840a6839311e505361f38b9b11da22040d2412180ae02d40f68107844e108401e82ed0c2217640db88f6820b07a449740b580ae0034210800708b203c401e82ed0c2216a4024843905ea06f411281d51762229202bc00700ae07b40fb81f311ca020e17a889680af0034210805b08b2015c078803d05da184430485a90b2611845e484cb124e2ec418f889680af0034210805b00ae0b9c30886090b52164c2318bc9054223bc18f889300662ed202bc42109f5001e22c800701e2015c470808304da2442041c1810ade0a1412f82f0800f020c48583931222001c487827104462382003c121121200340a9890108b2041421082ed0c0e18b4083808312160e4c48884eb06fa02d448283b907760dec305866d0b22220c16d805b08ee194c003864308ee0f74389814d0d9d02d600682db00b602645e688fb016a243a041c00d02a6240422c810508420bb430885b10c0e18b430981211212041c44183e707d20694482833705c6020c55488ac834b0f741f383e9075e0de442d837d109e100427983330f82217c04781930b020d1a0a9c311024224241cb891109d6107c1c8890b001a0b6c02d83e707d2241c0a98905013223ec0d48335179a11c430f890e82a70f9c1f4833f075e213a090c3e705ca185c47f838704d22442083c3e701f203dc4848beb11fd041601e803f01e22382045c8a100cb00bc5d8400d801a107c1eb84210241003603283d708b20694006826f01e101961cb81a5001a0194111808a80cb0fa40a982e1020a0b6403281070c9e18242c9805b133223f20a9c10505b20194083864f0c12164c0d2800d00b6088c0458999124900361f4800c81170fa40454121872e04161f48376814700c40514065861e019418f895280cb0c3c49284d10aca0d5c22c857109ca240c10f806508220f9c17a88eb03d20b1c0028057020a0e3c1cf82750242255c4a883af1026072412d825f02a50b1e187821f12060bd413588ea843f0c3c10f88eb04da0f5a10fc90300ca10240fc8b0c80cb11640328903034a23ac17c80f0834b1164135826d058e015a02dc459087a1114221821f020e019402d8057034a0b1a02dc4450886087c083890304d6016c17cc2f504de0f5a17ac1f9170d054e1f48152843f110c2228459034a0f5c10f80fe85e3096c47f421f888611140d283d703ee087c1d6803307ee09ac096805b07260e1c17683b10242184407c85bf0b52045c0aa822117cd087e2218445034a0e5c1eb41a588b209b413780f100b5054e49b82e111fd04861f4890905c22552083c3e911360b8444a410587d22f9202dc3e900b503fe1cd805781e201544628107000a22a408288dd00aa03c409088cf118a00fc46f80ff08460bb41f38b9b11a60b7421181a500ae054a090c31111be03fc1f380051152041446e8b9b11a60b7402a80f1118a108c0d2805711aa048432a8593119606ae21181e9178904861f380051152041446e8b9b0242234a0a9c6070ca6048623f821f1191041600288a907ce0fa409080f1118a06940d5815311be03fc02a805708460b742e7843b020a235418888cf007e0bb2082c1ab00ae237c07f82dd080e19b42648495020a151c467839111b109d61f383e901260cf20d5c47708f2234c04c88c882a703c44628055020f041c1cb88ce82430b8c4694107884600fc17686110bb20d0c0db40f1844203c2082c5cf08760b9a07fc3e709d613b446b8beb1199029e1ca80a681e3029c00288a900aa03c4460841d071622ec16f80ff115a069c22281e1073e230c2938107073a22d42fe865d0ca602d423b88af013222e207fc3e905c222dc07888c100aa15c42b288b103e6137c26580ff03f22c244618527102d03fe4588443083a0e2c45d82df111e266432e80ff016a085445740ff871622ec275839f118503c65f1839d116902d60d4841d1741029e00280550ad615941f48223014e02d429e85591612085411081d5057622bc46088b1065a11e420e84cb1166125c334866b0bb6164c07888ad05c207e445b888f08862662078c445045a)) (q (ReplayFast.packedGroup 6 0x4c62c38b16821b043415e8130821b043415f8131889e04ec0988736827704ec15085428277113c2ad876082631e3412287b2821b061c25c844f026204ec10f87d70e721df43e5878f0aba062c1f282c9056e1f643be85690ac612ac2b687ab026a14c4119879d05ae16740b6816f0d1e0a0c57c810d07960f143bd42338a6215e428982530cce17d45bd421f8276064e1508864827704c40c384b90326087c09d823305f60d261ad87be85f715f42b184b90ad212ac2b682fb0ef214141f5832d0c8e0c9c147867f05ae1dc415b816d02de1dcc1418531021a15241e3877a85f715f42b18569095615b416386450c4214142e18b5905f602cc1a48327051e0b5c15b816d02de1ea43cb8283021a0f1a17dc2b70f4d08ce0c384b90a96153209dc21f0ac6061c25c8569095615b43ef87cd0b020fac1968645064e0a3c2f982d70f460adc0b6816f0f620a0c128810d02760f1c3e9421f889e1cda0c9c2a10326061c25c886d0a9605a43f741938542064c2b18131089e15b43a1838f05ae0adc0b78b5108b504c622785350262146422785350a1e04c62278187097214d40ea84ab08e204c42c082fb0b2e0a6c3da87750f161b3436480b306b60f4c28283ad0b860b1c10f86490c8a191c3438ad70c4219fc1a485490a5a0a3c22e8477088610742e883330b3e08cc0e2c05d03890bee0c384b9089e14d4150813188e214242a283d90532211c09883a6830f113c0c382bd09d9061e22785630ada0e2c27f82d7056e0afc0c3816f0506094426384cd09fa13cc2c082fb09ea03543bf87ad0b861f72266c4cd05422d943fa44cd8542147c089859b1076133443e459b8492160c1af881d0b8620c2263c4c709fa1cb4399873f09e6141429883d316b5131e26382a10e85131e150845b8eaa1db4263845a89ff113c276438b889e0e3c1c582a1051e13fa1c5c4fd051a0e2a266c4cd16a5165e3ca82450f79157605980b11051143e150850e8ab70a9c3ab4559890612a20c8c1970321155e2a187608a9b0af43c0857d0b860adc3d7454b86b621520aec15d0c8d150e2a188428a8b1fa412287e48a87091441243d99062091442642fb8b0213d43bf87ad0fba04d41e9853107b20bea27ac24906be1dbc3c485c30f290e2e1c58249103113b627682a109e914fe5e880468a7b0c8c0ff45358a6a1d6415087348a6b0a6414d873c8a5315f410f45238d7e091c35a451f905a092443d45198f6e09143c7450f905a091442445098f7609143c944ed89da14244258245105d14263a88aa089db13b43b544ff8f3e09243c344fd8fb61e4c124873c89ef2b0403944f589ea1a7c39a82470e5d13d63dc873b048a1e42279c78f0faa092439c44ed8ea21d62274c015004602ba26ec2d702de0a1226cc00f1731133643d887d07a61fd2263c7690eda0f4c3a1444f80fe113a1cfc3d3073d130621a84a888bb11c43ba87bd0a0a0f4c294855b16b5113e22e844f09b22cb2258c3cf107d11f65b0886c889f113c596845c889f117424183690982113c22982230405117622e84010ac60d0c23e44978442081a231c463092b210c15087b288bb10042b1834308c6210c150845c890310b427d447f81820d4a23ec37d08c70a6c231447b80a600c45624083899e020a238c199031e064c3ba434782de0d1a231c2990fb61eec123879288bb1ecc123878c81df05bc077445b82262d4a225c1b1035a08a2223c22103fd10fe029843d884e1682203c4890671101627b8aec88030dac59243ff82da2d120fec393070607f21fdc1b103661c141bb86f487df06c40d781b316d10fb6236820687d7065c1ad83f487b3171c57c412585060a0409281ce81df05fc0774047808e04621ebc1af03660a021eacb370a621a3c2a443bb889e11ba172c0311586028a11dc1b305ca13f420d41738476071c0b943b986122c6a1d9c1b1035e0d0212dc1f104b50e7e5a3854a832316041fa4169822606441cf8131819e02d608982c707a6192432385c115a604c40b480b487630e0c1e343ad8b0214141e9854d058d0dce32883f282a7054c1d683b1146d05660ac8a3313ca09a4514415f82be0dca1d8c26904e228aa0aecad302b90ebe2c183f4875b054c4f343ab80a60d161a28bc2875300c4051805315850e9e089839e82cb00dc5d785d5036d057e0da898b132609944da415d82ba05940af43a5807606da1cfc3d3058e2b540af439d83e6076450a438f871e0a841478730871f1d4c146873c87170e2c150828f0f3d0e2e41b828d0fb50e063a5874706ff0d643a4437d8f720a84425437b85421e2a1bcc1f103b226521bbc147056901ae03581ce86e7262c4cf436f84c628a21b2ca1713c20d8e1348a10869b177c30a837e86972a9408c434782fe039a1a2c5eb00e10d0e0cf82d6868302fc11a417982da05e4073433d974a0bb2199c2dd0bc5034e21280d28663109c5d5432f879a2ae2196c35b16b90bf6257844a85f7063c5bb42f9832a2c4a090c19702410bd601b81b685e300e417642eb85922e72173c19716510b8e2c682d6858f063c566427585b20baa053c10f014d001e003890c84bf108424f425b83ca07cc4cd420d810e11e4106421f87e618941a541fd8ada15a427f84b4835705dc0b78162834b07c40fb8ab082b30564132827115150566504826713fd054e0a98a8d04e2) (ReplayFast.packedGroup 6 0x29a098c58307d5031e2b1817105ad029e06386ed014e0d641b640c78dda12fc09883b3018e13cc1ad83590d7d04c63768131035e06c41d98237046a15b42b1817107de0b5c35a82890d6104c63768131046e15b41f781b1035e08d40b8856305220b5c377429182620a4436582950e150a4620c81b3004e06b42078015057a0afc08c850b02b104c625f81970dda04c41ac82370ada0fbc37982910da913ce05381af03621a243914131849a04c225fc6ed046e15b41f786f1051e1ca21acc1af03621a220ebca1f03ae28ea063c6ed014e0d6406386bc86b31bb4053835f06ba1c82173c2e71596031e1ac86b8814f031c25f80a689e3123c22544ed894e134e274844a890b02742254147828e121212cc259056912d6432885506b221a2256c42d0842288a254c033171d12160d981b10a760ad20c6c18d03161ad2241c42f095111be21582ec88c3085c10343eb81660d6c40083ea874f075c1d3439d80660e7200bc0170e35084e2c58342802f0a8400b41a7857a0462014c229056e084a012c585048e135200fc4ad07b5005e014801f004a005c0d3417d82fa15d2226c42709322ab424f439d977201ca0e2c44d03890a961ce82a488bf158c1a143e1963a188c1f04417827e2cd41174373831e0f3c1b9439d83ca0e72208c6eb0dce091c374440d890612142ba43f38dd21abc12286e687d3102427843dd90220d6c40a43c784ea00e45a743bf818202ec19c43a9897604321c6c5610ada1392170c06b15ba0b82185c30b09c10dd6312807685bf063c1e783f284cb295413289fc81fb03f412f429397822f52127c5e1164108b602982df0b22163c1ba8b8c838307742658445083a0d1411685e50bba164c2f781c108be0a4c1274005805a00120e8c22b041907360e881cd00ce17821b8c1ef07510d16116820c867f103425443218f860c6e5fa87be8627146c142430587e618f41df42f384d2289a172c58d06850ace12484af0b0601dc1af8ae6847b0a74150880a83871bfc37e802a834f1b4c368802a82cb0a6c14c87c68257121c19d40f781ee112a094c42f09521044205846e81ef105c20784a8814f06c411e4099896a137a041c429157e0aa202dc4790939000600088f30442016c0418055125613442b8856506ae13940c18175117a03b45cf40839256016c04c88bd01aa020c4a48039014e18442d884fc814f020c4a48099117a00e41744099800223cc04c805b1256020c4a48427014e133c305866d000223cc10b8ab31231029e0418949084e0004479849f029a2282041c05b06ae15c40c1856502ea020c1798bcd117a25f449580ed09c60354267875e8107258c053897d060a255c02d83570ae215941f4892b09c6020a053c00111e60894182895700b60cfc1ab818302ea0fa445e80ed06360acc4504099844a25f202dc96d06e225b41888949063a0154210800111e603c401e82ed0c0e03dc16c838d00b6258c04c82f3123222f4047c1a9010e163a02dc38d12da0c444a4831d00aa108400088f301e200f417686090b26181c2ed80f700b60b6444583dd014e015c0d381e316fa070c2c785a108c204a409580b10112023c12485cc814f0c4400088f3063a03c4053897f04d224e45f883a28147069c1e34005819e0d12000c0a300aa108c2698001000a25b4268892a800b028c2698055000a0c844a483e9062a0db445080c9071a0b92051c321062e2522002c32112920014211831700a900162618321129205940008055062625b400288a100620e340db85d70b4e01c406b892a800b0c844a484c302ca13cc000c00506422524179896300b6118432e86650b2217640db80a30002228418389570c860cfc188896c864310b427d816583ca24aa002c8bd006e0014269816511420c844b684f5129210b417686110b6213b427ec0a5175e022448c809912c513d60b288a1000a0c6c26944ed81aa24aa002c8bd02ca22842768949000a0e5c138897e89e70c6c02a400586360012276c8bd006e10b40db85d708760bc2266cb4f093d059645e80371256079c067816512c60224052838d0b4505961f383e9013224640b28429153a25f21c6c3e900a2014c1c640f781f203dc26644d380aa07a449544cd92722fc44b944c78b1a137a25ec3d3031e2d6a0a2c7bf107a0a9c42a4143828a050a0c9c1930f85050e0a1802a895b051c59843e381820b32107c54707f104e61f183df10b10236318808d041e04e42c744ab8bb2028a23fcb0d08122c8221ac435176511c62508b2a88bb2a5c0e9445b81722b3a1fac4ad06ba134a03bc583032e0d7c1fa407580ee000403a42a5854a07b40f08a0e847b06bc11e4195832a087a22bc1950589114e2b4855f09bd015e02b8054868b014c265841d03ea0d121d6c1d903e6291217ac4b316650aa621482f480d7115c035416787ca059a152ca3d03ae288a151c3ad054a0a8c42142a5854a0aa43d940e981d20bb2005c00b10bd0a8e15187c6889f0c8c270438b80c60e2a1e5c3cb10110dae1b580ea87b326c40f78a248797201c1ac8802843f2c54301821e878f017434b43ad8f0a202c15387fe874f07ac4d0438f871e0e9c4cd81e113290e9e0f681d713450e3e0fb81df03d628521c5c453039d0bee4d781ed132d094e25e853908fd08ce4e8852713a9087e2c284d2830f160c578413b8332)))) (q (q (q (ReplayFast.packedGroup 6 0xaf416080590536017204fc09f0143210414d8864813f0af415f8024812312c43f3408d82ca125202ecb7510d9016641f83cd1089009e40683cd100900961f380238046219c42d83d10fd9008e01187f1079a1faa011c3cf07a6218200ec4ab0cc9005605c8059004a008c25c805d003a00541b384e30102009c0508091011a1abc0688227013d02360ef808c804f007400a805901020094011836700ba06cc01381ad035e029c15e80af0232056406b86af0d561ab40ed81e70226278205cc059004606cc0d785610b1a0a043fb40a7814e08ac0b140af80ba06cc01381ad002a069c0af405980b2008e38c802305360a84365402380460afc07b402380460054051c2bd015d02860d981ad14a629ec1338a1e813f06cc0d689c31392099c4ea408d836606b40d7808c812306cc0d6809080bb1064207850b0aa60b042694025804a017435b4091932e2d8c4d3408d94720d8c507405d8e1e0d6c38a405988da1e0a012c0a701460164012824906ea04ec051805d004a028402c8197014e09242578b0b020e02440c380a7013e0ca419582dd016209240d180b915b60fdc09080ff0c8a00b4029841d088618ec24e8ab50cd214cc046822d077902e6053809f032e09241e783b5076e02e409f85b70c960eba05cc2dd032e029c05882490b060f7c25782c905660ebc1f5841d0c8a092c016805315ae17cc32b8293041608c204fc32b032e02c41248583095e2ba420b85ed15ae19342dc867505be036c5b384d5005a10745a04091804a028c02e80a11616016405382490b0612bc04f85ed0cf62ba45b384d5083a0242050c725057e1c02012c05d0d86009415f86b4804b017436186b900b2029c05184af048e0b9c5878199043e18042fd85ff0c4e2b5c33b8b81045e009420e82c10d5a0f3c048cb970c26187202ec0a300b2029c02e8091048e04ea048c6b5057a1ab41048b5f0d6501760518059014e12bc12481970172061c02e848f014e0f4c242812080bb029c12484af0162160c05081151632029c12480b1095e065c08a85ed04622ba424884930b060f7c0d681af08b2017431485bb01b6036403681e300a2046c10186a280bb029c12480b1095e04542f6823115d21244249858307be0b240d18b0b020e0b74048805d0262078c08d813f024216cc1e685410cae2cec28b8515069904c60538249032e04c208dc5f7014e0b240d1802d03c60a4c5c885310b56196c046820a822b12440cb864d0b72189c5bc80db01b200b458580890f9d028636e82bd0e01027e326807680b3028c01180590d6e009c00e80150142070a02cc05901460af426184e901ed016602c82c10db5016635e8059057e028c050870680b3028c04f870f0e560f940c580a7049212bc16481b3035e15ec37c81350a621aa402c809d0896123c17e83f5168619ec28682eb023609e414386f0822327f44f7826713c502e605180a1814e092405884af032a06c434a409f813e0aec38f409f814615ec0a382ad014e12bc26182c9056e0a240c6809f0d721aec35a83e5017204dc29783d10afe0b141f084930c0217ec2fc862715ae195c55d82f5045e1124050409f828e08d41568027003a008c00a809f0385028627782ae813f029c058857b095e068c0ca869508ae124404f80a10c0217ec2e285b90c4e2b5c099860515d208c40288af50bce166416d81070d4d028e0ab819102221c5408a823f01460adc37d82a10d8d028e0cb83df014e02c416486a50e021bd4259814705761c143868137079e0b1c2be823701460cba11fc0a7048a2b2c1e983cf0dee051c15d8726822b029c36b8359028e0adc37286d904ee091456540a38a522d64322830506e611dc32b8507014504460c881570d5a1af410486b28147140c158832b022a044422480a28413051c35d8137056e0aec35a86c30b0e2d6413783728323055c38a823f057e0644104423f855a055c161815709da1c5a104c6e305421b120c8cb5f0e3d055e15e815703221af409d86b483230644104813b05821caa104c2c10e190646053871507be15f41048701046e12cc0c842098afa05240538b0f15960be430085fb079a16e43138ad70c0a1c3c01680a7170208bc04884e7172d055e05382bd02ae091437e4191814e0b24381870b0a221a640c841578d6a0a6c3604059826a062c1f280a701620b240d180d90b9a16cc2da8ad70be61884569822f08b62dec5c0867d02ae082402c825507a204542ca8619172d058e0b183f3047e1ad20b1c0a7045609041f9413d827a058a20dc1bf08aa114402b4411818a00aa182c137031e0c121fbc35f032e2a7a1bfc35d06fd0d361a681c48133119c1fb8464802f005c04c4143802e050a09ec01702790fee00b847083fb005c0fe40bd802e02f2055c01701550fbe00b88328057005c015439f802e106a1b1c26714810bce1798a1886b30aec16086d6856306cc0d681af04e20d8a0bec56909c905ee0bd817c84b3063c1584025895e0092121c243082105060a08258868310ac178433383f211fa158c57d073d02d60c780b484a7094c1f142af83520cca148c3a7141e077c4cb4289814e0a2412282490e110a2629180a68487029c11f82430e1109de11a86df079a1b8211bc52b0a5e14c41fd420b855e082c158423587a21c42105c20b04ed06c604e84f0814f1bb40d781b10682) (ReplayFast.packedGroup 6 0xa8c0c2801505c605bc01481c3050901e623682a3030a00542c680bb085e1284111807903fe04940ab84dc817711b42c68029063a041c26e40ad825a27c200ec01d178502ae55682ec8153201c40687e104b21ff204dc17f0135029611e824b053e1f1a014c0290249028e3fe87e1101a2d7c4034081859a031458f4079852206541bc404188a20732014c29d053e00a200dc2b50282049a000c3230002010400d8221043602fc152812480c710245824041803601040d280a305450006040801b00c6038c16780dd01c202b400080790436088405480a5024602d40be8342814b0afc0c280ab035e103c0d984190a160564052815309a21baa054c01b015203740708185059e01040d880ab07de02d413f82830ada1474127408180c6006c16780e300f2038406e80ad00020a8c15f80a9030a0104110808101560fbc082830f04a608b40904081881e06cc20c850b01ed018e00d80410102018c00a81a507de072c189827f04ba0ae426c40b58212042a052c15303d207741b2405983d21202022c1470669006e18f801a80530a2c3d0401b8632011415180ed0176080c00d80a500b20a8c0228ac7003603b405d8028808b006c1518059034a01140a6830f01b10116022830f034a0164151820b003601b405a80d9833a00a202cc2a30036121c10481cb0036121c5f482a30416064415e82bf00b2130407f40458546082c00d89cf14b200e402280c9158e03b410180bb046a292c5ef8a79084e03a2022c20b14b2273c01c824714f2109c06c82ed008a1a6c3048a77061e164c11f8a64848f082c5f482398472287a0cecb6f033908be2408a5881b3082c50f8a590902048458080d884170a8c11782030322082c0f14229852e1eca014c229091a00a211ac2b7174d051e24481468407030407640a5961a102c19c4089814a080a01ac035007a00e44df401b846a0a8c191808900362b1c123824b847a1e12123c1e506660eb200dc2a306460224036801b048e02d656f83ad0169091e15183230112079403680b5900e1e1415e82bf0fc202d440642439526120451940a595b21d7c1ad885281130c64187823514ee273c52c8a6f14ca00e4044842105da184430485b10b26029411fc239143e2c3456f8439147629ec0f08bba847309ac13689f5046f0e6c53d423585460c3c063822f832208b2098c13113c609b44fe422d847a0c8200dc2a3061e031c0c8801b053a0c82063c353018e0d420f2c1f303ca28c2090c12113e9087e53d821184de27d2052c0c90149082e14f8b6c82231cdc3e2835f0f8503de07b811081230b3c0484209877e03b2101c75d10a20d7443141b18362090a00dc38107ba0e041bf801a806b272c01a89f083c720243a2835f100d076e01c80e8817f0b440318b83017e08e20ebc415067d072e0098afa83230c7c0c841c38a3614741fd8b7e82b700e40ad418f831e1a2a0d8c3b3002906b601984cc834f11e422641638eae058c4204191889e088c191838d0546163459c8191054a137409241a580221a420d1c28307ae0fba0cec49b0451029e26b84db08a2029a0c2c2e5054606740c2418b83161f1a085c10b00dd0676113840083330ec41ed40f7821e03da0cac1e5074d036606c81d680cb01940e7406b80d60c920bbc5af1565027e5de809e824f025c015409b82ee026c1f74027804e201a02fc05f024d064625d838a824b202c3c282950ff1029e167839f02ae029c092418d900e04ec3ff418b851e1e6a0c3c421083a29820c2c07f06d504de14181850ac215b43fd40ff826e03fc1368a08830b055c1414183833a0b8a0c0c53b06ed05f62b0828282eb157c0be416580ca072a072c0e501be01ba048c1570121058e1ad883c82bf117c58841578a3a146c1cf414789160242099c1f5026504fe18e80ea816f2ef4053827d016e0e7a09bc0ff13c9049e093806e826b110c099c421067903b60cf80ec81ef03dc179413184d609bc513412184d6287a08dc4b30659046604b806e822b050c1e241078ac215b427140ff84d609bc51940f784e20992078cbaf011e16aa06cc1d903ca284a034c1e70901019e0da80d903ce07a44de406580d2019c037402580660092021c1f700c90006021800081b714c425e40d9944e2a0c0f789b281730ce419b848b07890006000834a816f000420640af80021172053c00109f1017e000805e813f000422a4091800215d2037c0010309015e0d2825b05f5015642a876106b6219200dc35f101d0036068806e8017174c2c98bc2800f003c00d40018aca05d416b81810ade00041418798800300040488007086615cc2b8856b03061594005841b03f606f40078013039e08442aa400b82ea06042b282d70ade0a143cc400182ea06042b78001037e0a142b282d70f31000604880070016000402a826f072a10cc2b88183001a231a02ac091000e10cc2b88183122200360fd8451037a003c05b81ce800f02442b8818300aa03c4137809f00ae001c0068221042a088c46189330bc226140028333114d027e048805501e209bc04f8221042a088c461891f126607044c240098086002204fc00b07260002048c091001600041c9809f11f209bc462409f84d609b446f409180160e54000405d886607ec570405980860462012c0d10999002e04f83e700b2009415f80910536002a02cc09f07ce)) (q (ReplayFast.packedGroup 6 0x35c4ea407980a601e2047c4af0461013e0438427004a0b6423c8151029600b45c780ff093e06b42bd8607019618c410684af09aa19ec0b580f5009e023a04ec26d143d00fe1138b06803b0074003807f02b2088c103401d806e001a005c9af01a229da002c00b000a0c345054005807e28340028a0300160c3c04e89928017040c502803f141a00145018a09003a0c8c0638a0b13d21324005401d815600fc5068a09003a264c4fe84cf018902ae5048105064602ac0754105800a01fc19240ab8646264c01f8a0d000a280c4fe84cf0155040e18f8993000a280c01f8a0d063a027450540dd85420e7204ec0dd13f900fe0028a03044627a401f842d013a06dc2eb843b05e2089c4e0409d844627a44fe81e703d20422034c4210229001618b80050632264a002c9fd000a035c0344005941600144e0809d06e2042a04ec303140901a61888a08800b282c0028a0d013a0c4403680eb000d00160028a050996033c04e806d003a0c04075875e803b040c4c9807d141a27f400e89c100d2282c2708005140a037408240698206264c4fe83171406041c03489e8822b168400181ac820f0c5c261807d141a27f400e89c10206264c01680cf1406041c2138176803b0074085c22113d100760858a03062e01f408189930986282c270801d06022812085c9fd020601a44c941038646061408a8a050216001c081411586460614003830a8217031c4f48a030646282c261800b93fa00fc21181e9001502ae2138033015611e44f6821713d201a44fe410993260c8c5054083884613245538082818f031c18c8a0282070c5427040c782060884063410393fa0c8c5058103141a132c21080ab08f2041e10a89ec82070c8c5058421043208944f689c1018e0bb430885b102062eba082c3011405037601980dc816b01f426f4037844e00da015c1af016a09ec08c802a81f708ac0e740e594aa041454680e509962a3c07d81038192001a072c0e5145a29540828a8d03d2108c08184fb150d040e0828a8d01ca28b408180fb14aa2a2c06b810682070424544801d0205042608480fb14aa0c0454580d7060e26d2084c0e5145a29540828a8d03d2042207dca5501ca28b40828a8d03d203ec084c481150d03ee07d8107863226d207dc0e5145a0414546837101f5041652a8323136a04140728a2d03ce10b418e830d15162a2406b847a803b108c0f7801c8123108c0f780530121041618b8a8681cb088c1108215151e275c52a8a5108f204144da802d019e2ebc2d585b10c6219c41a2820d172a290c11580e5151904161118a8f042a294423c822113ae29540a68a8d03822e545218669066618c40e840e583f6039458f4103862a26d207fc427015503ee1818a8881bb132c20e812507fa02aa063c03d00722702062c0d70ebd030e06280b785360a643c9406b80d60f2a01bc07f027d00c601b8031130d02a60ea8108814f1634581409b964e0004075409780fe2c8a048c03109ed01f60c2800680f7270c4c381ef13a1011e0b0804680f301c42f58bd280df109420e8a8280b30d3c04b805902f5017e04b833880b30f0419d4049859605e45648164808301240de401f895a286c2118a5e803726a406889ca800f001c004c2bf0119001e00380090869001e046801b0712088c020810b072a048c0378009043a005415e82b701f6001c00f8add018e121c0eb83e90256120c17b81d3040e01f408a85670345007e111804100360adc082806f001207540eb808905ee090c136836e8037088c0378009043a006c56e80ff02622db4150878d0e6e09243e2401b8446041c004c041044601bc2508015003602342368207057a002400f401b84460104082846d00de05d4103807d00f6080425084a503aa089c10e801500360e4c031808b070e045400f8059027a06ac0b8813715ca074a02cc02300b214d200fc46d02ea0b8c2c68b3902de12ec09b81268037006c15e808c80370104111810508da01bc0ba820700fa01ec10084a1094a089c10e801500f20684161801f07461e640e4823b0036026a00fc2c3024611b40ba820700fa01ec100838307b6007c0a1818100be12e406181410f3101e62368b39075204c2037c0410446040a005c00b036d017e5de80dd00de037419c802100bd01060548041094e0afc25185510a9e10bc00a83bb01221fda020c0a9043a0054094831d064610bc250846909b6135c03c8041014e02dc572817f026d02a600080a882af079453b81ed143d02a60ab80a902b30afc15140a98546088c02b848f056e02a20abc2bd0545054e1cc80fe826726e44ee80cf14f5049e103820100f6038604f81d281b30c8c03c406f84f601ba02cc0d901c2035402c40b7836602da092c0330265026e0ab809a82470c3c09140fb802203ea091c30d040d026e04d8282821714f4100406b80d60e3a084c00100ad041e1b6808901fd041618b8319040d040e18f8b72803f007c1614101934a271c0688a4a8187030c16640f794be1204511407f80fe0002076c0d701aa2622072c00f0d35019e0338a3717b6267a02cc9c513be01644ec4047808e14fc080810301c903a62408a5681c708bc50f40e19442120452e40dd812a2f7a061c0c3082103665488481145d03161bd881e815702ac24c40bf86ce1a32009c01304b902ee0f881d903e6268a03cc079040a) (ReplayFast.packedGroup 6 0x5600a8013811a015403f8013030a14dc0608321054212d2051c2d9029d01ae0038b7e80cb298c2a38a5c809f021c213804f06c1017e191831f027900ce53f8a5d135a00cc533813514b90176236820480ab0174009c0130119012602a805e808f27ec1358a24803b26dc13789908027033c064807f0622007418e8013008e012415b844b057a084c0cf80e706ae028c1038215037202f4079830900ca26a44c3806b1349019603280bf14ae01a453440bf805a0b6c02980f1087a291a032c9cb087e2732024ca6113622a0403489d2808f0af404d807f008e033c06f8013033e007418880c9131a012402983b913e501264fd898d087a27c2009c31d017607540cf807f068602a42b08221068e05e45648049050601942048413056e004c0de409b8012044c0854093817e26ea045c5210a4a149c095408184de098c4f7406b810e0f1a014c323063a10c4052846b00520234045809280530024052846d0052033c18e804a80b3111407a403f8542002201bc46d0101001e00e800680530a845b6401d80fe00fc111818500fe00dc06b801d0052156409c820700d6026c054805880d70d5c035409b803a00dc03f82b7057a088c10380a9044e026c0514029806e10dc06d807f040e00a206dc0e301b60d5c01b807f086e081c0c2801d07d208740a180a900b2067c0af806481c700dc03f8437040e089c1a382850ac20d0c15140db80fe2cb206bc07f06d22cb205fc3d903ea07a44ce4043808617ac5e14097883e035a02cc0cf031901260cf804880ab048c02c401b81da006a004c0cf00121f0c05f87b300aa2dc425b405580aa036c0cd8097019e02fc3d9813b0f85036e39b87c5017e1ecc08687c2817f02fc0cf8097057a042c3e18009024a1f2204bc7c300aa0d5c04b831a817f0adc3d280090f921f0c02a811116be0af4085405580aa0afc3e18055057a061439b81970f9201540858b71031e191432385f315a60adc3d280db16f609a457f405581c61f0c3d98185019e03ac2538589017e015409d40eb8f861ecc06784b702822dc2071c46d04521e1206cc31100950346067807d862201f402540b98902297a057c0cf063e012a04ec37d05320a6c3ed4093833e2b4459380ef07fe0d0c2238561050602ba042c08502cd0176067804b80ba27d41c4804a80bb012c1c380928097038c4d58a73009629ec1cd8397072627d452c8a75005e03e411c8439025a017404e85bd01b102764fa81170082034202ec0e31356012c53d839b13ea04b41cb8239017229dc52c81d503f6043a025c09d0a02048404989f501c602e453b804b086629644d581bd00ba07540758a3a82430e64108410f96fa28ea071c31901c627d41918a59021e04a2071c237064629dc18c8121063200040ea80e28253055c2408a1e81d708dc028803308de181c30885db0b5201cc1468a77038a0c3453240cb888204a205cc0cb001202e2065c4591356296412f86090b26183433980cb046e149c33c80eb072a29d2090ca5904de27d41c4839514e629d427580eb15321a0421d83410442273a087c137021e048209bc09314ea043c1108223042a273c0688a791496056c1cb8a5882430e4c10f40eb8a8e088c53c40d580fe2b7a045c0090115034609b89ce817327d4137812104c229ec2028a5280fb02e418b84e100fa02e605c8027072e0e640678319062e2db411982a1024e1cdc13780d101a902e6013831901d5009e18c8317062202e42708027000d02e618b8221040e009c1888397062e015c0f18152812709bc53d402784420c5c1038159062e015c1038311030a009c1e580c10a6e0a8a013c311062e015c1cb820707fe0c0c1c283990722024c013814681270f141e1856901260f8c05c4147940e09bc54a4143844e05e2041c1ef010505060c1808c827f2a142938a80827b01f42704109830a042209cc21d1621032e53b81f71355031606280ca81ab26cc06a8311137104de0aa89f482671204512404f8272013a095c139154504a609c83d481130d5c04440558142058c02a82a706921cda06cc60d05d10206186808101b1049e002852713f100ae5de802a808f2ef40234065977a0192091cbbd028d01165de8044815f2ef40574115977a2bba086c24d06be04ea084c0071649033e0468109019e02940b9818a82130294067817315e60a8441a40cf820e0afc067810d021206143b1882704822032067c107021206142368007019d043608481070b1a064c0918115057a1ddc0868b2f06ae04965af82b70f4904560838125057a0452092c1090326049408983d302d2063c06a815c824b061415087608247092c14e8785021206143c682410e6d046615f88268213041c15e81090215045615087ee82171fbc15087768213041c08482bf0f921f1c28287c3057e1f2415b80db0f49042608382bf02920624150886d10d2044c2bd847d10ca0fc43238ad3056e2bfc41c409b86ae026a083c463020e06143d982a10aad041e0c28107030a0a9c2ab41078f1a091439b408989c2022205dc1d5000202ec08381f703be28f2083c9a103c226ba082c2151349020625c8b6f0101020e0418b3d0551040e2148423150103d62108b4a81af149c0fb8bd2819f0ea426340cb93a6034453c40c78196274c06880c681970c7406240c7863a29e2062c0cf01ae276a055c13301a2))) (q (q (ReplayFast.packedGroup 6 0x2d7c1af80bc801b010401e82bd00762d7c1af803680170c5c01081308007033c1ca8003001600341cc80110612001c1cd8013030e000400a802b0046110c029801701fa019200bc52705420e745314013800200540ea8b0903ee00aa008c3990016088400a8003000e012c0008187006200fc00d80270c1608543368ab3020100361cc800b04420054001800d000e012c0008187006200fc1fc801b0cde10ec013400d8712002c1108015000e000400689a9130e00e45c7847902090036005800700020c240068a57095211e410a8a48801b001c0008003001600541108309030e0034262835700a6000c2218007030e07dc00880dd01f9004600181f700a6110c00381870016088400089211396296c01680110cba198c33085910b4e19b45eb8b8b00e601c424e8aab0166047c09784030109004600180970736298a006c3f90cde19ac21d8593004e26a452b81f71785002e00a8003002e081c02b8011008e012c0058311061200cc24089a9047a0242005c01700ae081c4cb80030022011c02583110612007c50d8a1d00a608f41ce4003802a005c001800b1446015c18880b88017001c00b80030622297c11083570002109c013860d0c1619cc3368395002e29fc4968389073629f4541865f09d6034c107847508e6022a001c017000e003403e822113a2002c000804b0006297a006c017000e015c00940038442274400a89af084e0094001800d053a1682013c275093e261a009ca230026009c0214047800e00c2022c015040900c62688030802b00540574017863a005a021c497000e000402582210022132407b401180222022020c011011900fe008807e807b0044415403b80221f8a01bc011104500ce0748a1c80631324000402b9366151c4d6402394da151c5334021829a00841288221042a00ac01a800504de27c44c689bf004627aa017c9f1131a26fc011821513d5008e13a860b0cda18442d886070c62109408e81db17aa2e4402d80cd16a500860408005800a001c00040058066094401781310042298c0118a83084200141108a4f08f2298c01e89d50062021c5c780ff06c214c40aa8b7b05aa183a019c02f149e06a4098802114c6008c5418421000a00f40728007000211e411089d50062021c5c780ff04ae0d842bd84c501460554065403194c60bbc4ea402f842a04c2011c13100560084219814d004601044ea89b308b2298c4988005009e08545274023829a26cc010800503aa07ec096814d1366290402880230057088c00040239366298c213839c80430c5c010800700020014513803b15060c0c188831914da012c0338bdc80432a0c0028319009a26cc0ea8221005e0c4402580ab000e000403784c907560c0c536401d864a004402a40198022027200bc0cf00960056008803f0181004e136800100260e6c4d9801514c607ac240401593660c5c541808301b1004e0088031000210a40da898713aa00a403d89d1040e06dc40484c900960c4419889ca8003004c51280150001004e00989b101aa004c4d88319000208844e98a61007228fc1918a810176006402c4013802e004c0008019873604fa00bc01315020064530801704be18242c981f7171229ac11089d300d20c24062401980020e840098a8103ee2a1420f80170442274c016801315020c44062830300f229aa00bc01d002601b4049801914d60c0c00b4019802604fc512810300da024c029801901ba298200ec06d0026081c049880a80330e84000401584da0e6c5424013862e1164000830d14d6004c0ea869d062e116400981eb144900064fd8001136200540fb8a81005209bc5424015808e27ec00089b1025a00bc00c80150c2216a45da807514d60c2411080c48033006418b8a80803327ec00089b1025a00bc1818a6b176a16a43328097072e2a12000c32300020c6400c8015144a00040ea89fb0c221764044401983aa29844fd83231502061c0fc8a3f061e29ac00c85df0876005200cc445007a071417686090b260a3c57b401594c227ec01e83c9150a00a4540818705d9004e540805314c200a4542842b0b4209b45128221018d0046052805f07da0884236805f040a11b400880a7038e1e62008c0cf00be00440a0801502120d5c184831108da036c0ea84c3003205b417180128033066417f8023006500560848357057e004e24a813b014100460088577002600dc19380c28023050402f846d00ba0fb400980db021200dc05a84070032038404a801100d6012402280bf005606ec23680b5002a03241aa4013821200dc02f83ed00ba11b403580db05a6163415f806105ae037c04f816f080e006401080e1022a21ac1398309080a0c4423680cf00be004c0ea80070986061c01a80430132198c332843b0be20bb415580ad0039010e09385271366010c53640c38186035c050811b0289004e01b846d002602bc06780d108da001c261803701c6274452f8a81135e00b407f81a708ee293424d8a7081c7033c068846d000e130c2308a5f150226bc0d38a4c8093048c0244015800e005206fc007098d036e0038452815701b40554013800e004a053c007014d00de1b380370279022608183a4802f04cc53040138026022200ac015002d035e0098534819300540fe40c180262db205fc013034102f6009874c811b004c3a7407f80261d7a02ac01306d9) (ReplayFast.packedGroup 2 0x3ec00682e10039000600380cf000200140984017800a0002009c013002206fc06b8019002e02c404785ed0c9a01dc0504005844201f4002803504de098c017401380220a8c00987988023011400840178456041a006cadd0019004e0e3800c802302ec125400d816e125415b8119057a042c40d800d1042)) (q (ReplayFast.packedGroup 1 0xc00982bd002a0044009800900020afc06782a10726026c23e89f68003000410380cf000e005a000c00100260afc12580a9042a01345c28063001e) (ReplayFast.packedGroup 0 0x3019e0004014800a8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16247 : (runProg 6 (evenMask 217) (s16247,get4 s16247 0) p16247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5266 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z7104,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,(R u49 Z2518 49),Z3618⟩,⟨⟨(R Z188 u76 76),Z5886,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1389 u92 92),(R Z7564 u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2724,Z3848⟩,⟨⟨(R u65 Z434 65),Z6256,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u100 Z1845 100),Z2965,Z4522⟩,⟨⟨(R u79 Z753 79),Z6704,(R u79 Z753 79),(R u79 Z753 79)⟩,(R Z2135 u107 107),(R u63 Z3270 63),(R (R Z4919 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z7211 u88 88),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,(R u49 Z2544 49),Z3680⟩,⟨⟨Z258,Z6016,Z258,Z258⟩,(R u28 (R u26 Z1410 26) 28),(R u86 Z2783 86),Z3886⟩,⟨⟨(R u15 Z525 15),(R Z6361 u88 88),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u100 Z1863 100),(R u28 Z3075 28),(R Z4634 u112 112)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6765 u88 88),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u106 Z2182 106),Z3352,(R (R Z4989 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5721 u38 38) u102 102) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1188,(R Z7319 u88 88),Z1188,Z1188⟩,(R u49 Z2596 49),Z3746⟩,⟨⟨(R u79 Z335 79),Z6096,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u94 (R u86 Z1546 86) 94),Z2855,(R Z4042 u124 124)⟩,⟨⟨(R u79 Z656 79),Z6536,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1980,Z3185,(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z939,Z6900,Z939,Z939⟩,Z2341,Z3434,(R (R (R Z5024 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5810 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z7529 u88 88),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,(R Z2670 u36 36),Z3795⟩,⟨⟨Z390,Z6172,Z390,Z390⟩,(R u113 (R u65 Z1701 65) 113),(R Z2908 u88 88),(R Z4174 u112 112)⟩,⟨⟨(R u94 Z714 94),Z6608,(R u94 Z714 94),(R u94 Z714 94)⟩,(R (R Z2051 u36 36) u38 38),(R u127 Z3249 127),(R (R (R Z4874 u38 38) u102 102) u124 124)⟩,⟨⟨(R u28 Z979 28),Z7037,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u63 (R u15 Z2417 15) 63),Z3506,(R (R Z5064 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5282 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1037,Z7157,Z1037,Z1037⟩,(R u113 Z2525 113),Z3633⟩,⟨⟨(R u1 Z201 1),Z5930,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z7604,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,(R u113 Z2738 113),Z3861⟩,⟨⟨(R u65 Z446 65),Z6272,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u108 (R u100 Z1849 100) 108),(R Z2986 u42 42),Z4542⟩,⟨⟨(R u15 Z759 15),Z6721,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u108 (R u106 Z2166 106) 108),(R u127 Z3292 127),(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5484 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u86 Z1125 86) u88 88),Z7220,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,(R u49 Z2548 49),Z3688⟩,⟨⟨(R u86 Z276 86),Z6032,(R u86 Z276 86),(R u86 Z276 86)⟩,(R u28 Z1414 28),(R Z2800 u102 102),(R Z3959 u112 112)⟩,⟨⟨Z567,(R Z6380 u88 88),Z567,Z567⟩,Z1885,(R Z3092 u44 44),(R (R Z4714 u112 112) u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6796 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2210 u44 44),Z3359,(R Z4997 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5748 u112 112) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,(R Z7402 u88 88),Z1192,Z1192⟩,(R u49 Z2608 49),Z3760⟩,⟨⟨Z353,Z6112,Z353,Z353⟩,(R u63 (R u15 Z1573 15) 63),Z2871,(R Z4077 u76 76)⟩,⟨⟨Z671,Z6556,Z671,Z671⟩,Z2001,(R Z3200 u30 30),(R Z4780 u112 112)⟩,⟨⟨Z952,(R Z6946 u88 88),Z952,Z952⟩,Z2347,Z3460,(R (R (R Z5028 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1298 26),(R Z7536 u88 88),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u100 Z2679 100),Z3810⟩,⟨⟨Z401,Z6196,Z401,Z401⟩,(R (R (R Z1734 u36 36) u38 38) u42 42),Z2912,Z4210⟩,⟨⟨(R u15 Z731 15),Z6628,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u100 Z2063 100),(R u127 Z3254 127),(R (R Z4899 u112 112) u124 124)⟩,⟨⟨Z983,Z7052,Z983,Z983⟩,(R u127 (R u79 Z2447 79) 127),Z3525,(R Z5146 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5289,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1051 86),Z7175,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u113 Z2530 113),Z3641⟩,⟨⟨(R u1 Z213 1),Z5960,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1400 28),Z7750,(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2755,Z3874⟩,⟨⟨(R u26 Z465 26),Z6292,(R u26 Z465 26),(R u26 Z465 26)⟩,(R u108 (R u100 Z1855 100) 108),(R u63 Z3024 63),(R (R Z4602 u38 38) u102 102)⟩,⟨⟨(R u15 Z763 15),Z6738,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u108 (R u106 Z2173 106) 108),Z3318,(R Z4963 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5508 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1154,Z7275,Z1154,Z1154⟩,(R u113 Z2569 113),Z3703⟩,⟨⟨(R u15 Z308 15),(R Z6048 u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1471 u30 30),(R u63 Z2820 63),Z3998⟩,⟨⟨(R Z587 u44 44),(R Z6397 u88 88),(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1894 u38 38),(R u63 Z3128 63),(R Z4738 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6804 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2301,Z3380,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,Z7422,Z1235,Z1235⟩,(R u113 Z2624 113),Z3764⟩,⟨⟨Z366,Z6136,Z366,Z366⟩,(R u127 (R u79 Z1599 79) 127),Z2878,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨Z682,Z6572,Z682,Z682⟩,Z2024,(R u94 Z3218 94),(R Z4811 u124 124)⟩,⟨⟨Z967,(R Z6956 u88 88),Z967,Z967⟩,Z2358,Z3467,(R (R Z5049 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5828 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1308 26),(R Z7543 u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,Z2700,Z3817⟩,⟨⟨(R Z405 u88 88),Z6212,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1765,(R u49 Z2927 49),(R Z4454 u112 112)⟩,⟨⟨(R u79 Z744 79),Z6652,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2095,(R u127 Z3260 127),(R Z4908 u76 76)⟩,⟨⟨(R u28 Z987 28),(R Z7085 u88 88),(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2477 u44 44),Z3587,(R (R Z5164 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5441 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1109 86),(R Z7202 u88 88),(R u86 Z1109 86),(R u86 Z1109 86)⟩,(R u113 Z2538 113),Z3665⟩,⟨⟨(R u65 Z239 65),Z5992,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u28 (R u26 Z1406 26) 28),(R (R Z2776 u22 22) u38 38),Z3881⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6336,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u108 (R u100 Z1859 100) 108),(R u63 Z3035 63),(R (R (R Z4614 u38 38) u102 102) u124 124)⟩,⟨⟨(R u15 Z768 15),Z6751,(R u15 Z768 15),(R u15 Z768 15)⟩,(R u108 (R u106 Z2177 106) 108),Z3325,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1179 u88 88),(R Z7307 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2576 113),Z3724⟩,⟨⟨(R u15 Z320 15),Z6072,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u94 (R u86 Z1534 86) 94),(R u127 Z2840 127),Z4018⟩,⟨⟨(R u15 Z630 15),Z6436,(R u15 Z630 15),(R u15 Z630 15)⟩,(R Z1920 u102 102),(R u127 Z3162 127),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u86 Z902 86),Z6868,(R u86 Z902 86),(R u86 Z902 86)⟩,Z2312,Z3397,(R Z5009 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1273,(R Z7524 u88 88),Z1273,Z1273⟩,Z2647,Z3773⟩,⟨⟨Z377,Z6156,Z377,Z377⟩,(R u49 (R u1 Z1669 1) 49),Z2888,Z4146⟩,⟨⟨(R Z694 u30 30),Z6592,(R Z694 u30 30),(R Z694 u30 30)⟩,Z2038,Z3224,(R Z4857 u124 124)⟩,⟨⟨(R u28 Z975 28),Z6997,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u106 Z2393 106),Z3496,(R (R Z5053 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5866 u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1361,(R Z7550 u88 88),Z1361,Z1361⟩,(R u49 Z2707 49),Z3830⟩,⟨⟨(R u1 Z415 1),Z6232,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1786 u36 36),(R u113 Z2953 113),(R Z4498 u112 112)⟩,⟨⟨(R u79 Z748 79),Z6672,(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2105 u42 42),(R u63 Z3265 63),(R Z4913 u76 76)⟩,⟨⟨Z999,(R Z7092 u88 88),Z999,Z999⟩,(R u49 Z2510 49),Z3613,(R (R Z5238 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5277 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1019 u88 88),Z7136,(R Z1019 u88 88),(R Z1019 u88 88)⟩,(R u49 Z2520 49),Z3619⟩,⟨⟨Z194,Z5890,Z194,Z194⟩,⟨(R Z1390 u92 92),(R Z7565 u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2727 113),Z3854⟩,⟨⟨(R u65 Z437 65),Z6260,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u108 (R u100 Z1846 100) 108),(R u26 Z2972 26),(R Z4530 u107 107)⟩,⟨⟨(R u79 Z755 79),Z6708,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u108 (R u106 Z2163 106) 108),(R u63 Z3272 63),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5478 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z7212 u88 88),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,(R u49 Z2545 49),Z3682⟩,⟨⟨(R Z269 u38 38),Z6020,(R Z269 u38 38),(R Z269 u38 38)⟩,(R u28 Z1411 28),(R u86 Z2788 86),Z3907⟩,⟨⟨(R u79 Z550 79),(R Z6364 u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u108 (R u100 Z1864 100) 108),Z3082,Z4638⟩,⟨⟨Z811,Z6776,Z811,Z811⟩,(R u106 Z2187 106),Z3353,(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1189,Z7331,Z1189,Z1189⟩,(R u49 Z2597 49),Z3756⟩,⟨⟨(R u79 Z341 79),Z6100,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u94 (R Z1549 u90 90) 94),Z2859,Z4046⟩,⟨⟨(R u79 Z657 79),Z6540,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1983,Z3189,(R Z4766 u124 124)⟩,⟨⟨Z940,(R Z6903 u88 88),Z940,Z940⟩,Z2343,Z3452,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 (R u26 Z1292 26) 28),(R Z7530 u88 88),(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,(R Z2671 u36 36),Z3799⟩,⟨⟨Z392,Z6176,Z392,Z392⟩,(R u113 (R u65 Z1704 65) 113),(R Z2909 u88 88),(R Z4182 u124 124)⟩,⟨⟨Z719,Z6616,Z719,Z719⟩,(R (R Z2052 u36 36) u38 38),(R u127 Z3250 127),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨Z980,(R Z7039 u88 88),Z980,Z980⟩,(R u63 (R u15 Z2420 15) 63),Z3517,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,Z7171,Z1038,Z1038⟩,(R u113 Z2526 113),Z3635⟩,⟨⟨(R u1 Z206 1),Z5938,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z7617,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,(R u113 Z2743 113),Z3866⟩,⟨⟨(R u65 Z449 65),Z6280,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u100 Z1851 100),(R (R Z3013 u90 90) u124 124),(R Z4546 u124 124)⟩,⟨⟨(R u15 Z760 15),Z6731,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u106 Z2169 106),(R u127 Z3294 127),(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5503 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z7224,Z1129,Z1129⟩,(R u49 Z2549 49),Z3690⟩,⟨⟨(R u86 Z285 86),Z6036,(R u86 Z285 86),(R u86 Z285 86)⟩,(R u28 Z1419 28),Z2806,(R Z3974 u76 76)⟩,⟨⟨Z576,(R Z6388 u88 88),Z576,Z576⟩,Z1886,Z3124,(R Z4718 u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6799 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2212 u44 44),Z3372,(R (R Z4998 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5750 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R Z7404 u88 88),Z1201,Z1201⟩,(R u49 Z2609 49),Z3761⟩,⟨⟨Z354,(R Z6116 u88 88),Z354,Z354⟩,(R u127 (R u79 Z1589 79) 127),Z2872,(R Z4078 u76 76)⟩,⟨⟨Z676,Z6560,Z676,Z676⟩,Z2002,(R Z3201 u30 30),Z4781⟩,⟨⟨Z964,(R Z6949 u88 88),Z964,Z964⟩,Z2348,Z3463,(R (R Z5032 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5815 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z7537 u88 88),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,(R u100 Z2683 100),Z3811⟩,⟨⟨(R Z402 u88 88),Z6200,(R Z402 u88 88),(R Z402 u88 88)⟩,(R (R Z1735 u36 36) u38 38),(R u49 Z2920 49),Z4242⟩,⟨⟨(R u15 Z741 15),Z6632,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u100 Z2075 100),(R u127 Z3255 127),(R Z4901 u124 124)⟩,⟨⟨(R u28 Z984 28),(R Z7068 u88 88),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2468,Z3536,(R (R Z5160 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5304,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,Z7181,Z1075,Z1075⟩,(R u113 Z2531 113),Z3642⟩,⟨⟨(R u65 Z227 65),Z5964,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1401 28),Z7753,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2764,Z3875⟩,⟨⟨(R u26 Z471 26),Z6312,(R u26 Z471 26),(R u26 Z471 26)⟩,(R u100 Z1856 100),(R u63 Z3025 63),(R (R (R Z4605 u38 38) u102 102) u112 112)⟩,⟨⟨(R u15 Z765 15),Z6747,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u108 (R u106 Z2174 106) 108),Z3320,(R (R Z4964 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5606 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1155,Z7277,Z1155,Z1155⟩,(R u113 Z2571 113),Z3706⟩,⟨⟨(R u15 Z309 15),Z6052,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u94 Z1478 94),(R u63 Z2826 63),Z4002⟩,⟨⟨(R u15 Z619 15),(R Z6400 u88 88),(R u15 Z619 15),(R u15 Z619 15)⟩,(R Z1896 u38 38),(R u63 Z3136 63),(R Z4739 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6805 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2302,Z3392,(R (R (R Z5003 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5793 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1236 26),(R Z7494 u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2633 113),Z3765⟩,⟨⟨Z368,Z6140,Z368,Z368⟩,Z1606,Z2883,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨Z686,Z6576,Z686,Z686⟩,Z2025,(R u94 Z3221 94),(R Z4836 u124 124)⟩,⟨⟨Z969,(R Z6957 u88 88),Z969,Z969⟩,Z2364,Z3489,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5829,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1341,(R Z7546 u88 88),Z1341,Z1341⟩,(R u49 Z2701 49),Z3823⟩,⟨⟨Z406,Z6220,Z406,Z406⟩,Z1782,(R u49 Z2929 49),Z4458⟩,⟨⟨(R u79 Z745 79),Z6660,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2096,(R u127 Z3262 127),(R Z4909 u76 76)⟩,⟨⟨(R u28 Z988 28),(R Z7086 u88 88),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2478,Z3589,(R Z5166 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5445 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z7205 u88 88),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,(R u113 Z2540 113),Z3666⟩,⟨⟨Z244,Z5996,Z244,Z244⟩,(R u28 (R u26 Z1407 26) 28),(R (R Z2777 u22 22) u38 38),Z3882⟩,⟨⟨Z512,Z6340,Z512,Z512⟩,(R u100 Z1860 100),(R u127 Z3057 127),(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨(R u79 Z786 79),Z6761,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u108 (R u106 Z2178 106) 108),Z3326,(R (R (R Z4982 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5705 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1180 u88 88),(R Z7313 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2577 113),Z3733⟩,⟨⟨(R u79 Z328 79),Z6080,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u94 (R u86 Z1535 86) 94),(R u127 Z2841 127),Z4030⟩,⟨⟨(R u15 Z634 15),Z6440,(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1922 u102 102),(R u127 Z3166 127),(R Z4748 u76 76)⟩,⟨⟨(R u86 Z903 86),Z6881,(R u86 Z903 86),(R u86 Z903 86)⟩,Z2313,Z3399,(R (R Z5010 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1285 u90 90),(R Z7525 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2652,Z3774⟩,⟨⟨Z378,Z6160,Z378,Z378⟩,(R u49 (R u1 Z1675 1) 49),Z2896,(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R Z695 u30 30),Z6596,(R Z695 u30 30),(R Z695 u30 30)⟩,Z2039,(R u63 Z3237 63),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨Z976,Z7020,Z976,Z976⟩,(R (R Z2398 u102 102) u112 112),Z3498,(R (R Z5054 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5869 u112 112) u124 124),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1381,(R Z7551 u88 88),Z1381,Z1381⟩,(R u49 Z2712 49),Z3831⟩,⟨⟨(R u1 Z421 1),Z6236,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1788 u36 36),(R u113 Z2956 113),(R Z4506 u124 124)⟩,⟨⟨(R u79 Z749 79),Z6692,(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2107 u42 42),(R u63 Z3266 63),(R Z4916 u76 76)⟩,⟨⟨Z1000,(R Z7093 u88 88),Z1000,Z1000⟩,(R u49 Z2511 49),Z3614,(R Z5245 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5280 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z7144,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R u49 Z2522 49),Z3620⟩,⟨⟨(R u1 Z199 1),Z5914,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1392 u92 92),(R Z7566 u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2731 113),Z3858⟩,⟨⟨(R u65 Z440 65),Z6264,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u100 Z1847 100),(R u26 Z2978 26),Z4534⟩,⟨⟨(R u79 Z757 79),Z6712,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u108 (R u106 Z2164 106) 108),(R u63 Z3273 63),(R (R (R Z4928 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1121 86),(R Z7213 u88 88),(R u86 Z1121 86),(R u86 Z1121 86)⟩,(R u49 Z2546 49),Z3684⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6024,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R u28 Z1412 28),(R u86 Z2792 86),Z3931⟩,⟨⟨(R u79 Z555 79),(R Z6368 u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u100 Z1867 100),(R u28 Z3084 28),Z4646⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6779 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2203,Z3355,(R (R (R Z4993 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5724 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1190,Z7380,Z1190,Z1190⟩,(R u49 Z2598 49),Z3758⟩,⟨⟨(R u79 Z344 79),Z6104,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u63 (R u15 Z1563 15) 63),Z2860,(R Z4050 u76 76)⟩,⟨⟨(R u79 Z659 79),Z6544,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1989,Z3191,(R (R Z4775 u38 38) u102 102)⟩,⟨⟨Z941,Z6913,Z941,Z941⟩,Z2344,Z3456,(R (R (R Z5026 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1296 26),(R Z7532 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R Z2672 u36 36),Z3800⟩,⟨⟨Z394,(R Z6180 u88 88),Z394,Z394⟩,(R u113 (R u65 Z1705 65) 113),(R Z2910 u88 88),Z4186⟩,⟨⟨(R u15 Z726 15),Z6620,(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R Z2056 u36 36) u38 38),(R u127 Z3251 127),Z4878⟩,⟨⟨(R u28 Z981 28),Z7046,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u63 (R u15 Z2421 15) 63),Z3519,(R Z5100 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5284 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u22 22),Z7172,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u113 Z2527 113),Z3637⟩,⟨⟨(R u1 Z211 1),Z5942,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z7631,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,(R u113 Z2745 113),Z3868⟩,⟨⟨(R u65 Z452 65),Z6284,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u108 (R u100 Z1852 100) 108),Z3018,Z4550⟩,⟨⟨(R u15 Z761 15),(R Z6734 u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u106 Z2170 106),(R u127 Z3299 127),(R (R (R Z4957 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5504 u112 112) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1130,Z7226,Z1130,Z1130⟩,(R u49 Z2551 49),Z3697⟩,⟨⟨(R u86 Z287 86),Z6040,(R u86 Z287 86),(R u86 Z287 86)⟩,Z1447,(R u63 Z2814 63),Z3978⟩,⟨⟨(R u28 Z579 28),(R Z6389 u88 88),(R u28 Z579 28),(R u28 Z579 28)⟩,(R Z1892 u38 38),(R u63 Z3125 63),(R Z4733 u76 76)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6802 u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R Z2214 u44 44),Z3375,(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5752 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1202,(R Z7408 u88 88),Z1202,Z1202⟩,(R u49 Z2610 49),Z3762⟩,⟨⟨Z364,Z6120,Z364,Z364⟩,(R u127 (R u79 Z1595 79) 127),Z2873,(R Z4079 u76 76)⟩,⟨⟨Z678,Z6564,Z678,Z678⟩,Z2003,(R Z3203 u30 30),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨Z965,(R Z6950 u88 88),Z965,Z965⟩,Z2351,Z3464,(R Z5035 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5816 u38 38) u102 102) u124 124),Z141,Z141⟩,⟨(R u28 (R u26 Z1303 26) 28),(R Z7538 u88 88),(R u28 (R u26 Z1303 26) 28),(R u28 (R u26 Z1303 26) 28)⟩,(R u100 Z2692 100),Z3813⟩,⟨⟨(R Z403 u88 88),Z6204,(R Z403 u88 88),(R Z403 u88 88)⟩,(R (R Z1736 u36 36) u42 42),(R u49 Z2921 49),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R u79 Z742 79),Z6640,(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2080 u102 102) u112 112),(R u127 Z3257 127),(R Z4903 u124 124)⟩,⟨⟨(R u28 Z985 28),Z7081,(R u28 Z985 28),(R u28 Z985 28)⟩,Z2469,Z3542,(R (R (R Z5161 u38 38) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5307 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z7185,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,(R u113 Z2534 113),Z3649⟩,⟨⟨(R u65 Z233 65),Z5968,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1404 28),Z7829,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2774 u38 38),Z3879⟩,⟨⟨(R u26 Z476 26),Z6320,(R u26 Z476 26),(R u26 Z476 26)⟩,(R u100 Z1857 100),(R u63 Z3030 63),(R (R (R Z4606 u38 38) u102 102) u112 112)⟩,⟨⟨(R u15 Z766 15),Z6748,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u108 (R u106 Z2175 106) 108),Z3321,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1176 u88 88),Z7290,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2572 113),Z3719⟩,⟨⟨(R u15 Z315 15),Z6064,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1499,(R u127 Z2834 127),Z4006⟩,⟨⟨(R u15 Z621 15),Z6412,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1918 u102 102),(R u63 Z3138 63),(R Z4740 u76 76)⟩,⟨⟨Z864,Z6817,Z864,Z864⟩,Z2303,Z3393,(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1241 26),(R Z7500 u88 88),(R u26 Z1241 26),(R u26 Z1241 26)⟩,(R u113 Z2635 113),Z3767⟩,⟨⟨Z369,Z6144,Z369,Z369⟩,(R Z1630 u30 30),Z2884,(R Z4110 u76 76)⟩,⟨⟨Z689,Z6580,Z689,Z689⟩,Z2028,(R u94 Z3222 94),(R Z4847 u124 124)⟩,⟨⟨Z970,(R Z6958 u88 88),Z970,Z970⟩,(R (R Z2369 u38 38) u42 42),Z3491,(R (R Z5051 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5830 u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z1343 28),(R Z7548 u88 88),(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u49 Z2705 49),Z3826⟩,⟨⟨(R u1 Z408 1),Z6224,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1783,(R u49 Z2932 49),Z4470⟩,⟨⟨(R u79 Z746 79),Z6664,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2099,(R u127 Z3263 127),(R Z4910 u76 76)⟩,⟨⟨Z989,(R Z7088 u88 88),Z989,Z989⟩,(R Z2479 u44 44),Z3591,(R Z5190 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5452 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z7206 u88 88),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,(R u49 Z2542 49),Z3668⟩,⟨⟨Z247,Z6000,Z247,Z247⟩,(R u28 (R u26 Z1408 26) 28),(R (R Z2778 u22 22) u38 38),Z3883⟩,⟨⟨(R u15 Z518 15),Z6344,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u108 (R u100 Z1861 100) 108),(R u127 Z3062 127),(R (R Z4617 u38 38) u102 102)⟩,⟨⟨(R u79 Z787 79),Z6762,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u106 Z2180 106),Z3327,(R (R Z4987 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5717 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,(R Z7317 u88 88),Z1181,Z1181⟩,Z2594,Z3735⟩,⟨⟨(R u79 Z331 79),Z6088,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u94 (R u86 Z1540 86) 94),(R u127 Z2846 127),(R Z4034 u112 112)⟩,⟨⟨(R u79 Z645 79),Z6444,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1923,Z3177,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R Z914 u90 90),Z6882,(R Z914 u90 90),(R Z914 u90 90)⟩,Z2318,Z3417,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5808 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1286 u90 90),(R Z7527 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R Z2668 u36 36),Z3793⟩,⟨⟨Z380,Z6164,Z380,Z380⟩,(R u49 (R u1 Z1678 1) 49),Z2906,Z4158⟩,⟨⟨(R Z696 u30 30),Z6600,(R Z696 u30 30),(R Z696 u30 30)⟩,Z2040,(R u63 Z3247 63),(R (R (R Z4872 u38 38) u102 102) u112 112)⟩,⟨⟨Z977,Z7021,Z977,Z977⟩,Z2401,Z3500,(R Z5055 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5872 u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1382,(R Z7554 u88 88),Z1382,Z1382⟩,(R u49 Z2717 49),Z3832⟩,⟨⟨(R u1 Z424 1),(R Z6240 u88 88),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1789 u36 36),(R u113 Z2958 113),(R (R Z4518 u38 38) u102 102)⟩,⟨⟨(R u79 Z750 79),Z6696,(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2108 u42 42),(R u63 Z3267 63),(R (R Z4917 u76 76) u112 112)⟩,⟨⟨Z1012,(R Z7094 u88 88),Z1012,Z1012⟩,(R u49 Z2514 49),Z3615,(R (R Z5249 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1022 u88 88) u92 92),Z7154,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,(R u49 Z2524 49),Z3632⟩,⟨⟨(R u1 Z200 1),Z5922,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1393,Z7596,Z1393,Z1393⟩,(R u113 Z2732 113),Z3860⟩,⟨⟨(R u65 Z441 65),Z6268,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u100 Z1848 100),(R u26 Z2983 26),(R Z4538 u112 112)⟩,⟨⟨Z758,(R Z6717 u88 88),Z758,Z758⟩,(R u108 (R u106 Z2165 106) 108),(R u63 Z3274 63),(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5480 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z7214 u88 88),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,(R u49 Z2547 49),Z3686⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6028,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u28 Z1413 28),(R u86 Z2794 86),Z3943⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z6376 u88 88),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,Z1871,(R u28 Z3086 28),Z4706⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6793 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2204,Z3357,(R Z4994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5730 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1191,(R Z7401 u88 88),Z1191,Z1191⟩,(R u49 Z2606 49),Z3759⟩,⟨⟨(R u79 Z346 79),Z6108,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u63 (R u15 Z1569 15) 63),Z2862,(R Z4074 u76 76)⟩,⟨⟨(R u79 Z660 79),Z6548,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1990,Z3194,Z4776⟩,⟨⟨Z948,(R Z6932 u88 88),Z948,Z948⟩,Z2345,Z3458,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1297 26),(R Z7535 u88 88),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R Z2673 u36 36),Z3803⟩,⟨⟨(R Z400 u88 88),Z6184,(R Z400 u88 88),(R Z400 u88 88)⟩,(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z2911 u88 88),Z4194⟩,⟨⟨(R u15 Z728 15),Z6624,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u100 Z2062 100),(R u127 Z3253 127),Z4880⟩,⟨⟨Z982,Z7050,Z982,Z982⟩,(R u127 (R u79 Z2443 79) 127),Z3524,(R (R Z5139 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5288 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1048 u22 22),(R Z7174 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u113 Z2529 113),Z3639⟩,⟨⟨(R u1 Z212 1),Z5956,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z7632,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,Z2753,Z3873⟩,⟨⟨Z459,Z6288,Z459,Z459⟩,(R u108 (R u100 Z1853 100) 108),(R u63 Z3019 63),(R (R Z4590 u38 38) u102 102)⟩,⟨⟨(R u15 Z762 15),Z6735,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u106 Z2172 106),Z3317,(R (R Z4962 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5506 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1153,Z7274,Z1153,Z1153⟩,(R u113 Z2568 113),Z3701⟩,⟨⟨(R Z295 u102 102),Z6044,(R Z295 u102 102),(R Z295 u102 102)⟩,(R Z1470 u30 30),(R u63 Z2815 63),Z3982⟩,⟨⟨(R u28 Z582 28),(R Z6396 u88 88),(R u28 Z582 28),(R u28 Z582 28)⟩,(R Z1893 u38 38),(R u63 Z3127 63),(R Z4736 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6803 u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2300,Z3378,(R (R Z5000 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5791 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1204 u22 22),(R Z7410 u88 88),(R Z1204 u22 22),(R Z1204 u22 22)⟩,(R u113 Z2621 113),Z3763⟩,⟨⟨Z365,Z6132,Z365,Z365⟩,(R u127 (R u79 Z1598 79) 127),Z2875,(R (R (R Z4085 u38 38) u76 76) u102 102)⟩,⟨⟨Z680,Z6568,Z680,Z680⟩,Z2006,(R u94 Z3212 94),Z4810⟩,⟨⟨Z966,(R Z6952 u88 88),Z966,Z966⟩,Z2352,Z3465,(R (R Z5047 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5824 u107 107) u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 (R u26 Z1304 26) 28),(R Z7539 u88 88),(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,(R Z2695 u124 124),Z3816⟩,⟨⟨(R Z404 u88 88),Z6208,(R Z404 u88 88),(R Z404 u88 88)⟩,(R (R Z1737 u38 38) u42 42),(R u49 Z2926 49),Z4426⟩,⟨⟨(R u79 Z743 79),Z6644,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2083,(R u127 Z3258 127),(R Z4906 u76 76)⟩,⟨⟨Z986,(R Z7082 u88 88),Z986,Z986⟩,(R Z2476 u44 44),Z3546,(R (R (R Z5163 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5310 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1108 86),Z7187,(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u113 Z2536 113),Z3661⟩,⟨⟨(R u65 Z238 65),(R Z5976 u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u28 (R u26 Z1405 26) 28),(R Z2775 u22 22),Z3880⟩,⟨⟨(R Z481 u42 42),Z6328,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u108 (R u100 Z1858 100) 108),(R u63 Z3031 63),(R (R Z4610 u38 38) u102 102)⟩,⟨⟨(R u15 Z767 15),(R Z6750 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 (R u106 Z2176 106) 108),Z3324,(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5650 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1177 u88 88),Z7291,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2574 113),Z3722⟩,⟨⟨(R u15 Z318 15),Z6068,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u94 (R u86 Z1528 86) 94),(R u127 Z2837 127),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u15 Z622 15),Z6416,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1919 u102 102),(R u63 Z3140 63),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z887 u22 22),Z6847,(R Z887 u22 22),(R Z887 u22 22)⟩,Z2304,Z3395,(R (R Z5008 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5802 u38 38) u102 102) u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u26 Z1242 26),(R Z7522 u88 88),(R u26 Z1242 26),(R u26 Z1242 26)⟩,(R u113 Z2636 113),Z3769⟩,⟨⟨Z372,Z6148,Z372,Z372⟩,(R (R Z1657 u88 88) u92 92),Z2886,Z4142⟩,⟨⟨(R Z692 u30 30),Z6588,(R Z692 u30 30),(R Z692 u30 30)⟩,Z2030,(R u94 Z3223 94),(R (R Z4850 u38 38) u102 102)⟩,⟨⟨(R u28 Z972 28),Z6970,(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R Z2370 u38 38) u42 42),Z3495,(R (R (R Z5052 u76 76) u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5863 u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1356,(R Z7549 u88 88),Z1356,Z1356⟩,(R u49 Z2706 49),Z3829⟩,⟨⟨(R u1 Z414 1),Z6228,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1785,(R u113 Z2947 113),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨(R u79 Z747 79),Z6668,(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2104 u42 42),Z3264,(R (R (R Z4912 u38 38) u76 76) u102 102)⟩,⟨⟨(R u28 Z990 28),(R Z7091 u88 88),(R u28 Z990 28),(R u28 Z990 28)⟩,(R u49 Z2509 49),Z3595,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5462 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1112 86),(R Z7208 u88 88),(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u49 Z2543 49),Z3670⟩,⟨⟨Z249,Z6008,Z249,Z249⟩,(R u28 (R u26 Z1409 26) 28),(R (R Z2779 u22 22) u38 38),Z3885⟩,⟨⟨(R u15 Z519 15),Z6348,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u108 (R u100 Z1862 100) 108),Z3073,(R (R Z4618 u38 38) u102 102)⟩,⟨⟨(R u79 Z792 79),Z6763,(R u79 Z792 79),(R u79 Z792 79)⟩,(R u106 Z2181 106),Z3328,(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5720 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1187,(R Z7318 u88 88),Z1187,Z1187⟩,(R u49 Z2595 49),Z3739⟩,⟨⟨(R u79 Z334 79),Z6092,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u94 (R u86 Z1541 86) 94),(R u127 Z2852 127),Z4038⟩,⟨⟨(R u79 Z646 79),Z6448,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1978,Z3183,(R Z4750 u76 76)⟩,⟨⟨Z917,(R Z6887 u88 88),Z917,Z917⟩,Z2319,Z3420,(R (R (R Z5021 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z7528 u88 88),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,Z2669,Z3794⟩,⟨⟨Z383,Z6168,Z383,Z383⟩,(R u49 (R u1 Z1679 1) 49),(R Z2907 u88 88),Z4170⟩,⟨⟨(R Z697 u30 30),Z6604,(R Z697 u30 30),(R Z697 u30 30)⟩,Z2050,(R u127 Z3248 127),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R u28 Z978 28),Z7031,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u63 (R u15 Z2411 15) 63),Z3505,(R (R Z5056 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5882,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1388 u92 92),(R Z7561 u88 88),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2719 49),Z3847⟩,⟨⟨(R u1 Z426 1),Z6244,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1817 u107 107),Z2961,(R (R Z4520 u38 38) u102 102)⟩,⟨⟨(R u79 Z751 79),Z6700,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u106 Z2115 106),(R u63 Z3268 63),(R Z4918 u76 76)⟩,⟨⟨(R (R Z1017 u88 88) u92 92),Z7100,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,(R u49 Z2515 49),Z3617,(R (R Z5259 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16247 ok16247)
