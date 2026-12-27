import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s33766 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2105569) (lf 8117333079141820743688) (lf 155653)) (node (lf 8117414157133615939724) (lf 1080971125033140276) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 32439015923739) (lf 837768490630152232) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 882782499154460684) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432583) (lf 3391803) (lf 7453313345080875483148) (lf 84122371432583)) (node (lf 1026919682161262724) (lf 702640709391581200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6912925767) (lf 918836583665713196) (lf 6912925767) (lf 6912925767)) (node (lf 16040911047) (lf 990896932388569124) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 3359103) (lf 6936741473815424745508) (lf 1140957193)) (node (lf 131403384938639) (lf 1080947480969150488) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 8265123228703135580212) (lf 113813078204559) (lf 113813078204559)) (node (lf 2105585) (lf 1004413779926663224) (lf 2105585) (lf 2105585))) (node (node (lf 14429642887) (lf 95668450738216) (lf 9002902918560800620594) (lf 14429642887)) (node (lf 101716973625493) (lf 783712100156801052) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 9150593980134220103758) (lf 14430134423) (lf 14430134423)) (node (lf 17249018101) (lf 1098993770618060882) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1335443) (lf 3326221) (lf 7231970428395444469768) (lf 1335443)) (node (lf 1269911) (lf 1080966176089964602) (lf 1269911) (lf 1269911)) (node (lf 9224227824150620029082) (lf 963872580610506792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 1098983321835044876) (lf 876645) (lf 876645))) (node (node (lf 11476770955) (lf 3244363) (lf 8560280119092047478796) (lf 11476770955)) (node (lf 819750800901554310) (lf 1116971880478474256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047012361) (lf 1117004865827602476) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803301) (lf 1004410480183771174) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 918823943845543952) (lf 8560136017098110894116) (lf 10134659219)) (node (lf 102816619602099) (lf 7896017195049270280216) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583948817) (lf 8855364996966898057270) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 1004418178241675324) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094446217) (lf 123158389325864) (lf 8560235107285029503032) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 7527082315773431414812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354475983000) (lf 630578720997998600) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846315739) (lf 6789032397843495747592) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 8117477194329896861704) (lf 11074084997)) (node (lf 4362346521) (lf 1008918477656555596) (lf 4362346521) (lf 4362346521)) (node (lf 12685107357) (lf 963883575726948392) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 1004410478975811604) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3244381) (lf 6936777493816350752788) (lf 81000834017446539126980612)) (node (lf 10920940896786378440712) (lf 8265060158517142978576) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314800843) (lf 8043600166933097791534) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 882810541734133802) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182836931262867980292) (lf 878300893584719896) (lf 8560054953404329705510) (lf 10182836931262867980292)) (node (lf 64325255864371) (lf 1008889885857677336) (lf 64325255864371) (lf 64325255864371)) (node (lf 12470512453668770955282) (lf 1080976068271767616) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114405) (lf 990899676537126980) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111123) (lf 117658683621420) (lf 9003056051943247773766) (lf 14698111123)) (node (lf 35737953558581) (lf 7600977378459460927516) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 891817738707189768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1810621) (lf 7305577260705321746440) (lf 1810621) (lf 1810621)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 7453223273088327909388) (lf 10134560903)) (node (lf 1368227) (lf 1117010368419266646) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 918829986595848236) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1004396186398179364) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154255887) (lf 3457393) (lf 9002893894868871446548) (lf 3154255887)) (node (lf 24741897609229) (lf 6641530511643681980440) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241755149) (lf 1008905279020466228) (lf 6241755149) (lf 6241755149)) (node (lf 16175194347) (lf 1004411580500721714) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147990677) (lf 783715955829489692) (lf 7231952432688632627242) (lf 12147990677)) (node (lf 64324987297813) (lf 9150548914451132366872) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810629) (lf 8265105227498765598796) (lf 1810629) (lf 1810629)) (node (lf 16577781975) (lf 1099000917913403462) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 981891932828155950) (lf 86322065875085) (lf 86322065875085)) (node (lf 35737953443865) (lf 102258474057768) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853197) (lf 860268902083624972) (lf 14832853197) (lf 14832853197)) (node (lf 2056383) (lf 8560027915313891016712) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 7748434226463977652232) (lf 1106053)) (node (lf 270359) (lf 981891933365026870) (lf 270359) (lf 270359)) (node (lf 94905178124558541550600218) (lf 963869282075574312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 909832137485139980) (lf 778319) (lf 778319))) (node (node (lf 79174032212100) (lf 3408193) (lf 8117414146134136815628) (lf 79174032212100)) (node (lf 56628003282983) (lf 7895909104260166680592) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007486173319) (lf 1116994970222805036) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 1098983323445657636) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417976457) (lf 10939293740) (lf 6936777502612443775012) (lf 88520417976457)) (node (lf 1966254) (lf 83567179038744) (lf 1966254) (lf 1966254)) (node (lf 1071978770998050958) (lf 9150666023434607001652) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 1004423675531460664) (lf 7852679219) (lf 7852679219))) (node (node (lf 13745439023113) (lf 100066497314856) (lf 9003056040948131495986) (lf 13745439023113)) (node (lf 134702859460773) (lf 85766202294300) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 9150566962934502342742) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 1044956066809110620) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 872488965) (lf 3326229) (lf 8117414143935113560072) (lf 872488965)) (node (lf 1237135) (lf 113260637044800) (lf 1237135) (lf 1237135)) (node (lf 35738222026805) (lf 113254932676648) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 1004392886789505044) (lf 942183) (lf 942183))) (node (node (lf 11476885643) (lf 3162451) (lf 6567779561946705330196) (lf 11476885643)) (node (lf 8486322024707295297670) (lf 7600869285471334072336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 860169) (lf 1008923970718318636) (lf 860169) (lf 860169)) (node (lf 136355080093924) (lf 945860936248999974) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013723795) (lf 963877532305375248) (lf 8117450188125295378468) (lf 12013723795)) (node (lf 133603213615283) (lf 9150395792063801491480) (lf 133603213615283) (lf 133603213615283)) (node (lf 7584096333) (lf 918836583665762362) (lf 7584096333) (lf 7584096333)) (node (lf 13724918087124272316468) (lf 1098983325056270396) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12416458905) (lf 95668450738220) (lf 8560181066288524214332) (lf 12416458905)) (node (lf 101717107859607) (lf 7527091322972686172188) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 860277697908342792) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 7453115184498247565320) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 8560235080896750436360) (lf 13221601413)) (node (lf 10805813401) (lf 1117004870861127756) (lf 10805813401) (lf 10805813401)) (node (lf 532543) (lf 1008923970718318632) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 945837291984273428) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3318163) (lf 6936804515414115024916) (lf 112710479093899)) (node (lf 25841543503883) (lf 8043708236831480463376) (lf 25841543503883) (lf 25841543503883)) (node (lf 8634004080183119200394) (lf 8265060175009817395246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974507) (lf 1004423674591936554) (lf 1974507) (lf 1974507))) (node (node (lf 10268876947) (lf 918823944382414872) (lf 7305739406784581795878) (lf 10268876947)) (node (lf 29140480991253) (lf 7896125281440327368728) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 1080977167783411776) (lf 14698569875) (lf 14698569875)) (node (lf 2007221) (lf 1044957722250641476) (lf 2007221) (lf 2007221))) (node (node (lf 8043618171440365453450) (lf 123158389325868) (lf 9003056064037875679324) (lf 8043618171440365453450)) (node (lf 35737953558569) (lf 8855355975473992138780) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817037) (lf 945830694914506760) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056879) (lf 8559955857719852957704) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 6272640659568023879692) (lf 13355835527)) (node (lf 29140078370853) (lf 1117012567442522202) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 98960341893164) (lf 1614019) (lf 1614019)) (node (lf 1876133) (lf 1004403882979688484) (lf 1876133) (lf 1876133))) (node (node (lf 5301723143) (lf 3277173) (lf 9003056024455457079316) (lf 5301723143)) (node (lf 1351112876580225036) (lf 8043483061248158040088) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 990896933328093234) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691192343) (lf 89620667170844) (lf 8560136020396645777450) (lf 3691192343)) (node (lf 101716973740197) (lf 9150593950447406153752) (lf 101716973740197) (lf 101716973740197)) (node (lf 1613973) (lf 8855419052257054507084) (lf 1613973) (lf 1613973)) (node (lf 2039929) (lf 990902975072010314) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 1116988376039227438) (lf 88521223348365) (lf 88521223348365)) (node (lf 101717107974297) (lf 117653515894824) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510733389981) (lf 860278797688422412) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958111) (lf 6936723444023752441864) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 6936804508817045258248) (lf 1597573)) (node (lf 221199) (lf 102265520652346) (lf 221199) (lf 221199)) (node (lf 103916399583387) (lf 837769590141796392) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 945832893937762316) (lf 1827023) (lf 1827023))) (node (node (lf 1138699) (lf 3522881) (lf 7453367388276404027404) (lf 1138699)) (node (lf 56628540203047) (lf 819734300642836496) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 123151745286188) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227497) (lf 860285396503117862) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 720655664502898824) (lf 878287698908119056) (lf 6936804524210208047140) (lf 720655664502898824)) (node (lf 1466419) (lf 1008889885857513496) (lf 1466419) (lf 1466419)) (node (lf 6510207053) (lf 927841584031465526) (lf 6510207053) (lf 6510207053)) (node (lf 16577896691) (lf 1098983324787834936) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428900450345598984) (lf 10939269160) (lf 8560136028093227171896) (lf 10330428900450345598984)) (node (lf 9002857885867424759972) (lf 981870486713892892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761433) (lf 9150666047623862812768) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 1099000919389798492) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 8560172030501967134728) (lf 1409392645)) (node (lf 1826959) (lf 123158389325888) (lf 1826959) (lf 1826959)) (node (lf 33539064504349) (lf 131948912050216) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3293523) (lf 7305649324896429572116) (lf 1155085)) (node (lf 31338833174537) (lf 819734301314039824) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385855918146) (lf 1117015860944044076) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449960523) (lf 1044940128051331110) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161436819) (lf 1116999919636250640) (lf 8117477209723059650596) (lf 14161436819)) (node (lf 8929061901273753084066) (lf 8264961083723387158552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 794641) (lf 1116994970222854202) (lf 794641) (lf 794641)) (node (lf 16712114419) (lf 1004411581708681284) (lf 16712114419) (lf 16712114419))) (node (node (lf 3959660571) (lf 100066497314860) (lf 9003056046445689634876) (lf 3959660571)) (node (lf 135801968418983) (lf 8264979100320919928860) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 860285394489851912) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056381) (lf 9002641686692668473352) (lf 2056381) (lf 2056381)))) (node (node (node (lf 1105927) (lf 3211559) (lf 9003056017858387312648) (lf 1105927)) (node (lf 15100813465) (lf 1008919577168183374) (lf 15100813465) (lf 15100813465)) (node (lf 1564859) (lf 1117012562409111592) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1044916484390510612) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3490145) (lf 8560117993903508357140) (lf 112710479093893)) (node (lf 90068884532266470469812234) (lf 8043744265628499492880) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5167996997) (lf 819754092523339828) (lf 5167996997) (lf 5167996997)) (node (lf 16175112397) (lf 1098983323848310826) (lf 16175112397) (lf 16175112397))) (node (node (lf 86321931657349) (lf 963877532842246168) (lf 8117414160427787976742) (lf 86321931657349)) (node (lf 33538930286613) (lf 9150503878454858579992) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810643) (lf 1117015860944044096) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 1004413780866187334) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521685) (lf 819750800632234030) (lf 51129505521685) (lf 51129505521685)) (node (lf 66524279136297) (lf 8855364982673246896156) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567305453124927564) (lf 1004423672310235144) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2105595) (lf 6567779555349635563528) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 8560036924712169029644) (lf 7305658333200028598407)) (node (lf 88255274414894044227608610) (lf 1117024662070427760) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 1080962874132037676) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 882795693293994020) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3375481) (lf 6936723459416915230756) (lf 11745239183)) (node (lf 61026049810471) (lf 810731499300388888) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758931085) (lf 9150503893848021368884) (lf 13758931085) (lf 13758931085)) (node (lf 16040714415) (lf 1098983324385181746) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 8560181056392919564330) (lf 5838921751)) (node (lf 103915996995733) (lf 85766202261532) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443285653) (lf 8043744299713359953998) (lf 16443285653) (lf 16443285653)) (node (lf 66528306077753) (lf 1098989372571549770) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506840682637) (lf 107214463828020) (lf 121506840682637) (lf 121506840682637)) (node (lf 101717040857240) (lf 136347495268392) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101304989) (lf 860285394758287372) (lf 15101304989) (lf 15101304989)) (node (lf 8658034801) (lf 9002758780282980319240) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 7748461248061741924360) (lf 1597575)) (node (lf 1319063) (lf 981886984287633466) (lf 1319063) (lf 1319063)) (node (lf 138001260109979) (lf 1008906378532012072) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 1004423672578670604) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 5033287691) (lf 3260741) (lf 8560181039900245147660) (lf 5033287691)) (node (lf 88859811120685952352403462) (lf 963849490866176016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047012421) (lf 963882476215304236) (lf 7047012421) (lf 7047012421)) (node (lf 7584161833) (lf 860290894061338662) (lf 7584161833) (lf 7584161833))) (node (node (lf 3422724115) (lf 783715955024183312) (lf 8560118002699601379364) (lf 3422724115)) (node (lf 32439284424723) (lf 6862999526919656341528) (lf 32439284424723) (lf 32439284424723)) (node (lf 925775) (lf 8265060179407863906358) (lf 925775) (lf 925775)) (node (lf 16577880275) (lf 1004410481660166204) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462601) (lf 117660831105064) (lf 8117450199120411656248) (lf 101715094462601)) (node (lf 9002857885867424645268) (lf 6715398554930970476572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2040033) (lf 107764958093380) (lf 2040033) (lf 2040033)) (node (lf 2056435) (lf 5460866824533992112136) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 8117459179931387346952) (lf 4630683653)) (node (lf 2214830097) (lf 136352529055808) (lf 2214830097) (lf 2214830097)) (node (lf 35738221912093) (lf 981896874993221672) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 860290892853379092) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3490135) (lf 6789149498030877360148) (lf 42333143965709)) (node (lf 57728185999397) (lf 963849490866372624) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291233317385788735498) (lf 810743594733699118) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056427) (lf 860288695306485802) (lf 2056427) (lf 2056427))) (node (node (lf 29138736029701) (lf 89620398571544) (lf 9003001990056021557284) (lf 29138736029701)) (node (lf 1482805) (lf 9150422813661565763608) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 8265105217603160948794) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 945863686705791044) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537361547) (lf 10939269164) (lf 8560199085085080240196) (lf 10537361547)) (node (lf 9076653869361651925142) (lf 927827290380304412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 1004406080123928584) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105533) (lf 6567707497755597504520) (lf 2105533) (lf 2105533)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 6125057699778824273932) (lf 4764852231)) (node (lf 319523) (lf 1117005970372755534) (lf 319523) (lf 319523)) (node (lf 11806492703664705601592) (lf 810743593928343596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 1099000914557960212) (lf 7852564517) (lf 7852564517))) (node (node (lf 918820095555379338) (lf 3309923) (lf 8117414150532183326740) (lf 918820095555379338)) (node (lf 1053937981793255562) (lf 8265123208911926280208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 42336231399437) (lf 7600896326860307644468) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 860290894866645042) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 1080971123154092056) (lf 8560172046994641551398) (lf 10268876933)) (node (lf 64325255864341) (lf 9150512885654113337368) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832787653) (lf 8265069198701746569292) (lf 14832787653) (lf 14832787653)) (node (lf 16712130775) (lf 1044943978019749958) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569869) (lf 927837191689322542) (lf 51131384569869) (lf 51131384569869)) (node (lf 66524816023605) (lf 8855446047466539712540) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305051) (lf 1098953083654234120) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 7305649318299359805448) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1677860873) (lf 3424567) (lf 9002812825677532119052) (lf 1677860873)) (node (lf 98967120789636) (lf 7526956208386795044880) (lf 98967120789636) (lf 98967120789636)) (node (lf 15369543813) (lf 918834384642424876) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 909832139095752740) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 3539321) (lf 8117315080136474017828) (lf 11745222791)) (node (lf 11745452175) (lf 927825091356852248) (lf 11745452175) (lf 11745452175)) (node (lf 5302214727) (lf 9150512901047276126260) (lf 5302214727) (lf 5302214727)) (node (lf 1974511) (lf 882810542673657912) (lf 1974511) (lf 1974511))) (node (node (lf 14429659287) (lf 1080953531236483100) (lf 9002839868166017318962) (lf 14429659287)) (node (lf 134702322573461) (lf 981870486713860124) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672278) (lf 8265123242996786741326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554745) (lf 1004423677276291154) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121508719730829) (lf 981883685752750132) (lf 121508719730829) (lf 121508719730829)) (node (lf 136351858458776) (lf 95661806960680) (lf 136351858458776) (lf 136351858458776)) (node (lf 1810637) (lf 860290892316508172) (lf 1810637) (lf 1810637)) (node (lf 8657969217) (lf 7231889363602151653384) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 155655) (lf 17249018097) (lf 8560054936911655288840) (lf 155655)) (node (lf 8117414155484147122316) (lf 837769597188259894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 67623924949035) (lf 98960341893160) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 1004410478438940684) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3506491) (lf 8117396131735627300876) (lf 84122371432581)) (node (lf 1368103) (lf 702640709660016656) (lf 1368103) (lf 1368103)) (node (lf 56630687883271) (lf 927843783054671916) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 1004423674189283364) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3383707) (lf 7453250307880231714852) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 1116976278524985368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717199) (lf 9150566944242804670516) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952553) (lf 945860937456959544) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429905047) (lf 107214061027368) (lf 9002920932959310135346) (lf 14429905047)) (node (lf 134702591025317) (lf 810733698323677212) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650887) (lf 9150666037728258162766) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283577) (lf 1098993765584724050) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597587) (lf 3178773) (lf 7305757404690416893960) (lf 1597587)) (node (lf 1269903) (lf 1116994973108994106) (lf 1269903) (lf 1269903)) (node (lf 9224227824150619963546) (lf 981886979388424232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 1098955282677751820) (lf 942181) (lf 942181))) (node (node (lf 13624254603) (lf 3260747) (lf 9003001976861882023948) (lf 13624254603)) (node (lf 1035927981531652258) (lf 837748699420786704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 860229) (lf 963883575726948396) (lf 860229) (lf 860229)) (node (lf 1117024664621465828) (lf 891817740720455718) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403094675) (lf 918841536031588368) (lf 9002857874867945439268) (lf 10403094675)) (node (lf 100617462112403) (lf 8043591147639215128600) (lf 100617462112403) (lf 100617462112403)) (node (lf 794701) (lf 8265123229802647207990) (lf 794701) (lf 794701)) (node (lf 9224480056519836713138) (lf 990896933999181884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876937) (lf 131952334995496) (lf 8560280143281303289912) (lf 10268876937)) (node (lf 101717107957927) (lf 7896017197248293535772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1004379691844468744) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 6936606350433440595976) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 8560199052099731406856) (lf 13221568645)) (node (lf 6509830169) (lf 1008918473160097859) (lf 6509830169) (lf 6509830169)) (node (lf 12685058205) (lf 1008919572671741992) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 1004411578487455764) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136196747268) (lf 3277149) (lf 7305712375291212873748) (lf 81000834017453136196747268)) (node (lf 10920940896786378424328) (lf 8855355968876922372112) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 120410416439435) (lf 8264961095818015064110) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 882798991828877354) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182836931263069331460) (lf 878301993096364056) (lf 6936777503711955402790) (lf 10182836931263069331460)) (node (lf 33538661834789) (lf 1080947480969347096) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698602707) (lf 1117004865827602496) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 1004423676336767044) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627467) (lf 117660831105068) (lf 9003056054142271029322) (lf 12550627467)) (node (lf 31339772813353) (lf 7896125283639350624284) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 1004411577682149384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058959936684220) (lf 7453151213295266594824) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 8117306059743079727116) (lf 11208302727)) (node (lf 1400995) (lf 1008926174237950042) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1008901980485435436) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 860285396368900132) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301739535) (lf 3482023) (lf 9002902902068126203924) (lf 5301739535)) (node (lf 33538124898317) (lf 702645109048705048) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458639373) (lf 1080962874132135988) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 1004413779524010034) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925125) (lf 810737553593761820) (lf 7305739408983605051434) (lf 12147925125)) (node (lf 93091568025198314593337380) (lf 8265123213309972791320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2007261) (lf 8855401037858544992332) (lf 2007261) (lf 2007261)) (node (lf 16577781943) (lf 945866978798223434) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230805) (lf 1008901984982138926) (lf 121506572230805) (lf 121506572230805)) (node (lf 66524816023593) (lf 4295327784) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810651) (lf 1004384090159480844) (lf 1810651) (lf 1810651)) (node (lf 2023663) (lf 9002749773083725561864) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8117369107938839773192) (lf 1138821)) (node (lf 270351) (lf 1008906383028650038) (lf 270351) (lf 270351)) (node (lf 103916399648939) (lf 1008905279020367912) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 909804096918732812) (lf 1843423) (lf 1843423))) (node (node (lf 83572078723204) (lf 3440961) (lf 8560136003903971360780) (lf 83572078723204)) (node (lf 30239321546759) (lf 8264843985735028801552) (lf 30239321546759) (lf 30239321546759)) (node (lf 127008023044231) (lf 112155286831148) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 1098968476817285156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940489) (lf 113260637044803) (lf 7305712384087305895972) (lf 9731940489)) (node (lf 16107552912) (lf 918817891967926296) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998018190) (lf 837769590544482358) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 1044940129259290680) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 107214597963816) (lf 7231970454783723536440) (lf 31337759285257)) (node (lf 134702859460757) (lf 918820090991181852) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018089) (lf 1044957723861254236) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 8560136001704948105224) (lf 1409359877)) (node (lf 1564823) (lf 113262784528448) (lf 1564823) (lf 1564823)) (node (lf 35738222026797) (lf 117653516058664) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 860278798225293332) (lf 942187) (lf 942187))) (node (node (lf 13624369291) (lf 3195219) (lf 6789140490831622602772) (lf 13624369291)) (node (lf 31338833174565) (lf 8264952072126085890064) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 1080981565829988396) (lf 1663051) (lf 1663051)) (node (lf 136355549880550) (lf 1004418176765280294) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 8560172045895129923620) (lf 14161207443)) (node (lf 133603213631667) (lf 819738699360550936) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510190609) (lf 927843783054721082) (lf 6510190609) (lf 6510190609)) (node (lf 13724918087124272316468) (lf 1099000917242314812) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12416393353) (lf 95662008287276) (lf 8560199080687033729084) (lf 12416393353)) (node (lf 135802102669479) (lf 837755296893321244) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694811) (lf 1004392885984198664) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056437) (lf 7748263089678137262088) (lf 2056437) (lf 2056437)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 9002956938666584981512) (lf 11074183301)) (node (lf 10805813393) (lf 963883583041880142) (lf 10805813393) (lf 10805813393)) (node (lf 516155) (lf 1080981565829988392) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 1004418175557320724) (lf 1597603) (lf 1597603))) (node (node (lf 86321394720901) (lf 3375457) (lf 7231952420594004721684) (lf 86321394720901)) (node (lf 58827831894059) (lf 8265069165716397735952) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 8855355985369596788782) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175161549) (lf 1044940128319766570) (lf 16175161549) (lf 16175161549))) (node (node (lf 99516339626131) (lf 918841536568459288) (lf 8117396146029278461990) (lf 99516339626131)) (node (lf 64324987412517) (lf 8043699234030272217112) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361377491) (lf 1117005965339246656) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443547829) (lf 1098986074036666436) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286173) (lf 131952334995500) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 9150503880653881835548) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 1004418174752014344) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 9002677715489687502856) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 6789149493632830849036) (lf 11208417415)) (node (lf 29139809902597) (lf 1080987066810892384) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630403) (lf 927840484519739436) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 860290893927120932) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301985295) (lf 3309941) (lf 6272640672762163413028) (lf 5301985295)) (node (lf 1351112876580175884) (lf 8264843990133075312664) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14832738507) (lf 8043699249423435006004) (lf 14832738507) (lf 14832738507)) (node (lf 16040943791) (lf 1004423675128807474) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838675991) (lf 918823944650850332) (lf 9002857878166480322602) (lf 5838675991)) (node (lf 101716973740181) (lf 9150666008041444212760) (lf 101716973740181) (lf 101716973740181)) (node (lf 2007189) (lf 8855446073854818779212) (lf 2007189) (lf 2007189)) (node (lf 66528440393833) (lf 1004423676739420234) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914654638229) (lf 819754099167117364) (lf 103914654638229) (lf 103914654638229)) (node (lf 136901614297269) (lf 119852807585832) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 1004393985764278284) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 7748380183268449107976) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 7231952413996934955016) (lf 1138823)) (node (lf 778263) (lf 918836589504331834) (lf 778263) (lf 778263)) (node (lf 138001394393259) (lf 100059853537320) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 1004418175020449804) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3547567) (lf 8117450174931155845132) (lf 2885787659)) (node (lf 88858040197222780681601030) (lf 79169132494864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 131948912050220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032805) (lf 1004400584578973734) (lf 8121032805) (lf 8121032805))) (node (node (lf 1204243) (lf 89619861667856) (lf 7231952429390097743908) (lf 1204243)) (node (lf 32439284441139) (lf 1116976278525018136) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583948877) (lf 1008906378532094006) (lf 7583948877) (lf 7583948877)) (node (lf 16846332147) (lf 1099000916973879352) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428900450345582600) (lf 112161125400616) (lf 9002857885863061717048) (lf 10330428900450345582600)) (node (lf 9002857885867424759956) (lf 1008892084880769052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950551) (lf 105012488036360) (lf 16711950551) (lf 16711950551)) (node (lf 9445854497302812360888) (lf 1099005865245966440) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 9002893888271801679880) (lf 2483134469)) (node (lf 8191210140627507527822) (lf 131952334995520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 33539064438813) (lf 136347495432232) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 860285395295158292) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 3342675) (lf 8117306064141126238228) (lf 24740957888523)) (node (lf 57728185999399) (lf 9150404794865009737744) (lf 57728185999399) (lf 57728185999399)) (node (lf 99739700883462732043010058) (lf 1117024657037197356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255266891) (lf 1044957720237375526) (lf 8255266891) (lf 8255266891))) (node (node (lf 1220629) (lf 878287699444989976) (lf 8560199067492894195748) (lf 1220629)) (node (lf 8929043885775664726162) (lf 8855256894083166552088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 925713) (lf 7600977394952135344186) (lf 925713) (lf 925713)) (node (lf 16712114419) (lf 909834889686761540) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107144219) (lf 100060054863916) (lf 8560181070686570725444) (lf 6107144219)) (node (lf 135801968418967) (lf 8855274910680699322396) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439131) (lf 1004400582565707784) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846135485) (lf 6051198663690790535176) (lf 16846135485) (lf 16846135485)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 6051198665889813790732) (lf 2617319431)) (node (lf 15100813457) (lf 1008919579315667022) (lf 15100813457) (lf 15100813457)) (node (lf 1564855) (lf 1080987063388209192) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1044957719029415956) (lf 7047258181) (lf 7047258181))) (node (node (lf 702640716170477700) (lf 3514795) (lf 9002839851673342902292) (lf 702640716170477700)) (node (lf 102816082649227) (lf 8265105194513416765456) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241755211) (lf 9150404814656219037748) (lf 6241755211) (lf 6241755211)) (node (lf 1974477) (lf 1099000916034355242) (lf 1974477) (lf 1974477))) (node (node (lf 99516339658901) (lf 981891931351760920) (lf 8560136018197622521894) (lf 99516339658901)) (node (lf 64325524332597) (lf 7896134288639582126104) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728709) (lf 1117024657037197376) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 1004418178912763974) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 837765199141748782) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279136281) (lf 8043744272225569259548) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839366271999406604316) (lf 1044940126038065160) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105591) (lf 6789140484234552836104) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122313) (lf 3309875) (lf 6936741460621285212172) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 684626310882066448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 1116991671687872556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1004410480049553444) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892722831) (lf 3424633) (lf 7231871364596804927524) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 819738698689347608) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832738445) (lf 7896134304032744914996) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 1099000916571226162) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 981891931620196380) (lf 8560235099588448108586) (lf 10268893331)) (node (lf 134702859460787) (lf 918820090991149084) (lf 134702859460787) (lf 134702859460787)) (node (lf 1098999269451923604) (lf 8265105228598277226574) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872528070710259515448) (lf 1098989367538212938) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386137229) (lf 918841538447507508) (lf 103914386137229) (lf 103914386137229)) (node (lf 136351858475188) (lf 810743593928343592) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305037) (lf 1004400582834143244) (lf 15101305037) (lf 15101305037)) (node (lf 8658034785) (lf 6567806576947399835656) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 8117396129536604045320) (lf 1204363)) (node (lf 1319055) (lf 981891933633462330) (lf 1319055) (lf 1319055)) (node (lf 138001260044443) (lf 1080963973643681832) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101304993) (lf 1044940126306500620) (lf 15101304993) (lf 15101304993))) (node (node (lf 5033517067) (lf 3293509) (lf 8117477196528920117260) (lf 5033517067)) (node (lf 100617059360903) (lf 981863889644093456) (lf 100617059360903) (lf 100617059360903)) (node (lf 4765294601) (lf 981896874993221676) (lf 4765294601) (lf 4765294601)) (node (lf 8121032745) (lf 1004406082137194534) (lf 8121032745) (lf 8121032745))) (node (node (lf 5570207763) (lf 878300893047848976) (lf 9002839860469435924516) (lf 5570207763)) (node (lf 63225878470707) (lf 810731500105793560) (lf 63225878470707) (lf 63225878470707)) (node (lf 647185) (lf 8855355989767643299894) (lf 647185) (lf 647185)) (node (lf 16577880243) (lf 1004411581171810364) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893321) (lf 119857706909736) (lf 8560172056890246201400) (lf 10268893321)) (node (lf 1499191) (lf 6715425576528734748700) (lf 1499191) (lf 1499191)) (node (lf 1843353) (lf 120959097626716) (lf 1843353) (lf 1843353)) (node (lf 2056427) (lf 6051162634893771505672) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 8560181037701221892104) (lf 4630814725)) (node (lf 4362346525) (lf 927853684363739212) (lf 4362346525) (lf 4362346525)) (node (lf 33538661785629) (lf 1008918473160097832) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990887) (lf 1004406080929234964) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3539287) (lf 7231871355800711905300) (lf 42334217707533)) (node (lf 57727112224777) (lf 1116971880478670864) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 7527082325669036064814) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925323) (lf 1004403883382341674) (lf 1925323) (lf 1925323))) (node (node (lf 10182728842672787832836) (lf 107212584615960) (lf 9003056033251550101540) (lf 10182728842672787832836)) (node (lf 33538930286643) (lf 918817891968090136) (lf 33538930286643) (lf 33538930286643)) (node (lf 12470512453668972421186) (lf 927853678659469376) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 945863680263340100) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550643867) (lf 112161125400620) (lf 8560280149878373056580) (lf 12550643867)) (node (lf 9076653869361651826838) (lf 1008892084880932892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 882810539452432392) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248788669) (lf 6789068426640514777096) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 4764917767) (lf 3309867) (lf 6789140486433576091660) (lf 4764917767)) (node (lf 352291) (lf 1008923975214694486) (lf 352291) (lf 352291)) (node (lf 96718788228421268288241696) (lf 819750793317302316) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 860278799299035172) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095354028164) (lf 3342691) (lf 8560136008302017871892) (lf 918820095354028164)) (node (lf 1053944578863022218) (lf 8855446040869469945872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 8264979113515059462196) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 1004406082942500914) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147957909) (lf 1116999920173121560) (lf 8560181054193896308774) (lf 12147957909)) (node (lf 33538661720085) (lf 8043744270026546003992) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832787605) (lf 8855365009061525962828) (lf 14832787605) (lf 14832787605)) (node (lf 16712130743) (lf 1044943972181205062) (lf 16712130743) (lf 16712130743))) (node (node (lf 85835946946058649289785356) (lf 927848737299611694) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 31339638497305) (lf 95660598984744) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890977997) (lf 1098983321566609416) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056439) (lf 7453223270889304653832) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2751602697) (lf 3506487) (lf 6936804511016068513804) (lf 2751602697)) (node (lf 125356406513826) (lf 7600743184681767469072) (lf 125356406513826) (lf 125356406513826)) (node (lf 1026932878448541828) (lf 1008906378532012076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 1004413778584485924) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706439) (lf 3187075) (lf 8560036937906308562980) (lf 13892706439)) (node (lf 16040452267) (lf 963853888912687128) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 8043744285419708792884) (lf 7449731147) (lf 7449731147)) (node (lf 16175194345) (lf 882806688410271800) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282159251) (lf 10939105320) (lf 9002857882564526833714) (lf 12282159251)) (node (lf 103916265447589) (lf 1008892084880736284) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248573974) (lf 8855419053356566134862) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 1044950575089516626) (lf 16712130793) (lf 16712130793))) (node (node (lf 6936696433977169445004) (lf 1008905283517022260) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1531963) (lf 918829986595848232) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 846753702135431180) (lf 14832738461) (lf 14832738461)) (node (lf 8657838145) (lf 7305676339897124077576) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 155659) (lf 17249018081) (lf 9002776794681489833992) (lf 155659)) (node (lf 8117414157133615890572) (lf 927841589735833654) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 94902964506261946789871642) (lf 918833285130780712) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 891789698409218060) (lf 778331) (lf 778331))) (node (node (lf 684626317392527492) (lf 3350935) (lf 8560117989505461846028) (lf 684626317392527492)) (node (lf 30239724216359) (lf 7526974222785304559632) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 1008908577555300396) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1044940127917113380) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956877) (lf 3506559) (lf 8560054952304818077732) (lf 9731956877)) (node (lf 16174669969) (lf 810731499300421656) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770998051014) (lf 8855446060660679245876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 1004418177973239864) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 98966985670696) (lf 9002956961756329164850) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 819740897712635932) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430036119) (lf 8265123247394833252438) (lf 14430036119) (lf 14430036119)) (node (lf 16712114409) (lf 1099000918718709842) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 7453331357280361742344) (lf 7158066364012550996100)) (node (lf 1564827) (lf 112161125400640) (lf 1564827) (lf 1564827)) (node (lf 9224227823600260169882) (lf 1008908577555300392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827459) (lf 1099000914021089292) (lf 827459) (lf 827459))) (node (node (lf 11476787339) (lf 3293515) (lf 9003056020057410568204) (lf 11476787339)) (node (lf 1035923583015338118) (lf 918813493921415184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565257) (lf 1008919572671741996) (lf 565257) (lf 565257)) (node (lf 1117024664621465828) (lf 1004411579695415334) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013707411) (lf 927831143100301328) (lf 7305793448880598712356) (lf 12013707411)) (node (lf 133602945179827) (lf 8264952076524132401176) (lf 133602945179827) (lf 133602945179827)) (node (lf 925773) (lf 8855446061760190873654) (lf 925773) (lf 925773)) (node (lf 2007157) (lf 1044940129527726140) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 131954482479144) (lf 7305793462074738245692) (lf 12416393365)) (node (lf 101717107957911) (lf 9150395794262824747036) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 860268901815189512) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 7231754255613330292744) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 9002920909869565952008) (lf 10000375941)) (node (lf 4362346513) (lf 1008918479804039244) (lf 4362346513) (lf 4362346513)) (node (lf 103916332548252) (lf 1080977167783411752) (lf 103916332548252) (lf 103916332548252)) (node (lf 1925283) (lf 909808494965243924) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3293533) (lf 8560090972305744085012) (lf 86321394720907)) (node (lf 1400875) (lf 9150503874056812068880) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456770) (lf 1116988373153087534) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 1004410480452206634) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321931657363) (lf 837759151089598488) (lf 6936804525309719674918) (lf 86321931657363)) (node (lf 33538661834773) (lf 1116976278525181976) (lf 33538661834773) (lf 33538661834773)) (node (lf 16309215443) (lf 963883575726948416) (lf 16309215443) (lf 16309215443)) (node (lf 2007269) (lf 1044942878508122180) (lf 2007269) (lf 2007269))) (node (node (lf 14698111115) (lf 119857706909740) (lf 8560280157574954451026) (lf 14698111115)) (node (lf 31339772813337) (lf 8043699236229295472668) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 1004413776705437704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 7748299118475156291592) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 8560027917512914272268) (lf 13355786375)) (node (lf 1466531) (lf 1008926176385433690) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 819754091852234796) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 1004400584444756004) (lf 2007269) (lf 2007269))) (node (node (lf 5301723147) (lf 3539313) (lf 8560235087493820203028) (lf 5301723147)) (node (lf 33538124849165) (lf 7526974227183351070744) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 1116991671687970868) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 945860937054306354) (lf 16175194319) (lf 16175194319))) (node (node (lf 6641530511650192507012) (lf 878300893853155356) (lf 8560118005998136262698) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 9150566928849641881624) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810581) (lf 9150548943038434689100) (lf 1810581) (lf 1810581)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386186381) (lf 1008913530592428078) (lf 103914386186381) (lf 103914386186381)) (node (lf 66524816023577) (lf 112155286667304) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 860277698176778252) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 6272640657369000624136) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 8560090965708674318344) (lf 1204357)) (node (lf 778273) (lf 1008913531129298998) (lf 778273) (lf 778273)) (node (lf 103916399648923) (lf 1080962874132037672) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 1004413776973873164) (lf 1827035) (lf 1827035))) (node (node (lf 83572548509830) (lf 3473729) (lf 9002857861673805905932) (lf 83572548509830)) (node (lf 56627600613383) (lf 79167790317584) (lf 56627600613383) (lf 56627600613383)) (node (lf 1035945575865442498) (lf 113254932676652) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 1099000915631702052) (lf 1908841) (lf 1908841))) (node (node (lf 10805715085) (lf 878285499884830736) (lf 8560090981101837107236) (lf 10805715085)) (node (lf 16107552912) (lf 927825091356885016) (lf 16107552912) (lf 16107552912)) (node (lf 8781650092016033906830) (lf 9150422830154240180278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 1044936275599810616) (lf 8255332435) (lf 8255332435))) (node (node (lf 10330428900450345598996) (lf 102265520603176) (lf 7305757431078695960632) (lf 10330428900450345598996)) (node (lf 134702322458773) (lf 927827290380140572) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843415) (lf 8855446081551400173658) (lf 1843415) (lf 1843415)) (node (lf 141303956185273) (lf 1098999268176199772) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 9002857859474782650376) (lf 2483101701)) (node (lf 1826967) (lf 119857706909760) (lf 1826967) (lf 1826967)) (node (lf 35738222026781) (lf 119852807749672) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 1004393986301149204) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3227987) (lf 6936714443421567451156) (lf 13624500363)) (node (lf 22542605918217) (lf 8855247882485865283600) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1008926169741606956) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880548) (lf 990896932522786854) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 12013756563) (lf 1008913528579162128) (lf 8560181053094384680996) (lf 12013756563)) (node (lf 133602945163411) (lf 7527091320773662916632) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583932433) (lf 1008908577555349562) (lf 7583932433) (lf 7583932433)) (node (lf 1675403390463279156) (lf 891820491177246788) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 6789122479188201341064) (lf 98966985670700) (lf 8560280145480326545468) (lf 6789122479188201341064)) (node (lf 135802102669463) (lf 7527109337371195686940) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 860278797419986952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846332093) (lf 8117197971152999383048) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 8560280116893024223240) (lf 13221666949)) (node (lf 15100813469) (lf 981897979403911246) (lf 15100813469) (lf 15100813469)) (node (lf 516151) (lf 1008926169741606952) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1004423673115541524) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787525) (lf 3408225) (lf 7305739396888977145876) (lf 112709673787525)) (node (lf 90068884532267570048622626) (lf 8855364976076177129488) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634058124478159274122) (lf 8265105211006091182126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925325) (lf 1044928579018416170) (lf 1925325) (lf 1925325))) (node (node (lf 10537312403) (lf 927848735823216664) (lf 8560118003799113007142) (lf 10537312403)) (node (lf 64324987412501) (lf 8265060162915189489688) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953375891) (lf 981902372551442496) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 1098986069003329604) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 136350381572140) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023607) (lf 8043708243428550230044) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 990866690986729480) (lf 51133398229021) (lf 51133398229021)) (node (lf 974943) (lf 6125057697579801018376) (lf 974943) (lf 974943)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 6936723446222775697420) (lf 13355901063)) (node (lf 55528894308389) (lf 1080987068958376032) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663171) (lf 981883680853491756) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1004406082002976804) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956875) (lf 3342709) (lf 6567788577942053109796) (lf 9731956875)) (node (lf 1433647) (lf 9150287705672744402968) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 8265060178308352278580) (lf 13758980237) (lf 13758980237)) (node (lf 16040911055) (lf 1044940128856637490) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838659603) (lf 927831143905607708) (lf 7305793452179133595690) (lf 5838659603)) (node (lf 134702591025331) (lf 85764860084252) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443482309) (lf 9150593979034708475980) (lf 16443482309) (lf 16443482309)) (node (lf 66528440393785) (lf 1044946171204460618) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506840682645) (lf 878301994975412276) (lf 121506840682645) (lf 121506840682645)) (node (lf 136901614297241) (lf 123151745122344) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305037) (lf 860280996711710732) (lf 15101305037) (lf 15101305037)) (node (lf 1827007) (lf 8117315064743311228936) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 7305739390291907379208) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 927843788759089210) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102816351084699) (lf 918834384642424872) (lf 102816351084699) (lf 102816351084699)) (node (lf 8657838173) (lf 990896930777956364) (lf 8657838173) (lf 8657838173))) (node (node (lf 5033271307) (lf 3178821) (lf 8560172032700990390284) (lf 5033271307)) (node (lf 88859811084653856798556166) (lf 918813493921382416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 136347495432236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098345) (lf 860288695038050342) (lf 8121098345) (lf 8121098345))) (node (node (lf 1543675923) (lf 107212047712272) (lf 7305739405685070168100) (lf 1543675923)) (node (lf 32439150206995) (lf 783709902341521432) (lf 32439150206995) (lf 32439150206995)) (node (lf 5302231057) (lf 1080963973643763766) (lf 5302231057) (lf 5302231057)) (node (lf 16443662547) (lf 882810542942093372) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 113260637044776) (lf 7305793459875714990136) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 1080949679992438812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255833) (lf 105012756471820) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 1099005860212703327) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 7453376393276635529224) (lf 4630618117)) (node (lf 1318945) (lf 131954482479168) (lf 1318945) (lf 1318945)) (node (lf 35738221977645) (lf 927853678659469352) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 1004400583371014164) (lf 1876163) (lf 1876163))) (node (node (lf 42334217674763) (lf 3359063) (lf 8560027921910960783380) (lf 42334217674763)) (node (lf 57727112241161) (lf 918813493921579024) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 6715425586424339398702) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 1098983323579875366) (lf 7181262891) (lf 7181262891))) (node (node (lf 29138736029715) (lf 89620398538776) (lf 8560235096289913225252) (lf 29138736029715)) (node (lf 8929061900174174208146) (lf 9150404799263056248856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7584096273) (lf 8265060181606887161914) (lf 7584096273) (lf 7584096273)) (node (lf 2007283) (lf 909834883244310596) (lf 2007283) (lf 2007283))) (node (node (lf 6107389979) (lf 102265520603180) (lf 9002902928456405270596) (lf 6107389979)) (node (lf 7010591510958326464662) (lf 9150422815860589019164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 860288693024784392) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105589) (lf 6124985639985762959368) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4764803079) (lf 3424553) (lf 6789068428839538032652) (lf 4764803079)) (node (lf 1335331) (lf 1080977171206242382) (lf 1335331) (lf 1335331)) (node (lf 1564847) (lf 1117015860944044072) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1098983322371915796) (lf 7047258149) (lf 7047258149))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 7231970434992514236436) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 8855401004873196158992) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167996941) (lf 837768491032854580) (lf 5167996941) (lf 5167996941)) (node (lf 1876173) (lf 860288695843356722) (lf 1876173) (lf 1876173))) (node (node (lf 10537345173) (lf 1008895936929988632) (lf 9002857875967457067046) (lf 10537345173)) (node (lf 31339638464533) (lf 8265069170114444247064) (lf 31339638464533) (lf 31339638464533)) (node (lf 2007251) (lf 7896134317226884448332) (lf 2007251) (lf 2007251)) (node (lf 16712130803) (lf 990900776048754758) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129237020685) (lf 95668450885678) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953542185) (lf 8265105201110486532124) (lf 35737953542185) (lf 35737953542185)) (node (lf 1567303803656044572) (lf 1044909887320743944) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2105583) (lf 6936714436824497684488) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2751537159) (lf 3424565) (lf 8560054939110678544396) (lf 2751537159)) (node (lf 88255274414891845003001860) (lf 684626311150501904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369609413) (lf 837769590141796396) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 891817740586237988) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 3449251) (lf 7305658340891777351716) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 83567179005976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990904631520952460) (lf 8265069185507607035956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200723048) (lf 860290895269298232) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268893319) (lf 1008895937198424092) (lf 6936804531906789441586) (lf 10268893319)) (node (lf 99517816152213) (lf 927827290380107804) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 8855401038958056620110) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 1099000918181838922) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506572181645) (lf 927840490224205876) (lf 121506572181645) (lf 121506572181645)) (node (lf 1116994424628740248) (lf 819750793317302312) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123709890863261) (lf 860288693293219852) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658034753) (lf 6789167505832317108232) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1335435) (lf 3244301) (lf 8560117987306438590472) (lf 1335435)) (node (lf 1564833) (lf 1008908582051905594) (lf 1564833) (lf 1564833)) (node (lf 7010609527555859234970) (lf 1116992771199516712) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 1044912086343999500) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9597722763) (lf 3342661) (lf 8560199054298754662412) (lf 9597722763)) (node (lf 127005875364007) (lf 1008885487810969616) (lf 127005875364007) (lf 127005875364007)) (node (lf 860231) (lf 1008918473160097836) (lf 860231) (lf 860231)) (node (lf 108807751488355205487820840) (lf 882810541465698342) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3422740499) (lf 837759150552727568) (lf 7231970443788607258660) (lf 3422740499)) (node (lf 92487031301390908245950482) (lf 7527082313574408159256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7584096335) (lf 9150503894947532996662) (lf 7584096335) (lf 7584096335)) (node (lf 16846315731) (lf 1004413780195098684) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416393367) (lf 119859854393384) (lf 8560181064089500958776) (lf 12416393367)) (node (lf 31339772796967) (lf 6862999529118679597084) (lf 31339772796967) (lf 31339772796967)) (node (lf 2039961) (lf 127556167467103) (lf 2039961) (lf 2039961)) (node (lf 2056411) (lf 6124949611188743929864) (lf 2056411) (lf 2056411)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9002902895471056437256) (lf 9463472261)) (node (lf 6509830173) (lf 927853686511222860) (lf 6509830173) (lf 6509830173)) (node (lf 103916399665309) (lf 1080976068271767592) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892547) (lf 882810540257738772) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3490139) (lf 6789167512429386874900) (lf 42334217805837)) (node (lf 57728185999369) (lf 7600977371862391160848) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509478091) (lf 9150395804158429397038) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925291) (lf 860290894329774122) (lf 1925291) (lf 1925291))) (node (node (lf 10182836931263069331474) (lf 783715955561054232) (lf 6789167522324991524902) (lf 10182836931263069331474)) (node (lf 31339638579237) (lf 927825091357048856) (lf 31339638579237) (lf 31339638579237)) (node (lf 12470404365078690807826) (lf 963882476215304256) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2040053) (lf 1004418178778546244) (lf 2040053) (lf 2040053))) (node (node (lf 14698127515) (lf 113260637044780) (lf 9003056050843736145988) (lf 14698127515)) (node (lf 9076653868811560468630) (lf 1080949679992602652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 882780300131205128) (lf 138003407790235) (lf 138003407790235)) (node (lf 2007261) (lf 6936642379230459625480) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4765048839) (lf 3326251) (lf 6936714439023520940044) (lf 4765048839)) (node (lf 417827) (lf 1008923977362178134) (lf 417827) (lf 417827)) (node (lf 11806492703664705601568) (lf 837765192095219756) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908965) (lf 1004393987374891044) (lf 1908965) (lf 1908965))) (node (node (lf 918820095555379332) (lf 3211625) (lf 9002857866071852417044) (lf 918820095555379332)) (node (lf 8633913991695749628042) (lf 702645107438092312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241755205) (lf 9150422829054728552500) (lf 6241755205) (lf 6241755205)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516339626117) (lf 89620666974236) (lf 8560280133385698639910) (lf 99516339626117)) (node (lf 64325524299813) (lf 8265105198911463276568) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443400389) (lf 9150512914241415659596) (lf 16443400389) (lf 16443400389)) (node (lf 16577880279) (lf 1044957722384859206) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127537679366701088780) (lf 963865988708352046) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 66524279119913) (lf 98959536521256) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305051) (lf 1098953083654496264) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 7748371176069194350600) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2751668233) (lf 3522871) (lf 7231952416195958210572) (lf 2751668233)) (node (lf 125355399856260) (lf 7895891089861657165840) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 1116992771199516716) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 945860936114782244) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892968591) (lf 3219847) (lf 9002758795676143108132) (lf 13892968591)) (node (lf 11745419407) (lf 981868287690604568) (lf 11745419407) (lf 11745419407)) (node (lf 43435743043599) (lf 8265105214304626065460) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952553) (lf 1004410481391730744) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429642899) (lf 4496654376) (lf 8560172053591711318066) (lf 14429642899)) (node (lf 103916265447573) (lf 1080949679992406044) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134471) (lf 9150566958536455831630) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 1044950569250971730) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117288054694580748428) (lf 1008913530995081268) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064487979) (lf 963865983540641832) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810589) (lf 1004406080392364044) (lf 1810589) (lf 1810589)) (node (lf 2105593) (lf 7453250292487068925960) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17248952545) (lf 7231925392399170682888) (lf 77978150488493595035746308)) (node (lf 270363) (lf 927848737836482614) (lf 270363) (lf 270363)) (node (lf 94905178124558541550665754) (lf 927840484519739432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1004411577950584844) (lf 778327) (lf 778327))) (node (node (lf 684626317392527492) (lf 3375425) (lf 7453331359479384997900) (lf 684626317392527492)) (node (lf 25841275035655) (lf 7600761199080276983824) (lf 25841275035655) (lf 25841275035655)) (node (lf 118211393151111) (lf 1080966172666970156) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 1044957720103157796) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956873) (lf 3539327) (lf 6789203550022498926628) (lf 9731956873)) (node (lf 1425552) (lf 819738698689380376) (lf 1425552) (lf 1425552)) (node (lf 999912930287337614) (lf 9150593965840568942644) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 990896933730746424) (lf 7852679251) (lf 7852679251))) (node (node (lf 1253401) (lf 107214463729704) (lf 9003001997752602951730) (lf 1253401)) (node (lf 103915996881045) (lf 837755296490553372) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577650839) (lf 8855419057754612645974) (lf 16577650839) (lf 16577650839)) (node (lf 136905641238713) (lf 1044956072647655516) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1089541) (lf 3293461) (lf 7748479262460251439112) (lf 1089541)) (node (lf 1826971) (lf 112163272884288) (lf 1826971) (lf 1826971)) (node (lf 1548349) (lf 112155286831144) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 860277698713649172) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3211601) (lf 6125057704176870785044) (lf 13624270987)) (node (lf 1035927981061849222) (lf 7527082309176361648144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7046995977) (lf 1080977167783411756) (lf 7046995977) (lf 7046995977)) (node (lf 131957033582820) (lf 1004413778718703654) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161191059) (lf 963859940119330832) (lf 7453367401470543560740) (lf 14161191059)) (node (lf 102816485367955) (lf 8855247886883911794712) (lf 102816485367955) (lf 102816485367955)) (node (lf 630801) (lf 9150593966940080570422) (lf 630801) (lf 630801)) (node (lf 1675405039932162148) (lf 1044957721713770556) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10805780617) (lf 136350381572136) (lf 8560172059089269456956) (lf 10805780617)) (node (lf 135802102669491) (lf 6863008536317934354460) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 1004384089891045384) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 7305541231908302716936) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 8117513223126915891208) (lf 11074117765)) (node (lf 6510092321) (lf 1080976071694614604) (lf 6510092321) (lf 6510092321)) (node (lf 1564735) (lf 981902372551442472) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1004413777510744084) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3342685) (lf 9002812830075578630164) (lf 112709673787531)) (node (lf 32438747504683) (lf 7896134284241535614992) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 7600977388355065577518) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 1004411579963850794) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 107212584779800) (lf 7231952430489609371686) (lf 99516071190675)) (node (lf 64325524299827) (lf 7600977376260437671960) (lf 64325524299827) (lf 64325524299827)) (node (lf 16309248211) (lf 1008919572671742016) (lf 16309248211) (lf 16309248211)) (node (lf 16443547829) (lf 1044942872669577284) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698373275) (lf 123156241842220) (lf 9003056058540317540434) (lf 14698373275)) (node (lf 66524279136309) (lf 8265060165114212745244) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 945860934235734024) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 8117233999950018412552) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 9002749775282748817420) (lf 11208351879)) (node (lf 1351717) (lf 1080983768276009050) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 837768490630152236) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 860288694903832612) (lf 1876165) (lf 1876165))) (node (node (lf 3154239495) (lf 3178869) (lf 8560280123490093989908) (lf 3154239495)) (node (lf 1351112876580225060) (lf 7895909108658213191704) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 13758980293) (lf 7600977391653600460852) (lf 13758980293) (lf 13758980293)) (node (lf 16175194287) (lf 1004418177570586674) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 837759151358033948) (lf 7453331375972059414570) (lf 1237015)) (node (lf 103916265447603) (lf 8855446045267516456984) (lf 103916265447603) (lf 103916265447603)) (node (lf 2007237) (lf 8265123241897275113548) (lf 2007237) (lf 2007237)) (node (lf 9150697582724241866934) (lf 990902981514461258) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230797) (lf 1080959579020197934) (lf 121506572230797) (lf 121506572230797)) (node (lf 66524279021593) (lf 113254932512808) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853197) (lf 1004392886252634124) (lf 14832853197) (lf 14832853197)) (node (lf 2023615) (lf 6789149491433807593480) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 9002812823478508863496) (lf 1335429)) (node (lf 221207) (lf 1080971125167358006) (lf 221207) (lf 221207)) (node (lf 138001394393267) (lf 1116991671687872552) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 945860934504169484) (lf 1827031) (lf 1827031))) (node (node (lf 83572548509828) (lf 3506497) (lf 7305793435686459179020) (lf 83572548509828)) (node (lf 30239724199943) (lf 810727101253877776) (lf 30239724199943) (lf 30239724199943)) (node (lf 963883583311200390) (lf 117653516058668) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243881) (lf 860280998456541222) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10805715081) (lf 734172510832263184) (lf 9002812838871671652388) (lf 10805715081)) (node (lf 1966224) (lf 981868287690637336) (lf 1966224) (lf 1966224)) (node (lf 647245) (lf 918834384642506806) (lf 647245) (lf 647245)) (node (lf 7718199347) (lf 1044957721445335096) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330428896601853558792) (lf 107214866432040) (lf 8117414170323392626744) (lf 10330428896601853558792)) (node (lf 6936804533563976614036) (lf 963856087935975452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2040023) (lf 9150593986731289870426) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 1098999263142862940) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 7305793433487435923464) (lf 4630585349)) (node (lf 1564815) (lf 123156241842240) (lf 1564815) (lf 1564815)) (node (lf 33539064504365) (lf 123151745286184) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 860280997248581652) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 7231862348601457147924) (lf 7453250302387237781643)) (node (lf 57727112241189) (lf 9150395787665754980368) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 1080987063388209196) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 1004423674323501094) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 1080971122617221136) (lf 9002902910864219226148) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 7600878297068635340824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 925793) (lf 1080966172667019322) (lf 925793) (lf 925793)) (node (lf 1675405039932047412) (lf 891820484734795844) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 1269787) (lf 98960543219756) (lf 9003002003250161090620) (lf 1269787)) (node (lf 100617327796375) (lf 7600896313666168111132) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 1004393985495842824) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056413) (lf 8559919828922833928200) (lf 2056413) (lf 2056413)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 9003001974662858768392) (lf 13221798021)) (node (lf 10805780625) (lf 981897981551394894) (lf 10805780625) (lf 10805780625)) (node (lf 516143) (lf 1080983764853276712) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1044940126843371540) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3440993) (lf 8117396136133673811988) (lf 112710479126669)) (node (lf 90068884478223274941366282) (lf 9150512881256066826256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 6863008549512073887796) (lf 1679437) (lf 1679437)) (node (lf 1974501) (lf 1044957720505810986) (lf 1974501) (lf 1974501))) (node (node (lf 12147925139) (lf 963859940656201752) (lf 7231970444888118886438) (lf 12147925139)) (node (lf 33538930286629) (lf 8855355973274968883224) (lf 33538930286629) (lf 33538930286629)) (node (lf 8929206034056095482002) (lf 1080987063388209216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 1099000917779185732) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 810743601377476654) (lf 18143888187405) (lf 18143888187405)) (node (lf 31339772715033) (lf 8265069172313467502620) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555702301) (lf 990866691188293640) (lf 53332555702301) (lf 53332555702301)) (node (lf 115457138689183988937637950) (lf 6272631650169745866760) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 7231871351402665394188) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 1117015865977405536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 1008905279020367916) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 882810541331480612) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956871) (lf 3252619) (lf 6789149506826970382372) (lf 9731956871)) (node (lf 25841409253391) (lf 83565836828696) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738501) (lf 8855355988668131672116) (lf 14832738501) (lf 14832738501)) (node (lf 16040911023) (lf 1044957721042681906) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838659591) (lf 981870486713819164) (lf 8560172049193664806954) (lf 5838659591)) (node (lf 103915996995749) (lf 837755296490520604) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443482261) (lf 9150666036628746534988) (lf 16443482261) (lf 16443482261)) (node (lf 70926621122617) (lf 1044957722653294666) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 103914654638221) (lf 98966985769012) (lf 103914654638221) (lf 103914654638221)) (node (lf 136901614280857) (lf 131948911886376) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843421) (lf 765688908842614796) (lf 1843421) (lf 1843421)) (node (lf 9445859000902036996286) (lf 8560036922513145774088) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 7453313342881852227592) (lf 1335431)) (node (lf 1319067) (lf 963872585778118714) (lf 1319067) (lf 1319067)) (node (lf 138001260109995) (lf 927841584031383592) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321697) (lf 990868890211549196) (lf 6510321697) (lf 6510321697))) (node (node (lf 2885804043) (lf 3227973) (lf 8117459182130410602508) (lf 2885804043)) (node (lf 88859811120682653817520134) (lf 927820693310341136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581701) (lf 927853678659469356) (lf 581701) (lf 581701)) (node (lf 66528037642281) (lf 1004403883113906214) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812111379) (lf 89619861700624) (lf 8117396144929766834212) (lf 1812111379)) (node (lf 63225878454323) (lf 6715425574329711493144) (lf 63225878454323) (lf 63225878454323)) (node (lf 794703) (lf 1116992771199598646) (lf 794703) (lf 794703)) (node (lf 16443662515) (lf 882808887433527356) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893333) (lf 113262784528424) (lf 7453367412465659838520) (lf 10268893333)) (node (lf 9002857884217955877012) (lf 1116978477548273692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868569) (lf 105014367084580) (lf 16711868569) (lf 16711868569)) (node (lf 8255135803) (lf 1099005867393450088) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 7748524298456525225992) (lf 2483200005)) (node (lf 2214830105) (lf 136350381572160) (lf 2214830105) (lf 2214830105)) (node (lf 35738221977629) (lf 963882476215304232) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 1004403881905946644) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3424599) (lf 9002749779680795328532) (lf 24740957921293)) (node (lf 31338833158153) (lf 927820693310537744) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233316286277107722) (lf 6862999539014284247086) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1958123) (lf 1099000915765919782) (lf 1958123) (lf 1958123))) (node (node (lf 29139004497941) (lf 107212584583192) (lf 8560280132286187012132) (lf 29139004497941)) (node (lf 8929061901273685835922) (lf 837753097870065688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396716473472877428752) (lf 8855355991966666555450) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16443662517) (lf 1004413780731969604) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537361555) (lf 102259078152236) (lf 8117477227315245695044) (lf 10537361555)) (node (lf 9076653869361651925158) (lf 918820090991345692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 1004403881100640264) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105565) (lf 6272559592575707807752) (lf 2105565) (lf 2105565)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 8559955859918876213260) (lf 2617368583)) (node (lf 303139) (lf 1080977173353726030) (lf 303139) (lf 303139)) (node (lf 11806208975238779568160) (lf 1117024657037197352) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 1098959680724262932) (lf 7852564549) (lf 7852564549))) (node (node (lf 918813498284261508) (lf 3260771) (lf 7305757411287486660628) (lf 918813498284261508)) (node (lf 1053944579064422562) (lf 9150548910053085855760) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688581) (lf 7527109350565335220276) (lf 51132458688581) (lf 51132458688581)) (node (lf 131957100675276) (lf 1004403883919212594) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 99516071190661) (lf 1008913529116033048) (lf 8117450189224807006246) (lf 99516071190661)) (node (lf 64325255864357) (lf 8855364980474223640600) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728661) (lf 8043708269816829296716) (lf 1728661) (lf 1728661)) (node (lf 16712130791) (lf 1004423676470984774) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569877) (lf 918829992434565166) (lf 51131384569877) (lf 51131384569877)) (node (lf 35737953542169) (lf 9150548916650155622428) (lf 35737953542169) (lf 35737953542169)) (node (lf 1567305453124812828) (lf 1044957718224109576) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 2105567) (lf 7231862342004387381256) (lf 2105567) (lf 2105567)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 6936777489418304241676) (lf 22541666230281)) (node (lf 88255274414894044026257412) (lf 684626312492679184) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758931077) (lf 100059853537324) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 1004411579561197604) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706443) (lf 3506553) (lf 7453232293481722200100) (lf 13892706443)) (node (lf 11745452199) (lf 918817891967893528) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 8855364995867386429492) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1004406083345154104) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282175639) (lf 1008913529384468508) (lf 8560118010396182773810) (lf 12282175639)) (node (lf 134702322573477) (lf 963856087935942684) (lf 134702322573477) (lf 134702322573477)) (node (lf 12617996332616565440534) (lf 9150548944137946316878) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130805) (lf 990907373118521426) (lf 16712130805) (lf 16712130805))) (node (node (lf 121508719730837) (lf 927848737702264884) (lf 121508719730837) (lf 121508719730837)) (node (lf 136351858475160) (lf 837765192095219752) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101304989) (lf 1004403881369075724) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 6936741458422261956616) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1597579) (lf 3293453) (lf 9002839845076273135624) (lf 1597579)) (node (lf 1826977) (lf 1008913531397734458) (lf 1826977) (lf 1826977)) (node (lf 9224227824150620029098) (lf 918836583665713192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 1044957718492545036) (lf 843877) (lf 843877))) (node (node (lf 10403029131) (lf 3162443) (lf 8560235083095773691916) (lf 10403029131)) (node (lf 127005338427527) (lf 1080943082922639376) (lf 127005338427527) (lf 127005338427527)) (node (lf 581641) (lf 1080976068271767596) (lf 581641) (lf 581641)) (node (lf 136905372803303) (lf 882796792805621798) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570453523) (lf 107212047908880) (lf 8117414159328276348964) (lf 5570453523)) (node (lf 92487031319405306755432466) (lf 7600869289869380583448) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510206993) (lf 8265069186607118663734) (lf 6510206993) (lf 6510206993)) (node (lf 16846315699) (lf 945860937725395004) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954912905) (lf 123156241842216) (lf 8560199078488010473528) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 810733699129049116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950489) (lf 134153237332063) (lf 16711950489) (lf 16711950489)) (node (lf 2056379) (lf 6272523563778688778248) (lf 2056379) (lf 2056379)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 7748542312855034740744) (lf 10000343173)) (node (lf 2214797329) (lf 1008918473160097827) (lf 2214797329) (lf 2214797329)) (node (lf 12685107381) (lf 1117004865827602472) (lf 12685107381) (lf 12685107381)) (node (lf 1892515) (lf 882786897200971796) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3178845) (lf 6789203541226405904404) (lf 81000833945388945089052676)) (node (lf 10920724715757726105608) (lf 7896125277042280857616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 113813212455051) (lf 819750793988456494) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 846770194809847850) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182836929063844724740) (lf 878297595049787416) (lf 6936741474914936373286) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 963853888912883736) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470512451469747699730) (lf 1008918473160097856) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114357) (lf 990899682979577924) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627475) (lf 113262784528428) (lf 8560235114981610897478) (lf 12550627475)) (node (lf 1515577) (lf 1116978477548437532) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 1004410478170505224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2007229) (lf 7231790284410349322248) (lf 2007229) (lf 2007229)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 7231862344203410636812) (lf 9597689991)) (node (lf 1351843) (lf 1080981571400237142) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705568800) (lf 95661806960684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 860280998322323492) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3285391) (lf 8560172037099036901396) (lf 1171471)) (node (lf 33538124898341) (lf 702645107706527768) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167947789) (lf 918833285130879028) (lf 5167947789) (lf 5167947789)) (node (lf 7449731119) (lf 1004410480989077554) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312389) (lf 89620667007004) (lf 6936804527508742930474) (lf 10537312389)) (node (lf 64325524299797) (lf 8855401009271242670104) (lf 64325524299797) (lf 64325524299797)) (node (lf 16443400341) (lf 8043744298613848326220) (lf 16443400341) (lf 16443400341)) (node (lf 16577880247) (lf 1098987168514957382) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280076) (lf 981880387217866798) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 66524279119897) (lf 100059182366760) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890977949) (lf 1099000913752653832) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 8117306057544056471560) (lf 2056415) (lf 2056415)))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 7305739392490930634764) (lf 79790579942186610048679940)) (node (lf 1026919682161262724) (lf 9150269686876188377104) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839118407) (lf 102258876825644) (lf 5839118407) (lf 5839118407)) (node (lf 15638257831) (lf 1004418176631062564) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3416479) (lf 6789167521225479897124) (lf 1187857)) (node (lf 16040452263) (lf 1008889885857480728) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717255) (lf 9150548929844295155764) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974505) (lf 1004411580903374904) (lf 1974505) (lf 1974505))) (node (node (lf 12282159239) (lf 13086588968) (lf 9002893911361545863218) (lf 12282159239)) (node (lf 134702859493557) (lf 1116978477548240924) (lf 134702859493557) (lf 134702859493557)) (node (lf 16577650899) (lf 8855446074954330406990) (lf 16577650899) (lf 16577650899)) (node (lf 16712130745) (lf 1044957723190165586) (lf 16712130745) (lf 16712130745))) (node (node (lf 8117414157133615939732) (lf 1080962877555081268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064422427) (lf 819754091852234792) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832738461) (lf 882810539720867852) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 7748398197666958622728) (lf 2105585) (lf 2105585)))))))
set_option maxRecDepth 524288 in
private def p33766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xede22983b68777114c1dd43bd88a60ef2212c4510849107e228841e883b114420e42a784c20a9a151c26105450aa613082a885b7098c16d432f84ca0cba199c2650665153e237854e85430984150449388d6124a2c5c60f0b150ed622983b48773114c1dc433784ca0cda198c26506610cd6132833485bb098c16e449588d61252248c46b09211236235848c891f11ac24744c988da1322265c46d0995478e37291e28b8718342e145c18c1a17022e2c60d0b89475e23691d68c3b182c30e52cf88d64b3a956c66924814a1e13192868c97192c95652658cda499213fc25f04fd08161328204913f114c44f482f91ea20ba45cc689054920f641e821490ab23d442a487b90f6234c45c487991ea21e296cc89b11d50be617c80a505b14b5e41388eaa5ab1a1c33f8792a5a71b24367864ca5a3071490543018fde0c0411952cf80de1a2424a52cd84ca1e7c3cc833681eb03e407a8024a597004431a827ca59318f400c9250a58f180c3fd8618a4b714a492d52c58f3a17ac3e152c3838a03b411952c18cba1aa2957c247255d4afe12781aca57b1e7c20f52bb8cfe1aa2370c6e30dc2193295cc45302ee0ed2479c8f511e54ade95b92b915ea0f3457952b987ca0f4c60952b787ce0f441f18b2aa5674acc95b81d703b23e6295bcfc703a63eb295ac67f0d494ace7de8fa303aa40a293ac063007e0212644c2f705ad30763379274966b307459a4bb599122efc5da842b172d4ac63ff9239253e1932957c6030ff61864922845ca53711b4363864c99134a6c64a842d19114ab631e8019054d108622884209a2f085c11081ac90bb221442e4c1d9a2e0f841e58c1c9a2f30cc1e78d16a557087c11681ac966b2cd458183c916894aa694e8249044207fa953c01100320212952d29f25414a8e19b802505a6070c21152a180c60a9a94fc6870d061fba18ec25d06394a7612481aca53710cc21c8d30a5331e7c21052398ffe48e294bc66904f920664648818a52b265c4a683e114554a4e01f81a301154a46130867f05454a3e07082f4a51b092c22085ff2511108e2288422a51711443cf8422a51306ec10052878d8e02b416d428184be19b41bb8280a3bb477416852858dde1bac32642d184b6024c16851b789c2137c26a91b6a3bb215c40d4cd3a3ba4a149438cd107ca334a943c3cb07a63392942d1dd16522c5c1e68b1aa507096c04d82d0a4f7097c93d489b9192226a13fc66f009e09fa940c11b006e0d8490e927fa42e04fa413c8c9104d09e60238278915f196412b88af1152237c47d884911ce09d493ec3e70e5549ee0238280a4f3118427181d5244248cc93bc89d105322144145275809e09f28f2c68923c949ce32e867f24a549c63f087dd053e0c0a284c60b01e61422932c25f071a4992937c86d104549b692987fd0fdd1e3623586110c1e12523bec77d0f1a1fba935c303014e03f4264526981360b3a436c8fb10d9499e12f838124cb012c13f5263849e49860798110a4bf04c42a7439f889a0e7a91fc449247d0a96130806f05fe0a92263c0a3098d497630791ed004a06dc119525b8a6a147455e5259910e21964818864a4af08741178110a4ab233441bc8ff106d494e3cd87990c9903762e58c9a81b3036400580dca4a30984152524f814613228f2c26123c949360d985aca403184407e9200a497028c26552498f42151c2e152478cba1aec36b5245911e234646988d0a487198c920c04704f948fe123845ea47b01140908024a4771e5c0da84068f4f11443d392398dc21fba91bc04d08f548d639e87c2840b1c8409883328407080c10b8204a4670d3408c8140a4630f841e78d0ea45f195413a522d85da03fc185522b8f3e1fba914c8b5120620aa913c2bb04e548960e5814088e711842395223830e04fa44fc76503060ee20cfc89f11f622520cac19f032a08ca910c657007211ca37ec6fd0dee1fba90fc11b0281487632c836104ed486e23387070236150290cc141242f2124412c8df10494856024847aa4270644908c775241f20c446988f6a41b1dd443b890311e1482e3ce85c2a413198c13d408f84be098c7e7408d811e002404652078ef648163c587eea40711b436380ad0991048e05082f705b104860918121046548063788508a3b709941bc91daa3ff05dc1f481aca3fb184428451fb91ce47e647d889e91bb19b48f8485791f6215a408c811115d202e40588dca3ef097c1c08278a3eb228447788aca3e7198c13e485191fa2142452c25f04f1205640a88a484fb097c13e484f91f6213a42cc8ef10b147c612f8280a3df092c06581fca3db05f40c08024a3d705fc0bd8024a3d305d40b98024a3cf1e740de85c2a3cb01bc15351e38c1a12ec284445d889211728f0c36b024a0cca8efd1df07b20f041ea8c1ca3bf477c68b83c31865477e1e383dd182547768ee91df07be0f1c59551dfa3ba345c1e28b44a3bb0f641e083d71669476e09287170665476610c82210401475e0dc81bd099509ce12b8272a3ab475c8ea91d922460cf48bd51d7a3ae0d4c19d834f221d47661a08357221147568ea91d7a3ae0d1c1ae9106a3af446c1a19178a3ab44448ba834b2325474e29785191ab1474629185270a1e2b2a8e7c3d707b2256a8e6d1cd239e00a40169052a39f47347d980331f3147360158031006e3e6a8e5c24708b5) (ReplayFast.packedGroup 6 0xbca431c441266d217e12392f685d30b1c21582e910be218c432888d05e61f2422e536183764a62355c6ab0c5e1ab29afc14902b200929aec03d01a54d6e03c8190a6b31b1416d5357836e05340fe535582d608529a9c125065d4d462a78572a697150c3ed85c2905b20b40ed52ef838208ca940c7d10faa34262e28d07844647f267cc82f107533c6029867524652e96410889c846b2e949408235155e341c369852319e12abe1269322846b34242998aaf0a3233e40798ba504964a042978d070c3a1f5428582350a4a33c4067926104064a960329292a50317f45d24ce5807e017c0124ba5974a341c952928118e7094c400861c974b33945d292ef19e2173c63952ef8a5e4bba952d34b0b8e33945d28c7398e64a929a7c82f269b222c22f5281955e4a042938cf0a69717bc683534984a64d1e40092e0a68b19b413d52818da64a0468453438da60c3a9a0c4eb240117c612688070be14cfe12685f526454cf622e81df1072223a92ec0cb24b94cee0db81b900494ce60b48190875f08cc1d78302a66f06ec9455335836e05340ff53338b360232998c75d0fdd4cbe38d87eea65b1b7c179532b809647c2994c815107d4c9e3f18302a64b012c0d64c73887231ca991c8070c39054635e82d6828b05440a28024a6430b1c20452fd90024bf2988c1bd26214c7e068815f03f94c76400930aa637213444e5319845206b298bc45b25620642974d1eb0775340e3a98cdd82e215ea65ec177077108d668186d31a0608d4683842719e24ba42208ce5048e4bdc444886118e633742958aaf060a32f416392a509c20ba2974c2351a0e33c45d285cf25d14c560da85aca62705dc1dd52df80c6494267fc2070811303e40392e2965306ac04645f382d6064211acd03100e303c21393130be64b9430e8aaf046a09446728b2907c24b7c03b888b105e06440b5858d19fd4c4e6788d03100e149c55782530f8218722f8c5f10c394c3e0de85c4a60b1a2424952c384460442681c7b9260a340c2ff92c31a0e14bc6844d039a124c149878d07174a147467c85f925d2172c681879d097617140e38444a62312ec2e2530f9a124c142f9861d04a614cc557530d849205540fe530b84a64c262f6861ca60f071c3d485c4a60b34242928cf0a60708ec980c7f908b94bfe12387fb08ba2224173c86105cd4bf62fb92c2a5f7117497cc2eb10c6223297bc7fb08b94bd6900830aa5e701048f85255a4aa077a978c809104604fa977c6d31a114bb607991e2a5d706c40ef52e9884e4a92973c79d0b89239644888e4a5cb094c30e52e384a64b862f7861ca49b0104926482d906e20b296fc3e108ad4b7609981fca587093430e52b19062223a952d2af19c90bd636f82f4a54719fc950528f90222262940c6f3061d49e627980d8a4e7223c46892c6a4d7033c0fe485d90ba2102934c04b249b198c8f852398cd209ea91ac0a5015a47f202fc05f00c208ca919c813107d48be32e86a491b3085446c521d8dca142a8e5c0130109322602088a4966b0984958490784ca4a8a180c4550601241613092a4915f0d5c457490388da49aa480c60d25851e6e3cd923891ff098464448fd889e4a3a47dd2b7166923d6130927291df095c94048e9807249e2471c6b524d12386302924c91a700dc90e48c984ae48ba45ec039246512e63fe92348247098c091426f84ae09ba22fc44908bd0bce22782f2859b096c16642cf84b60b3a226c46509710e8622683a0852f096414b429584b20a52149c25905250a6612c829885eb113c17a44b588ca12d213ac25704e909c612b827084ef095c13b431f84ba0c7a449c4492395116e224845a88b3112422c44578892115a29fc4670a7d14ee233853a8a7b119c29e45ad8c0a16b2448c893112121f6449887c9067224c419421591a6085241cc8d31071221646988bc9063234c4184007910a001a426c8851099208644288209027232440948c59192231240fc8c9103d22c646488b091bf238c470486391c6218a43ac8f510e922de47a88b6910323fc440486191fe218246bc90311ad205e4818816916b240c45a487f920621fa43bc90310ed236e46f88e89187237c46148c191de2302450c8ef11412076477881c914f23f445348d591f62352404c8fb101122a647d88a88f9f241c3e748d9920a1f3a46bc9010f9d18b646b862c91ab2354316484191b618b241fc8d90c5908564208214907720fc10a481790760852003c817000d204e4098006901f203c003480d901a001a404c809000d10162258404880f112c2034409889610222d7c6050b5d15e630385788aef181c2bb457b8c0e15ea8e9c52523a512ce23284b2896f119425b44b188ca12c22a0c4670a811866301861885f3098c17c52d18c1a4b42963c247258d4af622892bca417183490552a184c24a8294dc26325354a662289298a51b033c946427984be09e2941c7fb247d49c635a928281f303e493844c788da131a92fc72124bd492e236924aa4431184910523b889648ea904c25f2411493e236924ea46f11a491b521588d24852924c60d2491479e2f591e6a5b7012c8fb430388aa0c0a13dc25f04f51436308850c85ab098c16a42d984c60b6216bc26305ad11ee234847a8b7f18342df44cd88da1332262c46d0989478613291e08a0f184428345058c221412285c6110a15)) (q (ReplayFast.packedGroup 6 0x1bc1544e9188a611549484e2b806e0d540c592169b5b1aec925438d871a38ac6d685691d393a3e043801301a936b61c68e2b092e129475192a51b59396e04a884b1bd3207c0614cbf8afa30260328492871b32fc7568de91092236c1c68c091cb63ad2604cc0906724f7272dccbf0ac63ab21c6c38d1cb632fc756865b0cb23a742b68eb49bd337a41c68e5b006e095c604833904ee234c327865b1d6a3a7474a84ef27c137a69e687c11d3132fe1c68e5b006e095c604833908aa3aa475a86591d22234c13a93d11d1e0b8418383091bd21bfc0858cbf1d613a467548eb51d220e3472d865918120ce49f4c84927cf236c3964ea99d520e3472d803718120ce49f48dad1d2a212c4138141027e075c0c593ea9d2b36b41c68e5b006e302419c93ed0caa3ac49f39397056e3a549f8c78727df1bfc35553e7a79a4f9a9f6c38d1cb6302419c827704ea4f3415b93eb9d320dfc74a53e9871a396c01b8c09067211542b38e9d0cb64fa4425827727a23a3c1708307021637a29f4c38d1cb63aa401b8c090672209c0a081d727cf1efc74c527fa4fe09da9eece910e5932fe15d8dac962b114c22a8cbf07a62c52748c70927ba3a42754c11b02323aa474893e588a2114c9f1c1310e420cda9f0c04308f54f7e3309214a7bb114422987050e0e0cdc0988ea8a7b711549d253d984de4f5642380c0a7a713c423d53cd871a396c16f93d2a77f19b413e438da55a0e3293ec10b060d33162288455277d0e369ea8e95181211443ec87e708aa0e341c48eb527b24f3493e8eb10f261dc46988cc5058e3a3c16b82d50c624f5e005827ca4fb4f346f48c09071a0e1c715803107123ad41b78e9127aa3a5419c822b043a30748f98e9d0082195c6d681ad24fa062c57a53cd9bd230241c683871c5600c41c48eb506de3a449ea8e9506724f5c9e653d99bd230241c683871c5600c41b78e9107123ad49ea8e9506724f5c9e6927d17c54f5e60483891d6a195c9eb438d9bd24f5474a8c0908a2087411284531d324f6c9ec838d1c5607ec0e98b8517120f3439f8bb4a7b337a474c93db27aa3a5410e822508a64f6471581fb03a62e145c483c916d94f6675a8de927b64f5474a8c090fb21f9c02591f31d621e4c3b88451176a4f640a98b12a7b70b8c9e953d988a632541e58c7ca7ab30241bd838306d20e0474c8eb51d2238ac9568de927aa4f5e60e8e9ca7ab074c384811918120ce445e882310da0c7c1fe93d39d1e4f46228845502a14f363848119279a0c74439886d104e239c09f93cf87ca1caa9e6c3cd07964b5a93ec70902324f3418e887310da209c473927d027d4f361e783d125af04fc96b872aa79707cc22253c98e2e0cc29e0c27908a2087411287c127814f1e04980c291bb012c46e4847903a211a9e2c453034a4f0e3c483f4a78307f422253bf81420b5290bc13f242e23229dec037277704fc90b8274a76b159c3c953af8cfa124a9d0d3ab04e932d646d872a981332d474893a118114eb613b93ab8e56236c4244cb5a756396c228845308aa30241a4833d068638ac74a8e9907e2068422281f324ae0c1a604c45308aa302465a8451199e319416381511d1d4eae9a293b91d2209fc74e93af1812114c75a93ab1c564eb401c93b519a21c2418e887310da209c473813f0e56061c1f283f11d294ee6228845306620cbc31993b7801a47c29dad3a1069a3a429d5ceb508a2114c9a9804b27563a448f883410cc63a549d3d3a707e54ebe9da8eb50cb2195c9d753b5a76a193c13d53b59cb6196c2b38e9ca75f396c13f8e9ca75b1144229811302320cbc74853a58dfe0c22604c453276a0fc41df93af1cb64eb49d287910356165c7588dad05761284604875302e24dfc43dc87b0af54ed69d28e95276216749d653b1a7620f241e78b1aa7632bc41e58c02a75f4eb49d2822b043a4ec4932866d1c5647c40208dad0f124ebc74a53b1a75a114c9d893b38b3a0fc29d8d3a5275638ac9d6822b0fb208743f38e950f26198c8f880411b5a4ebe0d6818b15e20f2458d53ada74a114c11a83f31d2a0f341e88c02a7573ad4229804b23e2198c75893a7046a0fcc3b88e94a74f1f6422987e727521e4a9d2d3a11d22114c9d38e5b067a0d2c74a93a51d694e9e9d08e9108a64e9c75a834d068238ac74a93a9834a0fc29d3d3a11d22114c9328e2b067e3a549d2c78907e54e8e02088dca74311442298331065e4d4c3198717001a38ac8f88eb506c2396a9cfc45308aa4e7603182a0a73721dc4435399a73214c428b8ac6a7332b4c28d8d72a65f1c7c9975397806e09ba9cac0b90472077a9c9c80725c94e4639a874525094e3e3a7816b0af54e36067824b04014e2e0e387a90b854e2607680ef00494e1e0dc81b7270b020c0408024a707200498453818ec60ef29bfc75302e20e829bec12b00490c8e8f5802506460ee29bdc5550b1548f605082632479360e2978d82a6f314bc28b8bd0a4ab08f40d985cb24aa18629bbc3d302d21d441d053758306162a9b9c24303214dc612185f2825f1d3c3b9412b825e04ac119536f84024a240dc82daa6db11440dd8232a6af01e499c531f8bf64c7c9ab80249b07145c6c1536b8de203f4285536986ea4caa9b2c40926ca117297bc247058e10ac3cb81b525ee4d9e2049365910222229b1c0a1266f1af416c5259a4b2) (ReplayFast.packedGroup 6 0x7fa7bdc1870316021c6d44f5980fe18946f28f591ee3331472f4f5980fe1894737836d1bca3c447ac845108a60cdc08993e51cfa1c1c7c9807f27ca189473e870706da379478883391cde3d64a008e2708a2114c19b800d0226006c01c8f7b242e168c2a088b310523dc27bdce791ef6226426892209ef700e44128f718282072c06d4f59a7ca39f4383833908c219043198f711cbe3dec7c9872d11ce22a42a085a3249639e435a8f589f27133c27984ed1d0239e404d86b50b4a15048fa84b69ef74f9473e870706720004a068e271ef63e069f388989ef719043198e7d0e0e0ce42308473099e1cb447380451ee2397c3f082251eb21ad473c80a31b5a170c0fa80da9eb30aa412c88d50cea3a14796c6ff0dad3c469f2845108a60cbc9a98331001a006c38b8f1108a211140fc85729e233a2473e8e6f1c4e00e43828e6b06be1f843ec87c30e5a13cc47580db104e072c90f46259d1e18949568e209d1f1144229871706ee0cc2312c375255a18946fa8dc786d24ee21bac45108a60dd49a946258c4a0dbc9e04625843a08946fc81fb077e1c9422887d90fce4f6c70d87930ee22ed21b6c07f06da194432b8f451cde490c6ff436d80fe4f94228845306da194c6e38717066e0cc41bb8379022639f43128e269b8f3a2471092431f25189601c86530c461894154825908a2114c38b83370662005419c837306ee39ac7428de5198a397c6e38823115214fc2a085750b46485c73c809b101201749d78e749b8f05040eb85631d010db61888e6f27920ddc7a5407f86220aa403f865b0cb237fc9e48f4b06720db41b98379198a3be478a8e3d1d820aac01b8f8105be4e5c42588270282075c2b18f3e80ff01fc7964db5801a006c06b48198026035a149c03d1d1d01fe9fb829300fe507c6f0407f855236d415580ff27ee00ec7ac835504ea212c424881911b601fc7888f7b055200ec07f82ab06aa09d4425881900fe226c4138dc708e53e060898f809b8f133c1aa803b02164f9422884531b8e376c08d871702820cdc0e592b7801a006c06d4f7ba7ca042c9ee8dc69e230aa401d82ab06aa09d4425884911b6209c9f284531c36383c08d813f030e3c447108707256e1caa788c18708a61e1447d4db5a7ee00ec1498f5927ca50746da8e0f1bc237d4a1194191c4136d601d93e5283e3c446da8f7b284612946e34f7ba83250526dac4a51b693c46a0f803b27ca11442298f7b1e06046ca118f110e2e0cc419c837304ea3bd442588270282075c2b18f069ef700ec9f2941928423dec7c9942386c2506ea0d8274a843114c0d5879107ed507e08584a51b495076a0b93db1c35506622884530e2e0db4198541785520ab422a810b06121bfc6e953f785264f9418882a91bfe3ce471e803727ee3cb4a0c941b04ea0ab4a0b541b8e0e4fa2a0cc0ff06224fdc01b82a927923d2c1b68ef9055609d4425881900fe505e0858dba80ff014c0c5807ea7ef0ce4748c36127910a4e7ac93e50552114422991db28024d4c382864106720dac1b88e911e8a37fc79c8f4b1df23c547b8846705563b0416f82711086212c424881911b637046dd802d05264f3e22a86ff06190a4e1548053109e03fc03f8293279e0aa412c845108a631dc63f93ed85220b2c46a42938552115414983cb18bd3a46229845126a60dac19c82a908aa00ec74888ed109a09d415593f724fa37d2748c45308a24d4c19c94010e0a476c748872d1c413a46229845126a60ce4a0086330e0a18ec8ed8e910ed21cb43548f929ee3114422a93ec9d234f9422991db007611449a983392802190438282a90fc2089474882ab04ea212c44d84730e56133c2b285c31f1a492c26b8f70a82b12946ed4e9188a611449a9836b0672500438283110e563a429fbc2a905560ab46da53f38ee21caa7acc4a31eb14f76383872ca79b1f042b9521789da36b27accdff095236ec6e0c45524f90e362d284b68553370415484f1071a4e7c92b8f2c9d3337fc1708ec085533d641c682a9242e01cc9fb8e98a42f3d641c682a927e64f741c64f59871a4e7c90b8dd3242e0e34154849f1eb138266f693cd1c11504e22a8308a7ef485c9fb838ca8231da41fb4e9188a63c448ed8ed49b830e347488dc0a81f1e143514f818236114422993e5066e1c5c7c0540d8232046c73193e51cf949c62d087070ed21caa799c093012a3b049e68f3290bb1ad442e9270a8170f4c1f28c76a813002413e5407a80e19543298e6ea80f3d1432d8e849e5b11541834e999e5a12846dd4dc1871a3a646e054058de61b5aa01c62f0c721b5aa00c45108a64ffe0928336a7fb483c0c653fb8fb21f9c9fcc7430f254ec69d88bfea7eb1dc411a4dc1a7ea37049fbc49b0552129c7ac4dc185524fe49fb8dc0a7f34e7c6e953f789324fd61548f2d27ea3d129d3c453274d4f2622884531e964f2476e53f589424f729f9c499094e37029f6c0a105b94fae04980c0a7bb4e7c6dd4dc1a73e37029e6c45108aa1b1c05682dca52300b41a588c89d330e3474c845508a618bc15152179d220e3275ac00908f53a6674c838c9d631ad425a4ead8ed20fd476a4e9988a6115474c4bc58b4a2f1274cce9908f53aa632c834b04e93a8e30480eb04293a7608c8349242d3a6600482a09d2b204c425456d8fc208942ae856d0b850aa622984550d12))) (q (q (ReplayFast.packedGroup 6 0x19fc33e8ff100ba40f2731c6a70d5a18ec33c8335081e1df272fc2e1200a393e35e8df09c7319f42484d0b85ca342a719c11b03aa16949e385411152206a717d21f0a8222a44114e2182363f6c7ef809503aa16942a088b3115a208445088c1017e12cc28f85d289ef13dc27c84911fb1386e2498fc091631c1c35786b51f6e0b6c1fd840b1f720d2c08f831f197222c44394e158f8213847e34e0f86ba0b9413b4e098d7a1f049c582da9be3102c16d4de186be074c90f4dd38f3a16fa6e0c6bd0dad36c617b93369a1b1d8432648598caa09dc139834906aa0abc807901f1fe20e8c42c863b054d342e1ad81d3243209da65bc6bb0991300636384ca9737200c3f741a983520674119487187460a9a42cc33906aa0ccc1d1901e8f0f20a409f46218eca4dd22b7c03b04ed0db6019802d1f490b361548453055e0ab41f883f303421e1c6e942919be20a441a182cc86374a3c239429185220b363df8df88523196c01d8d0b04ee210c425886d1136157c2b784731c1e3854387811f09ae0c7c1fe8e0880af015c03f82cd0076196c42c829106da37c46f08df91a160d2408c82771096209c18d814086db18841b68343069238e21b6c6210cb600ec1b68e39196e0464421884b1152209c44d814108e615542b18f1f1a1a3c8a1b6c6210cb600ec1548453196e210c42588a9104e226c239874906da0e744388119028204fc0c393c31b6121c6154845108aa331471783fd1801188632d803b1c663b641ad8cb71096209c70d81d70ac63ba21b6c21d044a0db2148c65b0076087411283970c4221c41488ed91de232dc4258849104e236c5cd836d86da17f40ff4b9b97364f747724b9b9db238cc5cd81d70aa23ba25cdce33043a08940a18b9b173e15440ff4b9b830e114c1e58ead0e5d0a4632d803b08c211445cd8e551e52046465b884310962134413889b028211cc0eb8f8d052217bc2918cda8523072c1b683fd05223b425cdc7090cb600ec9f48cb690e3188432d803b1be237e46858e2104ee1c249f44859859a015c03f88590f7e21c46f88de117363882438c7bf072a18846e0884911b6212c413865b007611442298871088a072c0a081430232061c7788ed519a61da43974e1b8282046c2aa8ee49b83196c01d8cb69b6315542b18f031e0e34362e68cb890b3015c03f88591be237845cd87bf1c412e6e38483490552115472f82af274a386a42cc057059a196c01d807f05521efc31088710f82216477484a31dda50846d882ad04ea212c44d84dd08e521663df88590f823e3432d803b05521374239889d109a09d41568dc090e3115425193a51c9d216638482a908aa2e6c72f46219a1a38cc1b08ef0859b015c03f8edd1bfe38f4166834905521efc7a587091cbe0abc1568f451b76042c9e742cd9dba0aa471e8e63073a3be408c8349006e3c5473a8cb70c42188c6628ec105be0ff49cb831f050a21c442c82cc9ceb3b7471e8119069200dc4258827027e061c22983f107ee1d0c1cb4e638552115473182ad24fa36ea731c037069204647318f4b0aaa158c79c8f3f0e1e0c7443988270282075c3df8f149cc719643848275063a21b44214e5f806e19649f482749c4f205c4434dc19b82376a6d6c23b2679365e37f92469a1b0d2c1a48e549973047c38785408637075c3de8e1485230aa412c845108aa0c6c2168cb905220a3c42088090d5e024416e4d0b85be4f446f64cb78552115413a8b9b855e505c1834b158f221a8a19dc89111f1015e03f8e631cde379419d8057162a342c7138e6b068a0aa4228845308aa331472f83fd196e2e6c6674d0b80fe39bc6f2833b00ae2c547338e631a1639ac1a393c51d11342e22880571cd601fc7318e6f1bca0cec58a8cc51cbe0ff42298ccf05521154600ccb717370a146004b159cc62c547138f711cce0e147448657067239ac73a83fd0e121896312831e962b04cc3a48396917b090422f41df8fea1dcc47c889108bd025e3fa845e80af01fc7318e6f0676399c6f2845100ae025c9e58e26812f015c0ef88eb0f7e3a24384834d012d077e41381df0f7e3a220efc451117a072c222405786fa0dfc02b8e26812f195c39640579d121c2432b803902320ce421384611bca365c15484470e5a331447388eb11da397c436882711360c7418f8141027e11cc0b48401046e015c40b883509ba077a02bc259012e015c003436d88a2114c6678cd1085a2e6a19dce6305520e746f287e1044a0db431186571d12331472f833b1a1a2c546858e270abe39f42b7811f1f263a042e1831d1b5a21cc73c88b11b5316942a04d0b823200e409f926f06392c566628e5f05520e742288453030e0f9458a8d0b058e31da19dc33f0676389a686ccc51cbe34341fe87bf1cd534362288453199e1d0c686436d9cc60db46f28e271b520cee228833906764f2c7354da99c4e36a473ac11f0aae39f26d4ce271b5215ac7444da985520e74384831d0c4b21b4473872c86db398c154839d1bca046401c833f06da39f49e08625027e208c436831d0e12155474446259bca062c6d4803d1ef6019424b8e7486db0cfc01c811905520e74387831d10e622c444d854108e6168c26784d11b5a39e203fc45108a601fc1b686251cde37947888f591d120de438b8373066e003400d93b901a64f0608584a51b514ee610e82250f7a) (ReplayFast.packedGroup 6 0x184472f8e639ae614646c54e5f8c1e1844710c52f0a2e35d270dc7f908b12d7e305860f0c222d4c5ae8e1b0a3a2d7a70dc6d30c22183c5a9860d16b621645a48e15895a3dba704c1270a9d205640a8e1e9be3183c3068113023604647098df30e42153a6f5c46f24bd376e03192929bb319a41bd827a9b4b010494b4b1586c209d2458ce07259e37aa457c6692655216e334838726552166306861110831aec26248158c1e184425384991b46381c316c065091d18963a7816b0fea0f9422f888b105e22dc47981910af612843ba44838f52071c211448180de4c12168c43f25310a363ff922a82df0464384834d027e49bc18f40e7842e4b0a059c335066e0eec1f483eb0b4101360248043009e0134006800b0a7211dc073870701660a347d9811b05a20ce40b7835f1faa15847ef81d509020cd438f84831fb6132426585a30b86150410b91d7115a230493084e1150a14c42e94483809e010c0268fb30ac23f7c38380270956136c71044819fbe14e4205938b1f9e132c7ed85a50d6a15048fa838c85a3013c021804d1f66046c3838477004e002c1688fdb0996168c2a088b31052487c0ea85e31fbd0b460278043009a3ecc01384b710b10a36073870704ae1964146836105a20b8445742d185a2009c24080e7051a0d8405987070092010c026800b102a120c413921f0c5a0b6c20585612565120e32c862485a3009c24080e70cb20a341b080b30e0e010c005848305c20b4440ac3610cb21c1c0ea81410d5b209c312c8eb0e5913de1fd82da85a30b4431682db07f61892241c65906c2095c38388ae88f3017414a42d18ac2402a146c48101ce1964059870708ee11e4021804f009a009c005828d02de120c17282e11f7a3edc70a86d705b60b6437f843f05ee3f247da82af18090a3624080e70cb202cc383847700860134013800b05a20a347dd83570907120c13b428d8016013402180b305a2120407386590e0e11dc23c8027001e00340048469051a09cc241c843115215042d184cb1f861694241428d9b4e369427b864d0e3e21c41468fb489ef0b4432c870708ce20542658fc30d5a0ce427b46ad8ce218ec6d38da504ae0cd419983fb074e0e8c42e8fb51f6e0abc20b8fc90cf21df43f787030d59205632c87070a72168c2a088b3109a09dc19c835d102a1f047de448181ce1964059847708f2010c0268027001a002c0048539023e046c7dc82d11082210c13b827306720d741ab8fbd1f76120426587c1102920fe35386a90dca1df240ad38b066a0cbc31d83a31f6a0abc7e487910d511206168865904ee0d747de82570e0e119c7e187c11f8e37642d288a3102a22c4408883f0a7619c42ba849309023f02420c11b009a010c07380b310820d5c7dd835d1f7a0ce48fc800b023e3ee46d38da508ee11e400685390f821ee47e38dd91f861324265938b066a18ec997885b0dca2c547e44dd98b4a22c41c6485b899213fc24e8fc090831c1c32c802700160134021811b023e3ee416884f784ee212446d86590e590b4617282e11f7a37c47db40b381ce11e4021804f009a009c00686af0d7602cc08f811b1f723ecc7e182d1108647e41c684838ac23f1a168c6591b4e3694320863909ee0ce41ae8357066a0ccc7de8fbb0816103c1d18fb71f6a0b84139828d855e3f2435486a70df61df2059c0e70d76190435787070086013c0268027001a002423380b31f663f0c12b8659012a120c42184f7067205bc1ae8357066a0ccc7de8fbb07f6102c1d18fb71f6a0b84168827310ba216c1468812890718e4357846711522354404853f0aea120c70d44f784ee0b8435e8fb68167039c35d86390d5e1c1c021804f001202cc7ed80951bb622b445084d509ee12d2059c0e70cb202cc1a6825d0e0e2104457d3e911a5210607380b3069a0b8435d8043004e1af47fe84b70c5b158480040b38086013c0138dd91c121964685862d109a02cc46982e10d7a3fda316ce090cb2013c0218dd90d5e1c1c23388b3108214fc24080090c7215d424983610d76010c0139035096e397a059c0271c1219641b0804f00863764357870708ce20a4426921f027e234c13a81d505c202cc00388af27ce18b2457c6390086002414688af1cc61af47f988711fc9398e3e0901a915f1c1c0218027001222bc29f85750906124c72fc5612071382602780430d761abc3838fdb1bb622b44508859071b025426d838c9bb7010c02785410b4a21626ecc25704b61af47e748598ac23f7a0b7c16f06960d347d9416f9f720d847e840e78086398c822804f1fc6095c0268fcb023637646ee847708f2009c007800d0016002423484670a721aec26585a31bb6215c4548541197214f431586230e0a403c685864d205a382472f900501260b44167880907f6039c73a816f066a414419c88591096209c0a081cf039a08544418e789bb7002c021804f1fc601347e5811b08f2009c006800910863a041a4835b201e40b472f8dda9d03208c0a081d51d01398e021804d1f96009c73184b71d03158482744b7812a046c0ea84db0b4a050441191f9115212dc73ec62b0a8139e6386870f080d398e26a8009001a009c0218479009a3f2c0278fe300160d24807835b205a397c6ed80951096207c06181d50f82413a6edc355203e0d6c8168349201e0ce46ed8ddf10b2414437f8e629ceb)) (q (ReplayFast.packedGroup 6 0x3a470f855b1ede15542b585631efe394c7c5811b0072135c2d284b708e6188c32d85411d0e22cc13c8829067204fa25bc1270aaa3dfc2b18f8b0ad6394c01c811b113a20a409d81d70f7e3c9a093c1271f1615940938f8b0aa2394c0938f8b0ac23d242ad8f6f1efe046c26881271f1615847a480391f2e488444e88290f8204fc1af8f26824f03a470f896f024e3d243339214824f25bc2e3855b1ede049c305860d08e2135c25b815b02aa15646768ba10b9633aa2acc5591f2d25be2e38f9701d2387c09384cf09e23d2432b84b702b609e4743803b08e6226446d896f0ab31564772496f9d9e3bbc58793dd1efd12de7a48f970c1e1834729857300724884237925f113a3bbc4148119069a04fa074c0e9096e15547bf44b78ac6159c2b58f8b0ab63dbc2d281270162089c9868f49006a02542328ae70c1e18343088e5303aa046c4b78bcd0276208c23f88091eba014424740e9896e03a47c54ae989b211ca2acc35706a62ba2074c5651f2e183c3068e5300623b54776846f24be15640748eef1e9204643c392209ddb3e5c7298ed500623dfc08d85611e92488444e8829027e0ce41b092391d0d3ba608d8359027d3b562ad84d51edd12de76a84b69dcb06947874ed5806200d47728e52896f3e5c25b85691daa155c7bf4ed59f2e3d2432b8b21112a22a48fc855b1ede136c04a812715ce1c1c2d284b30a8232e40898eef02b6069470a847f1eb93856116860f0fca1844967848d077618ec19944b78ab63dbc307860d1ca6075470a8f4908d23074743865906c212dc0a18f7f104e497c4758eef1d9f1c243964e1583aa156c7b784db11d24884777889d161e20a47bf811b02752f56239931b0add1e1e3c3889c964718343088b1f815a1b1c2664b198e2e0cd2574cf2710b63a1a2adc85909ce3d2424b8ae91eb903a6307860d24be156c777834d1ca5039607280e910112c4646d8726824f2c442b281269623394c09387bd0f823e5c793835f1f2e049c2b085511e923dfc01c865702361c1c5ea48dd843e089c457827903f90a06336927a824f237414081271bb23a1a093c2810f7e049c7298e151f16182c7cb8361163e2c92587c60f0c1a37aa574c60f0c1a1844246848f0c72004c266412785021efc70a8ae9115e3a1c7c5860d1f2e2c3c70f8045242e05947b78127024a3dfc77785a506962c8a587ce1505022ba44578e871f16182c58c8b0f0b962c94588826915fd2c3e3068b23161e09a457e4b1995c22b7c1a582e11dde3b3c205844495d3385476a8ae91dde0a040f98e1f0882109c70a88dd077e2c641a587bf1f2d2c66305860d164a2c8c58c8b1b160a06d43cb87fb048e0b849b3845a95d30a040f98e1f088238547c58125066a1c14319871726563e5c743865900662ba43b4872711d6226c5908ee58ad23d22590c4e308e52ba61fc88dc85030a043ef87d70ad61f0a140ce150fbe1f5c3e18b211e4e3e2c305860f043e089c30686111ca607fc0eb835b068a2bac57489331d0e3bbc2e4925f15ca3dfc36685a505023dbc00584cc9c2b23743ef87d71c2a39d63a487c29c2b0ce41b387bf06fa0dec7778f971ca63a1c08c87090cb200dc5eac6ad027d2c7e306861116462c7c2e48b1d0da6147459348dd8c161f5c3f288dd16c31e4c5afc60f0b41237646e874916412d7610f8227167f110c0b081fe96433e2c305821f044e18345928b230b962b842b587bf03fd23767878f8b1642237474383550ad6394a46ecf0f067219b493d8e1f11ba394c0ea873d15da0f7456e4b2186723c3c10f822716423c9c100834f04f23a1a590c44106723c3c11687e50e7a1d1439a8cd31c2a0ee40a6833495cf182c307860d16be3c3c5ea8b5b16ba39d47c585cb15ce2cfc39e874916422d8270ac21f044e394c0fe927b1c292cfe3ef87d70c1e1f943c987c316c2110c590cb2107b22cfa73acbd516be1f5c305860f0fca158c5ebc7930b412f565af8bd517ae39d473cc8591edd39d673a8f0f0c1e1ef43e08f971e4e0d4c2b285611e92134477292ad073233a25ebcbd509de3d245eb8e791dcb08c4307821f0c2204440408ed9891e397e24b8f5c99e703ac9964bd789e62f56305860f0c1a3e2c5eb8d8519e62f542e68e5f1ac138561aa8e8699e72f5c113930d1dca183c306860b1b0a18446b98d61098e38525ebc21f16be2f5c7298f0f044e3b6498681ff088633cc772c0cf1cf133ce7c5860f0c1a18442638f6f19e61d142b3927b1e923a1c26b835519d133ce308860f1f2e0d64679851119d13b665af8bd72556394c7c5860f1cf2397c42c8f6f1db2042c70f4ed989b607545e14e5f8da6397a67ecdeb0ae533ee020828097af3e2c787860f0c1a05540ad8cfd19f63b647cb873d17ae172c6c483dd188d2f5e5eb83dd16ed33ee307860d19f6172c5d14cfd82b63c3c305860f19fa15ac7cb8ed986ae3b564578e869d5b00ec01c8e8725b6394a5afcb5f1cf3182c308860f27312d7e73c8b5f0462087c7568ed183560442756c10b09e2375c2528f489cf3182c30786111cf2358428b8d549d131fec91f8e8181d61b7c92c4e798c16183c3088e790a4635ca73cc8591ede182c307860d095a14446c24e758c16183c3088e7515a62afc2888ac69ceb183c3088e750a3e14ac6aa4e758c16183c3088d730a2a358272fc60b0c1e) (q (ReplayFast.packedGroup 6 0x67c7bd811b0cea3a5c0c3813f104e23ac7c98ead1f2f159c251885c9f27187c31493f29ef73dec01b8ba09f1b068c7ae4f7b8d1a385401c8c1d10b93dc633a86730ce208b43f283b91ee2067c7bd8ea51f1a00ac9508dc29f1b19d43398f7b1d4a08b43f283b90ce24a847b8819f0ce619d474b8f7b1dc204646d78f8b831619cc33a861f0c52129c09f885d104e159c4758f7fa7e63ab27bdc6711e913dc633a86731edf3d740d184a91b5f183c3088dc3259e36ba7aec56b0d1a1f5c305860f0fca2f5a7acc16d06720d5c74b8f491d4a0e8c9d44f498c1e18442464e978c1e184477f92cf1d2d3ca615d92909163183c30888b086570cac1f84f2787460dac1f84f23855e0aec6d74ba18c1e18445d04f1f81420b6240ac8151c053c462b5816c9e1f068408592749e0f042c0d580849e07199c02493d29de3183430880a309993bbe306861109d2131a776c3d71dcb063476cd2b108b53b4e02393be9c2b02cc6be92ad1bc502ce30686110166156435d84cd00163a9c42c84e71c293a9e94b8e289bb71c1c9f9455981d202cc591885909ce156417084a31d89156607484a30c1a02cc30886bb099a024442c84e7006603a432a8e411d4e207c42582730ab20abc6df8ddb1d413a9e26780330182182c308851b0a62329272fc12502c92e962398ba5018539760938e768ab3195491340b3816615942ac4e2d8d7a0b6a70fc39d1d41385607484a31ce635f60259296974319d43398b919cba4b3c73b4b4b848e1fec939845e8ab302cc07485590ac21264720476b835616822acc0b31c861564720866709de1c9e30786111d6a123a2acc55901d102ce059816c8ab3390c09384a71b4d067e30786110cea19cc71692cf1c8505b6074849d1c86049c2548da6816715a472f8b9101d2155c05984610ca600d4271816d033e3d947ba870708e622542ac88d504ae097473d8e1f1dc5156630786110cea19cc75392cf1ea1067e271803501d2194c04a819f094e15620cfc4e3006a0e340cf84728ab303a432985571b96049c2398f53112a47e427c84b482db397c5c880b301d2155c0b684a71b96049c24c8f5282db397c5c880b301d205b42ac84a71b8915665c8816d1cbe02cc074812709323d420b6ce5f172202cc271803501d2194c23988951152213c315862701621f5c305860f043e089c3f286b50b4a2f342a08003022605b47698ef31c3e3a342538ddf007e068c2d0879306d63b540b28eb704020abc14b840b07360cba0b6c62b1722397c05984e3006a03a43298473112a22a42d285410a7605b48fc80950966226446d876b0e4e1dc42ac81a5094e36da3b5c0b10c1a01cc0d187270ed61dc427a8b4b031e13e441588b50af51566305860f0ab102ce074860b0c1e3cdc7a780b30ed21dc477e81a50b41217630786110cea19cc0a4cea1259e3cc2059cf4f0aae3cf42d2870701d2194426d80950fae1f940a487931afa3cc425086731b7e3b54750825900ba02cc76f8ba100663b6473940b39daa3a8412c803f034a0254058821f044e04941b5816503960804059863310ba0cbc70a92f3006639ca42ec46507f6102c995885c9c2b0e6c04692f301fe39cc05f82af1036213c14b40b3824a0dac750825908ca08b4305860f0fca02cc1fd840b114a21767628e7305c221726bec1a50aae3cf42d28095016208b4305860f043e089c3f2860d0c224b3c246848f1d4218bc31d800900a2005403282591b7e00a415a8ba11dbe0dac05981650402499c2058beb1ce60b847624ba188ca2f3408f8ba08293182c307860d0c2235f46c485a108fe056c0a481a51e6208d477e8e1506823b7a76cc03f23ed3b5601f81a11d9f018c0454ead8c1e184475b92cf1ec13826307860d1c1139e609283349cbf03a42b484a31e85394e6e881271ead387e33493689baf183c30886750ce62f4e75792cf1ead2e46074856b1c9a391c26d809517a62e442ae8e410ca600d4590889d1042375c0614b919c9a02c410f822703fa392c2d2860d1722375e0ec87bf1c7532e632a803304ed2f4e2b586650f7e38ec17182e51c6238a413d86bd0cca1f7c113837708424f5c16d4bcd8b4a32e2545c717024a0de419a456f8cb615ba2adc6bb099903a65458f490ab603a40c3860b0c1e15ac72985a10f123c3c0c58dd7179a019472f4bcd8c1e2a2c7a486111db12a2e2b3855a8d5b1c1c356921e8ab72a2c7a4855b099e21642688f6e9517156c2678a8b1c3e135473c4a8b8ab6133c3068611098e3dbc26985611f15156e2ad8f49151615847c585531efe13c43068611098e3dbc2d2860d0c22355c30585171acd2a2e2ad8f491516049c7ae8e1f0c1e087c113860d0c2215842a985691f163dfc72981fd03aa3ab47b785a5179a11fc5e94ead8c1a184427384c50c624f82743c60d0c2213e42d28bcc9517156c7a48dd70ac23e2c70f82310c16087c11386110ad2394c0fe81d502220404543851715152e86408880e8ab7156c5d08ead1e1d2e8607481870fae182c30787e5077e2f5a5afc4eb10b1016602c880895cf061c4b7c60b16bd156e7cb865708e6226446d860f0c1a156c7bf846f24be3bbc38485571ca60d34396455b9f2e195c239870701d2226446d8657030e182c30787270ab31da42d044b780ca1e32093c60f0c2218b2074c12701d2159c7a440e9824e) (ReplayFast.packedGroup 6 0x153a749c037243209d273ecde703aa3a0a715c66d071209ea6d7c8b511e12e86336838304f52e461aa8274916319b41c191f090f723543578ef090bb0bdc16a46738b4a39f41c6464b893a02122acc4e710b10b3e2898c42831319b425b4085810a194475686530ace0522042c0851b5e1a340c485591c2a00ac30786110c9619bc02786731d5a15842a98fb510ba062c74b887b259e3abc43882cf06f647c243dcf57201621c61af900490bb192c0c4855904fe192c2a98fb508d219cc75688710d1a06242ac8e151d2602146d7802b067204fc411882710da22a4475853f0e561dc474b836910ba0c740b8887a8ce7159c325c149010a129c6d745598c1e18445c841898d1a06240b685590aae3ed22acc68d031202cc458816d010a36bc016865504ae067c23385591d5a1c1c3258ea50ce623544218ff31e522e8442e863b1eb119ce3578ef11dde3d42325c1890d1a02cc45880851b5e129c0a4866709e21c9a2acc1891f25052630786110291062674980851b5e00b415d86550c1e18442ac82751086212443688a911b638ac9dd86731d2e0624967864b10ba21ec7da84a70aa63cc243dc70f063a14fc9bf875310f5192e308860f259e02146d783a30c96129c79885671d5a21c43964e93823604647498fb50e422172339cea508d602146d782bb005a195413a884911b6182c3078e2b27763a5c0c385a10ed21e2475688710e5515661b0835b1d5a1efc167c60f0c223a6a042c1270ce602143df8f1a810b049c167862f010a22c42ac84b71ced1566167863b0d1a19542ac4085824e3a940318673059e18ec31c862f0d1a00f4920810b1cee021432a81871d4a3c4409180371d260d6c76382df24fd15662ac8e931a1700dc6854e938c1e1834089811b0a9e3ed2339c2cf0c7a3ab443881270ce521c6307860d0e0e1c247da925f10b919ce3398e7704ae3a947568651059e18ec31c819f0d1a21c474980b302da22c47048ef11f6a3d4423388d51ddf1ad40918ec69d2719cc73b8ead0ca200dc1b08e931d2e1dc415c93a09d273a940318ead0ce639dc438886d06c23fc41508651059e18e40cf82f71d8e3a4c3148f309d2700dc12b860d0c22118446a86b51ea23bc426288b1099e0b84239931b11a521c6328884311ce21c46edc03719f70d8413a869b0e5521c647388431d4a1944167863b0d1a05b44388ba104ea00ec798862927e63a5a5d0c34b06ae217474b83a323c121c634680b3116205b475282b91e1e3a5a339c2cf0c5e12de020827c859f1a3425b8ea500c60b3c42e8b0f1e923ed474b86731cee38540208cfb1d5a0d643b88871183a3cc2438c7070236194c01c872b11d6022c41392228ce70b3c42e8f491d2e12dc752868d0ce63a4c1ab8f7102d919ce167885d1e923a5c15c865504ae2c3c7da8467096e067c3eb87e50d1a21c47638ba11e62376c4588eef1ea21ad4339816d0ae23ab43c987710e0e08d446a837110863c6c16f82709bb712dc5d08f31059e21747a48e97057219545878fb5006609d442488db0ace376c7564ba1859e21747a48e970572195425b803b04ea212c44d8ba111622ba45908f5116be3d5a5d0c03b0caa12dc306861108e6133c2638ba090e30b3c42e8f491d2e0ae432a84b71d4a018c130868d10e202cc0b688b1007e0494050802508d23cc401d82751096226c2398b23174313447a84871896e19cc2518f308ce70b3c42e8b0f1f6a3d2474b84b70ce6159c3838eac8ce711a415c8655006e09d442488db1086095c5878fb508ce3a94130819f11aa1abc333864d0e2e3dfa167c4b71d4a018c11687e506220b3c1dc82a689ef21b412e88d5063e1abc27b42cf896e3a9495092df059e3f4473b462b8356022a30fcc530a2e3112167c61f006e0d2432a82ed1d4a19cc45882f71d8e0b8404982771086215c43682cf0c563fc2339c03d1d4a018c783461f9d4a1a34059816d1e1e22c20cfc68d0ce219d4339819f0c3e36bc25b88711c2a05b45d08f6f10ba0d2c7b84f6f8d1a19c433a86730c3e36bc25b887102da3d247b74f718ad63ab27a4c4b71f1521c633a86730c3e36bc0cf83390ce23a947498ba125e64e8c3198ead06b20d3474b887110b93a4e1a4835510ba3dc474b48719d4a0e8c199801510e1217630786111d25187e30f84a710b9187e33986750c3e3a5c7cb819f0d1a0d5c1ac8fb88c3f1a346eb86711e9219cc33a861f1f2f159c756461f833e19cc1af836120162e820cfc6730cea19c4346819f094621747a48ea50c5236bc30f8dd78ad205b2314c1ab00863b3a30fc6730cea3e5c756861f0c5200ac6eb8ba127d23fca6ebc6730cea128c42e85531f6a19d4339819f094621743388f4920163e5c756861f200a15846eb500b9e360dec13f500583ae1ab27f9c2bb04e93fc61cd83a31dc2046418e4fd19d4a06ac0208ece9f7338545d04f8b9d4a3dc603188709ebb00dc09f4e9b9e364b3c74d4e939dc24b3c749419f8cea19cc74b8f71161e067c6d78f5d00563ed408d8f8a9f6b183c3088eab259e3d4a7aecf5d1f271a347884f5d8cea19cc74b87d70fca1a3475687930ee208d47c9816d02b63d727c9c7d70fca1a343c9819f0c16183c09992ab0b41067e3eb860b0c1e1f94346819f17ae067c7c6c60b0c1e1cf42d04f7b807a022a0cfcf71161e19cc0938f531f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2eea772c16b1dc9522e0b28572a91329142878a52a6fb1fac3f487e300e2162c237937ca21b027c04e8232952f443454b85111529521e54e8517152d5216096840d065d1b0636082d8a90702a41194147a3d2051c012548183c2036aa3fc32105a208841dc53f3a7e61682a3ec0090026036a6a3cd470a46145c69d4d479a8e143c69f547b9462289c2888a2aa8f30f942e79244a8ef17dc9c9547582ce0ef2975d2eb0c314ff69fe8774a8e701840c254718a321494673546f86de512aa26c7370fba1f5427987c2a88f1794a2653a382d21d449d146eb8dd61bbc3f1846f288e4a1413083bca8db218c5f0546b850a4dfaa34c6790d4d519e00b8490828f051c0d6542987ae08d25c3c7492851270e237846b0c42270a59acb87170610b463346e18fd61f743f487e30dc22cd4131826528c12e1e21b8429170d51961dc83b702fe49429e7c1c305b120ee9e7883aa8c351841de546389221882a30c2210849517e2a384bb0b7d51760228164a8b7098413283b6a8b31f743ea87c30bf2515e35b86d68dd31bb4374545586521082a29c011003e036aa28c5f525c9513e1eb8ee4a89b151c92c4ee584823b92a25c7dd0fc61514a24c7390e453b9609b84371dc9511e132846f0e421932a22c939127619324e4c9c713921932982c3cd2609510e896849b2255510634a869b17dd50fe2f385c4a4ab02f492a543d814a0b6291fc169247d4bae46680bd106e4baa885c16b221550ee440883ca873145c61a5433a8661682a1bd437194a143c64e54378a46145c64b54358aa6162a861d0c3237a12748da54338a861882a18c5eb261d49ce20582d6a277060c1de510d8c2614ac939417182e215e2858c7f318ad401680290b122760d341b0910ca85f125c895542d84963e2aa15d229032150a62fe87c2a84f14e4a12c1330ae515ee0b5857aa8470c84168542186420b4411083bca83f05a41cf52eb847a10cc97550b5826e20b22bdc47f0e9e15ea858d0052169402e80590b0905b08dc416818ca24b129c2509124a83b00ec23954198a32351aa0bc75107a61dd267cccf903193b661208137086e3b640c75415825a08caa06c5190a5e32929fbc5430b413bbe31b86351ddd4fce2ab858aa41f06449078772a7d3060c1dd53e7807609d29edc51b19ed11e633b8478a41b48349bf53d7825a4e9a423c03327d6211c13953d38a2230f2104c7910d55064e2058394831f064c104818ea79f21e41cf53c78b4215442c553c598620f3460d53c38fea442a98bc3e7168544be5808c310796306a885c241262d42c689790b1069a442a9e0c0610b154efe03792509a93352428b8d4ea73301ac9cc52118ea2484495048f18fea09044784adb959a2b6c2888ac2a777116c19dc33b0ee94ee681e9051093240ca9d4c06d0b0a124a9d3c40d06694e8e417887911e60e7c0c6834d0ee54e7e005801301154da69b48c7d078232529cdc3d717c54e661d482a6a6ef027c0f280daa397002c8e548f1a6ee4e6c22d43a191e223e443b88910742082422d537588220b6a9b4c3c707b231da9b3c75326bb11fc2bd5357831a083c0ed533d82420592922d2c7248a224a996c12b0a9d4c460ad8398a60b1d443ba4e3980ca38e2981c24b03f54bce0328490a5df1c2408c831e8187050400280c2a5b7046476352c38ca24fca148c07f05212ba601c8ae89d3b00dc74e52a1847e4d5a482d39f1209240e22a8902a43319e490c4f97825a3e5a4a8c23d12a13fce32a8ff2a523042c9ae4b91806e2e421c2c03515d10a36228828c859b0e141664de180623782590c03516413a8e2278ea29f6b0e047da4f6f8eca3dba947c43926050db601d836c91c717a4988425b84b6238a469c25711a5224e3fd8892a4ff01048f9527d8266385290ec0f32439479e30691e69d67192c759527b893a128c8925275837610925eac65b17a949ce61a851f187549be32f87852575499633c867b0fdd497e33093e0955f179492f439f8ea20e7a2efc5df155d497e2a19259837a170a564cac90a62146c6bc4ac995b2145c5644fe386aa0d647f1523f80fa0f3c9b9522b8c7a18d435151bfa37e12a424e9036a37f46fc24f9048a44f01b42475223844208640fe51f7a3ee488c28d85331afd488e8fb8acb0a322b6a35fc6bf0999486635b865d0c9947de298852f0a2e2b328f0c681092147460348232a36747448d98ac10a3635628d9c5310a2e2af2818d0310a6214bc2918ac2a06340c456d8525158140c629985271ad540be12580ef04653f467f8902f1fa21274818502fa05e3fc62528ff0a05f3f4481750c5893e44b2861c4970946470281dc6750529402e805834b0692438a805d0c306c24602802d00523120d84862500586960d248744ff18952127c8d94fd18946125c81d4fb985520abc1558f0a9f6b49949338663274d0a461488dfe9f2f089c1128f93a65e0cd27c5c61101e608ca7bfc24103193dc6130846b0d12494a7b7c55526e925462e58618929f253c4a8864c9eb3135c2d28bcd0baa230445646e98dd219327a4c61d042e086c2e287dd23f93ca605585b709952f5601d8bd49e1f028416d4f07849e24049c2860d25dd3bc612580cf24c13bbe8f481ac825f1fcc09746ad806e0d843564ec78e120c72756c361069a39926d4c11b1b513a6e08d81191dcd3a5e307860d0e2a) (ReplayFast.packedGroup 6 0x42ba2c0d0970b0242ba84bc7dd0fc6162c11085c28dd71bbc37892f303561f743f487d5120a4e641f594d30b42512c3754bbb8f821f549728bba912f230444b4bbb8d6e1b5c327825b0dde1bc4979837d08861f0433c950303560ce43f182cf298e2eec8948769212e430e861872f11d6226c2399221007600d48295129a992168284bc4dd09be428424c9096a15f03c43f587e9021e04ac11980ab0b7607225ddcbbb20de42bc0ea8bd0a0c313448305059a0b20b8c875511d85ca0b7c83482af20e9437e8d89155055e448a85dd14f223a0abc8d3400583aa050400280bea15f42bc85d82af21bd41be837905f055e42525ddd15722520abc8dd42cfa7a62eec29482ceaa07042c12d5501814613b406d54e387c62da212dc6f904b551261b483bca2bb094c9304c23836606c46114d27a8920f241f18d269fdb3fb4a7182bb055a4572a7fc6830545344e68983cf1681345668a83cf168553f68a29011055a4442a7dc5610f85305657b8c2707963052a7ccc3f184e0f3460a54f797c62bbc1f28bf0a9eb0bec18453d3988a4f4c6294bbb9876147461a4bb197622eeaa76cb7d0a9710e45f7425b8a96096c129830901e20442a73cc2f16f610e45f65459849e0442a24cd5107a2344a39bcc2f18320f3462a425b8a96531c12d8679296a512436a86b706121bbc37880f10222093c39b8fcd0c3d1cde12f92cb0e6e1932a24c67928ae19a47e683090de2187a6a7c07d0321096e6a786d504b61d24a2c4d4f84b619e42a587dd28ae18bc33383090de203c417d80e70222108c129824b29463f44246858f23a6353a12dd4c70cf21adc2a5833906f60d9c1be91cd29da4c7436a830905da1bbc37882fb2892133c07f8fd109ce187ca7a94f704b63f6424e8fe084b7539c12d8f9ca9ef3fec24e9002a9eb127c254915b055a431230fc61f29e71464a78c52f1885512623591e1091a005c2be94490c993e9e7d384991f5d53be253849b238118961208624a9db152c33c94570cce0c2407886f10c5e0d9ca6387e3296604441de824f07ee3f44a75c58f09193ac604d8eb099272ecc649506985ca0b7c8344f9f85be3e7a826d2d1196d3fb67f68fdf055e4132a74d065055a41c2821d4e71f36215e1718fce9037199ca2b425ba7d6206c40f88571096096c65c9042a467017491954e79f3a0b847f24f9d9f3a0abc7d754e5a0ca0ad482c54e3a26e0ad487c54e1a3d24afa7f7cfef07ed44ce57b8c3f07ca309a87bd133056a43daa6fc3e307a231da8a6c3991fdf0e8c1cb4fe7a892537a7e6d14d1fce3f847e682b31fa53f9e7f382b905563fba7f3cfe7203945368a682bd05620adc87d514da29a43bc15a9118a29b0aec156914ca9bf4a1418454dd8d064942a6dc68305fe49427f3c2af1fcd2bae1fb8aea9a9f2ecc6a74fe5a0060abc7f254d9a9b240ac7ea82af1fd15366a6c9121056a43c2a6cc2ad0576454a33cc67929af197435354d58aa2534e1fb86210b41534629789ca9b5b10b46d653c5a78a315aa66d4cd299f148c2978a46a99b29042928a6aa9972fb49578be2a9930fdc1b3913aa89b146461a454ba89a13c437c86d506121bbc3538fd10df2513418486f10dde152c246544d970e1be435b86d728fa199c32e944d0de247847e8544d8df20c222a5c6ef27521bc406680cf0daa043423591e1002e0054942854b087e5132a63c2ff0611531634d86991add530e86f84a51f915306a6082b5057643aaa60d105055a4502a5cd4b91ff2128c80154b9895252e2a51d4a32056128c81054a389524f6625291a6a5d70994a514d2d81260b849ec4bbb9a5a2eea6a7cd4f177a08f49754aeb9b220e5251ccaeb1471321664285250a5e34fa5e8cbd10a4a14645e04bd19792143c5e84d2d9a5a10cc6484dad836236b2975d2eb1aa552360ad8d16884710fc2115435a86a1682a37c4a3093a465251cca3929194baea4792ea990310b421c8c809a5310cc6944c878e9e4eea5d9cc87172a10ac5d95419801e007406d4d499a9214bca0c47378e6e1684a379458a97f19544234a6792f2172c5334e3380620b8471954498fba1f8ca2454bd8ff2117aa5dc7c30aca0e625c3c4430fba1f545c3537d9a4a0f2c5b35099893642622a5c6b70fd61f743f49389022208cc27684f3018e07242df857d0a964df4341864ca97312948b752eb9a82324c5de94b925d634baa5ccd410b9e2ef2642cd410a46353a5d8cc85176210ac5c954b789e6044237ac7f90de952d63ea87e327f123963fc86f511ca4c02643c439085a321a642c439085a3212423c2e1108d4f3e95e93cf253152ce10c82290221505669a82c719912bae51c824104762baa6c8d415066d360e6c18d910a323602057c221045202bc8f454b18a2e2aa2a57c05d052d52b60b08202a95702e42e69088a95317bc3e154a78a2a35faa52c7dd0faa17bc73a5175a19245d41a49110a947505401254a1807a021a9abc237026e4d5aa4fc3250e455276100856503f55226a4485170a4628f2a4dc52f0a322d529d3c7eb0fd21f8c1de8233274e50563f587e902525052a4cc3131a31525e3fa845aa92b1a0424a54938e2e0ccaa48c0f30a0d523e3f987f51a9d4eee3fa93baa39f03bc0384a39848e08f41218ae293e31a042464947928e473c11a83e51281251e4f88a3907be251aa46cb41046e)) (q (ReplayFast.packedGroup 6 0x9c26f847281ab19747a3849d1e5e12a46de80d50c5e30242be8f3b0b22193c7008065052639c401987070c0a181c29d88b3115221344738cfb09634a9471f42938082022a06ac62f1812164497980651b3218dc31a80d5294203cc062824b24b903563178c090afa3cec97993a91b32180406a86070e0e181429d88ad114218c430484cf09da3cd49008f1f09621ad476140d5821600f406a8293034e4432084c1091f15395e38386050c0e14ea711c09f221a065408494a09bbb094c0434d9f804a042409040498092395c7a640498092367c30084a50946125c26f84dd09a237747ca8f5f1c463e3c7b9867d1c7213fc60492170b0616d43db87ee9caf199c02484cf242a158471184e11f1d22ae33393e0914f027405191fc8a7b0ae45c84537812a12ca024d4bb1cae01247a68039094a128c24b8ddd1f2a3d7c33e8065181215f47c1853d10222264239864f0cb63a2c02086a90b2e022a024d4bb1cae53d46ee84a9093e3e547af867d29a6002402484931c4615f40808f830a7a198430486031156229c29b86f30b1e1a8aa7ad4bb1cae010ca6954f383aa174a29ec6050c0e046c29e54d38c12181430186671e0611ec71184ef09ce3e3c7b981d5012a174c25991f9117d531e13c816101b552eea5d94d3298e3772a6ac1f32a01534e24b92a51ebd531e25294bb8ad23d3291ac70f063920ee3729235266d045608b8115023220eaa5ac0630111510e229875b0fdd30060568c00a75b01bc9d653598eb21e4a8b7c8070dca187410d850aa2db45b48b784a11ff144969ac912528854eb63448490a6b33f847eb84991fb1104e20993588e3b19649d647198e3a1c643f754a58eba1fbc38e858aa91f0d8474954738cfe0a9a389c7130e221fbaa2fc7a128bd51be3cf8424a8cf05340af80f4a897052c0ae80f485eb03ac17a54478eae1d54326407787c201da787c6bd1e1d50c640192d30eaa1cc43c9541f8e9e1dd29f9c3ef0d554dce1f69312a6b708a428552b191164a0a03bc07726e64ac494147c7847e4d6a36fc7c708bd16ae1f292828af31b7c22786051116223c44388b71d46235c2d58578a58b49fc08843898da603cc962921d0712019437291fd0d92475c94993e984964c0c3e081fca7a7007426552c582160e2607986e523fa4874308824b02223bc41c486110dca4f4c90b87ff1e061b3c96243898fce1a1435d91d7249608cc1c491e6a7a71ffc3cd87ef0f3a492a9e2c26905d54b168f380b12482015c2af81f3258916260fe80b100ad0e262c4806d09250a061c48280912f225c2ea4ed987ae3b62068c15d01a2080a9e0c48d13e24efe34287eea6cb499435153618d2a3032993c26106054c0699383bca5d701a424752e3848a11728e1d1c3239216948e352e182ee06b28f0c4810605474e34a8774a37718fca3351a385b60c0a350c06501110cee19d845e84231cf43c9420b8d421a7c929420788560b1c3fc86dd040e0bcc105821126c9081e43388651102221c204820726013a06740885e8287192c074413d8cb6046c9de40018286000409e4d9789ce365a104c6ff0411468633e86a68efb197431c86b90efa1a9274ace9504dd2cc61f083c91661467e1278153270e07ea8abd46f2336125c8ce46ad8cb21ab2211c79f084545563f8948e9fe70f4ca0f4e33805a3fca6c8c7a1288d34763ce94309a1f1d949f44b878d124efa41fc44126c11d1e308883e875f11541d7472180ca4f02341c7490731160637886e506110a96a7c8581054a350a2c0c3c907c63472152c3d11a1d096e2c08679296a096c3ea87e30e42043c37c830925c60a94a6386f126261a0c6c183e31a911a0ea7993c486031a6c6c142a58fba1fa43ea87e3273e453c47d85a128fe4fa40c18b870d060a9496f83010b16150c0e446798dee19e2390c25b1b4a1adc2c087eb0fd21f543f194b52a061c84127819b0106068c040914b020e1be418494f529b64b9411986f126261d1c8aa86d7099e13d42b38399072a154c21f8d910e0a187c88b8d830d364594842911921a24684719919ea2ab11b405592eb0e920e523a3c6330e8e0e641ca843f1b211c862c094b504b61f8c390866700864f84045931d0aa60194030858b0b411c8612d8581296a36943ea8107021e1be4a6383090dde1bc497992e10e41452e3e08aeb8f7a0e62390c7e30e9216848ab93e9087e1f04390929300c24fca390c3950ae61c845755133a266452c8aa8d42a2970f8c1f38b3a8c331fcc30c5117a296468c1579116a2af1f743ea94baa2ab0f845a8514f801a005404545818df2160284bc2c110aa222a640cc8b171732045c54bd1a12e474c5e885171ab544a600780170115430e03291e0a15f448484582e122d116063a4825b1b4a160284bd1d317a235aa5ddc52518a516063ee87d50b021f0c2b083090b0252943ee87d50b021f0c2fc8bba9fcf125c25191a89777096c0d586f10fba1f542c087c30dde4bcc33c95030d6e1b5c32794c7170e0ce4a6a85650ed23f9c5dd8c849fcf0b3c85d90c317a3474c291850f1afd2eeea1b843917a1160612d81ab06ce160423486670086022c2a980171fcd16062c083088dd7064495884568d7f018ca6e4581887e096c0d5939f06fa0d9c22187c12a061f8c37786f125e62eec98e86d50dd644a41f584f50d7e16042b9854928e6) (q (ReplayFast.packedGroup 6 0x160c2c28487090a528435181090b7a1bf22bfc57f0b721bf436b44cd9146181430186070f1636142608a5b0b623584258846d00820354266852715a62044326867d1f1213742708f47115b485470e48118c7649246c88c09092651f4073478b808216c445184b10f1611b406a87cd0c0a083430385250a4e200430e92e5042e09441268ad515a2249c55c8a7d24922a242cc916f0982193456b867d07ca3e2440881d727751e2e3e6820d0f96181c69e85990b3635943c58b48914716c425886090c0e35542edc6070c0618246b985250a4e35d49c98ac68b63182430386030b6212ec4568d730bb616646bb45db896201044518f890b6212ec30388ad0c12180c6b98d450bb6166c7be8b530aa60f947a384a5197d228e30386030c1216c425d88ad1ae603542cc86070c12180c6b98601114522b62c688ad0b6212ec30486030b1e3602456c5b10b1a010430184bb0c1216445aa85371885228e9c188010f3a087436993648b6312c4262858d0b6120463e6820d04261f2c9fe478b87ca0cea30dcf5b092e3d1a2edc0410092395c40884e709da22647a38e1d0cae2c822d8c6050c0616c425884c5008216442e8cb630c0618146c78c4d0a6f01f429b45b781e6142a2d8c4b10b1e131602086050c0e180c6c28d4d098a361c9c9880715a218741288b5b0b6216646c445b187ca01e465f44c58c0e18143018d850a664c7456844b18c0a181c30184b1098a16c42f68d848b63182430386030bb612ec6b9453787ce32fa262c4b10c12181430384c5099a17646af8d710a4a149c6c3921d15a1133630486070c0635846b985250a4e362c90e8ad2898b12c430286070c0613146b085d91abd1316258846d0082035430486010c0e180c26285b10b6a16dc26685d91ae6296c28084ff0a4e2b4c29b861b1efa17442928d8a8ba3181c3018a5b01aa18042e894471735174602080490b4215847a38e8b0ba1186e33e93a90466093c2d094472409174625286ff1ba914de02087d909ca158460485d11b311396300867d0d0a36743f744cd8c72130424644c589621814303852715a21aec30386050c1235c43018d850082035492584cb22ba006c9f08c09254a18ec33e854f11463d1a258c46d0082035430286010c061aec2f188ad099a12c426284cb00160074053847b1e8e366429b84e50a16230430d8d670a4a36343d786fc89cb181430086030faa1f7437293650b26359c2928d8c8963139445680411e8e178c06a86090c0a180c258858d1af236342998ad901e6364a258c8ad09ca178c35d846d0b1a01047a380d50c1218143018a631af214dc372878b0cfa1a7c2c884b08f17180c3028a630c9a366430286010c06313435485970f161e445b1932f1df6227c1e78d22899b22b42f186bb0082035411180ab099613342728f471b261b9428584850b1e1aa26c9d1a128d2142a456c5510bc61aec6cf88ad01561334111822101aa230c28584851b25367e30185e30c36181410d86091af208642a888c30a16121435d80d51b2715942c786a9114532fe3e6820d04261f2c90948c38fc613fc2c548ad8aa222b2460c5850a0208ca456c0490bc61aec27586050c06492c26580a7115a384426f858d1acd22b632b8e571022226445684df006a11ca456c6011b2a08cc2c284971c09228e02080491efa394472b88111132488426784df24963872450c4a51ba917462528d928a6f19ec3ae864c89634d6c9e3409d85ee2e1a020c8a10ba2012430286070c0612c427684a3093a12a47978dbd08d600f403280411e7615f465f862d0c7e1a048fe80f3013a021c012859b0a923612020c4a91b7a12740208f2e8963174445084b109ea133c02484a31c023cd429b88a31022395c2a88f3a8963128c02485d11142380424e8f2f0962174e2548dbc896313ac7a08d99099e181430188c31e76395c45688c10ba6075425848c380ca181430086070c0615f465f862d0c7612ec2808d850a9e04ac2cd800d1bb922862e884cf09e213bc27380490c0a180c2b48553114222b472b8e111eee3d8c724853703aa228c46185d29143182430286070c0622847118e0b0966367c0488def266e38b490093071af216346b84e239182228430286030a6e3da4a798e449bb71aec3264dc986f609e2654c2c71951368637c87ee9b3f1824302809b0d6a1132686c6e50a11231e36b86e50ffe1e743f7875d1a1918ae0d582928ba3128c24e80d50952367c7978dbd00ca012432880411e7615442ab8cbf1e8238fc3448e9f0ba23bec315853d1b4a39c2315c3590ee2194442488db0e5d174602486050c0606ac1498e71006e0d8415788c9109a231c2e884e11ef63802020c0650e0e395c45488e700824a9471f88b30c563bea459c3592585010672b88a911ce22cc42687070ca200fc0208e3f1bb639c26cfc47b242a4f846d0804d1b3d035633380d49b3f154c6e44cfb80ca022a350c0430d41193e02294d48a77011406b45378c12181429b40d5809218dc31a86310c9e18bc30286010c0e197406a84a50946125c6ea8d9d1eb64bcc9d48065181215f47be87070a76204444c8e8b19f603cc76184732442009c01a8e511c3a388c6cf4ec39b3a133c26f84dd09a238747c48f6d021216dc9254e8b8c0e1c1c302853b116620a40c381a30356394478680391dd133eea5080871c3a) (ReplayFast.packedGroup 6 0x15742ed84d51ed5176e26788588abb38643388f6b16463b2404985ed1e8615747bc84670bb519c670c8465012a17b47a185db8ce213942ed46718066048c12b880d103a040406041238246182618f8f428bdb183c30884a7093603a42668f568bb715c472641238ace048c76482e109ee38622e9c03d021652d227bc5d3063f183c3088497094a3d5c3168dd082473e44281865916463dac2f685db06c2048c70c8095063e3d0c7c08384863f1af41b0803709ca2c8c7b584650a06196412b822d0c1e1f9430884f7108609d43048eaf259e23fc17b8db11eae102c18f801310e60a8440983b900aa18a46e84609855e0aac07482091e1113de5918f6b08ca21b4404831f11fe3abc02e80531ca50c7e1fd840b063e3baa091cf910bb60d8427285ed16463dac23285030cb202843048eeb024621b427b831f0ce21c541fd885d1d5d048e0508361006e1964411884304ea1ccc35781231d5d1cce32c8361006e210c13a88230c12028411687e50c7218c43578eaf05ee4b7c1518dd107720aec074879125751abe01b84e5055a374491292908c1302841b0803716463dac23285030cb2095c587840b1ef20b6c16a86af0c720bdc757871511aa208c421921f04ea072c15686088e2b183c3088677091a3d5a335d2d927b9176e2f68e4d0d7a176c074865d0dfe1b5c3358b230ddf15a427a46a38cb2506a335c0a103e613c49488f43094a37422edc68d0166176c70c4609a52237422f6c7df0fae1f0a2edc4a30ba73c0c7a144e58236046427245d181d215b6157864a8a071c2438384e59dd62c3c7bc42138f7a1efc844420d96022df409b8c0c81ab1d04399864c8093115437787ee8083035402480410e4a1f34304820d04261f2c303858d0b36159c2cc8d771a8a2d4c1f2920f00e622842e984cd8cfa12320e2c5dd241507060e281c081ab13342e886070c0618240248d7300821c943e6820d04261f2c9d680d50afa160c2b185910b1e2d546c084e50ba601cc90783bf07a6343c68f44e58c1218143018d7914a62944300867d09621a8c2e182250df9133630180490c12181c6b985910c06012430486071ae6010439287cd041a084c3e58b55099a36042b38f6f11421e2c68f44cd8c06012430486070b1e35ca06ac5670081012602087b5115a139445180410c0a180c0248a6301aa133424287350bb5133630286031146012427280410e4a1f3410682130f963dbc69184cd0e721ccc2c88d011b1e2d8c1e385671142483a266c8a309ca01243028603099a03545318a6500821ba4285822901e62b642938d67097a19343b0937a899b0104335865f0bd9035645186030c0a01245318a6509ca01042e884cd01aa141438a86e8899b010439a88a300921744301860514c6299437486030092228c30284e5090a298c532804123fa03cc56c85270a66359c6c686650999012627285030a860122281c4e5114612ec2b682230a064d2c3d0456d8f3a139430085430b86088411288c30fde160c28544e59146010430286010c0e180c6c28a5d14b6230439a879d0e8a1ba468484c10c9a249c285868509ca1fbc251856d1b31249e3018607114601043028d851182231e3ce82230aaa170a460c8a30c06181c30285e31b09228e45188ad8ac60102451c58d0c3a094497280410e4a1f34302820d04261f2c30388a315a235345ad859900f222b46c448a38c3a085c45148ad87ca483a451c0410aaa482a450c4a5093e3cba2e9c5d311423d1a3d0c0f3045e08a430087ef114611ac24280410c061e8433284b09147162c2dc85048f432904293892a8ba7128c2e9478b87a6483a30dc6ed090a142a2f6c61b0946127479745db88da19946ed45d18cca01022e0c10b09e907060e080248b63092c930457f87a6484229bd3d30c991336365864c898b1aec26540d58a0a141c3f182290b1501262df85c10fba341a020c4c5009218243038603008203546b985430bc6374a06ac0d50b22163c02484c500824fdc26691fd0446178c2e044cd808213149fb80490fba178c2df4041898a010430286070c0636142c8858f0ba103563038603098a01243048d73240233343028d850082035426691fd0a0a03cc07b80fb15a6124c29386390cfa35842f093071a720b746548ecc899b181c3018a5b0c1235cc3028d8514ba1f7437286e91b16151c29285bf0bc23582262c5990b1a012426285d90c0a181c26685ed1abd133630386050c1235c429285271b0e343456844c58b1a181430384cd098a357c29285271b0e4e4c56844cd809213349408f48899b163402086090c0e35dc6a285db1aaa166c5a983e5197e01e498e8ac689631e843d2864c82131b948fe4049899a163426685b10962010430180491f1214dc7a384dd021114de02485b10082035445686090c0616c4258804100923e242708d590c0a359c2608a411b3a133423680d50c02231a024c4cd0b62180c0248041021316442c78b4d1ada14dc61d4049899a16c425880d50092180408484dd09c21e2c9ef8d990d76485c2bf8f3b1cae22a447380a30ae60114a638e711022193c78b48118cb20d749ee478b88da18047008d950f15042626685b1096211b406a86011b3604243c5c47b0016003c35d8cb7118e132a084c4b11b3613342d880d50c023d0426f8e170d76485c92785910b1e125c2528f551b9e)))) (q (q (ReplayFast.packedGroup 6 0x2a463728504951309240a981fe8327064c1cc4a7d84924db21a3c20303910d161a2835d06850d161a290b7068e42a21a2c34506be443a53ac7b70f5e1fba531c4eb23f9296e4d783ba936f0c841fc49b38afa15ca4d7c6850eca3022108c7fd042126ae34287591811136627184d91ecd25f628b8d0492971b94861494987ae0f1460949278d6e1ae43f748d587be300a469c75302d650ac66e48c382d60644914857691831a143ac8494915b07cca2e40c1812a0302451c0f301da1322450ca93079a2a4244dc0f3021121761e88cd0906b20d4546807d14e920d603d807915dd1b1e3b2913a8d87198c93345b58d8616d426540ad815a1b1c16c481d904e0002409c34b06ba0d84860434386860d241ad917a868743741a190c6901b1d6c9b947cd8e9e474a3e5c63b0c661aa23d0c4ef24bd1e2e30793308e834cbc19b47398e0e046c96b473385fa4942396c40d066d1ca632c8e0e8e2b092c0ff46af8cb62c82311c11b1a160d6c3118e2e8cdf08842104325864a0fe2304c7a328a90b5616a80a5290517b616391008bb71bb4604455d944e28940124447929625240124401880250a45a8440187b20f9458e418f831e09049a7411f823e48d21c5c4d509be449a1bcc7e30d7e0eea1bad1a7093a4692148c2911bc90dae1b5907d09a242021b5c4df09aa465a18ec55b09e90c6632d865523350b361f19316851f2dac1f08d52851718e431886a4850f18fc31b86a484ef18bc249427184c64c9a137c75b077108be99d81fa823b013c337847a80ff0abc74e405380a639bc2298375045e047403f8f33006609dc71e826f1dba4f241b0871518c909be1548453069209bc1388c6484ef014c737807f00663ccc117811d06ea0aa4228845326a63b74137827118ca0d2c19e8f4b1df20b345ef427184b20c641898285051e26bc74a426f88a6115462c831318b501fe117811d06ea014c2288dff00fe015c6628edd1d820ff49e58f14845f0dd402987e10fb20874112845308aa08bc2ed8f151bfe015c0f98cc50bda3b041638b990aba1f0479f85c50c3a33042e58cc2823b0ce41ba80531cde3664154844708a611541378edd0516316c63b82771bfe015c66281331d820ff420082ef1e2a0df41c581f31df23d2c5c282ab0cb21c2411d827103b6210c41a886d102e047418e42778672014c737845500660a1c13b93a5280d0a1e1378edd050e046471e860908a60a2c1378edd06ea014c73782a907fa3c541be8ef905562f7a143c84300a639bc0198f3308a60a2c4d9845518b60aa412c8809050e2f7a145c26f1dba0dd40298e6f0552115418c839d1df20dac78a837d06fe38f402b8f4b006e3ccc4698843051626ac142897c85170aa412c845510120a3c1458bda86d71abc1ba426f86720dd40298e6f05520964228845308aa4f8c03f8f390066119c3968e3d06d60dc4a0083791df23c5438286411e960aac16b865904de3b04421884911b61ccc39493ed18bd1ca61e687288e670ce42298c77085a2e14394815328162c1a396c45306721c545ef80531cde0aa422a872c8e2b014c73782a908aa1c54396c2af06121bfc7a2471588a611449f18f3908ce014c73782a900fe00cc799811b04b21154137884310120a3c5ed437580a639bc154825908a2114c22a83750e2a38f402b80371e66176c62e89b7050a0a3c396833904de210c404811902363b749f18f388e5b014c38a80570bb638f4737845118ce0d24748471586ea0aa422884550bda31741428be08bdb0aa4228822f0bb63c546ff807f03e63b74222839d06fa3be21bac05308a2114c63a85db00fe015c1ba8edc8bb7014c73780b127a23a621bac45308a231d41178f1500a639bc154837506fa3be41558c1086eb114c2288c75045e3c540298e6f199e0d2c3df8f4a845f014c73782df0c11014e0298edd0552176c77c839d045e1144229837518222f7c16386088bb74ab40298edd1f6a38f42ed837b1e2a08bc10e82251bfe07ec0e985ed0d5f0ff4304d3d11d8117b6154845108a62dbc1428ba68bb711541838c8904f2495a029c0531b8e3be2117c5ed045e371c76e422f8bb60aa4228822f043a115430486af17ed182638a85ed055208bc10e845506260c1c3048f45056a2fe45f98bdb06f610ac78a4715855208bc10e845308aa2fd4357c2b5060e3d14304d243258917b6154845308aa3be40298edd073a2fd41bac2a905620acc6dd927f1e89014e154845108a64f8c03f8e8f06ea3ce47998f4b1c7a119c08d803106b2014c2edcda51b75014e12c805303164bc22e8c37d00ad15766ff864f00ad15660bb84530fde4c4c1de83e90a0710647cb44f7809647ca18fcda50221048e18f8f430246307474144e584b248ca091c4f70c1218442728dd10246140c2e88e391eae15647b5860b0c2213e437f8ca50a5e329a281c55d1e86140c32c85671f21140e70c855d1e86176c2b385031f21176e2b48e4c8a07140c091803304e6212446d83610e59157670c80330246196c139884b11360e147b585db08e513962728f6b0bda15647a144e58aba3e4432c8e1909ca17441568eaf0cfe1abc2f68f428d5f1984338c6ff0d4d139604a84650ce200cc091825704e617b4421884b1e86202440f84e51c9a02cc33081010182133c91b455d8aba19c6307861100a601545e9455d9c32) (ReplayFast.packedGroup 6 0xf161e783c5130d116e3ed87c2873f0904a5e41dda0d2416206fc0df073e24c40ee8a59144e14cc53841dd81be0e7c49881dd0a3e29ba0eec0df073e24c40ee895b16d629a400c801108d611b42f7858d14c2021c03c847f17f240d21cfc0df269229bc06f846b08da524452c851d0a2229c43698a4883bb037c2cd8c5f14dd037e06f839f03ba116c2c8846d0a62145c29789291496226c52f445b8c6a18f43548447803211a4008846b18b90e7e06f858d073e303c51389290a36292a1cfc59b24564d1c00c8469002211ac1298c7483bb037c235846f164629743108591141a255c1e981dd073e2c8453686dd088e25dc22d883111ee1dd434b89a088b716444ab823708d611bc3108a0d02d211a40c88073197d111e5068b6b14ca18145e98b230c8e008c3b989fd066620fc50f879706261f3c43e8ff2873f0e7c1208514873f11b444d8a5307a605a45b58a650c0a2f4c1cf830513ca03ac40b81b3036a25dc2ae8a1e873f2c8c443839f143e111c4bb877313fa1454214845a888f14542169496873f191c31a86430c7a0e7c4bb8b9b0a290e7e2fe84410e2907762c8895708d611bc3108a0d07a605a45b58a65125a08fc0ee882b254107764968bcd0c0a2f4c43b8817117a0e7c0da8311107e287a06fc0df0b360774223892d0b3615ec2998a6c8af71b4c5688a44888f077429885230a5e248c369892e83bb037c2cd846b08da5244a4486d303ba084e28b852f14ad0776529851914d9037e10988cf01be25042bd895703ba008c00c801f002211ac2368ad72922111c4a686d30a3a25620eecb6b12a624cc29a88cd106e08f42e581b30e92008c00c801f08d20044237890d107a0774099852b174e15ca41ec6470c6a190c31e8ca88af7037c0118019003e00442f78ad3088e4d24293890c8a6b1fcc4a840df919e2dac234846f02d614d43a4883d12e608dc06f882b119615ec2b98133133a06322bdcb6b0b8e17bc30c8a6481bf2dac467883d12e608dc29a816b0c0e21dc45a80df0af6293c28689e1089e205c0d781b11436508c1688a0906220f4c1cf49119152239c9ee40df907a037c5b5846b08da15ec2838a4e917b25dc5e9892d03662f3440b483d907a20bc4458bf50a2a1fd445e483d97ee14d40b588cf0c0e246c28a89110e92191c31a864308d218f4237844907ca3dfc09985730b8e17bc2fc8977125a29140d98bcd107a20dc4e4939492372fdc29a874902d61d3c31a864308d211bc5fa85150fea09047bf81330ae617bc2fc8b6f14a6246c4a3c3050dad246e4f2857908bd14d610988cf12ca1d3c0b582370a6a27f440085ef18ce4b943928515128e246c3fa8079241d14d6235846d0a6a246ca4889f70a3a14444f948cf84261dcc97e89fd119e246c29ac52b0a6a27ce4f986d31401233e97e89fd08d611b4a4889f7173214444f947738bfa11a4237874915a9084e3b98ca50426233c4ab8c5908d211b436984f512b2033c29a890c98b31dcc46789570046006400f8011088e2b5e2958511121a2dbc4a648cfa5fa084e3b98ca515ae254c19c80230032007c234801108de059449985730e4a233c4ab8c59127610ec569844728a617341094ad3803211a4008846b263a2b4c0438cbfa4563f4262cc6470c6a190c31e94450046006400f8011017a02dc223931d1219233e56b895306721fcc4a888cf11e604bc62c8936995302dca224ca58ee6191c01180190c6a007c321863d002217f42f785f90bc624cc4ab844712a61fcca22843b24a91dce0b583df0e9e14543fa82411dca116c3b9934c8e2b1ffc00f80110f3e06ec3e1856b0da6080c38a80d68ee70f7c41788f3031a0d7c3b9445b84821fd41ef846908de116c776888b111e04cc47988d10ee61c942b985c70bfa17bc963897698eb021c7e84c67804611a4008846f25fa17bca454911846e08fc4884c5f88d611b429885171262524452c4c5d81163f4262dc16b1efd3166609895b07ba2502609c3db07ce08d2608c46908d63f42568ca2715a12c8e235846f0e9e1d445914bf988d611bc81c85a5206d2f3607180e1179926761f3899c97ef184c2ba85a097eb0f9428a4bf388d211ac0858fd097a71124227881313c91b7636d86dd179b294c28689e4974f17e42234b9ba92e272621c89c896c713cc06d44d7844e1fba18dc03b0cb6135c18d8bcc96b7196c9f34a318eb60eda1c2c1bb0839026632d838480b3026402c4a2b86660e6c14b4999933211fc4cb466f86420edc1da87db0cdd247e33b94ae8abb007c32182d910c5145648f8a310a2a008c00c801f00222dbc5158b6316b615725cccb99003e11a42ff80cf06392e662f38ad696df11ac236949096d7178c56b4b63923e133ca3d491fa6921456409830d00320044011801f0a2a1b4c2ae4515923e289c28a8a2a946b17649c94a2788d611b45484813902628c42868a2b144e2d6c5b1830514692d8e31a864328092d6e369851d1469204e9a48a268687204c1a14b5587560a9a5a9d4e5057653a2591ca0d0c422972590cb2114de1fdc5384b218fe21fcc5364ad99f463e7c7cd4ad788da11bc6e94ad18a5614545294a278a1a28ac568891f0a2a289a56ac1610ae52b463698ad095a74cfc00f8469002211b406984f495a3247c51a850d0a4228aa286c6f108d611b407e850c957311ac23686e50a19)) (q (ReplayFast.packedGroup 6 0x285444788870d1e1a440da8797110a21fc46b9315247610243858eb10d6a4ca23c0c63d083e04bc311851914a1107620f812f0c46109c20e87810a3a271c2158a1c8c7b107c535812f0c46145c52a4213825e107c46688f7042618f444692af14d5223611d812f01e209c436c869911c918f620f812f0c4625b44ba851d12f1084e09780f104e21b6420f863d04b6084c1ea86f59c36223446f86990de923de20f812f0c46233e5148a330a3a28ba31eca6714d5107e097863d083e03c413887d526152336213841d119626e44b484331421232e465895f085a26d2465c42b0872259a45ec245297921f6132826104c6088411193008f0326f42158a14883f04bc31e8781061d10761328263083a107c11187dd04e11e0613082630dce201c181821b261118f609786230c7a1e042878527124921a612f826110632d4c7ce8f9a902708a418147818c8a18dc4a3463d825e18dc3228947025e18f449046fd8c6e191436b463d8c46146c51d462381fa1bc4138412f825e0c222e0c7c1272504be008883713ae26a44ea86490c6e191431f812f13c61fec29585111232276444d83890a6e25840c880bd0b8104be09788370f82275c9c98527123104be3c089a913aa0074007881312c208ec43480b101a650645b19501263a20c431189e313be18f442f879d0dfa222c4478889287e16fc25c88f3107221840d7854313d20bac0ed89dd06c204ba434c81312c21e044d4825f0c6e191441b89d70dae02f437f905d0f9e260241bc6d30611188e1328645279e2754409862290630994322931d13c64f3c4ea881312c2172c31147cf84c21f3c83682af2115204e18392fd13c60c24369838913ae14444ec47cf84c2098c170913f055e45a23c0c9a913aa10ac21a89d30c86273a3bbc79d0f851bf64ea826107ae0f641e0893d13d220344e846dd84ca097c323c15b072906460e381908c7b273c3a4931d13c6172c4ef879d0b8e1f0c2e388010ffe278c4f385cf0c7a275a321c26504c610fc95e463d8f3a1f5428e89d90c6b12ec684462393a62584216931d255e278a2e0c9d713c625844e985cf1b59082e008820b0df915ee39e85fd08860584a5683eb255a12e496683968a2b004407380cb26751436008810b233d11be2be848088db507c6d7938e88d71ddc3c087ee88d312044d79312888f1d5c34543c580860222109c96313f6172c4fc419184ca098c3d4842481bf074c311401f83061d949e340198032408425091a68033126c24c902a8023037c0c380110032022c31a863d003e1bcc3538c1081bf037c0c883c50db90646297801e8047092ca4e401f842614342238019003e004428a864308d6487418286470046283428b8a068047064414280228323279428b89da8047008c0c889e48047008c234846d169652242e385c10af5064601180df08d611bc52982f510d220bc43c937f14ba165c3ac858b12ae059c12081908c8f037c00c80110b3e022c2bd42138c8e24bc3e780df0426167c53647cf8c8e24bc00f8a0f088e008c06f895902d21454109824114da06442c98b6f1056297c52b88b526cd191e2238011003203fc321c0890af7008c06f846908d63f443c8887c8a1b111c4d2850d122a146c51389968a1b11ac90e899701be006423480110a1a022c7e8879110611436235921d132e037c2cf85171341111e06f859d003e111c323850d106e006431e82a7060a1f3c321846b243a15ea3e7c02308d211ac8a4849b228d191e06f879108d211ac7f8464380fa24fc14289428af7037c2c78998888f15ec3238936803f037c00f83c50f22111a2bdc07d00f2245200fc3c5003e14364d289590046006431a84690c7a0044235808b0d4e01f42bd9012803f0f1400f80df0c861574964850d254e11ac2378621102622f403e864780f62432321d2a708d611bc31080230c8e18d4321863d04522ae440988cb129e24344a6807b0f9d232e03e88bd804611a4235887da026125c80a4813a54e008c2358937122a2664409401f878a007c235921d00460064008893b138625fc4df808b00fa1f3a00fc0df0eb6200c235846f0c420f1400f88778dfe1e4a41bc02308d211ac2529194803f004400c808b259611ac90e802301be007c32184690f0a0c1416c92c91f9a26648928bf322c60b8483f4831804611ac236901509f2405a409c07920291f3e23f90148af7405424c901c8047037c2ce857b0046037c36ec59912ad15ee2bd85170a46289c3698a3c8af715ec18786350c7a1a9c1098515077e037c4d083d5079227f4506875b107915ee31a863d0d4e037c00c8469002211ac2cf8c5c842711ac236949104250f162ce80de80471f3c36e83bf01be191c011863d10620cd41e2875b0af6204ca32457b8af620c641b88310de60efc06f86350c7a1d6c353883c9063145441883e1134120c62358831030e14541f089a5243a145c94a4837906e145241ec7fd27f120de1e583e1131520c600f86dd0c8620c416e80190022061c043846908d620dc4c78915130625fc03c82c71ff6125c7fc483790620c2c96592c9003200440c38087077e1bfc7e64831830e143440983e1252a146c48a47cf8b32037a3b9c7dd0f851c5625391708dbb14541e583e11316037c3ad851507ae0f841df947f130d15ee1f083d7130d15763ad83ba878b0f144f683db1315) (q (ReplayFast.packedGroup 6 0x28a467982e710cd034e05b842725fd02ee05b8427025e27ec4f78e8113e902de09780bb01a610240e282c70db202dc97e899f047209444c985111226102405b8389132909462958239132508f6136826b062e0c5427240d38bce102436986fd04ca098c95e80b728ee094205dc0b704ca098c95e85e725fa071411e80cf017610ac0698251871209c205dc5e7016e08f406792fd017628bc51283890a2228a211ec1c5047a08e405b92fd0bce099413192bd003a191413084090712132468e827104a21bfc88e4271943a28542888a1284a3191400e84c9025e097c13182c70856440c1db8a28847b07141318265257a26342158990847304bc1768836838b07144dd80b725fa271c36994d0838b02dc97e89c70bce14a428889cb071226f20d8c0f323f9034e5108a130a52287205dca33144a14a451740b7816e25a40e2823d025e0bb4069931d0175034e06986370c8a3cb2069c26504c64af405b8967025e097c0d8895f0bda08f4069931d036202dc4af94190f9e2572069c1b1025e0bb405dc30b016e243c1328263257a259c097801d001e257c06982c7017507161328263257a232a0d8c26504c64af405b88cb12d102de11e80b7181e102205bc0b704ca098c95e812f003a003c48b891d01a60bc205bc2ef01fe08f41328263257a00740078365016e034c0d886d3142617bca5541b1816e0c34177823d080606cc302812f047203841328263257a113c0d88817042a09c4443886b110626c4971845724761f241ce88fc83630994130825113621b1c20f40b786ca0c3417780ff047a007400781c501a602dc20181b1136209460b4841c816f2004305826504c64af41308a03143226d43ce85dd016e1f0c83b906d1bf21be41ce87ef0c3a41ec3bc82510e920fd20d8c30d080606c40e28365025e0bbc11c80e101fe113c132801d04c2003c06989b10da626ec05c907720da37ec1ce863c838b0c341778239047a099413192bd025e098436381c505e609c43038ebf142e0b1c4e042f385e6100c20fc9c102d610762cd8938880708e409780e1016e0ba2179c26504c64af450b816b0b3625120e2c80104ca098c95e81af036228643ce85dd038a15543e14271825e0384227826504c2205c10a888710d64b8c22b87c90fea0efc1798a3104e2288a1b2d22d025d0c3607f826504c64af4508812f003a003c06989b905e30b1c34742ef85de10b421989b885df099413192bd1196284211ec6f5047a099413192bd119626e211ec6f5138e257c11e826504c64af44da81b1061a10741328263257a26d412f9109080604bc13090f105de0bc41b289b11372180c097844f04ca09843fd885f111e221c10a841f11ad0d961b2812e883b1bd44e3895f047a099413192bd136a06c418682610bce10748a1840312be04bc13089b910be223c443888510ca0bd44de80f30812226c255870b138a478c4dd85cf0bc64542385c5cb11c11076097870b04ca098436389c1137225ec42f82ab055e223c20e8c8713991c2e1b289b08deb0c341328263257a04bc1638a1d0dea1c2c1328263257a10244c686d30dfe50643e7470b8dea099413192bd025e0b1c38580b125f2217c508470b84ca097c13192bd12ce04bc176905d017a20dc50946f584ca098c95e812f058e259c21c8a108d231b4c4dd44ad86961c2438e430d861a099413192bd025e0bb413089b9138e25ec183830911961fec89f8213050a221c4d888650d8e33cc256921d13790c361328263257a0c3450888cb04c604bc13292bd05da263436c8308861b1a44219830d025e0bb413183090db226444cf885f25ee221c4cd886519e626549769419132602f483946d984c6097c8808261227e0abc37f91688d2325d41328263257a04bc12f863704c218fc4b488cb10be4bdc75e913f2202221c4b888650f3a257467982ab055e25b48af874722d10c3600e800f01a60c3434789688177098c83986d3017625aa347c12f05da098c2199073016e02f449086d306150c36007801d01a6099413192bd025e0bb44659073061a1b4c34780b7017a2482347c97512d614ac487463d9c4e115a311c8072615179e09782ed060d12b600b863f0925107e3a6947484270994130845d08b2217c12083bf133e084c4aa441d825e113c1328261050a0bbc4d886c7101a270449c860726a9102609782ed06110d96142897a84e30b1c4e6421387924ae4505412f825e084c138840906ca147c48944098c460c144ca851d13450ede51684ad14490d96311899484e3084c20f899e842704bc1098305083e188c138892b0a2e2492180c443151109c609786230a62107c28d8a5084ab51bc22242138dfa0c3c1098191025e03c413887dd0faa107c311825b0bce095422287c30e4a233c09788cd01e209c43f1841f04ca09841808365077e0f541e483b713d50d9609788cd01e209c436c86f48603097c53589cb12f227fc42f826907aa222c444911f10ea21841b281d5278909562f380cf049606f48f3855703f9084e097841f0c46233c09780f104e21f741098409019e092c088841f04ca005c12f86370c7e003c12a85c704b61a9c045815504061efc2ce8301200a27fc29789fa8603107c097862306011026132826324e9095609780f104e21b6431e841d0ff21124267862304aa1e0430182470a3a217c472890b149a) (ReplayFast.packedGroup 6 0x20de2498fd0902f0d8485f47cf803a25ea174c0eb05d11626112821d0b1117a62f481bd0f9d176e03691d08a1303cc8ae85090bb6141a406c4bb03f91f3637081fc8e8f4bf4624874718821f342888c368f9b203454c874718821f346238c4917d230ac9468c2125ee2ff4182851d189520363a38c410a3e31223a3c747186e4d0c946838901e60c242c081b10a164a1c8f047478e8e31223e6cc49101a1f34620480d8a2e31223e7c24b24d51f363ce88e3186e1d1e29585290e8e2a623e4c283253e19fc0a147c5a2460d34884478181f600922f5c443037a17ac54447478712312a396c249044207ec394c0c501960b2a392cb8724024eb22a0c11b0a810e8600e899080e318fc33f867d00e200920e2c7f5038a0f343a883a08e17027ca4046f58fc61f543c940d58d024efa008c01101a912c600884b0838300440e0422f802208ba375c01128cd1ba6008925c8dc3004499d46d9802250c2348c011288d1a3e008944a8c9b0044974464580225382057c011015d051e00881468c870044374463d80223c1a30cc0112431181e00893908c0b00449c2460380224e1a2f6c01127110c8e0088322828b00440a2459f80224d7a29bc011263d1396008923c89af004494244bb80223392255c01125a511b60088906883f004447a4409802249b21e3c01124a50ede00891ea859700448f44289802247b2012c011004908f6008864c832313ac42040bd82d614f200ec12f05da0c1c05e808f0c9218dc322863f003a0f3c1e894450b3a273205dc4bb03610076047801d0322190c4da80bd055202dc213812f05da0c244dc80bb12be1ffc12d823b08ae222c447888710f22214432937f05ea27044de860f243a226c11e879d0b061fba11ec0110956192431b86450c7e271429b8797263a1c2c4e34191817a023c05b8427025e0bb44d683c306120c1c4dc80bb088a257c0c8823b138a115c44788d1181e271c3fd8950817b023c4d880bd078e107c1448408817b023c130826513621b1c4e080bd0596273404786251371007611e801d025e0a1404780b7084e099413080bd0bce26c41db89b905960ed44e68167296601cc11c40bd8c9218dc322863f136202f4a2243eda18a3f82165c26504c20fac518423d803a04bc142808f04ca09844d889ad078e4ae4518841f1272304c11e828981760fb211ec12f050a26c420f89b504c2099451889cd257224e436389c112120a2412f826313960a1c34b87f122ca45dc842911908da0b2c049823c87db111405b43c7811e02dc213812f05da0efc27283ed06120c1c4dc89cd01761fd4222895f08b2064411d888f138a234460789c70b96186200ec12f05da00740078309017617b21dbc08f04c20994097828513621b1c4e080bd127205ac05b8427077e0fac4dc89cd048208e43a782b5277502f6132826107d24ae2047c12f05da0c2405d801d001e17b4097808f017a0f1c1f48603076e0a1430381ab0c090ede05b808f078e180c1bf837d017a061c0d5812f04ca097c130860510d2473416382e121da429c0b790fc811f02f4097825f04c218fc0478285076e43bc1e883c90c063f3487d8a37093a165c60490f4876f179c12f8261076e042c3018fcc876f180c1db408f817a099413092b90bce0f1c12f86370c7e098c31e860721d6023c87f84d70d521a9c2cf8a0b0a2e281490e85971811181e303812e8c7b02f4132826125720f1c097863d0c0f0b1c303463d84c2098c31e913d0572180c8a0463d84c60abc155860322c90f1e05e812f05da02dc1328263078e0c2418380bb088a51bc36994190356039a1e3c12f05da0f1c18586ff001e005c130825f01123f321e3c0bd0b3a02f431e810b04ca098495c80b70c9218dc31f86a9076e0f1c20480bb0df2111414685910ecd18f612f863704c218fc3388fcc817b180c05e4607816e10fc501441f825e0bb413282610c7e098c20f408f84be098c87f82b1011d180e09782ed2749139609782ed0c0602ec18440bd825e0bb400b800f09ca0c2405d8603017a022c302c26104c6097ca608fe51f9d180e008812f05da02dc184864904ca18dc13083f107f211143ad86e1077a08b414640bd825e0bb418480bb003a003c05e85ed8da6036a05ec0b7025e0b1c1768309017644a4434843f12ce1b4c05e8a128a7b090437544e5802e097c130800f09c9135e12f826104c6135a272c08b1f99135e87582b32209107e1da946504421f6c212441d8d8e0fda201c5c306390fd61548e850566399a1e3c25f04c239a475982b301d10ede1308263076e0ae4155907105c245021dbc26104c60d94170913d055e45921b2d06b055e42121a2c22509ad0c5e0798a62862b109c1a2430d8fe21f32128c54504a10bce096872c85e300cc39442ef8caa14f2173c5e128bd09c6050841281eb0044176812f01e90016018800484db0f1c9d1426b806634b2128c63b28c508e61f293c284270f2c47841c58fea4c12069c4e7113502ee09780bb0bce51dc1c480d3058e271c4de85110d21034e2f38265107e0e24a3b86d304e102ee09782ed060e099441f80b70886109c0979477071202ec0e280d313723a044de40d3816e099441f94770712110c05d81c504d2034a0e2c0b7084e04bc50e8a2f14a20f54679886710ca2204443821308ae1f1467f40d3871202dc213812f01a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c3088d590c1e3584300874f0fea525c4478887110a235c27d85ae82b308b430587e5077e0f341dc8d188273222c44788b7110a08542bb84fd0b5d04d62e387df0fae39d2072c0770c1621640718ced0b8e1f7c3eb8e7500ee182c42c80e319da18346b3860f1ac2021411687e5084e03ac2218bc71a7e0394099815b06fa0dc40e88b4d077205ac41683cb1a310396305885900ee171c0718ced08861d2404286cf178e15cc48588590c1618446ac860f1ac21c9c23f8e4303aa381a071c33910b201dc04285c701c6039409a88dd107e1cd43058a4102b204e468c41598fda1f7c11687d70fca0ef43e484aa8273182c64e8d350626244c732413581ca038c305885900ee290464e80850fda1f7c11687d7044e1f945e387350f7e12ac21d8edb08421f2469a83bd29310396306861110820ce4305885900ee359c64e860f1bd604d445780e4826b18343078deb026a038c30686111082182c42c8077193a2f1c3df843b1c7623f478e41358c1a183c6f5861110820ce4305885900ee359c64e85c711ba03964898e7b0b4a39fa071c60b10b201dc30680e3169a021436786111082039409a81d118760ce4305860d10b201dc6b38c9d010a1f7c113826904f638a473d8de702b2169406c80db1cfe028458783051cc21094a0a41358c16216403b85c701ca038c5a68339193a237461d826902aa38a2075c1b3036a2f1c2208d3481cb01dc3058859010a1b3c306861110820ce46b38c9d0c1e30ec13d8269122a39ec6f585a51231038e3ef87d70b8e1f0c21383390c16183442c80771ace290c51f86111ab232743078d61010a18040b582eb178e23742208d3f1a6a112412083d70f2e06d40758cc901c604e409a89150622175c91d88bf1106039410a40e38c1618346b381b5048211243078d6102d618446ac860119f2038c1828ac085d7183c42c860b00ee35840b5860d1ace021409b81b303a2169c85a41d18dfe02ca03bc07703a103ae22580eb28764c8203bc077060221641758579080310046a18b3b07be337a2bcc077077e02143eb87e50e7a21da175c5c716b901de2e3821f044e2cfc42c86110db6171c3ef87d7043e089c3578427010a21642e3860b0c2201dc6a388931112218439e860b0c2215e4a1c9437043e089c13482eb0f2202c496e80b28af31f5c3f2887680ef01dc18088590b8e183465088dd07f221a41348e6880ef01dc307885906021fcc04285c70c1a18445f28c39186a30dc57b874f02d6090c5ae8c05184e10d44498a970af20c145fd46af8f8615ac0ff40778b8e216404283010ed220645ae82470c1e1fcc3b4860d0c2223741fc8e690d5e326464b8c9b16161d3c0b58077154a0c14630857925051abe123860f0fe618343088269250633a46758ce7163a1d3c0b585310af21aba40cc30110b2171c6458b5d19be0fe413488dd1cd10c0618081d0807b00f440c80888603171c10f822702aa07fc98683010c1618446a386150c2e109c05888590c16184444b92fb286d225e3058611286e50e413486db8a2e339a357ccbb060a2a9a263c013011108de1f18b7283a3145c483408590b218340e881cb120e021447a860b1ad616746b68207121203a2103c59d0d5502160e881cb120e021409988590c1618342638c9d1ace35ac5a681b30db608dc69f928f0872223c41c81db040e02ca2d3c60b07b630ea263c1d10396241c42c860d11e90746042856b0b8e216404281d102c215a40a687df0fae183430887c310821e3442d81f30882243c7048335098e39fc7328e731eb239ea263c4c706963e147a7831b1ee9131e6f98ee71dc63b7c35785a5112d081e34688e483a32164305860d120e23d45e3408590b2171c10f82270c1a131c0fe890711ea171c113821f098e07f4486890710b21fa4118860b0c1e18343088c9d1ace35ac5e386db03ae07440ea8dfd10821e343df8e0d1c4a16942d38e13161e153c6f9801b069a33b41688d3f1c5a34d410388e5199213e418182830109244e1348c3a921b171c113821f098e07f448388590c1a23d42638de302da2164305860f0c1a184464e8d6710821e3432e8e470dae169435e8e4b1c62153c170800d23e638a2263c60d10b2171c3ef87d70c1e131c3e1890d088609e448789171bd6244a48ccf8506c239fa48bc9151cb238a41a58e34921f182c308890f19d924567568ef306923a32489c5c7098e242a487ccef0a3a339a486c4c70b8e4adc306860f0f1a153c485cf030ae5242634b8c3a91eb14745e485cb1ad11e3632086330dad131e30685c70c1e087c11386650f7e1b5c0ff86390c824adca3e854f0f1a171c10f822703fe183430884c710b223d44848e431e363d4c0eb8bc49213171c10f822703fe13e4483c8590c1618343088d571ab2172c5e048fd90b2182c3068d67178e169447bc1d71e4123d611385c7043e07fc42c860b0c22391c78e81d7178e2f0428e8bc890b3216426988f509ba3cda47acf0309c23832478c1191dbd238e004881891c3194432a8e8c91bf1c1c3848f3d119f2c3c76f48cd88a2182c400879f01a9232e2ee92e487eb3ee41fa475385523c941578e6a83bb077489f906d05c243c20b8c75302e122b63808da0911b1b2c368823c9103183412d87fd0f3a1fbc435c6cd0daa1a42434cc510b9230fa092c1251159219e1ac818b0e71) (ReplayFast.packedGroup 6 0x15a42b3807f099e171c305821f044e184427884e701c607f478289191f0a3aac7098f650cb20aac0ea809509f209d45e7884b0a62207c05f429780aa154c2b482971c95097603192bb0b3a022a071c05500ee139c12e80e31b4a39ea071c25d00ee015427882310c16087c30686110b4a2b24071831f1cb9038e2d285c7044e01542b4821f00ee13c40fe82310c1618343088e8715920c7c071429784ba01dc02a856908ee3a9a12ec07700aa139c27885690ace068403f84cf04ba38dc7218e591bc6391c1ab865909f2169404a93dd23f612ca12ec5c7044e01542b4821f00ee13c40fe84e70ace068412e81d50d5a3d847438f7484bb389470687070cb20d844888da882df16749f7411fa3f222a4339405580aa09740d1803f02de01fc27e85571e7a3bf42b58f4f249a39cc1ab87070c16183c2d087690cb21cac473886d023e397c0e588eb118a01dc267860d0c2217542d28f37273e156a0b7c60b00aa09740d1860f0b421da42b584fd1e9e155c79e870700fe171c3ef87d7067205bc73986590e56239c436811f06e21f0a08fcefd045a1f941dc8edf2546387c08f425d80aa15ac27e8f4f0aae3cf403f8efd1b7e0a5c19c816f04ba39ca14bc0550ad613f47a7807f1dfa112c1ab8296889713f46df80550ad63d3c2ab8f3d00fe3bf412e8297a4d239ca12ec02d056e1a8a0b7c4f700ab112c24b80548137488444a886d02321c2496d86572442056444c83d319690156116807f0fca171c2668573161e0ee422584630c1a184477e8e411e9e3b7c1ac825d0232169c14b8dbf00aa062c0b7813f07f6208c40480910ab63cdc04a809b1c063c3c7624297823201fc77e835908964a8c750867700ba0e74763886f10a20a5c1558da51ce5133626685790b4f390401b80311ce6490c7014579806a00e401d8de3248638a22aac555007200bc6d345559c8200ac6df44cd89fa15542668e728aab13f472085551e7a046c03f8efd0f0a112c231860b0c1e095c1aa85a1030e3d749378823104a3a84427884900ba0aac23c939710120bb41648091266e3b121b9cf5d02263a6c1b9833289fb125c22544fb89f613f471b834f1c7513f61aa835b1ded13ee7348e2906a239b2227cf5d0002046c47b444b8342112c73b844f0ad613363c2807f0c16183c2d0927f2555113e0d0844b1cee3cc403f8eff00ee133c2e38f610cae113c2b98e43161e48841ac8ee1112a226408c870910da236c0ac92db07a61caa227c6570cc6068403b84cf0aae3d4c22784cd0cd611ca266c1a1005e49fc6e1444f86724caa225c1a11e6201fc77f8077099e196c01d8473113a21342258b91047e390c1ab856b1ec1112e03f81a11dfe171c116860f0fca183415582b71d4a370c93792a300c60ee49498cfc82cb00fc0b243138da601da180c67f0d4d04e6361927c80ff04e4074807f0506192a09cc07f0f2219fc96040e19b56126c739407f8c16183c070807f0f121daa03fc07f027236ac07085670f1239cc9f780e4842b08546e1407f81c201fc9f880e880ff03842b3830101c2192c305860f0f1216840c381ab00fe0c4c224c4a91b7d0c4e32a864b055e067c03b84cf0c1e184424c941d047e129c44a83391b8636cc427848f0e2e014400a8a2a86031a3478880e0842b125c24f8dbe83a306ac305860f0f221682070c20901c106863078611099903ae383870903a239fa070c21501d600dc09980e91d660abc09c80e111c201dc26785c7045a1f942788573161e0ef448b823f04ea3d3c76f884900fe1c2446d818728221caa075c1391d660384180816d01d201dc27884a31e3212a40f980eb034236fa180c5c70fbe1f5c21387c2847f507498d8b5a842b04e475980e11e0639cc25180e881d70df4022822d0fca397c1de83f081c303a447085c7043e089c10a80e11bce02cc0ea813303fa08fc0758e5d05d71274074423f847e12a46d5423f8c1e184411f8e5c81c303a42e3860f043e089c30882af01c2389405981d5026607f42548ddf024e3d8411fcb7508fe2dda070c0e9055e0efc0708dd7022b0d8401b8df104ea4ef4424818711b6154c305860f24e2384a070c0e9055e067c03b84cf0c0202cc0ea803306c23a4c13a80031086212c424884f104e207c46d903b052e0004002844f01c208fc08a872e842b03a447085c7042a0abc1758f4f1c0602cc0ea813306c215cc7498b0f11e10bae10a80e911c201dc26785c70c1e1834a0e889d109a2d6c1758e25016604cc67e891485d70d840598814842b171c7468e731bce02cc09988e90ae607465878e64836719b438b93b7066504e65d0813924fa08b43f281b3077a07441bd81b483a31f7c3eb85c70f8506d69d983f28367171c307860d1bd60da413f857282731e4409c86c3070630742e3860f0c1a15cc3e5854f001a47ca0acd22100721e1a09cc66300ee171c306861104fe47c40058047063904d65ad865b26365072075c2831e460ad46d540e5894e03a2071ce7d1c5102166f58f0480ef21642e3822d0c16089c3f2860d010a01dc6b380e319da039429c8b0f026a109c1688b5d0e9203ac69a8bc71a7e04e41df8159077235b468c859d07962d3209cc23b0c1618346b3879708961f5c3f281b31ada21dc305860d1ace18446ac860f1ac218041f78b4d02d604e422b41b38476182c3068d670f2e)) (q (ReplayFast.packedGroup 6 0xa2c36b40bf845a087c6db80bf026606b400081230ac60492070c05501c204540758db7024b000409187d70c16183c3f285a10ac21e4c77e81a109363bfa08ac05501c2000409187d70fca04542b085510aca155409287930cc606840a182b10272085475b4139836604e472041b385621f943eb87930cc61da40d98ea1042b4b5433841b38cae219c0c5c49b1ea5050e02a87e501c21f5c092879303421da40a18001024615942b085550aa203ac003860f0c222bec57c807708fe390c7a98f310cae1ce20a4ca7f07c629da0a1c001024615942b081150316385472081a10273126c721411580aa03843eb87e5022a1e4c092c0eb12dd045600081230ac2044e0d0821481d7038400081230aca4aaa070c0e11c2a03a409c80010246183430881911bb24ab42b088150226158c2a884a71b72377c6e58dc51bc249dc0754113843e089c0fd86110c1a0004091819101d208c440a8f191b7e3cdc0e9811102022a0454382b509f20522070d2430f2248241bd87df044e0da421086630fd208c410f92970dfe002c14592b505b60c0c088830a800f001c19c9238800f00040918565000e0494070879105d503860898125000e0004091860b0c1e16842b081ab01c1044e092800702860d840b681d1033e045424d811282870004091856100aa049423e80070286074403b4143822603a424c8125828604940d0812701d204540cf84a70225067e00085610245050e00081231cee068409380e91b56129c09dc5611ce5049602a8e4306c23d8208ac0551bbe0d846d3411380aa3d3c1b08e4081d7194c5744007800e0ce402a8f1300fe3bdc1ae835f1cd238dc9348e14817f017471b408580360b6a03fc0010f82048a03bcddf1e9e126c7b04007800e01dc19c920880ef001c70a835901d20ce402a827f1e9e32242538dde800f000409180550aca001a02ec0010aca048a02ac0010ac6048a003c0071d1a0d64714400786aa0d5c72c40018002061c30580550fca01fc3eb8b610002061c7c640018002159c03f808501d60154074800102860abc0898e9d1dae04cc13386550c1a183c6f58f0502364ef427d87e5045a0a0c1dd871706720cc42058ebb08ce00dc05f8db704ae01dc2678efd283a049c44a889d1dfe213c426805d08f209cc16480068227021403f87e5045a0154000814305060eec07480eb0caa095c0cf8077099e05b405985710abe476c6fb8efd1e0a3b5c230941d06361c3c44a887b1e01021602a80011e2201fc3f2822d00aa00040a18283077603a407582af0caa2e441aa93bd1096044c4138e971d36113c38b83728003015407480eb0caa01dc26785c70002021415c811502660d5474e8573047e233a08ac08501d602fc02a816d0166045419c8357069e0cf46ef8e251de63cac0d18124822b015407480eb010a0ae400087e500fe1f5c3c9865500ee133c305860d047e3d3c3b8823502b605845768b650b962da2042c00100aa03a40758655017e01fc03b84cf1dfa36dc789803b283a227442680851bee04540b6813b1dae15b4754413b80ee133c02a80e90caa01fc77e941d1132236c789860f0c1a37ac78281a310223bdc1b88124822b01dc267805501d203ac32a807f00023bf4a0e889d105200ec2e38133062615cc5878ed6810b01dc267805501d203ac32a807f00023bf4a0e889d10520214059400180fe06cc093800102763bfa000c0550ad205b407480eb0caa0ae41aa82ef1096209c00081d5073a3c0c08a41b380aa1f9403f87d70f2603ac05f80e91b6e377c1ab8771046a25bc0ad92aa81d702fc02a807f045a1f5c305860f043e1f9414080eb24fa06cc6df81ad0ace2f5a0d9c05506ee050c074807f050203ac70a84cd03aa159c77e82b30fca08b414183bb00620a5c411884f024e06cc798825d1dbd13361bb856706ee03ac33682812482380a1bbc05501d6385493e828101d201fc2e38c1d1dfa15cc7a78b0f06b23b7c38488b311ce21b41bb439d9e06389209dc05505d5021603f860f0c1a0754018813b0626046c0428ed686ef4b6c1ce864a81d70a0402a80e900fe39a473985671d1a3c0c0758de7016607544598359103a23aa140c0bf00aa03a414080391c2a0dda140c05501d202fc14083779b56049c24c8e7685030154074864b00aa385493e80e90ca601dc2678473113a20a4238807f0b8e1f5c305860f0fca0a0c14087930ae6168458792ab024e0c4c24c8ee0862701fc08c813f067e0d34789428180fe1f9411683bb00aa3854074865300ee133c239889d105202fc14b81d503ae06cc1408119027e126419f8db7024e3bfa140cedb050237ca0d9c07f0fca08b41dd837703650a5e09d80010226046408d83391d2e524c773425d873a247a05fc055017e05b4074807f0ad209742538efc84bb015405f816d0c16097430785a102b615a470a856b01d20c4c14b83570897129c739429780aa02fc0b685690ad60a5c074431380aa03a411a8771052f129c7a7425d80aa01fc3eb87e501c715ac3c940bf80fe04cc02a87e50422087c116807300fe06b44b7405580ee08c4305821f0c22015405f84f102220c4c8fb40bf80aa154c05f80e324fe39fa05fc07700aa11dc23a825d0aa615a42b381a100fe02fc77f8f611c863d4c7528359006e0aac35140bf852e00dc133807700aa11dc23a825d0aa6) (ReplayFast.packedGroup 6 0x50bc89647c5a2ae12443d9cf0b0946014a06dc13f01b51e9e36a86cd0ce1183e009860e8f430354249875d095512fe25f91fc8f371ec42484673888a19cc3648671022d1e3e00084928f0f01ac15041fd849607f233dc7b30cf51df636487ff0ed71b3c3d887418ce2017239cc25b08891c0e88d9107069a42aa253c7031f4e129c84c472b819613f2393c3bb077a0d9c1fc47198eb60fac41e47158ffa049a389c6e705da04bc22a88030d220172387c7c9054d1c2602e87c90ce20a9a381d08f212a12847d246fb8756017236dc7a304791b0e3c5876104791abe37382ed025e115436784608d5b04f42b9467b8f760172248c0d5092119de4298651162119ce22287b9040e51ba338c7630ebe08f2336c1c10b8919ae2c192ce8caf496c2958ada8ca71de43c1805c8c97444c25191188c231af411e460f80360612072c0e50ae518362c385a08c1710440548e2c8c03104402a45db85da04bc22a87b90d9a1b5409e823c8baf1ec43dc805c8bab1dfc3c7805c8b5f06cc12d84608b4f343c2d04579977a10cc6974571936616821bacfe706e9126e8b084a322c912668b684990e2a3fea24cc4990936400a2b1cf0309da06c42b1456f8ae215bc81545718ade127c8d4456f893a12a481144798d221e4a00cc01908f246922b6d1fd0ac74eb47e8455f8f861f6c34583c68ab31a1c5aa455589aa459a2a8c2830552044c1d881b3047913f615386e1076e015227dc58f090113ce111821b03fd13963ed87d10f2513362668fd7095244aa266c4a3094a3f820f8c1f103ce015225dcfef07f112c60c2805488ff046ca474479a352129c811446ba3260d8486444618d220262227c7b50275112e2c2848e8893066c0d3805488430d64891440b821a041402a4409a3ba4faa1d7d36918ca31a41e68234873b07042e143738a5e0dca1bbc4b10b7d030e0188827103e030a1b9c5171a410dc632c803716290d1e35e9272818300cc06043438e0e4eaa189d4b11555081e089833282df1e8437f816f040e043c189941300bd0c4e2b48312867b14645e7431b863614644be431b99ee14bc67a43138cc20c6c189867b0ce10c6e37d946886270c4c38187fd0d550c4e1128207021605bc02e8313002a004c3d8879f068d0c4e112879d00b9081e37f82070119047e08d81d50062047c411814080c318ec0318061002a0fc42299381024e017c20c833485df18f401c416f808605bc04542eb838606fc01242d5a90e146c2988c42859302ac2654249824651f20a2c2490102180c02a80ed020605140fe42b5850a0f44906429784364c62146c45302ee0152145c24f01e20152140c3430f8a42b212ec25d0a5e146454e85b7188509766298a9f0a2e16dc62240f581ea0c0a035c06b00ce015211fc10f00a908ce37291fd240250f2118c0a900a908b63f1868503621242113d1df17fe08d41e68c02800300042ed40d58002035210fc0011019085600088ac8417000410541d1800211aa0e6c001267906ce00089268353000453e41a1800229d20cfc001240d065600081a88323000416a418b80021d02024c0010091061e000855882db0004a52415980023e4a0a1c00126c904fe000910c827b000438c413b80021c4a09cc001278104ae000877c824f0004a21412580020652091c001205d04860009264822f0004146411380024cba075c00126d903a600084e481cb000409540e1800212ea05fc001075d017e000805e816700043cd409b8002241204cc001081101fe00087a680ef0004090405d80021fba02ac001046500e60008719265900b600082610f561ed4366929f0479001e08b81cd02810006308802d000e00040598e3900ee017402a4001807201fc000812303ea00b4085927880ff01dc003802d0c2205b471c8055892e390a01cc0070002048c2b28de2800f01dc01c802d000e183c3068611092e128c03f862d01d2074402a8eff1ec2195c910809b113a2264770882911b637ac7a9811b0e0e04fc395876915cd01fe308860f005a18b403b84970002048c30684d103223d4203bc19f005a049c7988001024608c4305821f0c2201dc79b84f900fe0264279849d23ee03a418f81d10cba39cc77e86a70cfe3a8415594f1188902d69ea8cb8813301fc308860b17a101fe01681271e621bfc175407780022d7c09140758c7618cc353402d8002048c2b180010246158400081230aca00b403a83bf045a1f5c305860f043e1f940d685a102261e4a016c07f00ea0efc0038001024608b43eb860b0c1e087c3f2802d056e01542b285610aa206b42d087690f26068403b86592742237c383818a80ff03846d5800102461584739844b00fd01d60708001024601d409d80e100ea36ac253807f81d2068424d8e7680eb02fc04c807f01ca03ac02e847108c200b412b80070002048c305860f094e126c2d080e90ac615440c381a100ee3d4c721811b11de04f409f815900ea209405a880e81d701fc04c80eb094e126c07481a11c0d03963c880e480ff01fc0cf805d1c8101fe07580010246067c70185630aa23d3c79e86590236342c03f8f18822b31a49228c6e8133000409180990ac236fa04cc0eb1b46001c000812301322274426856f05ca1f046dc40998002048c04c8b5f1b8903ae00081230ac203ac07484a3089103ae05f8001024613cc32e87910dfe))) (q (q (ReplayFast.packedGroup 6 0x8be0e082c880c3042c0878017016e08bc36786c900c2042c08787010df21bfc00b80b7074e0fe42bd803f0bfa080494491d91f2e1b84455881500ca12522bdc017021614de2fe8202874f05849818203044a1ef48a581a1072e0e9c1fb438b8716241c82f421189a24272030c10b021e1c0437c86ff002e02dc29b86c90d9e1a442bd821107e2114c42981a100c24a4c101457b802e1bfc087810b0a6e1b2405b86cf0d2220f48a7857a8a6f02dc117c0810106068c11744dd8e161366a5992be8247033c12592572966039c08881230a6d12c6242921c88e7033c1d0c0e703f9005e369801685d32bfc61783cb18310ad67f684e109ba41ba057c4e109a61374848408f8946225a01cc05f0961005e01c88030dfe1efc36486cf0f621c4c05780b126c6005c08586f9011e11e40d28851048f3c0c02b408f81621f049c9800f04ca04bc1d0808f2832267c48f946f0712091c4c682e91329005e3d880390df21c5415a80af01621b3c36487bf10061bfc78180170f2611cc10a40178eae1d643488017106d11ce2e883f0856b042c057c7c127261ec436786c9007202bc12782b524c2495c10a890f0d210ad63e093930d9e1b243df803910061bfc0a284d90d2105160d58792815f1f049c987b10d9e1b2401c8803084e02bc37c925700ba1a44467808f028a267c1c488be815f00e43d880af08a61d6c10a4145919e0e84047899f12ba173c95740af8d9e00e43d886c90f821efc40187690dfe03fc89488ab08f21a441f8837d06720854a03805300ae137c057803508e6227444c88291042236c002872f1ca902be2518f8680731b4c47a81450dfe1ffc18287c127261ec436786c9015e093c01c8f0308f621b437c92572966039c0889261261a0024006800f00ba1fbc0b6867311461d342e288931fda351c49182b509c2134c5a98fa8856b34646648d6d1ac21fd434d82b49247145c2918d331aae4bdc66348939126148c2878c428c9f002448f8000828b1bfc49187b1016200e40a283f308860df412d947d2832015c3f48fd0828b248c05886ff0f6200e47e8814511361b941c4864f28fa506402b87e8828b1bfc01c80af1fa2248c8dd814528fa164424749238dfe1ffc3d886c9015e093c01c86f924ae044402e80ef114608b61168fd0924331342e68b7a815f1b4c2e080ae90d34944004891f00d502be057808f0ed621a2057c869015e1daa434c6d310d1246e37f88ea90d31f049c987b10ffe00e437f842707ee0c14434891b134e267c1d088cf121e24d4a3c838912b9246e3d880390dfe1f049c983050df2246a48fd37701cd24766028c070a22302a48dc3f711ef1b3c3ff88fb11d61684781847b10da52cc92b800902d900e601c86d311eb1f043b5939309b3023c057c0af119d00e636980388823041c22440398072023c46787c1272602be291899e80730c1447b88ab007202b4040810702161be437f87b1015e1fa490e8cb701561122057c8ab00a6068c0d5805711ea137c152403991ee042c04186ff060a1be4380810f020e226c20880af01020a843df87c10f624e4c0d181ab09b218f40b6803889b3014c02b83f509b2224a0b6c6cf0d921fa40b68911047910469e884109233459484282e12231245e609890907aa0f745a24909921208d248ac04319f523de36988f692274c2c2d049118ec21a2a487c08f119e2654288899e921b451c88982af2335242e15982b921e524261f383e31635241e1c59060920b137426f908286cb0d9482d48fda2c241f4170911291ef22ac89488f70ed7114c38086f90d921daa47bc8fb07ee0c149cf93372252042c37c86ff0f6223d68ab849b0fda37d41708e6690bb05ac11c449591f6455a0bcd1df10b9028e023825f1b920e1c0d6864502f2028c44d417980da05e424a48f1a8920fda475c8eb095212948cd415784be4afc0ab88ae91df0eec1de836907f1084e142821291d7404c251901c91d30eec4db83bc91cf15849c948e5803e1682165c3b705960fda470d0f71fb5237e2548fd891bb127424f8fe091af53241fc48cf811e264a462c3e707c22efa45fc511132922ce6138c3b186a3a245fd48ada9c62d02103c451082a081a44bce8505c23b2a44ad09f226a0b848b94893a87230ea225c00108960152444c4e526b204e22d3c3f90b4d220e3b2818307760da4363487b891a123c317940890ef2bc457a83d9160521b6151886d054121be246848f10db18bc75a485d844e08d41f1885c85af0b5c31c86c500ba0b5c0c8864102f21d9a434cfcd07ea1f24151486786de0dec1dc486188360d120abc24f02ae4afa42cc13b02260e5a429c6c90d9e0f1c3a048518f62175241fc759030920b63e084ab0a8a15ca40ec1690a7920662c18504902b19c41dc480f8ce232f2356c0a926e908ae09d86ac843b087411581ac901b02a416d45898cba1b5a0fcc67f00d613f20a2c0c503f207cc06585890c8a0b2c0a2467388a210fc33947758fe21dd2385c0cd018e191201cc0390ae5055e0ab8146828719743dc87b102851b6e022870a8a6f03b429b407f88a2017403f86da829f053c01247f38f461092300c601032110460cd8449082206423f7d3370c164f4407680548fdb01943f4c7ff0f4201723f2d435278e13d23efc4d121351ba606286e88faf4f8c2b9420780aa04a410347cba4f6) (ReplayFast.packedGroup 6 0x12c0d18305273a1b64123801705de02cc15280530336020c0408107021e005c3e7805505d6180c39c87ff0f6205b2059c107048e005ca1b889b243a160c14980830102005c3e78225016608ba177c04b03461b64123801706320a9417780539b4a014a177c19b0346020c0408107021e005c3e7805505d6180c39c87ff0e920bbc9e6405380a60fd402b84e329950c660418081020e005c3e79437113648746048639045e0a4e3d984488097041c085810f00e61b6419c8247060a005c07f88fb0f92012c267915700ca0a4c31191570b4216143258bd50632014c8cd907d0c021a6c423849a80971b643f68017048e01cc08588fb273e4e4c2c6804b06d6176426247ed802e1b643e785a1286e487424292a50e9220b23e4cc951626207463e421398c2322c6508c7904262c2a36cc6ff0db11cbe5f18aef07962f7a36cc247002e1f3c343c6d90eae20f2123c247002e1f3c3f68686838b0a140e24199802e50dc0cc889a848f1cbc1bd825b034a06ac00b86d30f824e4c12394368c9f0aa43e44247849e487493182470c9d1fb62ce872f802e1f3c397876b07e11cbe00b87cf0e5e0dec1be83bf0da61f043f7858f2726005ca1b921d0fda495c123c0b1048d1fb603989150096014c26f8056822b31bc6368b830b9604520ccc24f2496132c93180ab03323e2a327c7b1002e1f3c3f6864f0fd11fbe37c88508e5f1dac1fb46878ed60fca1dac0170f9e1daa1b7c1e5081508b606a878e82af1b9418b404b961632640b58b0b0a7a322a00bc0170cd209ec94b804b001a002c00492ad1b4a1be460e825f060a1bfca5992570da6055c2138fd1170e1fa43ed87ab0f3a131444d887b11064b341c9858f0b2223c20abc6ff002e369460e94a3002e369495694b3060a19a413d92970012055c92882a10d0e219a0abc22d002e4a5c0048da5255a52cc005866904f60dec0ab836f0dfe30741da8554845b005c94b80091b4a19a413d837b1c561c0437f8c1d04be11e43c986bb04591c6e8db909286570ca419546e19daa453200bc6d3002d1456129811089a74514157919085d7022c17584488833106402a4495816e0804101803f0dc1104688f9029057646b2113c2e11fed005e2088f03002d04962e485cf16f1018605b851503fd005e2088667024a114c03086f90dfe0c1400b80b701ce52cc91b847b2606002c99b86c9181e4a2c338821503421eac3ce84c51136134c5d88227229a148c24a44d389a61254339cb870add089e1138435085e10ec5d54227844e07742e8c433173d125614b83bb077e1252208c12500c21be437f8305002e02dc36486cf0ce210422e2c42b08722eb224acbfb183e0b1c45942d79f9a2e1c7e84297a9b2410ca6082e316a5049603087010df2005c36486cf024a093c16b8f03246e11ec92b80e702220a5c00682f90ace06d4945818b072d0b5e03086ff060a005c16b8125049e1b2403086ff002e044417c8290824b1b3c03087010df21bfc1828017016e12542e28f0310da48dc23d925701ce303c7e6800b001a023c99b88fb2516051447b81250ace16840c583150fb61a2c1cc84851239171603086ff060a005c16b849500c21bfc00b80b724ae023c2aac8fb11d5125636786c900c2005c05b83f707e21a4439f84951e0648dc23d9257072e00349668214899b1b6c1cb4495802e1bfc03083050df21b2405b86cf07ee1a44208c11702a20a4216bd3630523528c26682df2971089e66b8cdb0a2233620eec42b08722e720a2d07b22220b848af4125816e1b3c38086f9078e12ac09d94fa811f1b3c36487010dfe1a4423c87ab0429018638086f9002e02dc087810700c21b243678495011e114c1468671101e045c10a8f970f564c42047c8ab02161bfc00b812527a2014c0478df91bda0b7c6f24125892a1b240a28061020e043c38086f9060a005c0ee82d7279e105410381250d050776182939d092a051403088ab02161bfc00b81dd0522455c3e582ab044e068c3414291802e02dc03080830d920204208822f11361644316414580c222ac08587010df21bfc1828017016e1b243678691028a045c3d5815100ba014c047829100ad12560d5806180c2041c08787010df21bfc00b80b7092a155422988ab273e453c2e283f90d921b3c4298671034218ec10a811727261eac3ce81c9066a132c02a889f23aa226c913891d1212455a2e2d14f273e15542298061020e043c38086f90dfe005c05b875b024e06cc42981170f561e740e487930996015444d8183244e0ea42234555892a042c37f830507e222ac9cf93370aaa23ec48c84a311f915ee3808cb7098a15ec90e879d01a915ee083810f196e131490e8c092752160c02a85bd0429155600b849507e21c0437f80b70d921b3c39e8478892b0184083810f0df2005c05b86c90d9e12542298671022e08543d5879d273e453c0e4805501c20e641d2839689a70e9c2aa908709a642222aac2e10aa9125608587010dfe005c24a87e127a215ec39f87c30ac2014c047856500ad15ee9e888fb07ee37d477a82e31d711256182939d0d9e1b24030810f0e021be437f8017092a4e7c8a7857b07ee303c2d0874912224a941cc457b816e1cfc34884790baa045c3ce92cd039203841cb44958d9e1b2438086f9016e11841e384ab07ee017438d871107210e9e82e84e1223d)) (q (ReplayFast.packedGroup 6 0x5b45848c8f0486234c4618c770a72049c152857282db453c085810f0096109c00b8b4b0b8e12542b9854f0a464bb42418b8a82cf4a0c445882f0a2e2c349b88ca282b33c0c92b40b583ae2e3a059c45305520a1463d404b802e02cc0b380b500961a34175818d15dd034e2cd8bec816b005c0598159016a005c0598be310be1fec44785230a2e23445f28be701e63bc48f18b6d12a22faa025c0b5002e02cc02580d317da239ca5141678dfe02cc00b8167016a012ca518191016a005c05985170a462f9c5f2889b09d2498a0b3c3bf016a005c0598be300962bbc1208457110e219443f826f02ce2fc41fb856f0c4a2fa43b285850d8e23a41888be124762fac0b68a3517d905b600b80b30a2e148c5f392ed17c9059e00b80b301a605662cc8bec81a702d402594a3002e02cc28b852317ce034c5f240b58dfe005c059816702b2041c085810f17c6012c3e7830504262fc43fa816d07b20f345ee8bdf0a1a114c0bb80b516da18f41ba823b17d6117444788d10a6a06464738bec82db020c04080ff1dea41ec8c8816d0892128c34981a3033608bc44781af0c0607048c590c917c206444428b6d17d630740ea915f0f2e16b488884d5108d084e2ce8167802e02cc577821317e21bfc0b3421382b201cc00b80b317c60f943fa816d221620744438be917be21941378d0e82cf005c0598be315de0564025880302ce0f5c1e58bdd0e322f7a0b3c073232220742518bdf23161d6c9da41598dfe06ac1df8073002e02cc5f18aef02ce056448a921d0a7a2f9c0b5851717d2164c5f641678166005c5f183bf15de090422b888710ca09bc43f8bf107ee1fd411c84532216059c1078be90eca1b1c474831117c2101c3ca821482b302cc00b8be3077e2bbc1208457110e21941378107021e01cc0258803229e0dd44d5894b0a7a20740b38bdf077a114c1f5812708320562059c6ff04261bfc16c808305ae02cc0258017060a0bbc1498177016a0dd460e824725be18bc369847a85df02cc02583052322128c8c58c1d048e2e1c24e918c85b31bfc02580b3002e0b5c02991910946462c60e80431d9e091a158c2d9056e0ac487842d99faa0aac7f442d78dfe084c40180b300960c146d28247170e4b7c3ab93b506e90b2e16582d722420adc81542d785720af47ea42cba322444415d901085670acc81582b122a50ace15e82b31fd1091e123911121e20acc890424789a60ae4155915281671bfc05982138096084a0b6c7f508b104562b48567229902ce37f81ab273e04541fb816d243a012c00b87cf06ea010c12382cb016505b6085811500960c1400b8b8702d90a9644d81570b6905b60d583f906722454032862b02d904560258305022a0fbc3c88597035615bc5c394d904f2498c43d426d837e181208ac6ff00960454109c21300960c143394213a9b23074a5141158f12084c1f583bf00960c1408a8b870c520dd208ac6f908a609b43ad8215273e3224401804b002e1f3c86f8115088e223438f83bd076e010c1ba41159912114c083810f0096245403292a521760454247844b0a061b1a08acc89020e042c087804b002e478c0ab9393092a0454251912106c2436a136d39f0af6226c00b8599286d084e085804b002e0c141f8939d0425091e00b88e7286d084e3c483390f9e1be46d287530baa05b448a88ab0ad2111c446871f072d05b685d84a32116448426f8bd4809705b40258017031b166c5f694cb031a07163698be4831b005c28885cf17ce0e245b6404b802e012c0b68bdd17c6091c577824107ae115c445888710ca09bc0c68bf10fea09b431282a4831b05b400b8be300962f7457783d70482115c443886504de091c182880304262f940c6816702d215745ef418d97ba0f5c1208457111620bc3e781c5031a04dc0918b6c84df005c18282d717b5084e00b8be315de0f5c1208457111620bc109818d02d6163c5f44213802e04dc5b6859917da14441c48be6838b2f741eb8073021e041c40e853d17be059c229826f06f2015408993d682db1bfc02582470426071436982d91f9a0fd412780170f9e0c140b6886902ee4b8431786390c761b8c3b18815022e39e216cc24f04f22294a599324838b0ed4369804b1912042c1778247060a005c1d7939d06ca0714455890c838b137c6308c8b194231e425181c484271b4c02592390426005c02582470f9e0c143b58fcd05420a8c0b68013002a18e431d821704960b64199825484271b4c0258c890216005c17782470f9e0c143b58053273a084c1b284e10f82445a177c6ff048e012c00b923907ea1f3c04742eb802e2fc45f187f5060a2f6c1f284591116221c4798865283e2fa4a0b8bdf1a1e0b5e1418b8705ea48745f342a597d2343c5ef4293a9be32541e48c7c845f1144175404b8dfe0ed402540b5970e296a059c6230b421d94a1a40a3806602d2029c053192a0f84589405387c60f9c584404b8da6091c02580a3183a0c1400b886d1f9a239c02940a38da622aa025c6d9048e005c3e783050096155405980a309ba0e1c16b40a3848e1b6402585550b36028a059cbe317e22f7c1e688ea8147012c1238305002e014c059824f02da028c7e8416d9f9a0fd415087870012247a059c04b0db2091c2aa40a3849e0e1c95f94b3248218bc051405397da2f94a6585cf08862db2025c5c10da6) (q (ReplayFast.packedGroup 6 0x43c00b83090aee0e5c89480e11daa0c0c2ea841b1c5916ce2cb89af011a005c1848107273e4bcc9d6863911d2468a2d6c5b30b7613d22cbc581218515ee71682fb0f3e1c522bcc25b0ffa10fc3d88e2d01360c0a2bbc7fd259a062c04d805d06061d6420a80388adf34e491d8d84826f118c09b833c8aab4b343e145478dce005c2f386cb05e619c414e868a8a7b0754061452d8a5a529a24dc49b0131148600b8308862b51841d2840d00a90a0618a82808423137c108451f8f6a1eac1ba451198024802286c58129290eb62eb83ad0756015430583028a07148c5dd44e38a4634121bcccaf0a2e329a11cc2e9225e14741bc41ef83de079402a4129825208e226ecbb30af2324a269c6e30d150f0657983c115e9131e3f387d90f2507f60de85e503f912c68689119069245da1edc3db1291126e14e844688b3116424d44ab98d22c141f08bdc89372c741f08cde892b08d434d9360853319d414c43d587b60f5458443c387b60f541e18b2a89071ff43c9447d967a2d0c28e8b4088b30f6c1ea8b3a870f11641c34479987a14bc61d4463a9362d5c28b8b6688bb513461e4459a4b62b0c28f8d5a88a351c4677444ba7362bba21bcc0b180e147460644358c5a302437681b08853245c43b842907ca50a2214c8d518651066093870e87ff02642eb80b687131f8c0d888c080231e0c00840ad871202b21fac5250a1e31121f7c7fd08f10f761da8588879b1ff43e1437588a61d02166c25b0341012e025872e851f0a3c580837518610a3e166828e876b18e431886a6875f4e7c767823a87134dac901404b809631dc1e78b08870f2b046ac85211ad505a60dd816886ef151c1bb437995f2305c1e58c28867b4de419e8bd8838b071460a437587ca315a1b2c66709ce4f82191cbc90d2e2f2a18fc6650f6a06cc36b43198ce208ea182c7a705eb096c2eb40118ef206cc008402d8daa00b202cc46300b1077659a843503b900c636486ae800f00c4003428b88aa0a2a179c88d002e179a177c6cf0d92005c2f3823c85d70a0c32740df806e037a095c6b702550b76a2d832285b30f9c55d42d786b60d74869405380a653da154c4831bd50a161ca82f30731094600584c6838b48c40e24167850a0942057c0af02cd0a961f28b7085270f8c1f08b58850b22b41f083e71aa109466178c5507ca2bfa121c2510b4108eea2d864c832324140c884e120f908e60968054838b2cec1e48b2c838302dc2f64199930a26241e08990832324148cc41878fae0e5a0b4c0a905b9059e38d91b70fbd0566361805c81a70e5421f8336816b0f741238c9481670314065802480ff16842ab862080970f841e48b06802f02cc00b807f17c6012c213830501a62db4216843717c22f7436480b481a701fc00b838917ce51dc5f68511038902ce00b807f0166034c03f801700962f8c0598bdf084e1f3c0b38b6d085a10dc5f08bdd08a21e7c0b48bf1079a1ffc0ac416987de023a0b3c07f002e012c5f180b3084e0e245f3816717ba10a45f0928d0a222f920b3c7cf02a614342f5872d253a2fac1df8b4b0b8e17240b38be48167303c03f801717be2bbc0b48be307960904025842717da4a0c447888710ca1ffc0598b6d085a2f843cf843717ba05663a487c30b8e2d2a059c017060a01fc5ed804b07122f9c6798ea3058a0ffca36407f8166166c00b807f1922005c0ac407f8dfe01fa05ac321279d01fe12180b3049e012c00b87cf060a1ffc0cc82470382064405a9283169603cc90e86e511162e1c36786c910f201fc1468671030d01fe367827b060a48745c3804b002e0fcc7e6807f021608e40ec83648333012c3a480b302b6093c213819907d247fc6d283988333096c3ff86c90da6005c0258243038208ec3a480b302b6093c2138293016a2d2c079889b0b8e1f0c3f0879d242e066418f839884772ec45c98cb1022e08ec1f187f50d361d3419d424787aa0f8c11a42438b3a02ce37f8c0f0166005c12180530382091c05a807f8ffe012c00b87cf0dca12c425586cf0f321d7403f878b176a1a6c785426f983a23aa123c5a1048702cc00b87cf10061a1c1218793268a0fd404742438fce023a11ccb8f170251ac5c2419198de10dc5c940b38322163405983f70322114c1fc80170f9e1ffc12d86d310a612c4a1b41c1802e1b4c1c49436832302cc1fc83f7002e1f3c0e08190842705ac6a741c1900e4e4c229825b10a61d8c0d04191816616820c6c7ff10a5055e24e903c816702cc90e80170b3202d636994368167163c05a80b30efe055c2478009002603bc3698017286e4e4c12985f716c604420abc6f91006055c025811707122ec20abc89b22ba232c90b40b3900602d41828017273e18b444d815718c602cc369857a82af302431c862d11364e4c0ab88cb099505b612580cf0221059e9c680cf01cd02d62c7801702da48740c683bf002e05b490e8167093e02d20b6c01708fa02d40acc5230da6322a05ac3bf0f1205b402580170f9e1be40c880b5042605640e085d48427005c44d807d02cd070633384e708f61e7400584c4816b4a0c44588b7105e2d2c2e387fb0382148c03e8c99031e048c05a41c182d6316ca1385768323005c29186d3161505b600b807302da48740b3818d8a2e32320b6d39f00e6200c182801708fa01944a58915254a3024316863b1076) (ReplayFast.packedGroup 6 0x181613084568a930a2c05e426d84ca37ac1278549120218120e1c1c304d90cb6196823c8e8f480405e47458c720a749c082db10251bb6a01878d28ae1d9c2eb4417860e06cc20b4629860e05622e8c1ab00a113562e8857288d704f423540498ec601221c5cb311a2508461b5838b0572084426a418d88a60632124c24911c5121637684848bcb1794314461184c618423a1c5e7002e29523a0c5e7002e291a39bc5e7002e268a395c24b0e5507e613081f88e6b1f4c3d044fd84c213f2397c67d29d5131e263888880c3092c030455184ca1542396cd270e6d1a1e05b86868e3f1c7c846441b8836021238fd16b05c2448a38ec5c503b2075c82a443b90ae3f52217c43b03ba10bc5d545dd82be053401245d183fe06dc0de854e8b8b43248c781d520f514462fa82028843171464043638b9a2e4a042c08500b90d7e288856e86a72004a54435183ba33542e88c68869f20042ee877685af0b5c1a78351084242b21a8c35306a242da16bc36305ae446c1af90aa8c6b1f4c31a442388460cda38dc7b70ae50d3e1aa834f06ae43721e8c3e307a22ac2382cce307ca2c9a197c129065d0abe021804d20923f741578fea8de31c1c38e46e3a1b2447c1b091ae8a0f47f428386ed09250f1603183c481f748045c380fa8dc31b8429993da81ef03dc32191fc8dc32aa428c8aac8db32b1c53d8625156d1a06292850f0a4e2b3232bc0f70a1512fe01280f7097d111e3408c0887ff111c1ff462b8caa342a296c52d0946129482845138202211a282c1e90c55061e0c393070d5d03ee283850501f653721c3c3870cae144a206c221081a0ef2053c0a7196d1b16324854e8d872e7c5d1862515c114b681984a92379144e2968acb0a262b6a07bc0f70f011b0628580f709891ade3ea8772831704a40c54125824a2482357ccfd072d116e3e9845a8d2f41344204485890a2442349c65d234107b62c9859507f1078e0f681e300a90dd68f288b906e913568dc84d521291a36090922e8d17074c850464d81ce482a154c3970ae60aa40c346358fb61f8c3f3815885931aec16445f7a6d647942b7441781aa08f21ecd11f215a075482e42939f360af4832415387c62bb205ac0b507b105261498d4b07ce17da098d3b929de46d425091bc810b1b1420b8085031501a6034859d029101a60a480170bce01a436786c9046205e448d4069829201a40a984430bfa4aa2034c1310f821b4c36787b1002e179c0a486c904621ffc37f8fd10df20c1c0ac846b0fd204e409e801300d20424262938b2416523422241318c6a005c2f381490d9e1b2411887ff0dfe23ac0bc815b0e920e4c2b987c302624b3231ac0170bce052436786c904621bfc47581790df21bfc7e887af002e179c0a486cf0d9208c43ff85910aca087431a846a8b8b17146948bb68a432a54327853118750f665f18bf107b22f72118c671262502960528230829319342cc891b002e1b4c0a48527226505260a485208cef005c06c46738b1e123a326c64d0dfe19dc3ad8a3110061e4c339855d02f62c6410c82290442114c37c8215082e02fc05e408f811e1cf42634677923619cc1e042f38f261d543ab82f28ce71bfc32693fb0c9a005c2f3808e861347f418480fb092508ae2c7822b26a1193e29385231539193648d85a11a1e23ea325d2ad1f9918d6089813b072518c622787ab01aa0bba1efc63507be18c45a043df87be0f5c6a84635846a33841f28b248c630f645b4462b829a078400080248c53152492c46238aca2baa069c0d30731188639a87450479180651883c085b3407c1b08fba829305241f082d88bef0a4c59e45ed87224ffc1cc43c187860f049d845eb98aa30bc1ec8c0a8bc31a6465945d9817a172607885148aef4eb42bb45c185de0c3a2d9c29b0179165e4508aa08af719f43c742478af63e8205ac247016a31a22bdd0850576416a2bcc121047915de687848d244e1a141dd456f8de203f4181452194e62a841f28a9289570bdc05e449b8cd23702235c05d01aa1d9a22bc0bd061e03c4181430ba6d60c2a225c129066d0f6e20a81c882c7178431a414f82c6053a1e0c3db0781106e17d86c087870f0c20d8b1b07922c5a20dc3e1079e33421eac51d165d0eb633f94d68737200c187436388d6444219ac12906690c5625583d508950c26321850480a33694028830788aa02f6290830680a301441fc83f7011a043c083914f273e1d249a3825b0b421d940c18055017a0df4221843f11ae19ec0e486290a8615ca05ec3f7011a043c9a385a103061d941fc825b0e92005c18481070dc202f4a1083030b660afe9439200853335546ae8b470c4a34ea05ec58d07ee060c3b283f9011a042c8a7939f11ca50cc7b794ad03921b8447440518b1e126c213841b07d61d6c1cd808d0b321da400b8309021e041c085914f273e44a41df83ad0af61f043d882ff0b020c54222821f044206f49d383bd0e0a1e34188831d00860094028808d002e0c241768073063635242318241017a115c3a3888b110e215443a887f0ade15dc13482c3057e0d8c33b82988aef14bc655449b8b1e106c04680170612041c9cf857b0936165c8f0449b88361e44046801706124dac894849b0b32005c5e8449b8eb617e436a84b90fba126a20dc08d002e0c24083939f07e215e49cf83f10e86023412d914f020e))))) (q (q (q (ReplayFast.packedGroup 6 0x67c0d0879d063902ae055831c85031804214427d834213d213bc1070cf2142a139c02106720b5c8ea8e5f0bf64e3212ac021002e118c6a483cb06e6008400b846307961e049be424f981614c4547422f806609ca114c6b30b5215048fa844c844f0d34977406d8b0a01b2112cc1d1b4a4a5c0058e2d044a115437f86e7001202dc08b879f0e6a3f42112c30f24724a5c0058e2d06d219a416882230442085c3cf8dc10706369401094b705ee116c1e688ef07ed00560068015011108762aa839683f715f4488404da08e01347d641f787560a8a0f7cad908760b9411341e398622d2c62941dd8b0a16820e4c625189502a626e8bb10a3a02a20b9c52f1761057605b85dc8297092c100814b02ba05ca0e0c66108f506d65e4852f178d06b60d6852509c506b6676852f19dd04de0108017026d06a62978b94833b09dc23d4195849606720c2c1950309067607381fa832f1ee43d886cd02b1055e0cb84a902ad065e8e0849f20a106562918525195d061664e852f193d01b603681848317006c1938e2c830f163443740a98152061c5d7842b1771061e21984391a5505de2e7836282eb07741ed843106a104d61ab813482e707dc0e081e282b703542494147a3aa10da09fc50308f1034e05580d30689040e31f86370d4d03be8ab82ab0f9503b615f85f681b70a0406d40e584c201bc01240dba57a0d42069c5bd099502a66468b8d085a320a041c01909320b8c253405785fe1bea023c6350b1500860238307020e00842cd8449086a180a023c0210eee0314065824f02aa1644146804704be1ca4322827d1b9222c431984d503ce1522023c59d00421ddc06280cb049e05542c8828d002e011c0d6864502ea18fc1438836808f1ddc082828d016200840aa80570b2206740ca81ef03e206f402387490d5d011e01081550eee041414680b100ae06740f781f100c206540de819d0eee04142ce8021019e093c0aa859107e602f414d91cf06be0cc4246863b03510086054810b0b3a005c355802102ee114c054840b017a21f42c8828d008e12047e84047808e008405e81770152114c2058105049e164409f828d1fa2124c3bc86392702105416d4047804202f40bb80a908a6102c0828591053651f48e7877902ee3c3c3d3841507790086054810b004202dc054824f002e020c0ad80d30e16345c95b947d01b6011c769827d028e0e4c31980a10845036e95b838f07321d2c3b340d381a64ab405440d3833a093c054828d0162020c0ad8057027e005c9f985910042041405e840b1fa21de43a48397030e04a420a85e30391020e2ce828d002e1aac0da80ec804302a408580e50042056c14680170b3a1aac0764081810240342519006810312a4252917c8043164414680a90162034c6d2805701065404081808101ca00846d280a90206020c127819b0892141c06d4021888a1f043df822f0ae64c1c01086c481a7039405480170b2208742ce80d304be19a438586ec81a7039407792bf02e6345c05480170e921e2c385878d01a503be00b80e5043a16740a1828d01db05e447540e5834a06ac14680a901620394076837b00ae02a40ce840a81db0a3405480b1049e09e402b87c10f7e15cc0ce8205051604fc99b825481cb093c00b828d0152088c112860b0b3606d41bf80bd0bee2f44a5b80e505da04bc305809f0446093c14694b7019a15cc012842f053e0bfc2ed40a98ed602a405b818b045203b4077859f020e4afa0c5d459010602a40d1876b252e1a0ca2c8083252e02a405b8081045e068c2ce859b0b221dac1278017031611a405b80bd26d60c6c16b86650c0e147c3668bd083170c1c00b832f0d5605e40cb84b122ea0f6c0c541978d5612541a891908153065c05481070bc30c1c22444d9802e1b720cbc76b09b202a40cb854884db0d649fa418b83161d8a054c0e71b4a02a20e1c2ab22b1062ea2085e081531dac3cb80e7010608941118221049e02f4176812f038618f439c87490c8e09b409687bb0cf602a407a83b1031509b60ad8591051a191c13685728a0f056c1128223049e02f4176812f03861ce43a485068f2f039c22280bd03860bb4097478fa24a126417084a6886331fc2188b888ef31204181856f13e11b769308bd0830f15cc35785bb030d10be12d80f487b710bc1a8433185364e041ed428d86620a3406280cf019605543bc824f242a042c777428d849e1de4198828d010602040aa85610b361f3421ac01d133e14bc39b428d82aa0a342b0922286630cc4455833108ea10d4041827c886b15a419885910b36020c04087790ace093c0838307086a0e6436e822f04b6141e182839507321ee40c54435820e005c0b78081086a139c283831b020e066c127830700aa020c04082d70f1e007411784448f1f0b5c00b80ff04ba1f8ca6d9313290a402c24e9004886b139c21a43319e060cc23c5c26304ca02dc36e82548663093c3bc94b3051b15a40d641e5860e01520d4c1a903ca07fc11281b7066a0fa419b41e586ce079414683308f130c1c0f743db891a473a1b1ccad06c63272054c0a907b516fe9c5928705b61e942df47839a4a1e0628c8d1e8a6b14d429785171af51de6781876a8eef093c3b9c77302211dae3b5877381e202f23b5c24f1da11d9e3c68dc108451d8ea208bf08eab199c6e0475389de22aa136d3e504d9) (ReplayFast.packedGroup 6 0x2c94b801b0026049c0ac826307ee0fe435594d90f621f041be83670bae0c1433686c70ebe1d549a84193817a01c478781270b9101c609380bd05ee0bec078845502b200843cf816900e2200498e868d09363f341fb83f9065e0c8421f83970db61452038c159017a115417d82f7024e1e7c03881698d7a098c0cf85d51f9a19a41f740718d5601c20b2c51d1a2101c601080bd024e01c4073832f05ee0bec22a80550d7a098c7e68669247235f4a11843f0c1223ec11e80a1034205a42d08485067901c605e82d30f3e049c17b82fb08aa056401086bd04c64ab40b2819308161ab420a80710c960fdc1fc83bd0f4e1332038c65d0b121a9406680708327049c05e82f700421aac2d0864b03060fda0b2c19f0baa192a093c0bd05f6115401086bd273e043c8a78e2d0f3e05943e087b90d5a175c639823f00be049c3064165804202f49cf8e2d229e369408785d104ee0bdc17d80f108aa01540ac81650326071c11f805f25320224021827f057e081c102871a857f0e3c2d3427f900211a41d98206838f05646d28021017a4e7c71685d100aa1154087914f02ca064c3cf810b05ee0bec20a81c705020a2c98e8c730eaa0b241af836b04fd0a2e078802103be06c4285835f09ce13ac1e6857082cb098c0b28391082a0382144c33d02d31c742e2908303a6433a0a8c5ef0b41028631a86910b41015635e824b00aa4d8c0b4815127d211042b2928880ab17f414480f100424f4497e824b0d7a02843d886ad00aa060c2d082fb0e290a26078802127a2092c35e85fd01421ab422080551c5a10c42c382fb0bad0286078802125fa092c0ac86bd04c64dbc78780a101961e7c0758289079a16820acc28b0cca1cf43da87ab1b824f4401086bd04c60564489428b85f602f213fd14b05ae114212ac28b22661c640e241df8042014400f4181a0ca441417190ae81571b541e38158811750341bc401f84aa163c0458255002e2f44010818108a6060c3b28577003e50cc010810b047e02ac3f2418180e606020c7c2bf2231060600b8d830042118c6a488fb22aa090422f888b105e4ce40c7408b84aa010c010808b04aa060401089150b1e50d20c7c3730f05060612a80210eca1d641fb82550ec24bcc00b87591b061f8c010846301fe063c1f3825c81170604045418f802e2f4423a84b704aa1d943ae818f00421f9c2b381df047e15a414241df8eb218320c7c01704aa1d8497987591b061d943a6827700e60c6c13f84590042005c2318d49048245540c7836103bd095624a8255002e00842318d4907ca360c13b83d70e320c6a24ac017092a008423180731a9209042f9882f11164a0c03980170042118c24a8d49048217cc417888b073e01cc00b802108c612546a482410be620bc445882b116a05ac6bf86df26b904de09b831a892b388473144939f92128c7df447da1aa128c86d41c3838644aa234c80108d111e640384698342187222cd119093a4452227c44f08b24382227c44f0cc211a423c844f089a127c7e54479a342438a227c44f004211e47e590e9093a2454871444f88f2113c7e54479895243a2234c6ff21d211a42548fca88d3005c22c844f21c104ae33f82610255116625284a31f961134874444f8d421134874849d21c5113637f8277061d0d8e5628a79156a189455f422b8e7a08aa0bbc44d0b4103760d4836302ee0372189c3130a3614c467a444d913e1544687406b890215bc9758778808f011c9a180d8808f15a4187830703d207842f3844d01921774035856503e64cd4070806925fa011428281550aae1b2c36880470b421e4422740478512011a227c5691fa1113697e804501ae15940f9856b0d6e229c8d942a5854a2dfa224c30f017a1b9c181418f802e118c6a48255031d10d601a8ba486a3242c486427b8cd20d4413d41bf802e10d2038c105081606fc038413d860e04f2222c45704b60fe2217c6bb085d0f8e1f183e107ce34c21f1cb3907c62cda21dc021002e11f221acc31185e147461444318c1e02920fbc7db0fa60bac0fb433b8fea0f8c19d42a380fa09043fc8699212e0a8a216c6c11081108e32f940e805700ac1b0834d85761a8a043c4232312021c254900e810f108c8c4842d094645fc021849d2302021c0d190c7069a443c0d5917906aa3c0c455856120f2154c2739187230a047c8c1408780ca021a217c66709ce1b5a216c423231210b424e9180885b10bc216917e885f108c2519188885b00842119189095224548074423884610ae37f86928847460424b917f230205bc24f900e82571bfc32e812b25810e3e3ad848281130224010808a869b36941a643519afa0e4a112c00b04490d368078c1d094a45fa112c225266d0d160108050847f041c11f433182b2056a197c3f928460fda0c3c187275a01a2193c079152908b62c1822c85a31984180415d840206e40ae422f8fc61fac18f86b6806700cc72d822e857f0b848b242ab8ffe197c3d586c90dee113c2bc4127824e20fa14fc021061d06a60d48adf00422a0c2cd8531172506a614f81a917250a8e1f0845e853f0a7c2c68b8f0c4a2e2214fc599172d06a60d480170a622a0a146c28d0fee42c2146cc530fe23152095c12b08c109de00b869304ed0a2e22c8c2715ee0f5c6024277802e0ed42c4802102de042c00b82770d564e7c3bd8679060e)) (q (ReplayFast.packedGroup 6 0x18b46048447060e18e43428747099614042f080d30b761ed42b943078c5a302431c87471e5214042f040ef81de456a0e1c90d06a2070a055c3070155071e18381c686f70c1c225412b860e04aa1bcc307285908ae183822a86ef0c1c2344375860e11e2052c30701490cc61838330845b0c1c11642ab860e0aaa0a5c3070295056e183815a80af0c1c02b4373860e11aa1b7c3070ef90dae183841a86d30c1c346410d860e04320f8c30703e10cd61838334868b0c1c2bd4129860e04a2096c30702590b3618382cc86770c1c20c431f860e0c7a197c3070bad0bd618382f480230c1c0084329860e2162192c30706dd07e618381f886430c1c3cd4193860e064a0a1c30702850c2618387e8860b0c1c38742e3860e194a169c3070ba90b3e183878685930c1c2304249860e0922162c30709f90afe18385ae855f0c1c205402d860e00b2146c30711010006183800081ab0c1c06a421f860e087a10ac3070429082e183820a83a30c1c0e841b3860e06ca09dc307027504e6183813882430c1c0904113860e044a070c30701c1017e183805e81330c1c04c4077860e01da02ec30700b90a2e17f86be851300fc767427f860e1c220accf7102b109f6638851918d509ee1ab844e84e70a7405e4263970e53742db419f860e067a12ecbd1002e46ca121c5330a322af211fc16b0ff6513a044c0430111009e1cb80270725089e11f8fbd044e090c02190db093a022486b4243844e11f211fc2270952436a113c22721aa11342528fbc844f05bc7de842b093e435a112c69b0675087601392388413186437a4207860615bc861407b80f601f453c41a1802e008458041978b0206c2066c0cd03ae075484540cd8d1646b2049c0ed017902069b580bc80ab075c0e990a2809f0d141874027832e013c1bd836907060e0494b92ad1b4a015460e8027019a068410386ff294652e4104809305c606a41c2852d01020ff41138aa310e6149c6f442099f4a128c7d7420786d20dec02a8c1d1b4a0e0495680cd061d068660e838106d20dec0cb92ad1b4a015494b8009019a4acc183830f0dfe1be438081a1017a0c1c3ed85590ade12447e841bf860e0682066c25b019a065400b8208832f065c1bd8381255a14da0cbd2ad06f601540df8c1d00e619a41b4825f257a065c37f94a31fa20c1c38086f9017a10840358583042a06840d983c7015e1a24481419786f619a402a81bf183a01cc36b86bb07ba500ca2b8457032e15b20dfc6d3183a19a4187825b04be0da41bd92ad00aa4af494b800b001201cc1c18457017a081c90085f726d61aec3a2806b047a3dc42a281be840f02f42e4825b24ae008495e820707d61d1436682430479081e01083f7040e22042ad4209817a115c2e483ad294605ce0b984dc840f0c1c00b825b08ae0a9c2ac827d2805013e1c082091b4a4a5c02794c30952124a102c25b08ad07ee00684568113019404441cd87ea11720e3c0c503c20edc20541bf8ebe527a093c63b024d03a618380e8832f019c399400d802e00320c9c2610e55062e02782ae82d3190c184415984c20dd20a3c6d10a8d04b612586e8824f18cc1bb410d8ffe18c2066c017001a4af2054c3ed11ba237a042c085233a127c80e4085893a12a480a4071801a0c3a02ac225252d00e601083f0801b4d240068071027d003601c8071017a0bdc17d845502b20084131931d0daa049c2d08197021a121402a800d04f60e440a3400d817a0bdc010931d0072168402a8d0f021a049c17d8911091607ec242863b0bf2098c22a86d5032e1af4050807102b202143e880a9001a04b40c5929704e610da054c33708da0b4c20a80cd08ee100a02ac021263a00e42d080bd05ee049c17d810d122216140388485037e07ec2fc86bd051a015451c82c5077e0fdc1fc845f27020c8444788870622203405488d110fe482c19e8d830a6a308c2028c24821b098c35e8021263a1b5405080390b4205641e386110a8a1c8c086832507ed043601080bd00720bdc98e85a102b2015422a80f10bf21b54308854504c60f1c35e80a10e46043417d819702d24e7c39085bf25260a2a086c0211e1e043427880cd065207342b94169804202f401c82f7263a168468788fb0daa18442a28263078e17e422a82fb032e049c02a80e70b8605a458f84f50ad20a220b4c1b109ce23aa093c6ab007301c405e82fb08aa056407f86bd04c6049c01c931d0daa11841f7867d04b900e609380bd05ee0bec078845502b2008435e87550936500c2c4816900720d7c2db838f09ca120c4d585e3079a23ac21f83c080730e3c3fe93590042064c087914f25e600e48ab86ad082a0e441404193898e3f420b4c159024e1af42c4838f0ffa4d642418755017a115401092871c5a004c218810f07123f42093c071017a0bdc17d84550baa1e443bf879f0f5e4a1c09381b118e60b3a093ce2d00264a1c36a83ff036219ca038c0bd05ee0bec22a805502b2049c0388f0f250e38b4005801b252e064c3fe81690f5e1ec40e38791106253647f681d903520f6c17283eb11c2087426d86ef0841071e0ac80bd08aa0bec17b8127032605a43d880711c5a002c94b80550d7a3f342c4931d0d2616dc05482b129f9064e05e80711c5a002c94b812705ee064c3558fcc8327064c05e805500e2008422a82fb05ee4a1c0d880a91c5a) (q (ReplayFast.packedGroup 6 0x3320c5c5530316159c455866708f6013408184a92389062e45581030aa6062c84f84a91f55062e270866708f6002c45581030ad2154c08e8567031644d487291c7209207541b081b504060e840808aa5154e225421e8e2c831712a4333847b001622ac08185690aa604742b38fc51fba412c0ea83610caa06d410187b124b2131481f81c10e4a062a0e0ce930066046417090091c9e3ffa0ccc25919e105ee2c6859b0b32358c6a08b4f0c4a35ba081c6610cfa070435480090b1e4eba018c18d00620fda07ac59707a22a8455d83c9156500ee01d905501ea3c0c865403b807603d486584a921a2307485586ff0cc2127c18090cd2172158433e82ad219e48bc21184e10e5e113c32c8513217a00346cb92f4807700ec7dd40f5807612947dd403b889a00ea044c7b90f620c140fd83b105fe0cba01dd0d10076128c865403b82de434424e8089219900d63808080805f00d4017803b1f350346068826305b103467e98fe31f650326344806f0589029e333842f078e0852047c38b05d100f61df803d00ea005c2f380a7011e082c3ad83c0811f0efc01e8075002e179c04740a788861bfc3434075819200f41df830f04960344220844301ea09dc05e8103076a01d41e080a7241203c43bd8013066a05ec140889f05a223fc24081f881eb110c01e873d077e03861c783c081a300f41df80d101920f72068c73d090617f422d40c9a6861b5436686d3007a1cf41df800d01920fbc33c830108ad0326070803d077e098413280b71462110c0cc403d877e23ec07a84290bfe110c068803d00260b7406494ac81eb08dc2fe820f0bce23ec1df80bd061e00f43ff86e700ba06340e1829d01ea476201ec03d08b5079e0f380cb018a0edc157417b864a05ec059420f91f60efc030820f046f110c214420f8bfa116c0ae80138012004c2d9823a82bb092c99a80b70166057410140498dce1ffc024818c836b083c18a8b73036a2f0c3a78017150a08945db420f862a1da45b983231792083c0da8bc30e9e1dd447c8891176e083c45e839f063a2a12107cbb7046e0c520dac20f178e14c40da80171509083e18a8bb70fea0aac5d4876503061da42ca8ae504820f9422f888b110e20bc42a887f0546005c4038a8500f21f1c28d820f17821b9402e879516e61a6c16082830d8e23a41888bad0842101a151c595062a2f2434a8bb715ca0f941558ba90eca060c3b48b730d5601f415182831a1e1c9c4748051084240aa155c36705562b921b3c3150ea20f4c1b38bc90d2a1dd447c8891073e2eda1b3c31506ce1fd45db4367862a005c542857f0d362dca18ec02115c90c5618e83150c2606d218ec017150a14c418acbcb0b322f1a155c021150a16542988bc684f700841fc83f10eb60cba139c367083900de01b83610d45098e1aa827a84ab1cec39884d70e2907ee1759250838709cc1dd40618f561ed401e805d0f7e02dc30380bc807b00f43df87bd0ad6080a01ec56b03f61f8c0108665007a070c6e087ab0f6a1cf4030821188ae015c05e40618f7e07ec08587bd00c20084332803d038637043f187ab0f6a1cf41b480bd08ae0a6c8f288fb010907ee01e830e8387033c9a1403d8f7e02dc3da87ab0e220bbc17586650d92159c3a486710f7e1b4c00b87bd0e7a15ac101803d07e601a20cbc2ed025e135a069c3f1053a115a05ac7ab0f6a0aac1b4404180822362053c3150b3a02d2049d1b30da647da02bc05707ed020637c80930102029a056c8ab01a5029e04980ad002e179c35d87b106de13240538013060a1122049c6cf002e179c35d832f0d221ec4314836f0f8247941b986970a02024c600844881271f043d886cf002e179c35d832f0d2218a41b783730d2e4e2c04940f58fb6005c6da80d90f6206fc08b8f0f01ea0c0c02284f283270b941ad8cb88293005c90b84ed0bbe0362077c0f3025a16c2070c02103264e7c8a7810b04ee007412583bf01de3694455814904221aec8eb80e127d1052613b802104a903be1df81fb04c6343c0c98021032e005c147810b04ee3694297851902ce052428480ef085e070a131c1930042065c00b828f02160a240318ecf008614bc28c8167029214442fa826326d611bc3df8572832f064c1df802103f61d6c1d7803f0bd2010c004939f0216065ca6d85fb063a13ec2db419780421d6c1d7803f070a042c2ae9223003e13ac0cb41fb832607ec01088fb078600741c14385900a51421c1c277077e21ac41e41fb8042064c47d83c3002e0efc0068da510c607ea102c017001a081491c41fb8f1a1cfc22185ec83f30f743c741938326071612587728327005c1df80cb018a064c0e2823b0fc607ea0e2c0cf00420e0429281c4832703140658105003a00840c98789076e110c1e14193877e031406580cf020a092c00b838323e619fc0fc81930db60e142118398870b00842d983c287073c0c1c180c5019e04140c9862f0d1248547e8438380de3f421c0c021002e3454010801707c20f2459940d381a6070a1a8c001091d08961228224804b00942a6839c86970e9415743498026104c07c4307a0ce075489c42518e0609442278349010d09461a58816840f4c749a140ef8ba2369423880ee81a711c46d285d101a603be083800d0946125c07782070179034e0468251017a034c9b5859b04b9034e2c881a308e2) (ReplayFast.packedGroup 6 0x1ed43d5802d03a20382081c017011903863d580630f6a0c140fd82eb0f7e1ef433280e1002e0084117805725ca05da070c0630f561ed418282eb0f7e02dc332808d165217043208717101d02ee0568045808a02ce00b813e80eb005c022c64f0a4100fe01286170b8e184c3ce87490da600fc010825b017635240ef8463011614bc28b874302460a3419e8d83087218942d58d75111e150c41c85c31ba606bc07380b109d250940ed403f8f3a179c8fb82e702c61b5432140258c26052400b8c850166148c0da81490042005c2978b4f00ea171c0128d1b07964ac40a480170a4614bc2e38075016606d40128d1b00422d3c309882f02150096291852f0f3a005ca67861304ba03cc0818d630a861d9430d81830b86374c2c592d101c2085c2608487004a18842b9803f008a1362081c5230042005c2978b4f0c2608fc31281ad1ade096c38a40b38292005ca67861304ba03cc01080750b8e06f41bc817b0986040c2db87dd24b22abc2f28539016605fc2978523169e358c68d8171117620cc085d23f027d040e309825d0b8e01d40a480f302f613fc12581bd0002057426084c3002e14bc29194cd0bba04b405981fd23de12041a2819d0bca09c43d48185020634dc66582c7021652e20bdd1fd0fba4c3a059c0b302f504b61bc80f302fa04b40bdc24b043e16c20a4c0750c2609742e39031012f1e743728d09012e13043ff805d0bce188434288c70a15025e3ff80810f8501f610081ff114e14ea03ac17b0042005c291852f1ad2172c0da80750c26185430b8c8508be222c41788550042005c03a809704ba04fc03e82131ac6163ca6280bd02920b020bdc5230a5e1d04309825d20621b9405e936b06be05ec344818c838305641af41b38366315c0e08c550a661494550931d187d06ce00b81b3187e149c55041b3836607060e08c57002e2a8429586d3187d0706379852f18ad06ce1038c54812f2c2c59d8097169e06cc97e81b5251e222c47985990b1a2d445a49133061906ce04b8b4f0a5e2d320cfc32b0fe5025e37f809682930a0c1af4097817a005c04680cd14f214c45a6807b15ee146c5a392011676052458582450b322d44899869b044a025c4758faf0e9e222c5a4885505862bdc1348b1d05c20b94a5c94a305ee09ca070c0e104b9066612e85b72061064e0258c7283031d5c34f84d2805f00bc1b68fd70052417a0b7c7fd10d601720b4c5b703bd00d635d80350dad056e8188a91236505463fe822a828b2e1ca7f850a828342bc0c082df05ca41d2027c151028205bc2b485671e0636940ad800d0276089c2cc804f05ae0e6413e90af0e3e09b40a2415b9b4a05440a085690ace2ca416b83990dc105460a0816f0ea63c0c2b482030ace22ac3338043016e005c3658da50e020f1459482d707320bcc11a83130b3616348e586c30632334c2e2414186ca1d1a09dc1df23ed04761a18370822b19f49d4402d827600b2052c267077e0ac4165867f0dfe535a04dc1b305f2029471682fb10c20792041c0a304d645a2026c6f90319012e2fc81410f5e1edc08e81150f821ef4010804d059a096c2b0801700ea003447d93590eae012c05e80f100d60c0c04d82a728fa020a0a0c15b037e1ebc3db811d0042005c0a0876502a1056e3d787b7023a008400b81150f821ef437a945704b619a42b2840105ae08d438285290bde0f7a08ec0170cba515c08e41158f6e1ebc0ad81690cba04520b4c5ef0f6e1ebc2b0915711d6035497985f902d1062e8ab92f311d505a60c587c10f7a05a433485650c460b5c0d641698f1a500c3e080b728ae1b5c0df86bb103205a20c5c7c1016e1edc3d786cf0d92062c37286290ac2455c4758309091230220c5c2150c6a04e42b0915682f70d7c17b85f682b7056c2fc87af0f8202dc3de819f04121bdc3c6415b8f7a120c2b088eb1356455a0a0c75b063e0e3a090c4ed248d01ee03d832715ed04760cf811582421aa2081c4cb0b6a16e42df8902819b033400b80e104ba16342cd85990206149c28786d9159d040e1b1851b0531038606685610aa6003c372850b0446482c066800f15221b9421640df9f363eac7d880371f31033600780df019a0c2c1c340df819a003c12e842f292103369a4800f06161a04121817a809b0384214402b818a0edc3c4400f9e061584333847b0012003c026802a80ab2e1c7f6404d8f621ee40ad8583042a1e3420b402b8316199c23d800b023a15a445591cd0206154c2b3802b009a033402a865906ba204443888ed0d4621341788f990576415a02ac44f00aa046c1ad8141104a212408a819901be064c2d184c5238506667d882bb214904561ad939711920b9485240cd8ace04742b481031156062c2a9802b009a080c1138115211a075406641158206047401b82cb29b2479424081150b22163c1fc404d8406066402683d9074e06d20ccc44f060e0334833404da39a013482981d9019b13840da404d90e2075c32881b509c24192015c20308ce199c23d800b023a4734026802b20c6447c8599139226e37840e9811b0e0e194441181b51152486c29f85a30aea1314240913121f202542578198805700ac371835b06ba113a015d1cd0056104435191ae805700ac22791c92146046c315402ba39a1964066811b0056342c41290a1109238ca066d1cd069a439a015d21f0056)))) (q (q (ReplayFast.packedGroup 6 0x16847b784ba803300e4169802b002e003401c845700220fac8f2841f0fb602dc3e88019057e199c07a4019802e003401c8457083e00640108051043a00ac00883eb23ca163c3b48339017a02dc07f940301f2133c03082a91e4e053c04880c7005e1e3c0989125094e12b45ea80a322f9018627885690aa6473407691bf01521bc40ab40198f560b8a008c017001a00e405e802b016e00841fc80d30022026c015821d002e003401c845700420fc41d1806100c602f406994d707f202dc02882d30d720b24333857308de006204dc017001a02f401c802101a6535c1fc80610056014416985690b1e01ac00c808d8f3e05d2030c0bd01e20084028816d049602f40788017001a00e422b9403273207940de81b700c200ac10e802100a21dcc781808d03e2054405c4039817a03c401580b70042014400b8039049605b4117825b0ee6079c1f84039807208740158679017a0bfc0108051013653642c080171a920cf421c808a8137160433c802b043a0084028800d002e00e404d808b01db0a442788074813719e440d822f0522026a01cc7dd0faa1f8c05e80f100560084028801700720c7c1a9403984a652dc972402b8056008400680170072199c3dc87b101de3ad407640398f8200ac00b800d08ae09ec1be837f025615cc23780f480570084028800d005600e439c80bd0b02039c2e4819f032e1b5412e40398056008402881c48057005c08180cf01961bf4082802b088600e2081c7e30e72040c05e82ff081a096c01c41038e721f740068021084a096c1a583f081df02f4176812f02de0842076c45706760842049c0bd26d600342b7806f05da04bc03580ef257a05cc9b586932945012601087ff0da60124040859b0e8e024a024c7ff00920fa410e81a5017a1be419482ef02064dac076879f01a9012636486cf0da61ffc01085e7017a0124081879d03824daa081c0210b36024a024c0490e260fca05dc6ff01e901d60f784a90281019e1508067028901ce27c84b2807f2b8c0a98adc807b0c3c618803d0b3202ea01ecc53007a2df401094ed10be4abc445888f00ea172c4178839187a313c039828f007d01ce3ce81070e6e040c25c873d0ffa21ac0708792807f00f45be85cb189e1fec08381a1004200fc606820d07f23b649ab803b00e602c42ab864c807f00f45be85cb007e313a083c03d16fa171c2f78c530a964aba01ec0210e6e4bf401e8c53169601d461e801f024502ee0d9858d0175040e081858f1895040e0108051077e06840b58103020e222c45d882f02163dfc681813318360fac106859903c6171c239813e82170efc081888b105e0684120849f0be5041e4488103a506166462940f5802a3f4206dc13f22ba073205fc279074102e6010801709761112059ce2d00d502b601080b30b0602b2059c00d0042005c3f180b3263a1b543668605014102ce00b87e326920662056cc730b4102ae025845a810f0a4c15c82b71f5d01e6128808706ae040a03ac07500f2133c00b92fd027d01e603a92fd0c9d01d605680ab00f2171c09280b3153a02e43ce899f099e539c06c830f0ffe01d43e184b90e9202f42f5804907e641ea03ac99f0ffe1e7436786c9006a01d497380bd0df208f411186ad05d60c0a059c4cf016501e640085c725ca01e205dc0170342072461840798b8e02b42e6830f00f2133c05d8a930a36025c61440bb8b3602ec2938a72817716342cc81b30a4e189454c40799536166c57e80790b32163461681b3188e217421c8bea815b02ac5bd93490a4e2a02055c5cf015a005c05540ad8a522df2055c52b1501026e5f6809b151a005c5f785f90a522f9204dcbed0bf214ac5f2408d808e05840f981f503c24e340ae824902fe00e2026c7db009901d6324812680cb1adc2af4063884e036a02fc6cd015501363e9822c80871c34114402d82964c0a00ac44d0ba2369400f8017008600549a180ac802b007c00b808d034e010c016801503361c0430e80170df202f4176812f00ea1b2c36882d524024dac2b7809b01da019494d87a3066100b600f8701002e02340d380150c3a010c0cd80bd0ba236949898a5b0ebe017a00ac043003e005c046819b0e021be405e85d11b4a00b42b0859b0b3a1644026801514b6017e0a380ad00e9005600f8017011a16742cd801501ea14c43964015805a36942e880bd003e1be43808017011a068c02185610b3a164402681a7002a018c1cc8395050a02ec19b840f00be15bc3e24063805a36942e880bd003e1be43808017011a068c02185610b3616742c8804d002a0ccc128824f015a4d04189404d85da04bc31d86410c66044c60482310c8e4dac0bc818a8087007c02180630e0201343d78304809b02f4176812f053a0132021c01f002e023405e82fd0bc21be4380802d0ba60f140d381a3002a15cc237936b027a18742c8854f0b5a097200fc30f003e31cc18785d10095007e187800d017a007c18780211d9e010c087806329b60a24083800d017a1744016816903be4794237806b0e4a227c35d80bf0ae60c5c794401f8ba215bc00f410386820d6485440e1828619e43bd832e81771af417c86ad0bc1021e2278087067e0942016c02d0f7a31cc999402d817600b407080bd011a00342b7813a81c30a7c05dc02d0dfe1b4c08181ab031202ea04dc5f726d61a1404d402d8516) (ReplayFast.packedGroup 6 0x44005830e8007000c8108037002200c4808803b007e13440909024807f00dc01f80a5000604d4810403b8006408401b8fa309be004480880a5004a04d48164003806e099c0089011014a00940014037806e528c7fb801b04ce004401482cb01fe3c0c7d194bf099e00ea01fc025205900ee00a801701b500d6010808f002e08e421d8381079e0592003c85b002200540258007088602fa003c85b0cd2097c00392390022012c63987b90f6219a4010825f04b616dc0d880d50d7600d4164805f0b41001e008804b18e61ee43d88021002e09746a486cd000e096c314816f0b41001e010801708c600ec003831a800b00840024009840a004401f9239252e002402587b905ea1ec4182875b015900fe01f80bc805b005407394b3260600b4457403f802a039c00b80f10b920444125803f02e60034945403f802a11c4a51403b802e04da015c02b0e7e4d12015c0ab0905002e05e80f104be005401291f309ee490c90486630156002400594b304b6009c01d87fd013200ac33f855c8077005492194b30cc6008400b88fb256a23ba01cc01504dd001600b8004803f004422d86b7016e1ff404c87930cfe115a00dc029003e3c0c00d908b09c246b4008804a8037007c00d8f032115006e00f801b183a007e9ec902b002e007a014c031061d006e008804f0596448481580290162464401880cd09ce46ac04a830f020200348b4814101061ad4204835506ae006c1fd8227151646c201bc03100e100ce01f88c5054900c601880bb002e179c00886cf0da61ffc364800f00661b9400a806900de3dc413f40338da6003c0088033002a01a2019c6cf0cd63dc410a402f806600bc0c782bb09424452019cfa11fea0b847e940318da6033200dc567002215a403c4019a6d6019a003c3d7007500069528007049602f43b980f10001001e008830f02c222bc02385650ad205340af85e7254a05540e58069013a2e1c17f86eb000e07ac03480e5012201bc2f38481275a163c25f8429032201ec8098fa11fa607bc32d8434800f0c3c95280bd0002001c03b81e50372057c2b480e500d1001e00392a502aa088410c81150b0a52cc2d0804d0736038a000c1e903c200040f280e90b0a01aa003c24d00320004003850d017a4a941a8804d00d603f4074915d06ea0c3a003c019017a0bb4097824d254a05542c9858503ca1a3c1fc8006803306e40dd858d016602f2003c0bd01e203f4187933f030d0016147852f02cd000e06684ef09ce13c42678011006215a406891cd0072006432c82751096000c0038ffd05c20012003d1cd0cb209d4425881f108647e4003801b05c2400408f85531ffd006e01980c103aa400428d8eb0800f3f1c7db86b5071a154c7e24005a08214f47e14003801a03342788569239a004406880390062000c00c865904ea2114405884911b6212c40f882709de133c00d93ad0aa64f747e29019208e3fac003800520921dc433a85330d39006e35e800d09ce08cc97a4019819a13bc2738018800703342b4801101a200c427784e700060066827844f208a047c2a9904a800f1bfc10391f6800703342788569239a004406880390cb209d442191f9006213bc27384cf0aa600dc04a80031f8e3f147e085a500e5000e04a84650cb209d44258827108647e442782570022001c001901b1b9a40e482384f90236487c08e8043096a202402c81cf0eda1dbc358805b0081000e32c81d5023e3a4c061801b206e000c17282e109f2409c7ff834705da0bdc00c40379f8600dc81f4039819a15a400880d1006213bc2738fdb1f663f7c08f85531fb900c62b480cd09e2154c06f402f810e091a015d47306d60c0a012c7850dfe0a1c05a401b9d2611fc08c90088033025425a84b30c4e169414a8fea802300441878019017a006c900880700561b4c040401b80921be405e80110bce00c400d802500921be401580110bce06041b783f6803700640158807009200940178321091a006c09c402f8b1e09cc0f640258032201c02486f900561ec4012402b8dfe006497e802b002a12ac10e86d30022036403a86d30022036400c880700561be400a8049004a1ae40d488350f5e4acc2b480f50d9e0562015c0190be21b4c00880150032201c2f3802b005e199c2b3800f00c900be00c932304360124369801101b203d4a5186f9017a112436980190022179c0868031069e233460080af084100ae0248019100e00442f385610f5e03d406a86f9006202f2012c05d05a6015c0fb401b869202f200cc01b0da6006200dc011061d006600890310dfe0044818825d0dca1b3c36480cd008a08742f38b29009202840df8215022e0cbc04b87990032002c16d84c502b6480407d810900aa088c10d807d0cee0a5c06e4019a062097437287ff0d9e1b2402285e70032006c453865701ee056460082b51fda0a5c0128c9c8033011412e82db098a035c057815b240203ec14b8c9d004a0152008c011007206fc00b800d007200843e987db05a60842008c02100a200e400b800d08ae00641fb83ab017a0a7400893ad005e0e8c01580b70362029c049402f84a60dda008c017001a00e422b802100320fdc028821d005600bc1d580610976005c006803908ae008400c83f7075202f4078825303ca0a6c008802b016e01440a7809f01cd018600b86ab063e158c2ec402f80fe)) (q (ReplayFast.packedGroup 4 0x528c44f80130111001600b80010a5e00f2001c0030002064c079800a8007000400a819302da0112000c0150006092c00080051f9a343c00e8007183a002408880cb038e079c9208ed30c661352004c223020a008a002c0030496064c00a800501e61dcc067825c800b000c12580150222032c06280c900090006001824b0326005400080090032003c0b6825c801f088c07882ce8013000400180151f9a001c0028105005900160c98015002e05b412e858103310006001824b002a00848f28fcd0002001c0ca82791da6041492080270c6604a41bd806d01d5000e0078193000a003c0158193001200ac00a800f005e000c130875b017a120c3d682548007006c15e8002805f00ac130800f032600bc004875b0e320234241825501790026010808f23ca00640048034805f003c0c980048057003c00a80211f9a001c159802b00a610a447d80330cde10cc1f1402b802a00aa007c015001e00bc015cfcd000e00aa017c00d002a064c00b803900623c0c21780fb0e4a00bc0454031801e13ec07a400f802a064c01088eb010a168460e81dd001e160c23b84751f9a00748f2806f0d1222e439293ad077212fc25e832c8017005c30f400987c20f2401083d50701000e00580031faa19a40148c1d20424904004400b80063f5400890110062) (q (ReplayFast.packedGroup 1 0x40258025002e0034070865d003e1aaa000c193000a000400a800b000602f49008017027e12f49b594e7133e008400686d5085e17dc2b7806b0142) (ReplayFast.packedGroup 0 0x290022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33766 : (runProg 6 (evenMask 217) (s33766,get4 s33766 0) p33766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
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
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h84 h86 h88 h96 h104 h106 h108 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33766 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u126 Z3293 126) 127),Z6789,(R u1 Z5 1)⟩,⟨Z721,Z4412,Z721,Z721⟩,⟨Z1464,(R Z5223 u84 84),Z1464,Z1464⟩,⟨Z2401,Z6063,Z2401,Z2401⟩⟩,⟨⟨Z172,Z3591,Z6974,Z172⟩,⟨(R Z915 u86 86),(R Z4751 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u36 Z1773 36),(R Z5354 u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2632 113),Z6218,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3880,Z7191,(R u40 Z366 40)⟩,⟨Z1174,(R Z4934 u84 84),Z1174,Z1174⟩,⟨Z2016,Z5577,Z2016,Z2016⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6464,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4194 u84 84),Z7604,(R u79 Z556 79)⟩,⟨Z1328,(R Z5073 u86 86),Z1328,Z1328⟩,⟨(R u108 Z2219 108),Z5833,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3109 108),Z6670,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,Z6829,(R u65 Z31 65)⟩,⟨(R u79 Z747 79),Z4502,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1496,(R Z5252 u84 84),Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6098,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3665,Z7031,(R u65 Z226 65)⟩,⟨(R Z964 u84 84),(R Z4782 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1828 36),(R Z5388 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2684,Z6256,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z434 65),Z4014,Z7245,(R u65 Z434 65)⟩,⟨Z1262,Z4973,Z1262,Z1262⟩,⟨(R u40 Z2040 40),Z5629,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),Z6512,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z605,(R Z4240 u84 84),Z7675,Z605⟩,⟨Z1366,Z5106,Z1366,Z1366⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5955,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3162 127),Z6719,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,Z6859,(R u65 Z64 65)⟩,⟨(R u15 Z764 15),Z4606,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u126 Z1536 126),(R Z5286 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2534 113),Z6132,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z270,Z3745,Z7096,Z270⟩,⟨(R Z995 u24 24),Z4872,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1911,Z5438,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6310,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4068,Z7304,(R Z484 u42 42)⟩,⟨Z1292,(R Z5008 u96 96),Z1292,Z1292⟩,⟨(R Z2108 u42 42),(R Z5722 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3005 106),Z6555,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4290 u86 86),Z7795,(R u79 Z657 79)⟩,⟨Z1395,Z5157,Z1395,Z1395⟩,⟨Z2343,Z5994,Z2343,Z2343⟩,⟨(R u126 (R u118 Z3223 118) 126),Z6739,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,Z6909,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4688,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5318 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6176,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,Z7136,(R u15 Z308 15)⟩,⟨Z1082,Z4907,Z1082,Z1082⟩,⟨(R u40 Z1939 40),(R Z5538 u96 96),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2834 127),Z6416,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4130,Z7424,(R u106 Z504 106)⟩,⟨Z1308,Z5045,Z1308,Z1308⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5803,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3061 127),Z6600,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z702,Z4352,Z702,Z702⟩,⟨Z1411,(R (R Z5196 u84 84) u86 86),Z1411,Z1411⟩,⟨(R u106 Z2379 106),Z6030,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3256 127),Z6761,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z6812,(R u65 Z19 65)⟩,⟨(R u15 Z727 15),Z4452,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1471,(R Z5229 u84 84),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6070,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3615,Z6988,(R (R Z190 u84 84) u100 100)⟩,⟨Z924,Z4762,Z924,Z924⟩,⟨Z1810,(R Z5361 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2636 113),Z6230,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z390,(R Z3911 u86 86),Z7216,Z390⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4941 u86 86) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2027 u104 104),Z5584,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z6480,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z567,(R Z4202 u84 84),Z7631,Z567⟩,⟨Z1332,(R (R Z5077 u86 86) u96 96),Z1332,Z1332⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨(R u108 Z3113 108),Z6691,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,Z6835,(R u1 Z36 1)⟩,⟨(R u79 Z751 79),(R Z4522 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1501,(R (R Z5260 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u49 Z2515 49),Z6104,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z7040,(R u65 Z237 65)⟩,⟨Z969,Z4818,Z969,Z969⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5404 u86 86),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6270,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z446 65),Z4028,Z7253,(R u65 Z446 65)⟩,⟨Z1268,Z4977,Z1268,Z1268⟩,⟨(R u40 Z2044 40),(R Z5654 u96 96),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2987 u62 62),Z6530,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4254 u86 86),Z7702,(R u108 Z610 108)⟩,⟨Z1375,Z5118,Z1375,Z1375⟩,⟨Z2312,Z5962,Z2312,Z2312⟩,⟨(R u127 Z3166 127),Z6723,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,Z6871,(R u65 Z68 65)⟩,⟨(R u79 Z785 79),Z4616,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5299 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6147,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z282,Z3756,Z7107,Z282⟩,⟨Z1026,Z4878,Z1026,Z1026⟩,⟨Z1920,Z5477,Z1920,Z1920⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6336,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R u106 Z489 106),Z4086,Z7334,(R u106 Z489 106)⟩,⟨Z1296,Z5023,Z1296,Z1296⟩,⟨(R u106 Z2116 106),(R Z5729 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u126 (R u106 Z3010 106) 126),Z6560,(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨Z669,(R Z4300 u86 86),Z7850,Z669⟩,⟨Z1399,Z5162,Z1399,Z1399⟩,⟨Z2350,Z6007,Z2350,Z2350⟩,⟨(R u63 Z3234 63),Z6745,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,Z6917,(R u65 Z127 65)⟩,⟨Z875,Z4704,Z875,Z875⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5329 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6188,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3847,Z7171,(R u15 Z318 15)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4916,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1957,Z5553,Z1957,Z1957⟩,⟨(R u127 Z2846 127),Z6434,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4146 u96 96),Z7441,(R u15 Z518 15)⟩,⟨Z1316,Z5052,Z1316,Z1316⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5808,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3071,Z6615,Z3071,Z3071⟩⟩,⟨⟨Z708,Z4362,Z708,Z708⟩,⟨Z1423,(R (R Z5202 u84 84) u86 86),Z1423,Z1423⟩,⟨Z2383,Z6038,Z2383,Z2383⟩,⟨(R u127 Z3260 127),Z6768,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,Z6818,(R u65 Z23 65)⟩,⟨(R u15 Z732 15),(R Z4470 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1481,(R Z5235 u84 84),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6079,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z194,Z3619,Z6993,Z194⟩,⟨Z935,(R Z4771 u84 84),Z935,Z935⟩,⟨(R Z1814 u100 100),(R (R Z5369 u86 86) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2660,Z6242,Z2660,Z2660⟩⟩,⟨⟨(R Z401 u104 104),Z3980,Z7227,(R Z401 u104 104)⟩,⟨Z1235,(R Z4948 u86 86),Z1235,Z1235⟩,⟨(R u40 Z2032 40),(R Z5600 u96 96),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2940 113),Z6490,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4210 u84 84) u96 96),Z7640,(R Z590 u44 44)⟩,⟨Z1336,(R Z5083 u86 86),Z1336,Z1336⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5869,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3117 108),Z6700,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,Z6845,(R u1 Z40 1)⟩,⟨(R u79 Z755 79),(R Z4540 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1506,(R (R Z5265 u84 84) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z247,Z3704,Z7044,Z247⟩,⟨Z978,(R Z4827 u96 96),Z978,Z978⟩,⟨Z1892,(R Z5413 u86 86),Z1892,Z1892⟩,⟨(R u49 Z2712 49),Z6282,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4044,Z7268,(R u65 Z452 65)⟩,⟨Z1283,Z4987,Z1283,Z1283⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z5661 u96 96),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u126 Z2992 126),Z6536,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4262 u86 86),Z7731,(R u15 Z621 15)⟩,⟨Z1382,Z5134,Z1382,Z1382⟩,⟨Z2326,Z5978,Z2326,Z2326⟩,⟨(R u126 (R u118 Z3212 118) 126),Z6730,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z6882,Z88⟩,⟨(R u79 Z791 79),Z4634,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5305 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6159,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z291,Z3762,Z7115,Z291⟩,⟨Z1048,Z4889,Z1048,Z1048⟩,⟨(R u40 Z1925 40),(R Z5510 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u118 Z2791 118),Z6346,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z496,Z4100,Z7349,Z496⟩,⟨Z1300,Z5027,Z1300,Z1300⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5748 u96 96),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3025 63),Z6572,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z684,Z4318,Z684,Z684⟩,⟨Z1403,Z5169,Z1403,Z1403⟩,⟨(R (R Z2369 u42 42) u62 62),Z6016,(R (R Z2369 u42 42) u62 62),(R (R Z2369 u42 42) u62 62)⟩,⟨(R u127 Z3248 127),Z6751,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z139,Z3557,Z6929,Z139⟩,⟨Z886,Z4724,Z886,Z886⟩,⟨Z1712,(R Z5337 u86 86),Z1712,Z1712⟩,⟨Z2594,Z6195,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z334 79),Z3858,Z7177,(R u79 Z334 79)⟩,⟨Z1142,(R Z4923 u84 84),Z1142,Z1142⟩,⟨(R u118 Z1969 118),Z5557,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u127 Z2852 127),Z6446,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,Z7458,(R u15 Z531 15)⟩,⟨Z1320,(R (R Z5062 u84 84) u96 96),Z1320,Z1320⟩,⟨(R u106 Z2182 106),Z5823,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3086,Z6626,Z3086,Z3086⟩⟩,⟨⟨Z712,(R Z4380 u96 96),Z712,Z712⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5206 u84 84) u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u106 Z2387 106),Z6050,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3269 63),Z6778,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,Z6823,(R u65 Z27 65)⟩,⟨(R u79 Z743 79),Z4494,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1492,(R Z5243 u84 84),Z1492,Z1492⟩,⟨(R Z2477 u44 44),Z6088,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u1 Z207 1),Z3637,Z7006,(R u1 Z207 1)⟩,⟨Z943,(R Z4778 u84 84),Z943,Z943⟩,⟨(R u36 Z1821 36),(R Z5384 u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2666 36),Z6250,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u1 Z414 1),Z3990,Z7235,(R u1 Z414 1)⟩,⟨Z1247,Z4967,Z1247,Z1247⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5621,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2952 113),Z6496,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z599,(R Z4232 u84 84),Z7648,Z599⟩,⟨Z1340,Z5089,Z1340,Z1340⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5915,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6713,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,Z6852,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),(R Z4548 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1514,(R Z5280 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z6126,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z262,Z3722,Z7056,Z262⟩,⟨Z985,(R Z4853 u96 96),Z985,Z985⟩,⟨Z1897,(R Z5420 u96 96),Z1897,Z1897⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6302,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z473,(R Z4058 u86 86),Z7289,Z473⟩,⟨Z1288,Z5000,Z1288,Z1288⟩,⟨Z2083,Z5694,Z2083,Z2083⟩,⟨(R u106 Z3001 106),Z6546,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4270 u86 86) u96 96),Z7745,(R u79 Z646 79)⟩,⟨Z1390,(R Z5140 u96 96),Z1390,Z1390⟩,⟨Z2338,Z5988,Z2338,Z2338⟩,⟨(R u126 (R u118 Z3218 118) 126),Z6735,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,Z6901,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4644,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1628 u24 24),(R Z5313 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),Z6168,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3773,Z7124,(R Z297 u86 86)⟩,⟨(R Z1072 u86 86),Z4894,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1931,Z5524,Z1931,Z1931⟩,⟨Z2806,Z6406,Z2806,Z2806⟩⟩,⟨⟨(R u106 Z500 106),Z4112,Z7359,(R u106 Z500 106)⟩,⟨Z1304,Z5034,Z1304,Z1304⟩,⟨(R u106 Z2167 106),Z5792,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3050 127),Z6590,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z691,Z4338,Z691,Z691⟩,⟨Z1407,Z5187,Z1407,Z1407⟩,⟨(R u106 Z2375 106),Z6025,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3252 127),Z6755,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3575,Z6970,(R u36 Z159 36)⟩,⟨(R (R Z911 u84 84) u86 86),Z4742,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u106 Z1758 106),(R Z5343 u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2621 113),Z6202,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,Z7184,(R u79 Z343 79)⟩,⟨(R u88 Z1158 88),(R Z4929 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1978 40),Z5564,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6454,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u79 Z545 79),Z4178,Z7577,(R u79 Z545 79)⟩,⟨Z1324,(R Z5068 u84 84),Z1324,Z1324⟩,⟨(R Z2212 u44 44),Z5828,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3101,Z6660,Z3101,Z3101⟩⟩,⟨⟨Z717,Z4402,Z717,Z717⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5211 u84 84) u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6058,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨(R u63 Z3273 63),Z6783,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3295 127),Z6790,(R u1 Z9 1)⟩,⟨Z722,Z4422,Z722,Z722⟩,⟨Z1465,(R (R Z5224 u84 84) u96 96),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6064,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z178,Z3595,Z6978,Z178⟩,⟨Z917,(R Z4752 u86 86),Z917,Z917⟩,⟨Z1785,(R Z5355 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2633 113),Z6220,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z380,Z3881,Z7194,Z380⟩,⟨Z1181,(R Z4935 u84 84),Z1181,Z1181⟩,⟨Z2019,Z5579,Z2019,Z2019⟩,⟨(R u88 Z2903 88),Z6470,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4196 u84 84),Z7611,(R u79 Z557 79)⟩,⟨Z1329,(R Z5074 u86 86),Z1329,Z1329⟩,⟨(R u108 Z2223 108),Z5835,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3110,Z6671,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,Z6830,(R u65 Z32 65)⟩,⟨(R u79 Z748 79),Z4506,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1497,(R Z5253 u84 84),Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z6099,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3666,Z7033,(R u65 Z227 65)⟩,⟨(R Z965 u84 84),(R Z4787 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5391 u86 86),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R Z2694 u100 100),Z6258,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z437 65),Z4016,Z7247,(R u65 Z437 65)⟩,⟨Z1264,Z4974,Z1264,Z1264⟩,⟨(R u40 (R u36 Z2041 36) 40),Z5643,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z2961,Z6518,Z2961,Z2961⟩⟩,⟨⟨(R u108 Z606 108),(R Z4242 u84 84),Z7682,(R u108 Z606 108)⟩,⟨Z1369,Z5109,Z1369,Z1369⟩,⟨Z2295,Z5956,Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z6720,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z6860,(R u65 Z65 65)⟩,⟨(R u15 Z765 15),Z4607,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u126 Z1545 126),(R Z5288 u84 84),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2535 113),Z6136,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z272,Z3746,Z7098,Z272⟩,⟨(R Z996 u24 24),Z4873,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1912,Z5439,Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6311,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z485 u42 42),Z4072,Z7321,(R Z485 u42 42)⟩,⟨Z1293,(R Z5009 u96 96),Z1293,Z1293⟩,⟨(R u106 Z2110 106),(R Z5723 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3007 106),Z6556,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4292 u86 86),Z7816,(R u79 Z658 79)⟩,⟨Z1396,Z5159,Z1396,Z1396⟩,⟨Z2344,Z5996,Z2344,Z2344⟩,⟨(R u126 Z3226 126),Z6740,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,Z6913,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4694,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5323 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),Z6182,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,Z7144,(R u15 Z309 15)⟩,⟨Z1084,(R Z4910 u96 96),Z1084,Z1084⟩,⟨Z1942,(R Z5539 u96 96),Z1942,Z1942⟩,⟨(R u127 Z2837 127),Z6420,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4134,Z7425,(R u106 Z505 106)⟩,⟨Z1310,Z5047,Z1310,Z1310⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5804,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3062 127),Z6607,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z704,Z4354,Z704,Z704⟩,⟨Z1412,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1412,Z1412⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6032,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨(R u127 Z3257 127),Z6763,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z6814,(R u65 Z20 65)⟩,⟨(R u15 Z728 15),Z4454,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1478,(R Z5231 u84 84),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6071,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3616,Z6989,(R (R Z191 u84 84) u100 100)⟩,⟨Z925,Z4764,Z925,Z925⟩,⟨Z1811,(R (R Z5364 u86 86) u96 96),Z1811,Z1811⟩,⟨Z2645,Z6231,Z2645,Z2645⟩⟩,⟨⟨(R u88 Z391 88),Z3943,Z7218,(R u88 Z391 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4943 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5587 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),Z6482,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z579,(R Z4204 u84 84),Z7633,Z579⟩,⟨Z1333,(R Z5079 u86 86),Z1333,Z1333⟩,⟨Z2241,Z5857,Z2241,Z2241⟩,⟨(R u108 Z3114 108),Z6692,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,Z6836,(R u1 Z37 1)⟩,⟨(R u79 Z752 79),(R Z4524 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1502,(R (R Z5262 u84 84) u96 96),Z1502,Z1502⟩,⟨(R u49 Z2518 49),Z6106,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,Z7041,(R u65 Z238 65)⟩,⟨Z972,Z4822,Z972,Z972⟩,⟨Z1871,(R Z5405 u86 86),Z1871,Z1871⟩,⟨(R (R Z2698 u84 84) u100 100),Z6272,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z447 65),Z4034,Z7254,(R u65 Z447 65)⟩,⟨Z1274,(R Z4980 u96 96),Z1274,Z1274⟩,⟨(R u40 Z2045 40),(R Z5655 u96 96),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2989 u42 42),Z6532,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4255 u86 86),Z7709,(R u108 Z611 108)⟩,⟨Z1376,(R Z5127 u96 96),Z1376,Z1376⟩,⟨Z2314,Z5964,Z2314,Z2314⟩,⟨(R u126 (R u118 Z3208 118) 126),Z6725,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z6873,(R u65 Z69 65)⟩,⟨(R u79 Z786 79),Z4628,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5300 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z6148,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z284,Z3758,Z7108,Z284⟩,⟨Z1038,Z4879,Z1038,Z1038⟩,⟨Z1922,Z5478,Z1922,Z1922⟩,⟨(R u118 Z2782 118),Z6338,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z491,Z4088,Z7339,Z491⟩,⟨Z1297,Z5024,Z1297,Z1297⟩,⟨Z2121,(R Z5730 u96 96),Z2121,Z2121⟩,⟨(R u106 Z3011 106),Z6566,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z671,(R Z4302 u86 86),Z671,Z671⟩,⟨Z1400,Z5163,Z1400,Z1400⟩,⟨Z2352,Z6008,Z2352,Z2352⟩,⟨(R u63 Z3235 63),Z6747,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,Z6920,(R u65 Z128 65)⟩,⟨Z878,Z4710,Z878,Z878⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5332 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6190,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,Z7173,(R u15 Z320 15)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4917,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u118 Z1958 118),Z5554,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z2847 127),Z6436,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4154,Z7443,(R u15 Z519 15)⟩,⟨Z1317,Z5054,Z1317,Z1317⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5811,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3073,Z6616,Z3073,Z3073⟩⟩,⟨⟨Z709,Z4370,Z709,Z709⟩,⟨Z1424,(R (R Z5203 u84 84) u86 86),Z1424,Z1424⟩,⟨(R u126 Z2384 126),Z6040,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3261 127),Z6773,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,Z6819,(R u65 Z24 65)⟩,⟨(R u15 Z737 15),Z4478,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1482,(R (R Z5236 u84 84) u96 96),Z1482,Z1482⟩,⟨Z2454,Z6080,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z200 1),Z3620,Z6997,(R u1 Z200 1)⟩,⟨Z938,(R (R Z4773 u84 84) u96 96),Z938,Z938⟩,⟨(R Z1815 u100 100),(R (R Z5370 u86 86) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2661 36),Z6244,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z406,(R Z3982 u84 84),Z7228,Z406⟩,⟨Z1236,(R Z4950 u86 86),Z1236,Z1236⟩,⟨(R u40 Z2033 40),(R Z5604 u96 96),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2943 113),Z6492,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4218 u84 84),Z7642,(R Z591 u44 44)⟩,⟨Z1337,(R Z5084 u86 86),Z1337,Z1337⟩,⟨(R u108 Z2274 108),Z5875,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3119,Z6706,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,Z6847,(R u1 Z41 1)⟩,⟨(R u79 Z757 79),(R Z4542 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1508,(R (R Z5266 u84 84) u96 96),Z1508,Z1508⟩,⟨(R u113 Z2527 113),Z6118,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z255,Z3706,Z7049,Z255⟩,⟨Z979,Z4836,Z979,Z979⟩,⟨Z1893,(R Z5415 u86 86),Z1893,Z1893⟩,⟨(R u49 Z2717 49),Z6284,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z459,Z4052,Z7269,Z459⟩,⟨Z1285,Z4988,Z1285,Z1285⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5672,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u106 Z2994 106),Z6538,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4263 u86 86),Z7738,(R u15 Z622 15)⟩,⟨Z1383,Z5135,Z1383,Z1383⟩,⟨Z2328,Z5980,Z2328,Z2328⟩,⟨(R u126 Z3213 126),Z6731,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,Z6884,(R u1 Z91 1)⟩,⟨(R u79 Z793 79),Z4636,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5307 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6160,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3763,Z7117,(R Z294 u86 86)⟩,⟨Z1063,Z4890,Z1063,Z1063⟩,⟨(R u40 Z1926 40),Z5519,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u126 (R u118 Z2793 118) 126),Z6348,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨Z497,Z4104,Z7350,Z497⟩,⟨Z1301,Z5030,Z1301,Z1301⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5750 u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3037 63),Z6580,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z688,Z4322,Z688,Z688⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨(R Z2370 u42 42),Z6018,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3249 127),Z6752,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z141,Z3560,Z6935,Z141⟩,⟨Z887,(R Z4734 u84 84),Z887,Z887⟩,⟨(R Z1737 u42 42),(R Z5338 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2597 49),Z6196,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,Z7178,(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),(R Z4924 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u118 Z1970 118),Z5560,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2859,Z6448,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z539 79),Z4172,Z7476,(R u79 Z539 79)⟩,⟨Z1321,(R Z5064 u84 84),Z1321,Z1321⟩,⟨(R u106 Z2187 106),Z5824,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3094 u44 44),Z6627,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z714,Z4388,Z714,Z714⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5208 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u63 Z3270 63),Z6780,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,Z6825,(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z4496,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1493,(R Z5244 u84 84),Z1493,Z1493⟩,⟨(R u108 Z2493 108),Z6090,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u1 Z213 1),Z3639,Z7012,(R u1 Z213 1)⟩,⟨Z960,(R Z4779 u84 84),Z960,Z960⟩,⟨(R u36 Z1822 36),(R Z5385 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2667 36),Z6252,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3996,Z7237,(R u1 Z415 1)⟩,⟨Z1248,(R Z4968 u96 96),Z1248,Z1248⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5622,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u113 Z2953 113),Z6500,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4234 u84 84),Z7649,(R u108 Z600 108)⟩,⟨Z1341,Z5102,Z1341,Z1341⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5939,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6714,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z6853,(R u1 Z45 1)⟩,⟨(R u15 Z761 15),Z4590,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1517,(R Z5281 u84 84),Z1517,Z1517⟩,⟨(R u113 Z2531 113),Z6128,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z263,Z3724,Z7058,Z263⟩,⟨Z986,(R Z4857 u96 96),Z986,Z986⟩,⟨Z1899,Z5422,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6304,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4060 u86 86),Z7291,(R Z481 u42 42)⟩,⟨Z1289,(R Z5003 u96 96),Z1289,Z1289⟩,⟨(R Z2104 u42 42),(R Z5717 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u126 Z3002 126),Z6547,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4278 u86 86),Z7763,(R u79 Z647 79)⟩,⟨Z1392,(R Z5144 u96 96),Z1392,Z1392⟩,⟨Z2339,Z5990,Z2339,Z2339⟩,⟨(R u126 Z3219 126),Z6736,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3524,Z6905,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4678,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1629,(R Z5314 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2551 49),Z6170,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3774,Z7125,(R Z298 u86 86)⟩,⟨(R Z1074 u86 86),Z4898,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1933,Z5528,Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z6408,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4116,Z7367,(R u106 Z501 106)⟩,⟨Z1305,Z5042,Z1305,Z1305⟩,⟨(R u106 Z2169 106),Z5793,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3051 127),Z6591,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z692,Z4340,Z692,Z692⟩,⟨Z1408,(R (R Z5193 u84 84) u86 86),Z1408,Z1408⟩,⟨Z2376,Z6026,Z2376,Z2376⟩,⟨(R u127 Z3253 127),Z6756,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3578,Z6971,(R u36 Z160 36)⟩,⟨(R (R Z912 u84 84) u86 86),Z4743,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1761 u100 100),(R Z5348 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2622 113),Z6204,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,Z7185,(R u79 Z344 79)⟩,⟨(R u88 Z1159 88),(R Z4931 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1980 40),Z5572,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u88 Z2892 88),Z6455,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4190 u84 84) u86 86),Z7587,(R u79 Z550 79)⟩,⟨Z1325,(R Z5069 u84 84),Z1325,Z1325⟩,⟨(R Z2214 u44 44),Z5829,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),Z6662,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z718,Z4406,Z718,Z718⟩,⟨Z1447,(R Z5213 u84 84),Z1447,Z1447⟩,⟨(R u106 Z2392 106),Z6059,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3274 63),Z6784,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3296 127),Z6792,(R u1 Z12 1)⟩,⟨Z723,Z4438,Z723,Z723⟩,⟨Z1468,(R Z5226 u84 84),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6067,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R Z188 u84 84),Z3613,Z6979,(R Z188 u84 84)⟩,⟨Z922,Z4759,Z922,Z922⟩,⟨Z1808,(R Z5359 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6222,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3885,Z7199,(R u88 Z382 88)⟩,⟨(R u88 Z1218 88),(R Z4938 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2024 u104 104),Z5581,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z6472,Z2912,Z2912⟩⟩,⟨⟨Z562,(R Z4198 u84 84),Z7622,Z562⟩,⟨Z1330,(R Z5075 u86 86),Z1330,Z1330⟩,⟨(R u108 Z2224 108),Z5853,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3111 108),Z6672,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z6831,(R u65 Z34 65)⟩,⟨(R u79 Z749 79),(R Z4518 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1499,(R Z5254 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2512 49),Z6100,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3668,Z7035,(R u65 Z232 65)⟩,⟨(R Z966 u84 84),(R Z4790 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5393 u86 86),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z2695 u84 84),Z6260,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4018,Z7248,(R u65 Z440 65)⟩,⟨Z1265,Z4975,Z1265,Z1265⟩,⟨(R u40 (R u36 Z2042 36) 40),Z5647,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2965,Z6522,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z607 108),(R Z4244 u84 84),Z7688,(R u108 Z607 108)⟩,⟨Z1370,Z5113,Z1370,Z1370⟩,⟨Z2300,Z5958,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z6721,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z6862,(R u65 Z66 65)⟩,⟨(R u15 Z766 15),Z4608,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5289 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2536 113),Z6139,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z275,Z3747,Z7104,Z275⟩,⟨Z1023,Z4874,Z1023,Z1023⟩,⟨Z1918,(R Z5462 u96 96),Z1918,Z1918⟩,⟨(R u113 Z2744 113),Z6312,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z486,Z4074,Z7332,Z486⟩,⟨Z1294,(R Z5010 u96 96),Z1294,Z1294⟩,⟨(R u106 Z2112 106),(R Z5726 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u126 (R u106 Z3008 106) 126),Z6558,(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4294 u86 86),Z7837,(R u79 Z659 79)⟩,⟨Z1397,Z5160,Z1397,Z1397⟩,⟨Z2345,Z6000,Z2345,Z2345⟩,⟨(R u63 Z3232 63),Z6742,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z6914,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4696,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5327 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6184,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3832,Z7160,(R u15 Z315 15)⟩,⟨Z1093,Z4912,Z1093,Z1093⟩,⟨Z1955,(R Z5540 u96 96),Z1955,Z1955⟩,⟨(R u127 Z2840 127),Z6426,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z506,Z4136,Z7431,Z506⟩,⟨Z1314,Z5049,Z1314,Z1314⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5805,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z705,Z4356,Z705,Z705⟩,⟨Z1413,(R (R Z5199 u84 84) u86 86),Z1413,Z1413⟩,⟨(R u106 Z2381 106),Z6034,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3258 127),Z6764,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,Z6815,(R u65 Z21 65)⟩,⟨(R u15 Z730 15),Z4456,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1479,(R Z5232 u84 84),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6072,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3617,Z6991,(R (R Z192 u84 84) u100 100)⟩,⟨Z927,(R (R Z4768 u84 84) u86 86),Z927,Z927⟩,⟨(R Z1812 u100 100),(R (R Z5365 u86 86) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2647,Z6232,Z2647,Z2647⟩⟩,⟨⟨(R u88 Z393 88),Z3976,Z7224,(R u88 Z393 88)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4944 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2029,Z5596,Z2029,Z2029⟩,⟨(R u49 Z2929 49),Z6483,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4206 u84 84),Z7634,(R Z588 u44 44)⟩,⟨Z1334,(R Z5080 u86 86),Z1334,Z1334⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5863,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3115,Z6698,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,Z6838,(R u1 Z38 1)⟩,⟨(R u79 Z753 79),(R Z4534 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1503,(R (R Z5263 u84 84) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2524 49),Z6108,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,Z7042,(R u65 Z239 65)⟩,⟨Z973,Z4823,Z973,Z973⟩,⟨Z1873,(R Z5408 u86 86),Z1873,Z1873⟩,⟨(R (R Z2699 u84 84) u100 100),Z6278,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z449 65),Z4036,Z7262,(R u65 Z449 65)⟩,⟨Z1277,Z4982,Z1277,Z1277⟩,⟨(R u40 Z2046 40),(R Z5659 u96 96),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2990 u42 42) u62 62),Z6534,(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨Z612,(R Z4258 u86 86),Z7727,Z612⟩,⟨Z1377,Z5129,Z1377,Z1377⟩,⟨Z2319,Z5966,Z2319,Z2319⟩,⟨(R u126 Z3210 126),Z6727,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z6878,(R u65 Z70 65)⟩,⟨(R u79 Z788 79),Z4630,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5303 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6156,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z286,Z3759,Z7109,Z286⟩,⟨Z1045,Z4880,Z1045,Z1045⟩,⟨Z1923,Z5495,Z1923,Z1923⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6339,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R u106 Z492 106),Z4092,Z7340,(R u106 Z492 106)⟩,⟨Z1298,Z5025,Z1298,Z1298⟩,⟨Z2122,(R Z5738 u96 96),Z2122,Z2122⟩,⟨Z3018,Z6567,Z3018,Z3018⟩⟩,⟨⟨Z676,(R Z4306 u86 86),Z676,Z676⟩,⟨Z1401,Z5167,Z1401,Z1401⟩,⟨Z2357,Z6013,Z2357,Z2357⟩,⟨(R u63 Z3242 63),Z6748,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,Z6921,(R u65 Z129 65)⟩,⟨Z879,Z4712,Z879,Z879⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5335 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z6192,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3849,Z7175,(R u79 Z328 79)⟩,⟨Z1129,Z4919,Z1129,Z1129⟩,⟨(R u118 Z1960 118),Z5555,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z2849 127),Z6438,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4158,Z7444,(R u15 Z525 15)⟩,⟨Z1318,(R (R Z5057 u84 84) u86 86),Z1318,Z1318⟩,⟨(R u106 Z2179 106),Z5812,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3075,Z6619,Z3075,Z3075⟩⟩,⟨⟨Z710,Z4372,Z710,Z710⟩,⟨Z1430,(R (R Z5204 u84 84) u86 86),Z1430,Z1430⟩,⟨(R u106 Z2385 106),Z6042,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3262 127),Z6775,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,Z6820,(R u65 Z25 65)⟩,⟨(R u15 Z741 15),Z4482,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1490,(R Z5238 u84 84),Z1490,Z1490⟩,⟨(R u40 Z2468 40),Z6086,(R u40 Z2468 40),(R u40 Z2468 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,Z6998,(R u1 Z201 1)⟩,⟨Z940,(R Z4775 u84 84),Z940,Z940⟩,⟨Z1817,(R (R Z5371 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u36 Z2664 36),Z6246,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3984 u84 84),Z7229,(R u1 Z408 1)⟩,⟨Z1241,(R Z4955 u96 96),Z1241,Z1241⟩,⟨(R u40 Z2034 40),(R Z5605 u96 96),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2946 113),Z6494,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z593,(R Z4222 u84 84),Z7643,Z593⟩,⟨Z1338,(R Z5085 u86 86),Z1338,Z1338⟩,⟨(R u108 Z2275 108),Z5879,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3124,Z6707,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z6848,(R u1 Z42 1)⟩,⟨Z758,(R Z4544 u96 96),Z758,Z758⟩,⟨Z1511,(R Z5277 u84 84),Z1511,Z1511⟩,⟨(R u113 Z2528 113),Z6120,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z257,Z3716,Z7050,Z257⟩,⟨Z980,(R Z4850 u96 96),Z980,Z980⟩,⟨Z1894,Z5418,Z1894,Z1894⟩,⟨(R u49 Z2719 49),Z6290,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z462,(R Z4054 u84 84),Z7280,Z462⟩,⟨Z1286,Z4989,Z1286,Z1286⟩,⟨(R u40 Z2050 40),Z5676,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u126 (R u106 Z2997 106) 126),Z6539,(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4266 u86 86),Z7740,(R u15 Z634 15)⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨Z2329,Z5982,Z2329,Z2329⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6732,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3510,Z6889,(R u1 Z92 1)⟩,⟨Z811,Z4638,Z811,Z811⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5308 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6166,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z295,Z3765,Z7118,Z295⟩,⟨(R Z1070 u86 86),Z4891,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1928 40),(R Z5521 u96 96),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6402,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u106 Z498 106),Z4106,Z7352,(R u106 Z498 106)⟩,⟨Z1302,Z5032,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5790,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3045 127),Z6587,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z689,(R Z4326 u96 96),Z689,Z689⟩,⟨Z1405,Z5179,Z1405,Z1405⟩,⟨(R (R Z2373 u42 42) u62 62),Z6019,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨(R u127 Z3250 127),Z6753,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3566,Z6943,(R u36 Z151 36)⟩,⟨Z888,(R Z4735 u86 86),Z888,Z888⟩,⟨(R u106 Z1755 106),(R Z5340 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2598 49),Z6198,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,Z7179,(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),(R (R Z4926 u84 84) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1972 u104 104),Z5562,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6450,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z543 79),Z4174,Z7567,(R u79 Z543 79)⟩,⟨Z1322,(R Z5065 u84 84),Z1322,Z1322⟩,⟨Z2189,Z5825,Z2189,Z2189⟩,⟨(R Z3096 u44 44),Z6628,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z715,Z4390,Z715,Z715⟩,⟨(R Z1443 u96 96),(R Z5209 u84 84),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2389,Z6054,Z2389,Z2389⟩,⟨(R u63 Z3271 63),Z6781,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3375,Z6826,(R u65 Z29 65)⟩,⟨(R u79 Z745 79),Z4498,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1494,(R Z5245 u84 84),Z1494,Z1494⟩,⟨(R Z2504 u104 104),Z6091,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z7013,(R u65 Z221 65)⟩,⟨Z961,(R Z4780 u84 84),Z961,Z961⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5386 u86 86),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2669,Z6254,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z420 1),Z4002,Z7238,(R u1 Z420 1)⟩,⟨Z1259,Z4970,Z1259,Z1259⟩,⟨(R u40 Z2038 40),Z5623,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2955 113),Z6504,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4236 u84 84),Z7657,(R u108 Z601 108)⟩,⟨Z1343,Z5103,Z1343,Z1343⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5943,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6715,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,Z6855,(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4592,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1532,(R Z5282 u84 84),Z1532,Z1532⟩,⟨(R u113 Z2532 113),Z6130,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z267,Z3739,Z7070,Z267⟩,⟨Z990,Z4868,Z990,Z990⟩,⟨Z1900,Z5429,Z1900,Z1900⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6306,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z482 u42 42),Z4062,Z7295,(R Z482 u42 42)⟩,⟨Z1290,(R Z5004 u96 96),Z1290,Z1290⟩,⟨(R Z2105 u42 42),(R Z5719 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 (R u106 Z3003 106) 126),Z6548,(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4282 u86 86),Z7767,(R u79 Z648 79)⟩,⟨Z1393,(R Z5145 u96 96),Z1393,Z1393⟩,⟨Z2341,Z5991,Z2341,Z2341⟩,⟨(R u126 (R u118 Z3220 118) 126),Z6737,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,Z6906,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4680,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1630 u24 24),(R Z5315 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6172,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z299 u86 86),Z3794,Z7127,(R Z299 u86 86)⟩,⟨Z1075,(R Z4904 u84 84),Z1075,Z1075⟩,⟨(R u40 Z1935 40),Z5530,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z502,(R Z4122 u84 84),Z7392,Z502⟩,⟨Z1306,Z5043,Z1306,Z1306⟩,⟨(R u106 Z2170 106),Z5794,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3056 127),Z6592,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z693,Z4346,Z693,Z693⟩,⟨Z1409,(R (R Z5194 u84 84) u86 86),Z1409,Z1409⟩,⟨(R u126 Z2377 126),Z6027,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3254 127),Z6758,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3579,Z6972,(R u36 Z161 36)⟩,⟨(R (R Z913 u84 84) u86 86),Z4745,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1765,(R Z5350 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6210,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,Z7187,(R u79 Z346 79)⟩,⟨(R u88 Z1161 88),(R Z4932 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1990,Z5573,Z1990,Z1990⟩,⟨(R u118 Z2896 118),Z6456,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4191 u84 84) u86 86),Z7594,(R u79 Z551 79)⟩,⟨Z1326,(R Z5070 u84 84),Z1326,Z1326⟩,⟨(R u108 Z2217 108),Z5830,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,Z6663,Z3106,Z3106⟩⟩,⟨⟨Z719,Z4408,Z719,Z719⟩,⟨Z1452,(R Z5216 u84 84),Z1452,Z1452⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6060,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6785,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3298 127),Z6808,(R u1 Z18 1)⟩,⟨(R u15 Z726 15),Z4440,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1470,(R Z5227 u84 84),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6068,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z189 u100 100),Z3614,Z6984,(R Z189 u100 100)⟩,⟨Z923,Z4760,Z923,Z923⟩,⟨Z1809,(R Z5360 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6224,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3886,Z7215,(R u88 Z385 88)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4939 u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2025 u104 104),Z5582,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z6478,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z565,(R Z4200 u84 84),Z7629,Z565⟩,⟨Z1331,(R Z5076 u86 86),Z1331,Z1331⟩,⟨(R u108 Z2225 108),Z5854,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3112,Z6690,Z3112,Z3112⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z6833,Z35⟩,⟨(R u79 Z750 79),(R Z4520 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1500,(R (R Z5259 u84 84) u96 96),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6102,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3690,Z7037,(R u65 Z233 65)⟩,⟨(R Z967 u84 84),Z4817,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1834 36),(R Z5394 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6264,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z441 65),Z4026,Z7249,(R u65 Z441 65)⟩,⟨Z1267,Z4976,Z1267,Z1267⟩,⟨(R u40 (R u36 Z2043 36) 40),Z5648,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R (R Z2986 u42 42) u62 62),Z6524,(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4246 u84 84),Z7694,(R u108 Z609 108)⟩,⟨Z1371,Z5115,Z1371,Z1371⟩,⟨Z2303,Z5960,Z2303,Z2303⟩,⟨(R u127 Z3165 127),Z6722,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z6870,(R u65 Z67 65)⟩,⟨(R u15 Z768 15),Z4610,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1553,(R Z5298 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2537 113),Z6140,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z277,Z3749,Z7106,Z277⟩,⟨Z1025,Z4877,Z1025,Z1025⟩,⟨Z1919,Z5473,Z1919,Z1919⟩,⟨(R u113 Z2745 113),Z6316,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z488,(R Z4080 u96 96),Z7333,Z488⟩,⟨Z1295,Z5021,Z1295,Z1295⟩,⟨(R u106 Z2115 106),(R Z5728 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u126 Z3009 126),Z6559,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4298 u86 86),Z7841,(R u79 Z660 79)⟩,⟨Z1398,Z5161,Z1398,Z1398⟩,⟨Z2348,Z6006,Z2348,Z2348⟩,⟨(R u63 Z3233 63),Z6744,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,Z6916,(R u65 Z126 65)⟩,⟨Z864,Z4698,Z864,Z864⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5328 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6186,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3842,Z7167,(R u15 Z317 15)⟩,⟨(R (R Z1098 u24 24) u54 54),Z4915,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u118 Z1956 118),Z5551,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2841 127),Z6428,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z512,Z4142,Z7436,Z512⟩,⟨Z1315,Z5051,Z1315,Z1315⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5807,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3068,Z6614,Z3068,Z3068⟩⟩,⟨⟨Z706,Z4358,Z706,Z706⟩,⟨Z1414,(R (R Z5200 u84 84) u86 86),Z1414,Z1414⟩,⟨(R u126 Z2382 126),Z6036,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3259 127),Z6767,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,Z6817,(R u65 Z22 65)⟩,⟨(R u15 Z731 15),Z4460,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1480,(R Z5233 u84 84),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6078,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3618,Z6992,(R (R Z193 u84 84) u100 100)⟩,⟨Z934,(R Z4770 u84 84),Z934,Z934⟩,⟨(R Z1813 u100 100),(R (R Z5367 u86 86) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2654,Z6234,Z2654,Z2654⟩⟩,⟨⟨(R u88 Z396 88),Z3978,Z7226,(R u88 Z396 88)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4947 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z5599 u96 96),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u49 Z2932 49),Z6484,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4208 u84 84),Z7639,(R Z589 u44 44)⟩,⟨Z1335,(R Z5082 u86 86),Z1335,Z1335⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5864,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3116 108),Z6699,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z6839,(R u1 Z39 1)⟩,⟨(R u79 Z754 79),(R Z4538 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1505,(R (R Z5264 u84 84) u96 96),Z1505,Z1505⟩,⟨(R u113 Z2525 113),Z6110,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z244,Z3703,Z7043,Z244⟩,⟨Z974,Z4824,Z974,Z974⟩,⟨Z1879,(R Z5412 u86 86),Z1879,Z1879⟩,⟨Z2700,Z6280,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z450 65),Z4040,Z7264,(R u65 Z450 65)⟩,⟨Z1282,Z4983,Z1282,Z1282⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5660 u96 96),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R (R Z2991 u42 42) u62 62),Z6535,(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨Z618,(R Z4259 u86 86),Z7729,Z618⟩,⟨Z1381,Z5130,Z1381,Z1381⟩,⟨Z2321,Z5968,Z2321,Z2321⟩,⟨(R u126 (R u118 Z3211 118) 126),Z6728,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z6880,(R u65 Z71 65)⟩,⟨(R u79 Z789 79),Z4632,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5304 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6158,Z2541,Z2541⟩⟩,⟨⟨Z288,Z3760,Z7114,Z288⟩,⟨Z1046,Z4881,Z1046,Z1046⟩,⟨Z1924,Z5509,Z1924,Z1924⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6340,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R u106 Z495 106),Z4098,Z7343,(R u106 Z495 106)⟩,⟨Z1299,Z5026,Z1299,Z1299⟩,⟨Z2135,(R Z5747 u96 96),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6568,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z682,Z4314,Z682,Z682⟩,⟨Z1402,Z5168,Z1402,Z1402⟩,⟨Z2363,Z6015,Z2363,Z2363⟩,⟨(R u63 Z3247 63),Z6749,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,Z6922,(R u65 Z130 65)⟩,⟨Z885,Z4716,Z885,Z885⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5336 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),Z6194,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,Z7176,(R u79 Z331 79)⟩,⟨Z1141,(R (R Z4921 u84 84) u86 86),Z1141,Z1141⟩,⟨(R u118 Z1967 118),Z5556,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z2850 127),Z6440,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4169,Z7450,(R u15 Z530 15)⟩,⟨Z1319,(R Z5061 u84 84),Z1319,Z1319⟩,⟨(R u106 Z2181 106),Z5814,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3084,Z6620,Z3084,Z3084⟩⟩,⟨⟨Z711,(R Z4378 u96 96),Z711,Z711⟩,⟨Z1436,(R (R Z5205 u84 84) u86 86),Z1436,Z1436⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6043,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨(R u127 Z3263 127),Z6776,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,Z6821,(R u65 Z26 65)⟩,⟨(R u79 Z742 79),Z4490,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1491,(R Z5239 u84 84),Z1491,Z1491⟩,⟨(R u40 Z2469 40),Z6087,(R u40 Z2469 40),(R u40 Z2469 40)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,Z7005,(R u1 Z206 1)⟩,⟨Z941,(R Z4776 u84 84),Z941,Z941⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5382 u86 86),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2665,Z6248,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z411 1),(R Z3986 u86 86),Z7234,(R u1 Z411 1)⟩,⟨Z1242,Z4966,Z1242,Z1242⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5606 u96 96),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u113 Z2947 113),Z6495,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4224 u84 84),Z7644,(R u108 Z595 108)⟩,⟨Z1339,(R Z5086 u86 86),Z1339,Z1339⟩,⟨(R u108 Z2278 108),Z5887,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3140 63),Z6708,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,Z6850,(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R Z4546 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1512,(R Z5279 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2529 113),Z6124,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z261,Z3719,Z7052,Z261⟩,⟨Z984,(R Z4851 u96 96),Z984,Z984⟩,⟨Z1896,Z5419,Z1896,Z1896⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6292,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z471,(R Z4056 u84 84),Z7287,Z471⟩,⟨Z1287,(R Z4991 u96 96),Z1287,Z1287⟩,⟨(R u40 Z2054 40),Z5677,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u126 Z2998 126),Z6540,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4267 u86 86),Z7744,(R u79 Z645 79)⟩,⟨Z1389,(R Z5139 u96 96),Z1389,Z1389⟩,⟨Z2330,Z5984,Z2330,Z2330⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6733,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,Z6898,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4640,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1627 u24 24),(R Z5310 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),Z6167,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3771,Z7119,(R Z296 u86 86)⟩,⟨(R Z1071 u86 86),Z4892,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1929,Z5523,Z1929,Z1929⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6404,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z499,Z4108,Z7358,Z499⟩,⟨Z1303,Z5033,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5791,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3049 127),Z6588,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z690,Z4334,Z690,Z690⟩,⟨Z1406,Z5181,Z1406,Z1406⟩,⟨(R (R Z2374 u42 42) u62 62),Z6020,(R (R Z2374 u42 42) u62 62),(R (R Z2374 u42 42) u62 62)⟩,⟨(R u127 Z3251 127),Z6754,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z158,Z3572,Z6960,Z158⟩,⟨Z889,(R Z4740 u96 96),Z889,Z889⟩,⟨(R u106 Z1756 106),(R (R Z5341 u86 86) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2610 49),Z6200,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,Z7180,(R u79 Z341 79)⟩,⟨(R u88 Z1156 88),(R Z4928 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1977,Z5563,Z1977,Z1977⟩,⟨(R u118 Z2886 118),Z6452,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z544 79),Z4176,Z7575,(R u79 Z544 79)⟩,⟨Z1323,(R Z5067 u84 84),Z1323,Z1323⟩,⟨(R Z2211 u44 44),Z5826,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3100 108),Z6659,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z716,Z4392,Z716,Z716⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5210 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u126 Z2390 126),Z6056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u63 Z3272 63),Z6782,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3378,Z6828,(R u65 Z30 65)⟩,⟨(R u79 Z746 79),Z4500,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1495,(R Z5249 u84 84),Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6092,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3661,Z7024,(R u65 Z225 65)⟩,⟨Z962,(R Z4781 u84 84),Z962,Z962⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5387 u86 86),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2678,Z6255,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z426 1),(R Z4008 u96 96),Z7244,(R u1 Z426 1)⟩,⟨Z1260,Z4971,Z1260,Z1260⟩,⟨(R u40 Z2039 40),Z5628,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2956 113),Z6510,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z602,(R Z4238 u84 84),Z7664,Z602⟩,⟨Z1364,(R Z5104 u96 96),Z1364,Z1364⟩,⟨(R u108 Z2287 108),Z5951,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6716,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,Z6857,(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4605,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u126 Z1533 126),(R Z5283 u84 84),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u113 Z2533 113),Z6131,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z269,Z3742,Z7095,Z269⟩,⟨(R Z991 u24 24),Z4870,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1901,(R Z5432 u96 96),Z1901,Z1901⟩,⟨(R u113 Z2738 113),Z6307,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4064,Z7296,(R Z483 u42 42)⟩,⟨Z1291,(R Z5006 u96 96),Z1291,Z1291⟩,⟨(R Z2107 u42 42),(R Z5721 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u126 Z3004 126),Z6554,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4284 u86 86),Z7784,(R u79 Z656 79)⟩,⟨Z1394,(R Z5146 u96 96),Z1394,Z1394⟩,⟨Z2342,Z5992,Z2342,Z2342⟩,⟨(R u126 (R u118 Z3221 118) 126),Z6738,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,Z6907,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4684,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1631 u24 24),(R (R Z5316 u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2569 113),Z6174,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z300,Z3823,Z7134,Z300⟩,⟨Z1081,(R Z4905 u86 86),Z1081,Z1081⟩,⟨(R u40 Z1937 40),(R Z5533 u96 96),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2826 63),Z6412,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4126 u86 86),Z7423,(R u106 Z503 106)⟩,⟨Z1307,Z5044,Z1307,Z1307⟩,⟨(R u106 Z2172 106),Z5802,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3057 127),Z6599,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z695,Z4350,Z695,Z695⟩,⟨Z1410,(R (R Z5195 u84 84) u86 86),Z1410,Z1410⟩,⟨Z2378,Z6028,Z2378,Z2378⟩,⟨(R u127 Z3255 127),Z6760,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z162,Z3589,Z6973,Z162⟩,⟨(R Z914 u84 84),Z4749,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u36 Z1770 36),(R (R Z5352 u86 86) u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2624 113),Z6212,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z353,Z3875,Z7190,Z353⟩,⟨(R u88 Z1162 88),(R Z4933 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2015,Z5575,Z2015,Z2015⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6460,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4192 u84 84) u86 86),Z7596,(R u79 Z555 79)⟩,⟨Z1327,(R Z5071 u84 84),Z1327,Z1327⟩,⟨(R u108 Z2218 108),Z5832,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3107 108),Z6664,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z720,Z4410,Z720,Z720⟩,⟨Z1455,(R Z5222 u84 84),Z1455,Z1455⟩,⟨(R u126 Z2394 126),Z6062,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6787,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33766 ok33766)
