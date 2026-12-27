import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s39481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 111056580591652) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1117002666804314179) (lf 1099005860212703320) (lf 88859811120685952352403462)) (node (lf 129206509461643) (lf 8043681241621995257920) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 97865662087176) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3342691) (lf 1098969576329019430) (lf 1138699)) (node (lf 102816619585683) (lf 8043645186436697161744) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184259220) (lf 9298276037806919712880) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147447) (lf 801731996492808204) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1116982327450206224) (lf 11946262578) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7600977378459460927516) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 14966636582) (lf 16980353243) (lf 16980353243)) (node (lf 70926889492573) (lf 9932406804) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1286173) (lf 900819991971561526) (lf 127556503011396) (lf 1286173)) (node (lf 11953940559313576148996) (lf 9150449850652492824628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 122609640079442) (lf 15638257863) (lf 15638257863)) (node (lf 3490055) (lf 990873289130475540) (lf 3490055) (lf 3490055)))) (node (node (node (lf 1597575) (lf 3342661) (lf 120953527566372) (lf 1597575)) (node (lf 7046897701) (lf 1135019267223158860) (lf 7046897701) (lf 7046897701)) (node (lf 59928551661581) (lf 8855401031261475225664) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 882780299661443080) (lf 1990771) (lf 1990771))) (node (node (lf 9887797112474035109892) (lf 3178869) (lf 891820483057057834) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 9150666003643397701648) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 1044940126038065160) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122649) (lf 1098976173398310924) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12147925125) (lf 918820090991370268) (lf 7748515317645549535288) (lf 12147925125)) (node (lf 138001260109979) (lf 6862999539014284247086) (lf 138001260109979) (lf 138001260109979)) (node (lf 193522637176864) (lf 12819251250) (lf 193522637176864) (lf 193522637176864)) (node (lf 1056879) (lf 891794094777778196) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 900827140340645946) (lf 909835983628353606) (lf 270351)) (node (lf 113812943986823) (lf 9298086853637220974644) (lf 113812943986823) (lf 113812943986823)) (node (lf 8121032777) (lf 9126903816) (lf 8121032777) (lf 8121032777)) (node (lf 3293461) (lf 97859890659364) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 8117369124431514189862) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 6420169578360718196752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717255) (lf 9150512912042392404040) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 945830694444744712) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 3375485) (lf 134148203937834) (lf 13892706439)) (node (lf 1499191) (lf 7896017197248293535772) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 1004411578487455764) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238713) (lf 1044942872669356044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 918841538044854318) (lf 12348751928) (lf 14429905047)) (node (lf 2072733) (lf 8043645202929371578414) (lf 2072733) (lf 2072733)) (node (lf 1990887) (lf 13153894463) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 828743701202665492) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 918841539252813888) (lf 127556905664586) (lf 1237135)) (node (lf 57730333745221) (lf 9298023804341949300790) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 666607518889443336) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 97862440861732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3342681) (lf 9002893904764476096550) (lf 13355835527)) (node (lf 131954281660560) (lf 7379508356586416799760) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309248211) (lf 8855401037858544992332) (lf 16309248211) (lf 16309248211)) (node (lf 16712114419) (lf 909808493555515404) (lf 16712114419) (lf 16712114419))) (node (node (lf 1543675923) (lf 734172510832263184) (lf 8560172053591711318066) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 8855274910680699322396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 122609103093796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 115455969345548) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 927848737702264884) (lf 1098979471933669432) (lf 3959660571)) (node (lf 1581217) (lf 9298239972726016966702) (lf 1581217) (lf 1581217)) (node (lf 7315693605) (lf 14966931530) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 111060607123476) (lf 17249050873) (lf 17249050873))) (node (node (lf 1335331) (lf 1116998268757762112) (lf 884824) (lf 1335331)) (node (lf 127556839325832) (lf 7527136375461634375738) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429734148749317144652) (lf 6789149491433807593480) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522863) (lf 13153894436) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 14764703780) (lf 155659)) (node (lf 819750800901554310) (lf 1135017065582231619) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 7600977398250670227520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 8560090965708674318344) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885804043) (lf 3244397) (lf 1044932977064558634) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 7527172381168909221904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 105012487553032) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 990883183660941324) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243008891726479364) (lf 810737553593761820) (lf 9002956961756329164850) (lf 1243008891726479364)) (node (lf 16711622837) (lf 9150503880653881835548) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766813) (lf 1099000915765919782) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619420) (lf 81371108507668) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129237020685) (lf 927841589735833654) (lf 8560235113882099269700) (lf 51129237020685)) (node (lf 15369609413) (lf 8043681235024925491252) (lf 15369609413) (lf 15369609413)) (node (lf 16577781959) (lf 134155384815704) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 91262283989028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3293511) (lf 134148204101668) (lf 1597587)) (node (lf 1333122668064718884) (lf 981902377450422358) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 120960038027460) (lf 9150566950839874437184) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 108860778528776) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 3342709) (lf 1044942872669356074) (lf 1140973575)) (node (lf 11363716797751741530132) (lf 7084333436405832597532) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 999917328870719638) (lf 122607492284428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66527500640313) (lf 12348489740) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147990677) (lf 981891931620196380) (lf 882806689282687032) (lf 12147990677)) (node (lf 16980123835) (lf 8043591159733843034158) (lf 16980123835) (lf 16980123835)) (node (lf 942181) (lf 1044940128856637490) (lf 942181) (lf 942181)) (node (lf 974959) (lf 1044916484390076436) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 1080966176089964602) (lf 120959567364166) (lf 188431)) (node (lf 8486466157489772093634) (lf 8855419039062914973748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 74774038544392) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440925) (lf 111055640805412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 107762072748165) (lf 3195219) (lf 7231952430489609371686) (lf 107762072748165)) (node (lf 131403384938639) (lf 7526974222785304559632) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770998050958) (lf 9298122893429356281928) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159669) (lf 74774039166984) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9346855575561) (lf 3539325) (lf 7453313365971596410930) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 9297969746852769595420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191374874) (lf 122605479329812) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153058410315284664) (lf 108858899480588) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805747849) (lf 1080959579020197934) (lf 134152767569976) (lf 10805747849)) (node (lf 516151) (lf 7527172397661583638574) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 107758045659199) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 107762072190996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 927848738507571264) (lf 9002956974950468698186) (lf 8191210140627507527822)) (node (lf 12101460469257547055112) (lf 9298059833138968330294) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8255266891) (lf 801715503818375176) (lf 8255266891) (lf 8255266891)) (node (lf 3375401) (lf 882806686598234148) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 11140792358) (lf 7305658333200028598407)) (node (lf 63225610018867) (lf 8855247882485865283600) (lf 63225610018867) (lf 63225610018867)) (node (lf 14832787653) (lf 9150566957436944203852) (lf 14832787653) (lf 14832787653)) (node (lf 139104933028021) (lf 91262015537164) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570224147) (lf 819744752043212816) (lf 108863597101106) (lf 5570224147)) (node (lf 35737953558581) (lf 7896071240443822080028) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 115461539381284) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 134148203937804) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 981891933230809140) (lf 891820484265033796) (lf 3959644171)) (node (lf 565315) (lf 7896026217641687826484) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 14966997074) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 115458653700116) (lf 17248952513) (lf 17248952513))) (node (node (lf 417827) (lf 1135012667535679552) (lf 134155183489116) (lf 417827)) (node (lf 58829979639883) (lf 8855301948771138011194) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 8117315064743311228936) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 1044942872669356068) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 115454627168292) (lf 1106053)) (node (lf 8486322024707295297670) (lf 963882483530252364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 9150503900445091135552) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 101164197019656) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 111061010333835) (lf 3285391) (lf 909828284765110314) (lf 111061010333835)) (node (lf 31339638579237) (lf 9150485859658302554128) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 1004400582565707784) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 344076) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243022086335799300) (lf 837759151358033948) (lf 8560280139982768406578) (lf 1243022086335799300)) (node (lf 67623924949035) (lf 9150548916650155622428) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763637916) (lf 122608834625578) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980599029) (lf 91269397528596) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164982626875817996) (lf 981891933365026870) (lf 1044942872669519940) (lf 10478164982626875817996)) (node (lf 47834058006599) (lf 7600977391653600460852) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161895) (lf 134155384815724) (lf 7584161895) (lf 7584161895)) (node (lf 3375377) (lf 891803990382395428) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 11140415526) (lf 1409359877)) (node (lf 10994520702000933650442) (lf 1117010368419266646) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120960038027460) (lf 9298276011418640646208) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577896691) (lf 909801897425715208) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3424633) (lf 720938) (lf 5301985295)) (node (lf 134702591025331) (lf 8855220867485170778140) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401673) (lf 122609640030220) (lf 5973401673) (lf 5973401673)) (node (lf 113643491687329514818043960) (lf 1044936275599491084) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1237139) (lf 1135014318951071772) (lf 8560181064089500958776) (lf 1237139)) (node (lf 2072763) (lf 8043600166933097791534) (lf 2072763) (lf 2072763)) (node (lf 942115) (lf 12819300408) (lf 942115) (lf 942115)) (node (lf 2105583) (lf 7305712375291212873748) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 1135014320964337722) (lf 1044943972181147718) (lf 1319063)) (node (lf 8486466157489704943750) (lf 9298239976024551850036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 6567707497755597504520) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359007) (lf 7248101412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 828753596807315494) (lf 4764803079)) (node (lf 1974447) (lf 6641611572038928285712) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 9150666034429723279432) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306044981) (lf 1044909887589253128) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1224988445433233416) (lf 3473791) (lf 8117396152626348228658) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 8043600157037493141532) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 122606686879780) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 990902974870536204) (lf 2056315) (lf 2056315))) (node (node (lf 828750302433935496) (lf 819754099167117364) (lf 1044936275599753272) (lf 828750302433935496)) (node (lf 1564855) (lf 8043699246124900122670) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 1004413780866187334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056893) (lf 882786898073387028) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 981890277923381312) (lf 990902975944425546) (lf 270365)) (node (lf 128106595147973) (lf 9150503894947532996662) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250187) (lf 9127100424) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 945857082320945188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4899086345) (lf 3440993) (lf 134151559610406) (lf 4899086345)) (node (lf 32439284424723) (lf 7527091316375616405520) (lf 32439284424723) (lf 32439284424723)) (node (lf 14161584277) (lf 9150548944137946316878) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 108856349065228) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 864770297789153296) (lf 9002902918560800620594) (lf 10403094675)) (node (lf 8120639543) (lf 9298023790048298139676) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605901) (lf 127556167467044) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 1099005860212703244) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 1116991674574110772) (lf 7748542345840383574084) (lf 12550643867)) (node (lf 1614019) (lf 8855274923874838855732) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 14967079004) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 9932996628) (lf 3195139) (lf 3195139))) (node (node (lf 6778429477) (lf 963880282359513160) (lf 990907372917162066) (lf 6778429477)) (node (lf 120410416455883) (lf 9298059835337991585850) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 828737101985300488) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 13288128548) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 127550328864804) (lf 1597573)) (node (lf 3825524745) (lf 1080976071694614604) (lf 3825524745) (lf 3825524745)) (node (lf 51132458688525) (lf 8855365002464456196160) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706664) (lf 9002839845076273135624) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42333143965709) (lf 3457393) (lf 990893079265738794) (lf 42333143965709)) (node (lf 64324987412517) (lf 8855355968876922372112) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104419557713788998) (lf 12818907144) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577650871) (lf 11945787404) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 900809546141335580) (lf 1098976173398786098) (lf 12147925139)) (node (lf 11585104751532957843482) (lf 9298140883638609985564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241853473) (lf 14965997610) (lf 6241853473) (lf 6241853473)) (node (lf 16980549853) (lf 8560036929110215540756) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832378013) (lf 1135007172595253302) (lf 990899677409542212) (lf 14832378013)) (node (lf 98531217821732469624815622) (lf 9150503893848021368884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258185) (lf 801715503818178568) (lf 7047258185) (lf 7047258185)) (node (lf 3522833) (lf 990883183660941348) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 7231925408891845099558) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1117012567442522202) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43435743043599) (lf 8855355999663247949896) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 120955406614536) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 3539321) (lf 16375513130) (lf 13892722831)) (node (lf 12416622741) (lf 7084360458003596869660) (lf 12416622741) (lf 12416622741)) (node (lf 1549304248486510664) (lf 105013292859412) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905775554745) (lf 909834881834975244) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159251) (lf 837765199141748782) (lf 909828285704781880) (lf 12282159251)) (node (lf 1581213) (lf 9150422825756193669166) (lf 1581213) (lf 1581213)) (node (lf 1990885) (lf 1044940129259290680) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 801722103438393364) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 900827140743299136) (lf 1098987168515063878) (lf 1269911)) (node (lf 40136939708425) (lf 7527136373262611120182) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 81372987424776) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178789) (lf 891810587452260388) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 107763280150566) (lf 10134560903)) (node (lf 1581201) (lf 9297942718657935556624) (lf 1581201) (lf 1581201)) (node (lf 12470512453668770955282) (lf 8043708269816829296716) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681396) (lf 747678904554258444) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731956873) (lf 95668450910254) (lf 7305793456577180106802) (lf 9731956873)) (node (lf 100617327796375) (lf 7379535384781250838556) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 122607492284452) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332443) (lf 14764703756) (lf 8255332443) (lf 8255332443))) (node (node (lf 101165808402568) (lf 864790088998453300) (lf 990893080339775544) (lf 101165808402568)) (node (lf 11806492703664705568800) (lf 8855419035764380090414) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 122608834773062) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 7748524305053594992660) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319069) (lf 1080969471201927232) (lf 14093746258) (lf 1319069)) (node (lf 127556839325892) (lf 9298122883533751631926) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722662989) (lf 74774038741000) (lf 62129722662989) (lf 62129722662989)) (node (lf 3359023) (lf 101162317971492) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9731907717) (lf 3539297) (lf 8560280133385698639910) (lf 9731907717)) (node (lf 92487031319406406267060242) (lf 7379562399781945344016) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443482261) (lf 9298276023513268551766) (lf 16443482261) (lf 16443482261)) (node (lf 2023543) (lf 120952453365772) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 927831143100301328) (lf 115460666966066) (lf 14161207443)) (node (lf 8120705081) (lf 8043681221830785957916) (lf 8120705081) (lf 8120705081)) (node (lf 6241755165) (lf 1004400584578973734) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 801722100888141844) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 909834884116725828) (lf 12550627467)) (node (lf 1613893) (lf 7600923348458071916596) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1564780) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 1044916484390453268) (lf 3285391) (lf 3285391))) (node (node (lf 3154436103) (lf 1080973869248479267) (lf 1098993765584830546) (lf 3154436103)) (node (lf 120410282221707) (lf 9150566947541339553850) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194343) (lf 1098953083654062088) (lf 16175194343) (lf 16175194343)) (node (lf 3522871) (lf 108858899480612) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 111057922768932) (lf 90117)) (node (lf 100617059360903) (lf 1117002671837872200) (lf 134148204101720) (lf 100617059360903)) (node (lf 129207314768011) (lf 8855337980866691924032) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 7748434226463977652232) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812045835) (lf 3178857) (lf 828760191729549354) (lf 1812045835)) (node (lf 133603213631667) (lf 8855301925681393827856) (lf 133603213631667) (lf 133603213631667)) (node (lf 134154513055892) (lf 14965792804) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986896951) (lf 828753594659684364) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 1134996725959720976) (lf 134152364916786) (lf 1220629)) (node (lf 136902151184567) (lf 7896125283639350624284) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 1004418176765280294) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 945837291111481364) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15944730714125) (lf 900827140072210486) (lf 13154222148) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 9298023803242437673012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 122609640243282) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 1044916484659019796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3162439) (lf 1098999263142838308) (lf 1204363)) (node (lf 7046733833) (lf 1135019269370642508) (lf 7046733833) (lf 7046733833)) (node (lf 59929625468941) (lf 9150548936441364922432) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986913395) (lf 8117450172732132589576) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887797112474236461060) (lf 3228021) (lf 13153894442) (lf 9887797112474236461060)) (node (lf 64324987297813) (lf 9298275985030361579536) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 122604674187272) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 882806686598234124) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220741) (lf 918841536836894748) (lf 882806687940509752) (lf 1220741)) (node (lf 1126004372998078618) (lf 7084360467899201519662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193522637144096) (lf 14966734898) (lf 193522637144096) (lf 193522637144096)) (node (lf 1007735) (lf 9932455956) (lf 1007735) (lf 1007735))) (node (node (lf 516129) (lf 918841538850160698) (lf 9002920943954426413126) (lf 516129)) (node (lf 127008023060679) (lf 8855401024664405458996) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 74772696367112) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326229) (lf 101158828195876) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 8560090982201348735014) (lf 10000343173)) (node (lf 11745419407) (lf 6641530507245635469328) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 9298086864632337252424) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 9002956938666584981512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892968591) (lf 3391869) (lf 134148204101674) (lf 13892968591)) (node (lf 31339772796967) (lf 8043591149838238384156) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 12819005460) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185273) (lf 107759387836428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659209) (lf 927837191689322542) (lf 120958627840056) (lf 10134659209)) (node (lf 1135012671697354908) (lf 8855301942174068244526) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1892547) (lf 13154902084) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 8560117993903508357140) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 927847081589604387) (lf 13556875338) (lf 1564823)) (node (lf 48933166948361) (lf 7527172402059630149686) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 9002677715489687502856) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 990889780730806308) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 108862791794726) (lf 11208417415)) (node (lf 1466419) (lf 7527082309176361648144) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 9150548943038434689100) (lf 14698569875) (lf 14698569875)) (node (lf 136905641320629) (lf 9932275724) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1812111379) (lf 783715955024183312) (lf 882803390747803698) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 7379562406379015110684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 516132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114248065300118170422165562) (lf 1098993765584617484) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 6107144219) (lf 963869287243235380) (lf 7453376426261984362564) (lf 6107144219)) (node (lf 2105537) (lf 9298276001523035996206) (lf 2105537) (lf 2105537)) (node (lf 7852564549) (lf 122609103208522) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 7748542319452104507412) (lf 17249050865) (lf 17249050865))) (node (node (lf 303139) (lf 1116999922857476160) (lf 16375513176) (lf 303139)) (node (lf 127556839309448) (lf 7600923351756606799930) (lf 127556839309448) (lf 127556839309448)) (node (lf 13429788193594314408012) (lf 7231871349203642138632) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162419) (lf 945863679390810148) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 15570108452) (lf 286739)) (node (lf 1035927981531652258) (lf 1135017070347386952) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058123378647646346) (lf 7896125303430559924288) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 9002812823478508863496) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 3260781) (lf 1098976173398310954) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 7896107262643771342864) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426915254355) (lf 122604673597448) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130791) (lf 1044926379994693644) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243022086335799314) (lf 878300893853155356) (lf 990889780731117618) (lf 1243022086335799314)) (node (lf 16711688377) (lf 9298077833243826683932) (lf 16711688377) (lf 16711688377)) (node (lf 16980353229) (lf 122607492284458) (lf 16980353229) (lf 16980353229)) (node (lf 14020102025499227553884) (lf 747678904822841364) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10477894764999764770828) (lf 963870386754863158) (lf 945863681135755332) (lf 10477894764999764770828)) (node (lf 13758931077) (lf 8855337974269622157364) (lf 13758931077) (lf 13758931077)) (node (lf 16577781927) (lf 1044956072647655516) (lf 16577781927) (lf 16577781927)) (node (lf 3260685) (lf 801731996492808228) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 801731996492840998) (lf 7158066364012550996100)) (node (lf 1333122666856742920) (lf 981902379597906006) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 120960038027460) (lf 9298140903429819285568) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986896947) (lf 891787498916200456) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 3252619) (lf 107759387836458) (lf 3154255887)) (node (lf 11363716797751741415444) (lf 7379481341585722294300) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1108007568553951382) (lf 122608834625548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943320) (lf 945857082320945164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 1116982328255512604) (lf 9002893914660080746552) (lf 1237015)) (node (lf 1532085) (lf 9150395804158429397038) (lf 1532085) (lf 1532085)) (node (lf 876647) (lf 122607492759602) (lf 876647) (lf 876647)) (node (lf 14093889000144529899582) (lf 1098959680723828756) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 516111) (lf 1116994973108994106) (lf 127556637229126) (lf 516111)) (node (lf 7896134315035445444742) (lf 9150566944242804670516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 1098953083653816328) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473693) (lf 344100) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3227987) (lf 7453313359374526644262) (lf 1105927)) (node (lf 1071961176664227982) (lf 8043483056850111528976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770998018190) (lf 8855419050058031251528) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329415221) (lf 1098953083654438920) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 18143082815497) (lf 3359103) (lf 101167015591986) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 7084369465202851627036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191309338) (lf 1044940126843371540) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1121531563521933496) (lf 1098987168514752524) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416458901) (lf 1116988376039227438) (lf 945857082723811384) (lf 12416458901)) (node (lf 516143) (lf 7896107279136445759534) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 122608700555332) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 7748515297854340235284) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 963875884313002048) (lf 990902974870650954) (lf 1318945)) (node (lf 12101532526851584983048) (lf 7600977392753112088630) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8255266859) (lf 828737101985251336) (lf 8255266859) (lf 8255266859)) (node (lf 3424553) (lf 891813885987192868) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3318163) (lf 120957419880486) (lf 1122313)) (node (lf 32439150206995) (lf 9150395787665754980368) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443482323) (lf 9298140910026889052236) (lf 16443482323) (lf 16443482323)) (node (lf 16712114405) (lf 97859890610188) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 837759150552727568) (lf 7748524321546269409330) (lf 5570256915)) (node (lf 3825655861) (lf 8043645193033766928412) (lf 3825655861) (lf 3825655861)) (node (lf 6241869901) (lf 122609640030244) (lf 6241869901) (lf 6241869901)) (node (lf 16980598971) (lf 1044956066809085964) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 1080962874132037667) (lf 891820485607211076) (lf 6107389979)) (node (lf 581699) (lf 9150404814656219037748) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1564760) (lf 15638241477) (lf 15638241477)) (node (lf 1157563659344281792) (lf 9932832788) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1368227) (lf 1135014321366990912) (lf 15570141288) (lf 1368227)) (node (lf 50033081278475) (lf 9150449853951027707962) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 8560036922513145774088) (lf 7584211051) (lf 7584211051)) (node (lf 3375413) (lf 107759387836452) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 115455969345572) (lf 1138821)) (node (lf 3825524773) (lf 981896879892283468) (lf 3825524773) (lf 3825524773)) (node (lf 59928551710789) (lf 9298077853035035983936) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 828737104132898824) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944059559947) (lf 3375473) (lf 12348489770) (lf 15944059559947)) (node (lf 31339638579221) (lf 9298059812248247402512) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 1004410478170505224) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880247) (lf 828760191729549324) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 878304192388087836) (lf 990889781804892210) (lf 10537312403)) (node (lf 11584834533905444192282) (lf 9298122869240100470812) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827035) (lf 1564714) (lf 1827035) (lf 1827035)) (node (lf 16980599005) (lf 7748380189865518874644) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361557) (lf 1080963977066709046) (lf 107759388000324) (lf 10537361557)) (node (lf 56630687948871) (lf 7896125296833490157620) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121032807) (lf 666607512983797768) (lf 8121032807) (lf 8121032807)) (node (lf 3440913) (lf 11140382756) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 1044926379994726438) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 1135024764781297750) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14765629636) (lf 7600977402648716738632) (lf 14765629636) (lf 14765629636)) (node (lf 16846332147) (lf 909801898767892488) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 3449251) (lf 14764703786) (lf 9731956875)) (node (lf 12148170901) (lf 9150368772665060474908) (lf 12148170901) (lf 12148170901)) (node (lf 8120901719) (lf 5906096140) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 101162317971468) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237127) (lf 810743601377476654) (lf 9002902921859335503928) (lf 1237127)) (node (lf 1581237) (lf 9150404811357684154414) (lf 1581237) (lf 1581237)) (node (lf 106994141370981130044981282) (lf 14966784056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 7453286327881157722132) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 900825483422728227) (lf 108858899628102) (lf 1319055)) (node (lf 1646665) (lf 9298276004821570879540) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 6789068426640514777096) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473695) (lf 134148203560996) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 8117396146029278461990) (lf 4765048839)) (node (lf 12953444497) (lf 7084333429808762830864) (lf 12953444497) (lf 12953444497)) (node (lf 50033618214931) (lf 9298239987019668127816) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329300533) (lf 9003056017858387312648) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1224996691971784716) (lf 3506559) (lf 8560118010396182773810) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 8855256896282189807644) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 12818137124) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615731) (lf 111057922768908) (lf 8389615731) (lf 8389615731))) (node (node (lf 87970997764232) (lf 837768497676632116) (lf 101162318233656) (lf 87970997764232)) (node (lf 1564847) (lf 9150503890549486485550) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 13289119814) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 9002893894868871446548) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 981891934036115520) (lf 14093582418) (lf 4362346513)) (node (lf 110514274869385) (lf 8043708257722201391158) (lf 110514274869385) (lf 110514274869385)) (node (lf 137454927306954) (lf 74772696563720) (lf 137454927306954) (lf 137454927306954)) (node (lf 3260715) (lf 101160975794212) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205138888510980100) (lf 3473761) (lf 990883183661350950) (lf 9740205138888510980100)) (node (lf 63225878470707) (lf 9150404794865009737744) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443400341) (lf 9150566962934502342742) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 111055640756236) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 7748542335944778924082) (lf 12013707411)) (node (lf 4362543157) (lf 7527172387765978988572) (lf 4362543157) (lf 4362543157)) (node (lf 51133398229021) (lf 12818677796) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 134148204101644) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 1116999922052169780) (lf 909834882774548548) (lf 14698127515)) (node (lf 1630403) (lf 9150422829054728552500) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 15570108479) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 134150351650836) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927598900822020) (lf 963880284506996808) (lf 1044950569250914386) (lf 10773348927598900822020)) (node (lf 129206509478091) (lf 8043699252721969889338) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449927727) (lf 882780298319052808) (lf 7449927727) (lf 7449927727)) (node (lf 3408183) (lf 945864778902454308) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 7248478244) (lf 1138823)) (node (lf 7046897703) (lf 1080976073842098252) (lf 7046897703) (lf 7046897703)) (node (lf 59928551710733) (lf 9150512907644345892928) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 7305793433487435923464) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 1044936275599491114) (lf 9887580933094851559428)) (node (lf 64324987412501) (lf 9150503874056812068880) (lf 64324987412501) (lf 64324987412501)) (node (lf 12617969311018801217558) (lf 14966390792) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9150697582724241866934) (lf 97862440861708) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312389) (lf 900827138327379996) (lf 7305793459875714990136) (lf 10537312389)) (node (lf 12550824091) (lf 9150666010240467468316) (lf 12550824091) (lf 12550824091)) (node (lf 193522637176920) (lf 134155384815658) (lf 193522637176920) (lf 193522637176920)) (node (lf 1153060609606975708) (lf 747678909252026388) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14832345237) (lf 1135014320695902262) (lf 1044942872938086468) (lf 14832345237)) (node (lf 98531217821735768159698950) (lf 9298077846437966217268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 828737101985054728) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 1044926379994693668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 97867675353126) (lf 4630618117)) (node (lf 1433647) (lf 1117024659922944112) (lf 1433647) (lf 1433647)) (node (lf 1504245711217672206) (lf 9150503904843137646664) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16577880243) (lf 127552476479496) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 3187075) (lf 1098993765584617514) (lf 11745222795)) (node (lf 16443187381) (lf 7379508363183486566428) (lf 16443187381) (lf 16443187381)) (node (lf 1794139) (lf 122605478903828) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 13153894412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 864786796906020910) (lf 8560199078488010473528) (lf 14429642899)) (node (lf 2072769) (lf 7379562416274619760686) (lf 2072769) (lf 2072769)) (node (lf 1876163) (lf 105015709368376) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 8560090972305744085012) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 918839882200645667) (lf 115462277578826) (lf 1269903)) (node (lf 57730333745223) (lf 8043645207327418089526) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621465800) (lf 666607517547266056) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195173) (lf 909824986230177828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 882796792335859750) (lf 11208302727)) (node (lf 1974465) (lf 6715425569931664982032) (lf 1974465) (lf 1974465)) (node (lf 14698602707) (lf 8855365009061525962828) (lf 14698602707) (lf 14698602707)) (node (lf 13724918087124272316468) (lf 801722100888010764) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805715081) (lf 107214463729699) (lf 107764085456946) (lf 10805715081)) (node (lf 135801968418983) (lf 7527109337371195686940) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 105015708942372) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 15570108428) (lf 8255332411) (lf 8255332411))) (node (node (lf 101165808386184) (lf 900818892459933748) (lf 9003002001051137835064) (lf 101165808386184)) (node (lf 1441222253865320480) (lf 9150566940944269787182) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047258149) (lf 122608834936902) (lf 7047258149) (lf 7047258149)) (node (lf 1056881) (lf 8560181044298291658772) (lf 1056881) (lf 1056881))) (node (node (lf 10805813393) (lf 1080971125838446656) (lf 134154512400466) (lf 10805813393)) (node (lf 110514207752328) (lf 9150666024534118629430) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727060930637) (lf 1098953083654012936) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408175) (lf 1098979471933243428) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13490004101) (lf 3162467) (lf 990883184735125542) (lf 13490004101)) (node (lf 102816619602099) (lf 7527136352371890192400) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443285653) (lf 9150666044325327929434) (lf 16443285653) (lf 16443285653)) (node (lf 8121147507) (lf 127550328438796) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 963859940119330832) (lf 11946098738) (lf 12013756563)) (node (lf 11511308769138242404404) (lf 8855337961075482624028) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 8389369885) (lf 1004410480183771174) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084845) (lf 828743699055018004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 878304194132918326) (lf 115461874925636) (lf 14698111115)) (node (lf 11953940561512800755778) (lf 7896071253637961613364) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 1826924) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 81371108933652) (lf 3293443) (lf 3293443))) (node (node (lf 6912598055) (lf 1080973872671359048) (lf 1044956066809086040) (lf 6912598055)) (node (lf 129206375243915) (lf 7527172407557188288576) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194319) (lf 6789203534629336137736) (lf 16175194319) (lf 16175194319)) (node (lf 3277113) (lf 1098987168514752548) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 14093533220) (lf 155653)) (node (lf 127005875364007) (lf 1135017065582231587) (lf 1044956067077619804) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 9150485886046581620800) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911023) (lf 801715506368626696) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 3211625) (lf 882803388063301674) (lf 2885787659)) (node (lf 6863008549520194945170) (lf 9150449830861283524624) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134155184144532) (lf 122607492390962) (lf 134155184144532) (lf 134155184144532)) (node (lf 7986798647) (lf 882796790993436684) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 783715955829489692) (lf 945853784188928050) (lf 29139004465171)) (node (lf 16711622839) (lf 8043699236229295472668) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766861) (lf 122606687289382) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672658419804) (lf 81369766330388) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 918834390481076278) (lf 134153572876356) (lf 51129237069837)) (node (lf 13758963909) (lf 7527172400960118521908) (lf 13758963909) (lf 13758963909)) (node (lf 16040911047) (lf 1099000918718709842) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 9003056024455457079316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3211591) (lf 127550597431332) (lf 1335435)) (node (lf 7046897673) (lf 1080977171206242382) (lf 7046897673) (lf 7046897673)) (node (lf 12249052438445024641036) (lf 9298122889031309770816) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255348851) (lf 882780301003620360) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 3277173) (lf 945863679390810154) (lf 1171471)) (node (lf 11363446580124630417428) (lf 6641611578635998052380) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804116066455) (lf 1098983321566609416) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 891813885987192844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1482901) (lf 963877533110681628) (lf 8117450199120411656248) (lf 1482901)) (node (lf 1581243) (lf 7527082325669036064814) (lf 1581243) (lf 1581243)) (node (lf 843877) (lf 1004418177570586674) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 945837291111530516) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 963877535123947578) (lf 115462009143366) (lf 221207)) (node (lf 118210990497927) (lf 9150548929844295155764) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803303) (lf 990866690986311688) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 107756703268900) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 801732000385220646) (lf 13221568645)) (node (lf 16040452263) (lf 7084252365015470014480) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998051014) (lf 8043744296414825070664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 990866690986934280) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7231952437086679138354) (lf 7600842263877932630150)) (node (lf 65424633258007) (lf 8855247889082935050268) (lf 65424633258007) (lf 65424633258007)) (node (lf 12765696388745191374922) (lf 14966489108) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153058410315284712) (lf 909835981346619404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12416376981) (lf 963865988708352046) (lf 127555697705016) (lf 12416376981)) (node (lf 532543) (lf 9150449847353957941294) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 14966882372) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 828743702544842772) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 927847087293972544) (lf 134153975529546) (lf 1826967)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 747672307484622856) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 1044932977064558628) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 8560181054193896308774) (lf 13355901063)) (node (lf 32439284441139) (lf 7896017190651223769104) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309182611) (lf 9298122895628379537484) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 945837291111350284) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 810737552788455440) (lf 9002893911361545863218) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 7527136358968959959068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1564708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 127550328864780) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 963877534721294388) (lf 108864805060676) (lf 3959644179)) (node (lf 17248559289) (lf 7084369478396991160372) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 14093533247) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 909808494495481876) (lf 17249018097) (lf 17249018097))) (node (node (lf 319523) (lf 1135012667535654947) (lf 127558113624156) (lf 319523)) (node (lf 1663051) (lf 7896071256936496496698) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 91268592222216) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227955) (lf 107758045659172) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 884772) (lf 548883)) (node (lf 1035923583015338118) (lf 927853684363739212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 8043699256020504772672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 7231952413996934955016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 3309933) (lf 882806686598234154) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 8043681215233716191248) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587159) (lf 1004393985495842824) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 1098969576328445964) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243022085866012676) (lf 819744752848519196) (lf 1044932977064869938) (lf 1243022085866012676)) (node (lf 1116998273120780468) (lf 8043744272225569259548) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832738461) (lf 105015708942378) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347548) (lf 6567788569145960087572) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 9002956971651933814852) (lf 85837127537679366701088780)) (node (lf 8412634141899923931268) (lf 9150485879449511854132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 127556167499880) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 828753594659684388) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3424585) (lf 828753594659717158) (lf 1089541)) (node (lf 1333122668064718856) (lf 1080981571400237142) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 13758972100) (lf 9150666030031676768320) (lf 13758972100) (lf 13758972100)) (node (lf 8255332435) (lf 891787500258377736) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 3375481) (lf 1098987168514752554) (lf 5301739535)) (node (lf 12416622771) (lf 7527055294175667142684) (lf 12416622771) (lf 12416622771)) (node (lf 1108007568553853078) (lf 1564684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 101160975794188) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175955) (lf 1116999920441557020) (lf 7453376419664914595896) (lf 3691175955)) (node (lf 16980074677) (lf 9297969756748374245422) (lf 16980074677) (lf 16980074677)) (node (lf 942183) (lf 1099000916571226162) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 6789203541226405904404) (lf 2105595) (lf 2105595))) (node (node (lf 10551816850932691550222) (lf 1116999922454822970) (lf 134153707094086) (lf 10551816850932691550222)) (node (lf 8486430125394151096454) (lf 9298140896832749518900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 666607514057605128) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490077) (lf 115454224187428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 101166210285606) (lf 1543577607)) (node (lf 1581231) (lf 8855139796094808195088) (lf 1581231) (lf 1581231)) (node (lf 8781650092016033906830) (lf 9150566955237920948296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 8560280116893024223240) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 7748461271151486107698) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 7379517370382741323804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 122605479493652) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186360) (lf 13556596748) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416360585) (lf 1116999921649516590) (lf 8560235107285029503032) (lf 12416360585)) (node (lf 1581247) (lf 9150485876150976970798) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 122608700719172) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 882786896731209748) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 981890277923356707) (lf 111057922883658) (lf 2214830097)) (node (lf 12101532535098123534344) (lf 8043699250522946633782) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7181262891) (lf 882780298319003656) (lf 7181262891) (lf 7181262891)) (node (lf 3506473) (lf 909828284765110308) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1140924423) (lf 3375457) (lf 127554489745446) (lf 1140924423)) (node (lf 63225878454323) (lf 9297969740255699828752) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832787605) (lf 9150666036628746534988) (lf 14832787605) (lf 14832787605)) (node (lf 136905641205941) (lf 101158828146700) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570453523) (lf 864770297587589136) (lf 891810588660383794) (lf 5570453523)) (node (lf 66524279136309) (lf 8855301932278463594524) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 14965997604) (lf 8389369947) (lf 8389369947)) (node (lf 16846315739) (lf 120953527566348) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 1080962874132160564) (lf 9002902928456405270596) (lf 10537361555)) (node (lf 614467) (lf 9297978767246163886132) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1826904) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 120956211920916) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 918844286085726280) (lf 134155988795496) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 9298023806540972556346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211047) (lf 747672312182259720) (lf 7584211047) (lf 7584211047)) (node (lf 3391797) (lf 1098986069003108388) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1098993765584617508) (lf 1204357)) (node (lf 2617548809) (lf 981896874993221699) (lf 2617548809) (lf 2617548809)) (node (lf 42336231399437) (lf 7896134310629814681664) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 8560117987306438590472) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559941) (lf 3408241) (lf 945857082320945194) (lf 15944059559941)) (node (lf 64325255864371) (lf 7896125277042280857616) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 1004411577682149384) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 882803388063301644) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220755) (lf 864780749122306076) (lf 1044932977333436466) (lf 1220755)) (node (lf 11585104751532957909034) (lf 8855419025868775440412) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827031) (lf 1826858) (lf 1827031) (lf 1827031)) (node (lf 17249050869) (lf 747678907909849108) (lf 17249050869) (lf 17249050869))) (node (node (lf 14832345243) (lf 1116992774085738550) (lf 1098986069003272260) (lf 14832345243)) (node (lf 98530627489893313900199942) (lf 8043699249423435006004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 74769206706184) (lf 7047274569) (lf 7047274569)) (node (lf 3457297) (lf 945847186716147748) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 1098969576328478758) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 1135024766928781398) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 7896125307828606435400) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 115457848393736) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 3473785) (lf 15570108458) (lf 9731956871)) (node (lf 16443154611) (lf 9297942725255005323292) (lf 16443154611) (lf 16443154611)) (node (lf 66526426882121) (lf 127556167467020) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955257345633878072) (lf 1098979471933243404) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1499287) (lf 878300895061114926) (lf 111063023042616) (lf 1499287)) (node (lf 12953493661) (lf 7379535394676855488558) (lf 12953493661) (lf 12953493661)) (node (lf 1892581) (lf 1004418177973239864) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 97866467393556) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 900825489529700416) (lf 1098987168514900038) (lf 1564833)) (node (lf 48933166964805) (lf 7084387493895012302902) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621465828) (lf 7231790284410349322248) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490079) (lf 828760191729549348) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 828753598149492774) (lf 79187223900077411688054791)) (node (lf 16174817455) (lf 8855220860888101011472) (lf 16174817455) (lf 16174817455)) (node (lf 12470512453668972421186) (lf 9298276015816687157320) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681444) (lf 1098953083654602760) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971784712) (lf 3539327) (lf 828760195219259442) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 9150404801462079504412) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 14965620772) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 14093533196) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165808402580) (lf 864790088797028387) (lf 1098979471933505592) (lf 101165808402580)) (node (lf 1581121) (lf 9150512897748741242926) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 14966898758) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 7453376399873705295892) (lf 8658034801) (lf 8658034801))) (node (node (lf 270353) (lf 1080969471201902627) (lf 120960372670546) (lf 270353)) (node (lf 128106595147913) (lf 8043744286519220420662) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 990866690986508296) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309867) (lf 990893079265738788) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9731907719) (lf 3490145) (lf 1044926379995103270) (lf 9731907719)) (node (lf 92487031301390908245950482) (lf 9297978747454954586128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 9298140915524447191126) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 294924) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161191059) (lf 900809545336029200) (lf 909824987169898546) (lf 14161191059)) (node (lf 66524816023605) (lf 7600959364060951412764) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 14966161444) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 747678904554389524) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 1135006073083625524) (lf 8117477227315245695044) (lf 12550627475)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 15570821224) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 945837291514511380) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 981894680869027912) (lf 115455969394770) (lf 1368103)) (node (lf 113813212455051) (lf 9150503897146556252218) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449731119) (lf 9127149576) (lf 7449731119) (lf 7449731119)) (node (lf 3424567) (lf 108857557303332) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 134148203937828) (lf 1204359)) (node (lf 7046750217) (lf 1117004868713644108) (lf 7046750217) (lf 7046750217)) (node (lf 59929625468997) (lf 9298086860234290741312) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952553) (lf 7453367386077380771848) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887797105876965343236) (lf 3506545) (lf 101162317971498) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 9150548910053085855760) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788950) (lf 1004418174752014344) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2039929) (lf 1044932977064558604) (lf 2039929) (lf 2039929))) (node (node (lf 12147990677) (lf 918820090991108124) (lf 7453367412465659838520) (lf 12147990677)) (node (lf 16845856947) (lf 9298239962830412316700) (lf 16845856947) (lf 16845856947)) (node (lf 193520221224992) (lf 1004410480989077554) (lf 193520221224992) (lf 193520221224992)) (node (lf 1056891) (lf 9002758786880050085908) (lf 1056891) (lf 1056891))) (node (node (lf 990879889489084564) (lf 864793393975787578) (lf 9003056050843736145988) (lf 990879889489084564)) (node (lf 118211393167559) (lf 8043708256622689763380) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121098345) (lf 882780298318807048) (lf 8121098345) (lf 8121098345)) (node (lf 3227925) (lf 91266713174052) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 7748434242956652068902) (lf 2483200005)) (node (lf 61026049810447) (lf 1135039060579942512) (lf 61026049810447) (lf 61026049810447)) (node (lf 1504262753983479822) (lf 9298077857433082495048) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846315731) (lf 9127690248) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 3219847) (lf 127550328864810) (lf 13892706443)) (node (lf 16443154581) (lf 7527082315773431414812) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278219) (lf 1004400583371014164) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 945863679390810124) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159239) (lf 900815593925050414) (lf 909828287046959160) (lf 12282159239)) (node (lf 1482909) (lf 7527136368864564609070) (lf 1482909) (lf 1482909)) (node (lf 1876131) (lf 1099000916973879352) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 801722104780570644) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 918839888039215168) (lf 13556711498) (lf 1564827)) (node (lf 48933166964745) (lf 8855301946572114755638) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621449416) (lf 8117233999950018412552) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227941) (lf 11945787428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 8560172046994641551398) (lf 13355786375)) (node (lf 1974417) (lf 6862999522521609830416) (lf 1974417) (lf 1974417)) (node (lf 16309215443) (lf 9150512914241415659596) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798452) (lf 882786895388639244) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 87970662170760) (lf 100066497421366) (lf 7748515314347014651954) (lf 87970662170760)) (node (lf 7010591510958326464662) (lf 7600896313666168111132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 122608700391460) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255266907) (lf 884748) (lf 8255266907) (lf 8255266907))) (node (node (lf 1269787) (lf 900827139937992756) (lf 1044936275868319800) (lf 1269787)) (node (lf 1581241) (lf 9298140893534214635566) (lf 1581241) (lf 1581241)) (node (lf 7852630117) (lf 1099000917913403462) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 891794097328144404) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319057) (lf 1116998268757737507) (lf 14764703832) (lf 1319057)) (node (lf 1044945627757707400) (lf 9298276005921082507318) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630988) (lf 747672307753074696) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457327) (lf 891820483057057828) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490069641) (lf 3195235) (lf 1044926380263669798) (lf 13490069641)) (node (lf 100617462112403) (lf 7600923328666862616592) (lf 100617462112403) (lf 100617462112403)) (node (lf 134155184259268) (lf 9298239996915272777818) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147495) (lf 7248052236) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 963877532305375248) (lf 120958225186866) (lf 14161240211)) (node (lf 12416639157) (lf 9150485866255372320796) (lf 12416639157) (lf 12416639157)) (node (lf 68725718491165) (lf 1004411579695415334) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732019293) (lf 882786895388770324) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698373275) (lf 864791194952532022) (lf 13154058308) (lf 14698373275)) (node (lf 11953832472922519257092) (lf 8043645206227906461748) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 16376127604) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 1098959680724205588) (lf 3318163) (lf 3318163))) (node (node (lf 3691307015) (lf 1080973869248479299) (lf 120953527566424) (lf 3691307015)) (node (lf 129207314800843) (lf 7600959383852160712768) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 7231925392399170682888) (lf 16175194287) (lf 16175194287)) (node (lf 3359035) (lf 13556596772) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 720932) (lf 155655)) (node (lf 127005875298439) (lf 1135017068199903304) (lf 1099005860212736104) (lf 127005875298439)) (node (lf 8043708269824413548682) (lf 9298059838636526469184) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040714415) (lf 8117369107938839773192) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 3178861) (lf 11945787434) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 9298023783451228373008) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 1004384089891045384) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 11140382732) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 878297595318222876) (lf 945853785531105330) (lf 10182836931262867980292)) (node (lf 12953526453) (lf 8855355975473992138780) (lf 12953526453) (lf 12953526453)) (node (lf 121510733389981) (lf 122606687453222) (lf 121510733389981) (lf 121510733389981)) (node (lf 14020102025499227619436) (lf 1044916484390027284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 18143888187405) (lf 918841538581725238) (lf 945863679793578052) (lf 18143888187405)) (node (lf 15369576645) (lf 7896107282434980642868) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 7248478271) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 1098959680724369428) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1099005860212703268) (lf 1335443)) (node (lf 1333096278577676296) (lf 1117005968225271886) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 121509793849541) (lf 8855419045659984740416) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 9002893888271801679880) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 3309941) (lf 107758045659178) (lf 1140973579)) (node (lf 11363716797751741530148) (lf 6862972507520915324956) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108007568553951430) (lf 1099000913752653832) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305946681) (lf 909828284765110284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312389) (lf 981874339434151964) (lf 8560172056890246201400) (lf 10537312389)) (node (lf 12953542813) (lf 7600869301964008489006) (lf 12953542813) (lf 12953542813)) (node (lf 876645) (lf 122607492595762) (lf 876645) (lf 876645)) (node (lf 1007679) (lf 81369766379540) (lf 1007679) (lf 1007679))) (node (node (lf 221199) (lf 981886984287633466) (lf 13288276038) (lf 221199)) (node (lf 127008023109831) (lf 9298122882434240004148) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404873) (lf 1044909887320064008) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391773) (lf 108856349114404) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 9002812839971183280166) (lf 13221666949)) (node (lf 16040452239) (lf 7379400270195359711248) (lf 16040452239) (lf 16040452239)) (node (lf 999912930287337614) (lf 8855401035659521736776) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 1044909887320686600) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187857) (lf 3506557) (lf 7305739413381651562546) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 9150395794262824747036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765561280206010400794) (lf 1004418175557320724) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9445854497302812360888) (lf 13288128524) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416376969) (lf 981880387217866798) (lf 12348915768) (lf 12416376969)) (node (lf 516155) (lf 9298023799943902789678) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1004418178778546244) (lf 1990891) (lf 1990891)) (node (lf 1827007) (lf 7305793440084505690132) (lf 1827007) (lf 1827007))) (node (node (lf 1564815) (lf 927847081589628992) (lf 945866979670638666) (lf 1564815)) (node (lf 57730333745161) (lf 9150485880549023481910) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960491) (lf 74769609555976) (lf 7449960491) (lf 7449960491)) (node (lf 3309863) (lf 97863783039012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 115459861659686) (lf 13356032135)) (node (lf 30240126951443) (lf 8043591143241168617488) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929206034056095482002) (lf 8855419052257054507084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 1044916484389896204) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570207763) (lf 878300893047848976) (lf 7453376416366379712562) (lf 5570207763)) (node (lf 1515577) (lf 7600923335263932383260) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1826852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 7248478220) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 981883685752750132) (lf 7748524331441874059332) (lf 6107127827)) (node (lf 1597507) (lf 7379517383576880857140) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 14094426194) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 909808495837659156) (lf 17249018049) (lf 17249018049))) (node (node (lf 352291) (lf 1135012670153392192) (lf 14764834908) (lf 352291)) (node (lf 50033081294923) (lf 8043645209526441345082) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314358860) (lf 747672310840082440) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3309875) (lf 990899676335603748) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 16375513124) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 927853686511222860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 70926084186217) (lf 7305739390291907379208) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624369291) (lf 3342701) (lf 891813885987192874) (lf 13624369291)) (node (lf 1482805) (lf 8855337954478412857360) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 860285394489851912) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130743) (lf 97859890659340) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931262867980292) (lf 878301993364799516) (lf 1098976173398622258) (lf 10182836931262867980292)) (node (lf 1531963) (lf 8855401011470265925660) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 122608700391466) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025498824900700) (lf 7231871355800711905300) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10478164982626875818004) (lf 981884785264377910) (lf 990899676335767620) (lf 10478164982626875818004)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1099005865245966440) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 882796790993436708) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3457353) (lf 882796790993469478) (lf 872488965)) (node (lf 1333122668064702472) (lf 1117010366271782998) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 14765629642) (lf 9298239982621621616704) (lf 14765629642) (lf 14765629642)) (node (lf 7718199347) (lf 9002902895471056437256) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239495) (lf 3408249) (lf 111056580591658) (lf 3154239495)) (node (lf 101716973740181) (lf 8043564128240474112028) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1826828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 990893079265738764) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 1134996726765027356) (lf 108863999754296) (lf 5838921751)) (node (lf 1532061) (lf 7379517380278345973806) (lf 1532061) (lf 1532061)) (node (lf 942187) (lf 891817741928415288) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 7231925398996240449556) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 1135009371618508858) (lf 945864780647383110) (lf 1319067)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 666607514460258312) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522845) (lf 127550328487972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 7748461264554416341030) (lf 2617319431)) (node (lf 1433745) (lf 9150287701274697891856) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 9298140907827865796680) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 990866692060708872) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035172900632860393480) (lf 3441023) (lf 828760193877082162) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 1099000914557960212) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410180968632) (lf 945866977925742604) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12416458889) (lf 1135002774548742190) (lf 945857084065988664) (lf 12416458889)) (node (lf 1564859) (lf 9298059828740921819182) (lf 1564859) (lf 1564859)) (node (lf 1597603) (lf 1099000917779185732) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 8560172037099036901396) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346525) (lf 981890282822516800) (lf 1098989367538155594) (lf 4362346525)) (node (lf 12101532535098123517960) (lf 8855355989767643299894) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943819) (lf 891787497707962376) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 12348489764) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1140924421) (lf 3408225) (lf 11140956198) (lf 1140924421)) (node (lf 63225475784723) (lf 7084369458605781860368) (lf 63225475784723) (lf 63225475784723)) (node (lf 16443400389) (lf 9298276018015710412876) (lf 16443400389) (lf 16443400389)) (node (lf 16712114357) (lf 107756703219724) (lf 16712114357) (lf 16712114357))) (node (node (lf 10134659219) (lf 864780748316999696) (lf 8560181060790966075442) (lf 10134659219)) (node (lf 4362543159) (lf 9150449837458353291292) (lf 4362543159) (lf 4362543159)) (node (lf 6241869853) (lf 120959097602084) (lf 6241869853) (lf 6241869853)) (node (lf 16846315707) (lf 127550597431308) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 1080971125033140276) (lf 111063828348996) (lf 10537361547)) (node (lf 680003) (lf 7084387492795500675124) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 14765514844) (lf 134155989721284) (lf 134155989721284)) (node (lf 3187075) (lf 127553281785876) (lf 3187075) (lf 3187075))) (node (node (lf 3557072901) (lf 918844288233209928) (lf 16375513196) (lf 3557072901)) (node (lf 99740291233316286277107722) (lf 8855337977568157040698) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 9002758780282980319240) (lf 7584211023) (lf 7584211023)) (node (lf 3424565) (lf 909835981346619428) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 120952453791780) (lf 1335429)) (node (lf 7046750245) (lf 981896882039767116) (lf 7046750245) (lf 7046750245)) (node (lf 59929625469003) (lf 8043708263219759530048) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 828737105475076104) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42332338626565) (lf 3441009) (lf 101160975794218) (lf 42332338626565)) (node (lf 29140480991253) (lf 8043699229632225706000) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 1004413776705437704) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 891810587452260364) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 878307490923020316) (lf 9003056040948131495986) (lf 10537312403)) (node (lf 11585104751532957909018) (lf 9150566931048665137180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827023) (lf 122609640030250) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 8117315071340380995604) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805813397) (lf 1116999922186387510) (lf 8560280149878373056580) (lf 10805813397)) (node (lf 98531217785703672605851654) (lf 8855355988668131672116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161893) (lf 747672307484426248) (lf 7584161893) (lf 7584161893)) (node (lf 3490065) (lf 91265370996772) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 6789203551122010554406) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 1117012562409111619) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028197556295) (lf 8043699260418551283784) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 9127526408) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 3506553) (lf 884778) (lf 11745239183)) (node (lf 134702322573461) (lf 6715425576528734748700) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901705) (lf 134155384815628) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 891820483057057804) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1761431) (lf 819750800632234030) (lf 7748542339243313807416) (lf 1761431)) (node (lf 16980123829) (lf 8043618181331607306286) (lf 16980123829) (lf 16980123829)) (node (lf 1925349) (lf 122607895248952) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 7748434233061047418900) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 900825483422752832) (lf 9003056051943247773766) (lf 1826977)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 7305577260705321746440) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522847) (lf 882803388063301668) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9002839861568947552294) (lf 9597689991)) (node (lf 16174669969) (lf 9150368766067990708240) (lf 16174669969) (lf 16174669969)) (node (lf 12470512451469747699730) (lf 7896134317226884448332) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 112434676557187077582389300) (lf 81366276538380) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971768328) (lf 89620667195420) (lf 9002839868166017318962) (lf 1224996691971768328)) (node (lf 135802102669479) (lf 7084387479601361141788) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 105015306240036) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 720908) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165137297544) (lf 864790095440904244) (lf 8560280143281303289912) (lf 101165137297544)) (node (lf 1441187619047669792) (lf 9150548926545760272430) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852597349) (lf 1004418178912763974) (lf 7852597349) (lf 7852597349)) (node (lf 1056889) (lf 108861583835156) (lf 1056889) (lf 1056889))) (node (node (lf 532513) (lf 1080969474624847936) (lf 127557442535506) (lf 532513)) (node (lf 128106595131529) (lf 9150548930943806783542) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930661) (lf 1044909887320260616) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326251) (lf 1044936275599491108) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490004103) (lf 3514795) (lf 1098969576328855590) (lf 13490004103)) (node (lf 92487031319405306755432466) (lf 7084387473004291375120) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832672917) (lf 9150666042126304673878) (lf 14832672917) (lf 14832672917)) (node (lf 9298276040563618513076) (lf 115454224138252) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013723795) (lf 918823943845543952) (lf 9002920932959310135346) (lf 12013723795)) (node (lf 8120639541) (lf 7896107269240841109532) (lf 8120639541) (lf 8120639541)) (node (lf 8389369933) (lf 134155384815652) (lf 8389369933) (lf 8389369933)) (node (lf 9298289549712696230074) (lf 81366679322644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 1135014320561684532) (lf 8560199085085080240196) (lf 14698111123)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 15571083368) (lf 7449927751) (lf 7449927751)) (node (lf 3260675) (lf 990873288056700948) (lf 3260675) (lf 3260675))) (node (node (lf 3691372583) (lf 981894683016511560) (lf 1098993765584666706) (lf 3691372583)) (node (lf 129207314784459) (lf 8043708259921224646714) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 1044909887320309768) (lf 16175194347) (lf 16175194347)) (node (lf 3506487) (lf 1044943972181000228) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1044956066809085988) (lf 1335431)) (node (lf 3825508361) (lf 1117004870861127756) (lf 3825508361) (lf 3825508361)) (node (lf 51132458639373) (lf 8043744292016778559552) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663541480) (lf 107761266884616) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887797112474236461066) (lf 3539313) (lf 1098979471933243434) (lf 9887797112474236461066)) (node (lf 64325255864357) (lf 9150566924451595370512) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713690646) (lf 122604674023432) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528440393817) (lf 97863783038988) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1286293) (lf 918823944650850332) (lf 107764488110136) (lf 1286293)) (node (lf 16845856923) (lf 9298275991627431346204) (lf 16845856923) (lf 16845856923)) (node (lf 1585337443753328672) (lf 1004411580500721714) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1056887) (lf 801722100888190996) (lf 1056887) (lf 1056887))) (node (node (lf 270363) (lf 900822190994817082) (lf 1098986069003436100) (lf 270363)) (node (lf 127007486189767) (lf 9150512901047276126260) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584161865) (lf 909801896485683208) (lf 7584161865) (lf 7584161865)) (node (lf 3277077) (lf 1098969576328445988) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 801731999043043366) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 1135043456478969976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1504262753983447054) (lf 8043708267617806041160) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846315699) (lf 134149546344456) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 3309947) (lf 7248478250) (lf 11745222791)) (node (lf 1098979476296319124) (lf 7600869292068403839004) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626206978123) (lf 1004410478975811604) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283577) (lf 990899676335603724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 918829992434565166) (lf 115461069619256) (lf 14429642887)) (node (lf 2072757) (lf 7896071250339426730030) (lf 2072757) (lf 2072757)) (node (lf 1925351) (lf 1004411581708681284) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 101165002326036) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 918839882200670272) (lf 120959835799626) (lf 1826971)) (node (lf 57729259986953) (lf 9150449851752004452406) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 8559955857719852957704) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 945853783786012708) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3293529) (lf 882796793678037030) (lf 11208351879)) (node (lf 16174817425) (lf 7084360451406527102992) (lf 16174817425) (lf 16174817425)) (node (lf 14430134419) (lf 8043744298613848326220) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250566708) (lf 891794094777597964) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1204243) (lf 109964249595939) (lf 882803389405626418) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7896044218846057807900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 122608834625572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 16375513100) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378259) (lf 918841538447507508) (lf 9003056044246666379320) (lf 1946378259)) (node (lf 17248559289) (lf 9150666020136072118318) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 13557555274) (lf 7315693637) (lf 7315693637)) (node (lf 1056833) (lf 9002902902068126203924) (lf 1056833) (lf 1056833))) (node (node (lf 1581217) (lf 1116998271643877440) (lf 15570108504) (lf 1581217)) (node (lf 1044945627757707400) (lf 7379562422871689527354) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314408036) (lf 6567788562548890320904) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506479) (lf 909834881834975268) (lf 3506479) (lf 3506479)))) (node (node (node (lf 900799099506311300) (lf 3309923) (lf 9003056034351061729318) (lf 900799099506311300)) (node (lf 133602945179827) (lf 7896071233846752313360) (lf 133602945179827) (lf 133602945179827)) (node (lf 120960373522580) (lf 9298276025712291807322) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121147479) (lf 134148203511820) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 127555295051826) (lf 14161436819)) (node (lf 136901614297269) (lf 9298059818845317169180) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 12819152934) (lf 14832853197) (lf 14832853197)) (node (lf 70926889558125) (lf 891794094777729044) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 864791188510081078) (lf 120959433146436) (lf 8043618171440365453450)) (node (lf 97926681079912863791333380) (lf 8855301945472603127860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 16376389748) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 8560280123490093989908) (lf 3326211) (lf 3326211))) (node (node (lf 6912663591) (lf 1117002669690388552) (lf 127550597431384) (lf 6912663591)) (node (lf 120410416439435) (lf 7896107289032050409536) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 7305712368694143107080) (lf 16040943823) (lf 16040943823)) (node (lf 3391803) (lf 945866977925742628) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p39481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdcc1d843ad86e60eb21d4c37307510eae1b983aa88130dd4204440b86ea102a253c515094d12a628a84a8a6df17ec90c44e78a26139a271c51309c5138628984e089cb144c272534586e64d1298cc305267d153e2a79318a49b1454926527b83da49ea92dc35124b5179e0f585e6a6db15a433b536ba436083c2c183dea6ab11e423b93551f3d4da609a9367823e054a9aad3551f1d4d9601f8380a6c74bbc1c0536181ce4c8a9afc5690b6a4d762a086768f9722cc3e5535b826e4c740a947f591661fd29acd23d04e94d5e9a7865aa6ab00d49a9c65b26a30e049a7c81f114d4d360729322a6971e84453534980be4d0c10646c78b16160c363534780b6019c1ef42498e9209240e4534580ce16341d85343817e02ec015438186d20e029a0c5430042083299fc3510d1e04d4170533d8ebe147a99dc137263d4ce60e7933782c2063a99ac17b01660722999c1d1266321e40c787af902a1eba98dc1d726354cbe2c185b8a65b17e42fb8550a6570d4409a82dca65321c4458c8b311614c9e2c185b4a64b1cbc39b871aa6470da401f810d25de0e02990c37706e2120a98fc5150d2a0e8c256531d8a2a486c989869509594c6e3af851f251a0d6a98cc5430042083a0a8c1af0372054298bc5c5010a14cc11a88810faf201c3eb5315a6224c4e02d820ea623162c2c3874884eb07a413a52818ec64a02987c13505c54c360f58583041548d605583490be21d6c94c86170fb348d43ec530b81560902984c74d0c9e1c228d8c0850b8a026c8b4d3071d853bb60f3808504613b4e30286010aa13b4624484b89d87079c04282369d7f3afc8c883bf22d13afe1e283b923613ae675c8ec31d7e104c7764ec39d723b442088ec29da3105c75cced31da2107475c5307a4621e1a982c7370e5a1b32981c74f0e114c0609b84aaa333106420a9198a5ff00ec1c152fd835e06e40a952fb83ce022c11b43838abe0e0a3b7c4210abe17141b481e7010a00ec3b7481f90d6207a97cc1af0372056297bc0e7007a0a8c92792f5a48e04323d0c86b0f414bce30e861b0e914bc60f6813301ee083c2a08288a5df20843d1c8070f454bb620e841f1b514bae29f85410ded4ba629b85390ded486e2c6921aa5cf1d4c1ac52e58eb61482971c5610b8a079c042926b046a4b8691887b8a5bf18a4072810d04ea4b763f1879aa5b74a743b08748a5b31aec3618748a5af022c11a47e391761f8a96ac1dd01720372969d2d3043e08647c752d3a09208547e452d182b6460c2b191ee82b715742af918482af055c0d8815aa59f03fc23342cb86920b2a904c34524114b3601a837ea5970dcc03080c307614b260f381e9210d4b1e167921aa58b45f42108ed6a5870d143ad928b25324b0640492bf919a1f6295ec1b5038e037295dc521031a4ae643792b7918a1e9a95ac1df256704dc0ac52b18d024a22957c75b0bde10fc956c617246a20ea94ec6e70dca1542106c1eb0419486e0f5921aa2df4aac8c1929d22dd4aae955841508263b72955d1c308423b32954c5d10812101401286ed0aa14a9e10a900ca54b15a433385b4a54715a436085b4a543069c069529f82c6132a94ec41b08263aea94dc5f10c2d4a662f881f70481112628b80c308914a5e376846109c54a5694a9183083e3b7294ac41d08463aea949ced923ce10848bf529183ae4824947c521251b204443ac87710e94a2e1a482ef24114a261a481f70be209040d482cca50f04d40ef830102b14a16370816b062d4a0e1a786f3250317dc3a4527f8a260d3c37a8748a4fb011c1c6527b8c8203fc144526f8a6649bc2f252798af6014c1cc47838f7622f43c15277902e0e02367c6eb0e911b2e367872f0d9549d63b1871aa4e722243de52718e06108c2f2437b86d20dea937c887117621ea936c7030cb949ae0f1803903e549a62e185e0a4cf0da41c152658b8a1782931c1d902a949861bf925f8bca496640d8889915622223e7d2590f9d497644385e08ef31de4452865c8edf08dc3e7876f102e0e0a92dc69902820b8292cc8bb102d495e0c480a0a4ab05240a181c8a4a7158c01f8382a4a318fc37a828aa49f159415181f2a49b1a640a084aaa4970dbc31380e708b1492608792478f7e1e7e448879e906320c445d8786a48b1adc35e8748a4871ba427145e78b060b54031820e8bc7179c29385e2a483052c91fc145039103be07880ef039148f63f188bb114111263038448a477145c303844ca42707b415b9212a473145c22447c78f8e20a64358828a45348a43e752378e56185c4659235919a224a919c8bb1061208e3b788229f5317142e18fa8a46322ec3e7522f826e0722426c779109922162b983968ee71dcc44248258ee620923bec77d0fa948b62f2922b906248a645d8886906b00cc0178e748efb1df441a47c591761f123f2c7e50fa322ac3e8522781ae4896439879591361e52911c13b027e00aa910c13d027200aa90fc133026200aa90ec0ab01a9486e033820ea433144c1f88448a42f1ff446688c086b70d141ad5215855e03cc1444bbf85e60bdc1758bbea42703cc31b8288a23b484c89e84212239484e20d8415225148460f580210a860842907c3b7078a0f04715520d80be018c0e4437d86d20df2905d20b241a00bc0198e56a41b482c6d680391b25482e0188037007a3652904c1d706b1) (ReplayFast.packedGroup 6 0x187c1fb85a70aa14f565d793c327a94f661f28430a7a7097409593d109d22b1c27c8b9909de2eac3748baf27a64f565c6859f27a94f5e338871aa7ab10cc80583890b794f4e03e838507b60f8c2c092a50e354f4656381d1279a04aa9e7d375257206429e6d37926df1d7c9b753cb82ae04d418653c9815a10f29e3c5690b714f1644c8616a7870e1421953c183224ae429053bf8bde0e4421f53bd9026227a9ddc76d102d4de619d8b8082572ecc0959379277313a42768bab276f05cc9dac1d92767047c0ce5385a756148a9bcd379270a2e029d8d36900fd4de619c812b97662b1c27d8ac7176604ac9bc8b80a75f17bc30b53ad8a424eae43a889c82572ecc563812b04b229ac0e68071049a096c5958baf01561d3c2cf929b26aa03529d4c83b0f214e9e2cf929aa74b219c1288b2aa74717d412053a18b064c4a9cfc0d5273b4d5430b539b8322035c9ccc7950f554e5e426881ca72b0c94145538f8daa13229b5c11f090904ae9c78b8102564dac5d95393801202829c7c33902572ecc563875109f60744095936f170104ae0958bb30da62b1c3a884fb271d4e460e08158a71f0c9412c824d04b62dcc5358b2b175e0d1c0b093750be221b443d87fd0c560c5a9c6c51f27171c2c9c4c8a510dd4e1e9ba9381a44a0352095cbb302562e049c0936b83b24e1427484ed26d62eaa9c2cbb30ea6075c9b75383a51e0d629c0c12b26fb4df45c0537f903e1eca9becbb3158e4dee27d93798ea6073c9b7d28f06b54dae08f931682570ce4095536980ae01640e45349824e045c01553318ef61eca97bd36f173d04ae97b81df17662e3456384fb0ea207449a4807d14d64cc40818155025604d409b8b6b174a0d243439368a44f489c9ba5369864a093412d8b7316562ebc0b086d7015617c49adc1ad10fd4cc60e8832504b62dcc5d7816126624dd29a4cbb3158e077c27d8157250e05640999348a6ab1e6444f5349849a2dac595820903ee3e646e2847908ee4d547cf856325a54cd62fd844aa63b158c9a952ff83b24d9a97bc35d17020b9c5d9830d25fe076498a814d25ee13a42768bab262f05cc0ce531583b24da297fd2ff17014c3e2fd861ea5ff2ecc56384fb25fd4c2e1ce84aca5ff0b9c5d992f78ea6234a978c0ad01a94b9e3a884fb0a3d4b7e44c8614a5af201443c52cd81fe190414552bb8e12157438552778ac649da124c35304914ac60f39316a4c30da493052a983d64daa94ac1eb26b54a4e1a8930ea52307ac98a528b83d24b7a940c1d1257549c617892b0a4db07ac9a4524f83d64c7290ec031021946662ae926c91ab157493848d3868a4a42468d2952525233e2899334919b106c8cc48cb88424bfa462c6e72501230e1a5930a917f04d497848bd868a4b9a45dc1e325ed0e0e1b4838291670da496648ab8b9a4b5a442c36b1109226e01e924e90ef1d7c945486b86ea4aa2119c1e7046508de0f382368473079c11c423583ce08d2433c1d324390e661b58398859b0d24166420183ca0802120c34b04810fb61b683ec85930d2416442c786920b1a18ac347062908fe1a5823e8463079c11841f383c607ca13cc1e904f109de0f4827686b30d141ac4357868a0d5a1bfc36906fd205601f837c88af0dbc22b439586d60e521cbc36b072d0e6e1b5839a88ab0dbc22a4781902a1e02409c8151025201640a88048ff320543fc47e1902a1f823ccc8150f3106b643b81ac80ab21dc02a47ad90ee1eb2421c8771085201e43b88668f2f21dc3cb400f900e003a3e1c8070f851e3e403878e8f0b201c3c247e9900e1fa23bdc86b0ef5217e435885e8f1b21ac3c6484f90d6213a44cc89b1131210644d8840905f226c41747dd91361f723f7c8b30fdd21564598854905b22cc41648a5918a230a432c8c510c920e646288388fff23143ff47ed918a1fb243dc8cd10f51dfe466877e90c723344314853919a214a41dc8cd10751ff646687fc8fe323343f848919122229242ec89110b91fee44887fa906722ac419478991561e2242dc8bd10b51ede45d87b68edb22ec3b648479176211a395c8d10e55220646a872a90ff234c395487d919e1caa43dc8cb0e551b8e45f86e28a6721f429947b790f614ca3dac8810a651ece43f8532835b1ed40d647b18f6606b23c0c7b703591dfe3d881ac80ab1e0402a400f8efe003a3bdc77b001d1dde3bb800e8eeb1dd400747718ee2003a3b6c76d001d1e9e0e8852110de23143d38161031e230c36b870910da23343fe829b062d4dde219840a86270d1c1894317868e0c5a18cc34706310fbe1b683ee88b30dbc22c533d83ae4cf2921c51324854c4e0f59312a603145498052c78b1a4b1a9bac1d525c94dce3af9208a5f7173497d52cf8c824b3a929c36924a54dc62b0926aa4a307b49285285868e4a1293cc36b24f149f61b8927ca52f144c94b424b86a6092a226c51708990e361b8838c89bf144c26f440d86ea1032203c375080d10161ba8404a42b07b490a44478a2e111a222c5170889112e28b844a85bf0d4416f42e386a20b8a172c35105c90c8e1a78322841f07ac107420b83d6082a108c1eb04210a160f68284851307b4144446786ee119a104c1eb04110ebe1b983ae895f145425744ad8a2a12b2255c51509550b761a882dc85c30d44170428d83da0a32143c1ed050d0a2e0f6828a8763)) (q (ReplayFast.packedGroup 6 0x167c1e64b1989ee13e42758b18a97b2b1c09a82b302a9514606085fb28a121a636a875f02d6132c4348863102620144609209250a0a54384536783b2521c9b354bb8c0e030c22554b9a69e19529f0c0bd27c152160979484a96f1ffc40553dd83ae4f72a5ac6e127f5500e2829402a9670e1428592df87e210a22dec4fd0bb61d3c0e8941925be4fca2ddc5bb0a6a16f2950c1cd0f2e1eb495054b181320734a0c94afa44a034a3fbc12f0d0e06b43fb82caa95b0454091802aa95709b41358777109a1162a54c45b09555286a5081770509528693d94a1050d529e0e89418a94b1b543855471a8e2063aa51c4fb09ee2c22a50c63f09c5527e21e949d908221caa4dc2dd0d260a2aa4cc2652509525e1328316a92b03cc1425493828212b2a48c1370959523e28f948da7121c22a45c7f911014fce3a893f2a907520c22d873709c552261bb837509c1521e28681b92769521634382caa907116c27084ab07f2488aa40c86d0a4151fe1fc817b09c91e063c08844a8fb05dc0e4547ba7520352a3cc4e5037648e2a3bc6d70daa2fe2a3ac7af032151ce27f8894a8e31eb440152df90e61c9496f47a789f61e9aa37c137261551b614f9008a8d71e843ea546988b64932a33c09d28cb1e3c41054638ef61f520afc10502bd51864198774a8bf1dcc40c545d80864da4015545ba712147aa2cc589075d4f8e37493e2a8af201c0b186d5035a1234264544d8ebe38e4a2688d2a8ab04d40aa545390aa21c2a28c3a10895513e71d8dd1042e3792a26c21f2011512e432886ea8631d6ca18544986b60644a23c7ad1021511605680d2a887142c2195441a7b60e02a1fc16d02de00aaa1ec1c905b2092a41ec865107950ee2cf8071273d50e60ec811f02a950de1c7843ea86b1794a19c78f111d50c6a0b9374a85f1a443a4542d87ce50ae2fa843ca85318ec3a45427902221d4291542580760282a11c45b09c61cdc25554218eda1ee40f9541f82c20642a0ec1cd0d0a5062a0dc73f0495506627d87510a41505e43988990f2a21b495f80ab0be2505694d94139186087406a541182c21b5c18c522f8a2a48baa06c7532819503e1c28428a81b0d6c385940b914a202aa04c82f10e5501e1c283e2a80b047c0ab54038dd205cc9f1540183ae4dba9c2d3850c294ffe22d9300a7df1d6c9c59374a7b71f0c41053c9a44a148a9d9d2bf0f214e9637083e709954df62319242975702c421f4b998dea139a0afc15f031d2e3622d84e6970312c41c88b2b8d0e04bc24f46858dae05841a384fb0ea20744436886f0ffa4adc4528319062e063c0c8870b0e124aec04285c50c52039404c85e1110e48c43f187b7046a09d434285f310f52b1e09a82e094d717bc9e44973815a10fc1df861692e30d6c97b80d28f5f1ebc464412b96560d04095425382d61b8418c412b965604ac129876312e625c456381d1173213a42778bab0dd24df49eb93db171a0974535807127de2e049ee88110f2e4e925cccac703a24dbc9f78b8084a72cac1a08b991656094c563537d89d22ece332871a965704ac9f78b8103ae2ecc9b784f717324f74408879726fa29ac274825108662cac1c2886700e22e329bed37d17664fbc5c081d726de13b45d5817309d2076c9d9537da7de4df29fec38508f94fee0b584caa7f30e1421653f7836607040a953f580b608329f9d38b0a414fbe12d812aa5434a840c84baf8bfa187a5d2c5830419068e3a9835a82574fbc09581a306821daa5cfc17309c9068e0d1812b0e5a1d2c5d78ac703a24fbc5c0876b26f21c5c408880f10ea22649e18b8d0b3e185c9b785230bde13bc2588b9f17562e941f8845b09bd4fc62f7843ca7df0d8c09553ed80e203529f5c58d075d4fa60b184f516d71b5426541a382562e645b581a2a7ab088c71e41a386c61daa095c12b0682068a9e7c0ad0bde0354111861683472b1c9e78b81175e073c0d1936f09de2eac9bc880f11321d749f48b8d0b3e185c94d85ef27aa2caa9f4c1a3279e2e0456381cf26de4f9e27493c2a7cb142c9e153e387e2139296ac07d25a94f7e2b0937124e617929e7c33b02554ee60e893ce82572ecc09593df1702075c9dc936ea7c30fd404853df867204aa9eacb9f27a70fc42244b73871e0f6a095c12b175e2ecc3a78ac709f60744290936f10da21cc5c092bf113209641268a6b165617c494d8217118522561f8861982fa1bd427241a38256068c44a93d3175e2e342cf833b1702073c3ae93791022202440787970ffa2264309929b0c2e2cac392833116e6058418c92e3049e29ac03880d68c2718643908612912b2ebc0d18b8d0b3e2e645d9874f0bb6186444e8895113e21d4452881327aa2b1c27b85210e16075c36b8b81064e2dca9eacbaf1766176c3a784fd0e161b5c5b99379064a2e029e6c1d10a414de60e793d083472e645d781a317662dae9e9825383a213e49e641a38eb6176c27b93790a424dd40d081a303a2075c5358ac7170201f4193928716e62dac36b870b11824afc94c825316554de64378873114a22649bc53d386822b1a9e8c75d06b54de638587250c294bde3cb8810825704ac1a0812b12e625c456381d127a213a427c84ef17322eac37493d727a629ac9ea871b0cca4f6c5c6807126f2035405280ad25ed4de60e88795101e4de49eec75f06b54f6e99683850852) (q (ReplayFast.packedGroup 6 0x59162448af6a6b3039431493592aa94b860f1889b25c222aab21c2cf2c830d7418656158a2a145cb0a563f859e0c32923d2472c7158eeb1d8d54ac7b14340ce563b8a2a145c9a28d00a6a7039c086459588ce120a292c5250a5a16542c99352ac7300f408656378a2a145c64a9345191958d610b8223191958ce2448c72ac630eec1db8d4aa44f0754913555983ce1554aac4c7d85120c8a58ecc7d1639588eb118ce6ac5f17542d1562d861e0a2ab15c7030ca958a6187876ea8bf517c1bf562786d255b492c88caac47588c662562590421e3caad56239aee088c1108c9b029a34ca63ec4ef18f958861ae8260ac3f03b413b40a18142499ab02d6051031587691995aaac3711e46625619878a22cab0bc81d10ba3b42b0accd1268a337a99ec1d70ebe0d64946933ca8cb51941bf561389de2c22b08c4ef15f9354628a851318e631a425883851899325e64b95f91aa11e063c0843cac1f02b40ea93c9a7920352b06c5150a2e34149a28d58ac17145428b8d09268a3572ae3c5150a26571ab04c0f3051549ae2ad926aac0f12f4ac656058ee6168a15bc63701e60adc14540a190421e3c0505603aa4a51941c1560180a615ec1cb55ff909a1dda419c775106656aaafed3290d65212e20985c310962134419881d07de000c1c155f98a2a145cafc47798ef22072afdcabd09de2e52afcc05d07a60eaaafbc41524cd57d62a08288abe7151c23355f1ab4a2082af7c76f2bdb0c3c1a144978c6e0a2a24ac497092a10e421b935aabd7502c38355e98a2a144c96755e78a2a144c28b83a9075614fc00d840cabcb03943148565007a578e086934b0cb95786197828aabbf07140db807d02b1319628a851318be13b463255dd83a2576eae78520abb3145428984ed09f62c3242dc85b1031575e0738627266157563ae85ef03a6574e9e28358aba31d6c9ba95cfa756185aae6c75d24114f169e2880eab97075c3af86d509da22f4ae4d40b0e11571e07a8466a59f0ddc96755c580ba0eaa387c7510e1d55e62af9578a7d7019c9f555c38eca1b32367c7630d9d570607286290536043496e8276aa77155ca9d4db18b0656b23f2c2770fca548a6d6cdb105320a6c6d64db19b620a8c6e455bf861e548aadec58107591f9e42787e6ab771d9436295b98e7e187aadbc6e909bd56d632a85db0b4556ce1b780eb01061db2ad5c0870b8656aaad8c573077e01441cb55af8b860fb2ad6c2cf041d56ae20d83ecab530b3c14455a790a256963d1810ca5eb4bd49b855a3876a5686210837ea98b1a64a62559f87520ec402e83e2ab3b021c2e1841b245a0fb2acdc03900663672accc52903e5565e9cb9266ab2b0f046ba55938ebe1482ac8c567008207caac7c27503ff1f8c3dc41fd83ca07f40ff9330a893073ca24558d81da18bc22c558b8826170c2f25589902622e2ac3c89111151fa613b87e90f69561645c881306b1560e3ac8358ab0312f422c557f8eda1e6aabed463115555ee2a085390b7155e693392590bc155de1c0939708ad55d631b82b5050d55ce24f838f089555c61a7835105665252ab7c25d0b6d55b62e288d4a4e749cc2f0554786a60d3413052bd810e0fb267fccff2a8e53e43a2873506a60d3495e95398c3e0982961c7d50f1a5492674c0b12585335e07280e719ae54e4674556b8c4e1a7432d482990521ecaab4c7cf06fd559e9188236aacb03b43b655638d4a04aaab0c5470ced557e01d837f28ca5492aaec287050a150400e8210aab7021404e55598b8a1edaaa3d54719fd555e9a5921caaab155c14d954eaaa7115caa8c84d104d553e314953aaa9b213c3e0554b8ef61f02aa4c73d037a11bc23a84e2aa8f0d441a9930caa8b499ca828820a88f511c0c7554380ba0eba045c08b0b9a0fbaaa0c087014154fe2598c4caa7b0dac028877aaa771a8c32d5539869e0d44a9bc0ff0c820a32a9ac3d72a6701141c655319112177aa97d52101391bfe37f935aaa5718a4072952b04ea1f9ca96c7a1021954ae1789529821a4d2c32d55278c6e0a1aa92c0850141548e2e28ec2aa431e243de551f87860e02a8ec3bf0ae601441cc551b80825332a8cc581075d545e31780ed08ad545644887beaa271be40c08342aa235404186550f821a1e7c3df81f2aa1b18a432d550b8aca18a4a84c65b2a0f22a4a82c7c303e5540e0e181b502a5540639a87430d8953fe3338342a9fb0c24a7dc12502a953e61a8835329ef016c10454f5868e1b5c43d497183a625c2a14c63f285153ce340826505da0b22385c6d70e1553c679f914905463f3aa77c099039a0642a76c6650ce23b4aa15c0b1285553ae09b8152a91b069c06a541989da1b543a881d1291a5062a4fc08d0859215e0ea80ad293e148a429c0ad10ae214c420886d087e1c84a6954e982fa1bd427154e78ec2199c364548f8ea2523aa72c0b3016a00aaa71c16f02da538603c80750055537e97b8358a9bb058436b8316a9b71a5c17254d98ea213b429054d78ebe534aa6ac1d52889534e0ea8522a9a31a1c09782cca99f13ec0c854cd8ace0e029c4d3890e1d532e2768c6884fb4884015827d05c153262ce93aea98f531ca6484b3189a13b462a54c995ee13ec62454c7896e12c463984ed18f153160a084aea9871b549f951d18cfe1aba8baceb9119a45d421091d0a98303f407c81c8a97f) (ReplayFast.packedGroup 6 0x475a947c1d70ebe13dc947972385e622f2b8ec7512e3950b6327875728595c860e88a44ae3f1414272538383ae4e0ab8ec4f70a3550b628d86af90e221bc45888a50d5e1c8c9844191832214729d2d1df22fa0edc8d3483da74a20f4a1647af8daa058c38487af031d5c6e2868432ae330e3c1ee545ba8b61c2ab8bc7f505955c568a2912f076e447a5cfc5a1079d14262848b9eae271d5c291571184f6496ab87c14105c91c3ea2d870eae1b04bc24e570b829a0f8ab70c7310e7e1b12999d3330a413e1695c851e866f3e14b708337204d5b4e88b900f1e020a6c7de4191a57206426d6cdad2da55c2614682be9f8b368476d83c51d750cde14d82a31f890ca619483370515522e1a48687291653429c1c4f927055c1e3ad8522ae0b1d6c28d56e19f0a3c1a7afcf5f2dc1483e3fa82cc9d7f3afc9075703878a0efc7ee57019ba23f841e2900aadff0104933511d870e19d42b7482f905e0f3a753d11d1d663a8c2098ea6aa970394aa556fd82820b8ab7dd2312d3d54c6a9887bc819f489406756f9854641c2b7bc3bd23555bd678682991e395bce7bc829722195b2e07d96caade347fc772842123212196432880a9c5b14349da4dc39b86392471683b51c49370e6e1916b077a464a6e1c3b9078646ca6d6cdad1b860a5c7054e9f85323a7ab77c2a32a895bb634e85ba8f4f1d443d35681adae019c3039680add70bc45de56e989d210cab73c063041d5b9618585baadc70a6c77b56e19ff63bfc14d8fb8adbf4b3417250039fd639f420a9002abfb1d5cafe56dd8a0a1c6ab6dd0071fc20f0c6e84c6198da12cc63056d982fa0c8ab6bc06704195afe03196beadab107473756d39b5a376ab68c3592b121acab67d6ab16fd483e723920f1c415b367178e53076e389ab65c31b05155b2627f845b08f95b1e3a6864f0d5d5b1680782951f795ad67e496b51b955b0e14d8f8aad8349641c156bf85aa083ab5ec3b51fe13fd67fa96bd1b9a0ed46e756bd877a0f0c7ee56bb883610f2b5cc14709595aae0eb96aaad6f376c1dc8ffa9feb374c7f283b91fe95ad61dc8fcaa813502429156b3902e208c1cc482f905e22d2b58d69f0f9e232ab57c1d7096e5aaab56c0f305115aae3af9427a84e4dcab54d4c108cd57f625b80a3abfa148a04fc0a30006027aadec3d500ba56f27efd3290a4539ce7398fdf083639ba739c421082639cab53c0f705115a9602e83ac84ef18a40728276ac570394b27416d82da040293bc36924ed4bd601c92f4aa570a84a9552618abe4982960c1d3258114960208524abef1574b1555a3807e57daa7cc03b2b45530e27694c2a99f0744a6754bd85fa52f2948d4f925214a2e14d928aacf703ecb3d567583a259d2b37c1d52cdd597e277965ead4700ecafb535985364d62367c34f0d9d562e2af958aa85b02c4a1653a582d64e929ebc50b27ad4dbe0ea936ea5330d2c94c56a18ace5a82acdc0412b35068e0e781a2a7c714149f148cb86d2232a455c1e71155226e0f1889aad4301041bf56198ab25862aa2c5672a895a7e042969d8b8a08d2a8fc5632a3d5a6e266840aa9271a64a4956998afa15fc3a455358ad654d2b49c5032d255a5e34082caad2b1484a4e843ead27116cb4853898eb6176c9c494a6ad2305cc271568f8e7e1ce4321932cad1b01941d5568b837206c40ce56898b9e1032b40c585075959fe03081c8887702b421d52c186ae4b044614e1b9c3659fcb4083bf230159feb3f8e1e9c375a24b3f8e1aad135a048b256879bea368471e92e31ba1445e88b9685852e0a8c88151179ee60a6479a4f5fa22e0a6414b8f5ea22f3cc415190f09f0b3e1488b82a31e753e1614c82971f095a0e8b6829921b15a061e283b9235559fe71d83b71c5159f667f8217042634e2b3dc1bf037a59e6a14828aacef145c05c81c8aceb13bc28f56578966595ab39c265055125ce2f780ad1022203c3cb8843113225cc06a56718bfe1542b37c0ab295e4dd2469c75f11a559b605685ef087d59ae04784d5081555160209544acd31cc439c871aaccf1d84362566583ba233ca70947d8a2651f2b31c66f0d9559862f795d0acbf058c0c8565d83a2063ab2dc1d529b106460e88190acb3073ca0f56578eae4742b27c62904e956062898af909f6313a691c2a30536336262fcd6d1a46317c6c0c4751ae1317eb1d83bb1a4606dc0df84e91b021224ac0847b033a2c3658685150a2613e42778c5e961b14542898b0309d62c32ac0c48909d214540db81bf2c9e560423d819cac9f122428a8513070a13bc6225581870a2bda6c0cd2308de35a269bc0e72b0134d624495169a47163cb118d452c7658c46808d371a4657a431b8d8101be039c67582211a6a0b3cb25c2b105113606af48559007e0e0440e885d02063404b1d9323051e36047688d689b0307140db96569a4758ec6a296310ab236049918ce7052e348a6c0c0df2c9e595269bcd450ab258ecb188d371a4e0394991829719d934de680964b00b63514b1d96310ab200fc1c088172462144c28b95e90c6e360467680e703c64c8c147829d1a6e0b3cad68209051214fc11d8023081a34644558d62acaf1a74b218154acab039c0728d24aca7039414b93228e4f1324393877eaca30c040aa564f8a2a144cb26c63508cd592e0819649836e07140a956478c6e19daa40c77f2901)))) (q (q (ReplayFast.packedGroup 6 0x14085584b8b020f542db55dd8eb65772c24c0e701ca4372c23c75b0ea230bac22c59f0c2553e62af94f8afdf159cbf757458d225d12b93c6912e4d2eae2fa8baaaa3f00d4a8f57318d265cc2284c6e90a111ad634886b4adfb1a64b7e56d78b1a5b5aa55c36f29551fa60f487e8afa3039ca965483a912520aa1ec35328792f465e897d118212f4617782f917a15f461788bb8ad035f44b834bc7978e0bc417c8bb68b0f161cb4058438a1619ccc20c125090941468a88fd3042e41425e3cbc705de3012c1fc59d0b4260f662584ef15f560eec1d822104363e5ac1dd019042641d2c1cd145209a085c7e75837a28e3aa4210911eb06b49641bd5625ac4a0dfac19d06d0426402ac18c21b04423e62c17d057042e3f6ab09d61318d1455e8299157042e3f52c16c57d0ad616daa1ac039286960ae11698298f962032c13c2171db55d66bac924cb04b608c8b283bb2301608e1da83c12355608676b91bd082a45f2c0fd00720d2085c8ef581d873a524ac0dc58508825a92c0cc05b2fd5605e04784d902fd605677e8f0f042e3d3a778ce8d1cfe085c7785813807e0104780420180a60802c08cfe12fef416410b9180a6a3158c01f93510cbd37a66f497f70446085483c580f983650ac5a2580d8b0e082a9d6c75b275a1852726ce4d2f25602e2e185c5212160260928156843360247ec82191bb16026c048219042637b2c04ce17042a415210cc21f04323e72c03c42124c1601607292f4a54f41bc9538e3cafe75fcc83e9025042a3942bf9d7f31bb2085c6f657f384465fca8dbc3c5077246da726d3bd2f8937a66f48dd5042e3932c01ce7b042a3a2ac00c21f042a415abffc2191f3d5ff60299330aff7365c10b8da6aff339ec10e8e68afef407c10e8f98a88356442b3804128815fd62b19322afe73e7410e9024a7b756449ed96a0afe30e841ed47d391221f4a3c1c03300e61e0c0f94deb8ab6481a6f0d7e11bc2375c6e2821b1b9537866f08221042637aa6f0cde11c295fbe2af855920495fb62ad85610ace466abf5c5870419378610b8de09c07189c3148e02afd318a432e4ddd9bee085c6ee419183a20642bf3c2f917f55f9671b8223200d576e3ad95daafc738dc803821520d15f7e6f297deafc35f84112821920d95f868a2821d20993796bf08de51ba15f8610c821f1f255f7e8268fcf042a3842beed145209a0874708544fafb2513a6f2c2131bc931b62d0859f18d95f6ebed821d04463e22bedcfaf042a40cabecd7d9043a088c7c957d9a016085483657d7a43e0562beac03f263950d62e28085286a0272be9c051009e418abe8c75b2b9d4f163ae93c526f15f3ea4e942aa8930584a2457cdae0e166cae757cb8b36185abe4c16309de5972be3c4ef13e95f163ae8614ae0b5c149d5d3ab0c254e163ad9384af87075c3af85232f834a349ee57bfa77a4f420d8c1b103820372bdec37306e20f6abddc0ff09055ee636a816309ea132296bd4a725ae5042bdbd4a90a215ce635a9738af6b13dc29048818eae12cc7ef9656900b06e40e08091243d1fe61a3868105da099444087f9100a5a5eb4b96d1834a0c5a9e0c5010e3545d60ea93c09d7312ccb6848cd9d7245d44668423083e45e29e0c09909f24f02141c28306851ffe3ff94dcaf674b34a6257b18bb61c2a8e8d58923a15ebe8a286a322915eb68a097aba3c61a948ef57a98daa2f9abd3c4ed15d55e964528704a7071d7c9c140cf819e1482051c7570cfe12cc05157a39162193c35857a19c320ee4895579fa30a46b41dc8e3eae130cacb84579d8ea25a52bcdc1d52bf946d61dc91b48b2b13fc2ca579981ea11f2bcbd2cd056e11fab0fc5c524c109fe13f8642a8b718a4b0f4bb38e721cc45d9511189f6516a7bfcf7f203e0a5c8885795a2ba3ac42109126af271d741ac5791892e4b342415409a8120f32bc7c4ef18195e362c283b0a987176ca61578b8bb64fcabc4cf0905363f1abc3c63705115e1605c8446af0713bc614578185323cf2b68c7592da15dfe2ed8c10aefb2e3c2768b88ade75bcc80c577b958613b456457799c6e45f41dc91a6aeef38dc8be83c523bd5dd62778c7aaee716141d446098a6a1822bb8caf109de30aabadc6372eb55db6bb684b7096627ca628c7590eba31425a5c4b709662d2abb7c4b116215db651884b114055dae25b84b317fd5da62588c228c1314dc30457678ce259a2bb2c32306855d8e2e78408aec303ec18d8284aebf0994a4256b9ad4a5ae263bd3ab2e09311e6238c7709623142623c4b70966311abaec37706e211f2badd73509055d660a0973505c95d5e0f689cf2db22672baac4ff09bd0c4e1328312aea7058c0d6575182fa5d42a67c4f709da2e527c2c4fb1f0a533aba8c4ff252d5d3e14b9114ab3f567c1ec574d83ee5342ba5c84310215d262be85b6ae630bf4b9857478a82151c304413d85c20b7c09e820cae8b117425546af8e9a1ababa1c1b924851abe0e886aeae830e14242573f83d607b416f46af89f6193c357851eae7b53d436b88c10e115cee2be85b4a8e353740b09470ace3180cb3857398aa25cde1bb8373094d5cd60f683770c821542b99c37908595cc613f8ac6ae5f0a6c7e0572d8dc205ac264572b9fee0ee47f4471f8c82120a35ac45d26011ac635a871f0d615ca6274847cae4f117425357259176) (q (ReplayFast.packedGroup 6 0x5fb6bf697ef1fd615547f446a5a0321a9480e59098ece642208dc1d902360552ca1c3530176023c0e4594188be120ac9fd8ff1db564f62668510b27714442668482b27312cc60559378abe0deac9acfd70d463f6a200c4012471149e01d8085013a1e1c3c79231104208d4293837eb26717ecbc659318d1a12aac8dc163323564be05684b1277e5274c3e592d83a213bc290592b8dc2646ac94c2f116c963063b098c0a97f5c1c438882d297d5c4e0ea9712b24f4faca5d5925826a5b9a9b1d36300095c3e34c970e9ea73d4c7f652c3a586548ac8ec6f3064563cec799344abab13540bf482b884220ac86d55b58036004c03f48838ba2134c20548498b56623a299c4d330ad002e244857306d61a8c31388490016001c1cc88271046209444888830a6658bc32a482b884620ac87e84771e69214623490f89093189c2b9855d09121a8c22b8849108e1dcc45095b49057108cc8e846921f914c6073836f006e01441de848910a214c4296839910561e8c3c2800f0212024c039485181ce00dc028848908ae5754428591d884643f4c8e90f8b2470dbc02884893243003c42884568f070a8c44d87830f820264c8fc7a10009647623a80e702063ef4b6992f4aea70a8c97a55d58f461e14084809900e510f605681cf068a5e4caea88112ea610f2c43c1c1036601ec0918152a4571a3cc43443d901e226440888430f2e1d740e9988b0bde02b42aa843d01a6170c04985e524560fba97bd2f701a15ecebd9925ab237074427792e528961322a17c515285d6466a14828cb22f1214b4d8482aa53189c0739528b22b05dc23184e0834310541be40f58486083206bc04301e9034606881a101ad1c1632685d70e09644e0e9947b815a51ecb3659118a42512c265590f8e460c5ac86c0ad255d5ec63a797b0a7574eac9ba590b85f24dca9d9d3b301a96426181868f0d99641e2f895cf8eb6573cc3e59058a7e151c145813cb203640476f59038b3a08b213ac0ed04e964068c2842123dd63fe8c0842123d563f639f981905c53d4eb9590e5052e3d4a903c55f0ab2158c90358fb88424032a90c03903e6548404d58f98a7e14dc2da58f78a8614ec2da58f58a8a14f42da58f3a49a486ac78d4932dae5bf2c77c68f05c163b62b5858107a216e2c64c34f06a20abc142567b826a0d443a4929305ca0bf4190967a8cd319a4c6458eb8b8a1792c74d4332a495ff60f380850ed95a5e0f297fcaa3b145428b83d131c1519eae3847c915b519c45947f989125472387c7510e1d1fae020803f1df11e760bb8100862b0bb413286810dae1d3432796970fd622b44609673054e1ab43848707007a1554c74880129ba0c5c18a81650b8a1fe430681090f3a222427b85e0b1d3193c36b874d04ca0bb4b4b8681115a1ab43f582a70fea085c16456978fe21ff4b4b58e789f60744a47528db0fa4a34bc958e58cd619842a858e386a618143a44d999b3236ac14c8d94857b0af415d8154b1c316041d458df8a0a51fac66c17b3199637609b98db83b2054aa3ad4750e11502e384940b2b056366376855107fa1392c6bc25b068563562c09542a6171a3498558d38ad2187aac4d5890d5963464439264b19f0c2c13058cd82ee00aac65c30902ad63263b083090d915d561fb9754b18f1d943a498670dd963162fd9748b0e761cc2a858c3873e180c22558c18bf661343a44b9982fa2e62376c6ed0de21542c5fc5fb247162f605c844ab17715fc3488550b17317ecc5bc7650c3d62d63b29884b16701141e99858b1631714119525d8b864972c57c85d104d62b602283d700fd03d607a802ab1571a349805453851e510213ac62f04e90fbe2e183ee893f5c1ca29849e822302c408858a986a21a3c3a458a78eba61b2c52c067314d627e2d585a50aa148369068210ae57627c15182991e5d5c0ec5297032e55629e2c683acb14b375c6e683b71b9d628e19b83bb1ebd628634a84acb13f3bf414d8fb6b13b14fc29b85b8b13750a414355098aca5422c4cce051bfe0ed46fe47f784ca1fdac4bc63d0c721d22257c6910e9218f425758958b06083ac49c6330c621d228e8c1d30eb247441ac53ed8b62187a093c1d327d9045e08b812726854e8e05893a28beb17d40fb88c2b1234adc4058356a84f1d740eb9426b11f1a2c3448550b11b0e3ca5d588b8bde1852c40c1d33101622618485bab10f0c1494958858d1a1b12c41c5b12b856206a6f80d4b0ff099c165587b8b5261eac3ec75b29a556163ab82f52b0a595ac3dc5af253961e63b0871ab0ef0e74a5d47d98b3a1d54055929b0fb24a62c3ace57053639aab71d6e31f4161ce012840ab0e3433c8aa82991fa561be34684acac071084b01586d8be202aca1d586b8b121d22bd0d2fd033946d68ca91b51c9544cebd091328237046c0898353268607240b79348b0d307ac1255867802e007c03f564da8360b921d5c4852c9a11fa030c061075561960e9835ab0c75484a92497383a61d744b9835aaf971d54be541118bea50ac0888240b0c3537c069585f80fe015c02e844ab0bb0ea4c2dc3af00c248e2c2cc05d00fd615e2e88404ada3203440487f50ffa5b4416558558e5a1cdc36458538b4e16b494e57cd8eaa5f32b6fc14129264934b6b96deb0a31cdcc27c6672ccd61362d585a52539044642187de8217317c6bb40058222) (ReplayFast.packedGroup 6 0x268a425c95f0a4e0dc41bb8e410e1f053424144c38682288c19789a30dae0ce44e081d709861914a4784e909da65c450b44c3867227044af837106ee39041739729267910ae261837106ea143421544c3a00e246c1b883752f9a130a316c3710c5a448c14890de8c5b5a84179881b1406454c444958a8987130c1b8843288b307441b8837506ee13ec3a898e70e1e463c8f891cb0f5e147c316884b08b221bc95b815e8987149c2a5853b06e20ddc27f84c30cee120c081814d1c82242c4bb89690ea25f2495c96749c83152c014837106ea390414f8291221e473c8ca828b2d420c3c40b854f218139062a5802906e20dd4772912305165a84187881724623902261c4ff09d2152c014837106ea0ddc7229173230e130c32284791e9a3c9c14b829d21be448c79cc30505113c9e485897712d21304c7344c386ee0dc48c3837522e61a7429391950906189c0a691230d960a7c4ae890b12d2542403e85b1098600e447393b912dd3916293854b00520dc41ba83772d42551440b92311c8a120c0a68f2705160a24187922b1c824d0417988529e4f00842a19319041e3b94109829f20ed3b96867829922a93916293854308f239147728291052e3d0436083051ef24c4c10b8f149dcb149c2a18f39053a433c3608305221a4c4c10b903e9c8b152c014837505160a2418783051c820a747b292fb1e4d390689c92fb212d38c692884de9c4302ac05888e72f0a2582501c52706ea44e40a68f649237246c1479441200d246e1b8917c91bf1d447c2452786e20dccbbc85268a9f48c497d45278a4e246c2a78e37140614ecbde85430b7238dc18488de940727cc83a8215203127ce111821d1f2d246e48d8e36934355a4b4f491b8a4e0bf446fd141043e401a293d7bd06e2149c7108fe51236237a4c1c4830e3211fa48dc371044639148c848df86ee0dc48c3837522e625742a5802913060a2486f8299052e09948ca8f4d134212f423c918e8a4f5ef44ae854b00520dd41bb85272002404446f898305123f0413289a1097a246c7e9835d1c61246e17482c310a648447cb48dfaf7a149c46f895d12360bcc94389c092370ddc1b88fd31236191423e89f309d24cf24f9c53b0a86214c4e0934106063e5c2dc821d2031246e80e8fd306ee25742a5853b06e20d744e0891b020611fc38c83050ced246e15587ef101a4f72293d7bd11be257448d8f751c820a4414c8223042a39141b8915120ea0d749a089c11dca5bc485e823b0a4e0dcc1bb94c513e60c148e88a029eeb5ef446f891b0446087c10a8e4522a20b3c83a4e458a76150c2db85b904a24d049154e418a76150c1118215221a40fc2db82512681246e2a580290512246c10a854f207d246e4c1895d06ea0ddc148829704ca268448d8f651e8239047ba491b9306257413289a105320a441ba8377123645548e791f71c830d7425e8e31a67a270248dc98312ba09944d082991c62282c36a811f31ce246a718c53b0a86199c11182150a9e16e483a48dfaf7a25742a5802906ea0ddc7208e311ba6237c4c182891c0a0a6414b82651c9639146dd48df9ba665dc709856732ea5ef44ae837106ea237c7028299052e392c6dd980313de38ae23c843091bf5ef41b98377298a27cc1ba8e311c8238ac46f854b00520d9c167828b1bce0c3c02989a108a60e0440b88230eda0facb00597786ea38c41bb8e412f7a25742a58029053a0a7c1488dbb1c963814145830f1c8b268425e84791c8965d601a80411ba5283e14c931c928317c42f7894113a6283ac7bc55f0bc24964459580386e20dd47108e3108263922bfcc4bd011520f6275883caf0b0dcc1ba9784af9b142c214573783aa034aadbc5b107b152be0ea94af0a4127061b88375085a27041b8837522dd214e1278852a73f1d5405685ef0b3a4e7a4fbc2d7041d26861ba837713422e644fb5385aff2088cc014853849a214a7e1d0231f860a547ea49eb86ea0ddcadb49e38bde4e124edd4a70f4e1a12429c25110a5272625b97cc93730dcc1bb8917826e12a2479c68d2e6d214e4e989c913b623cc4f189eb10a6245c47980712f7a26e24f1c91713b623cc4e989c906e20dcc4f1807113720f7c2c798f72cc213a4b2d49e393b6274c4e485ef015a278a48bc9db11e6274c4e485ef015a01ac48b89eb13c707543ad80d50f2a1e5c439889d26ea185c274859d13c6596e333975c97030264913491793b6274c48b89c893a7181ccba491780d6214e05681d501aa1e5443993752cb6529c27489d332e2245a1c8c391170212c4429597586e60dd4061844cb2e70534365597182e6522291dc0c3247565be13d98eeb2db125c96680fb24851b1e34782df0d8e04f2c5ac5b1316965ae1829454a007176c9d64e739ce6400a98bc1d9262d65a6aa2911eb2cf62ac9669318b2570584c955965896e658e17a96aab2c3162434c9542b2bf0c04995595d86025bf2cadc179012165663ad859b096e5022cabc1d11b1b13bc9994cb59b1a108465a5955896e1684a044b8d971a14429f9c4fb03a24fcabacc08f08195cae2c4868d2a853d4eb958f52a90713fca414f7d8d325d62782cf7d1e0a0a6479c59538d1e539aca8c44931e5558629b9560b29f5c3cca6c0ff2499652e966817924a965262829242b26304ecc985947811a174aca2c73f0e621b32200c0bd0801))) (q (ReplayFast.packedGroup 6 0x12248d045438cde212a293c37106ea10b217ac2f511f911668b8848922c50bd603e97bc85db511cc324055868a515c02a4167813259ba02ac811034500664dc801880431a3c364401980aa0a3c2a5853b00321a7401093210e3219da010c0190336008425989248043015423c80190042150c0b3835510a60bd4108835d0a960a3c014828906e20dcc1ba837705da1a9c81b90c51d26432486390cd1f6a014c2bd83b50a4e1224b5942ed8a960a3c014828921ae194c176898c85eb0a3c014854b272a0c041aa885326824caa0b3c10309d2270417a8759039e0d6440887ad09661c9a00cc4e906ea0ddc00c82e702ce040c0cd835d13821164182892d26e620443d693390e1a26b45cc8a3888b3066c1ae89c102060b9c2748459124a073cc48872786ea0ddc99c870d134a2e645154459938213a41ba837708b2521448781cf06ae20443d693390e1a25ec5cc899088b311644e0470d839e058c0c7416780320b9c02a828f0a9614ec99087190cee059c98c870d06ba27041938a2b0e4e2642386c05500324c843228719051e152c29d867702ce4c64173830b13821c34ae58a350e4f1164a42470dab96266a22cc7f110124dca1b3c6d50ea61c22193c37506ee2e64281834282cf0a3c990854b0a761c6433b80291e71006602a828f0a9600a41ba8377064e059c144828b17320064518995303430dc41ba842d0a2100662a5828f00520a2c187837308b211e40d0801906ce1c34393854f1d4a0a7472f472786e60dd47aa829d22591c36847829d1e410d9e1b8837322360a747a3401980420dc400c837306ea3bfc7ee8fef1f4e39c401f8087082a173411b87d50f1a207c04e837d018e0ecc03f8ff483430dc41ba8377091206843868fe31e063ffc73b8fad076a10541b388148e1b0dc41ba8377053a39947a58f630a9e3c9222cc54b051e00a4145830f06e20dd41bb84590e1a12248e48ee3202a42ec2a7918c8e1b0dc41b9837523463b2c8b68ffb215a153e04384150072159c2e6872724cd11661b8837306ea1c342a78565053e44b4752908f08b2446a393d567102d153e1b8837306ea3f747f78fa70a9e39c2386c37106ea0ddc24481a1053e3f8c7ff8e771f5a153e2b18459ad460d9e2a7881683430dc41ba8377226e3f4475590952242021c20a85cd046e0ed43e796a082cf01541b9837702ce06841b384790ca60a7c22c465386e60ddc884848921e1059e193805506e20dd40b384790ca6142c5088ea71ce60a7c87b8ea1082a4392329c055064e28c40b38479263226341b8837306ea0ddc51a870d13820ba486b90c51d26432486390cd0ca65a8c1da96168e1b28d40b38103124a13a41928259134a23f40e6947082cf4c8438c8a350c8a249414784e903a21d4438684ff14561b540b1816728e91c3638c8a350c8a2494274837506ee14445088b9927120d0c12d8a2c864f015414784e90a9614ec0cd81990a06143c99086770c8a1c340d08a3514561d44cb586d5131a1c2446087fd2932269419389c105d2572a386c54b005257820d0c37306ee06841b3829d08b3431c24490cc86cf0dcc1bb8fbf09123ee20d0c37306ee3cdc2448f3082cf0dc41ba8167105610b45084167a1aa44647e3829d08f23cf202ac16700aa066c27481a1024a26e44b241a18a9600a41ba837703420acc485828b173225a4258872702c6040c1b8837306ee2574bde807d11ce073422c818f0f4a0d9c3bf848d0e1a459a393c3450696214c49a470d86e60ddca208ff286cf218c24484910e4d08e63af995683430ddc0d0823906ce1224386436786e60d9a386d4411f7d0d9ea208fb8847306841b9837506ee12d41da90e71f7243ac74b90f10ace189c9ab96a283430dc41b9837721ba122486c416780aa4c82057d4b729b901562a580290a76191438c8479140619dc3f5828905160c144bb837706ea2e644b486d5061e23cc4b288db09d20d9c1b981670912123422981a112de39c477f8fef1f4e00ec043876f0b9a4d4c386879b02ae48ac46392310eda01ac0fa8055015e08e24b7c8f312ca1224010801906e6159c4b78e5f2646055ccb583b303ba01fa4b7d96b03ba0764473890b013255120d0c37106e60dd475b8fdd2142458c7a38039021a51ac97d416792ee0ddc1ba8b9912d21b5418784e906e2059c8b890a51d7a3f8c97d8325246265ac4e087b903964dc4a06416792ee1b5434784e906ea0ddc710895d310625bc9819441118e39dc7ff8f03100e00ec0d084c91042059cad24e2186e60ddc1da91a494070ad43f5c37106ee388472084890fd63edc74a8f2f007261249a9879b0f3e211c3df959908ad1fae7108e410fd60ed450194411df1280e1da8375140639ac7dd935325de0682720c37106e60dd487390d91f723cc474b87eb0ace568c97793529c430dc41b9837721ba3efc8758a03876a51024e9c1bf0e91258602085670822565cb03491b8d1e0b7a425c1250905130e91898d0885710ac1b8837309864e92293c5672d45130e21583b30a4e008429d85430032130a316c1e30072021ca1044c3aade01fa22cc0ad1c4225844e98934885710ac1b88375304110ae803891b0a4e152c014837106ee10ac4af84c31246212c3228a0308fe040c22c814d14460cec19889c1051618b2501c64512460dd41bb871914461444c738b990dae) (q (ReplayFast.packedGroup 6 0xb9c05c80a50fee236c47b89bd13da01c4479c75f3101236e00c87650a2e071c2fd874906160c2430f805531820d0a3fbc1b3004e17ec0e0930b30de1fdc221916e8fef1d9430f85ab2a6a49f4a7547938a220eaa0c2c4fb11a5015600c86ef0de6627a013c01911b617ec3b280c3060a0304104830b06120b9c05c80bd038e07040d980a50a2e015430f86bb25b21b042d885a531821b3c46286d10dca0ebc0139867088a119c0a983e50816040c2858793030a244c4798919068e240c0b097c700e223a43fb88fa923323ac038899e922723840388918920723cc0b0818f0f4a4adc431880b27f60d5c4e747939212254c4ab88e5126223cc0b0875f05d906160f69867128236640c28dd5126a381a0c2c903030a23840ea8792830b0d1c479818509de263c3fb8a289207244427789a680ab17ec3b2861f0032244c20788db0bf6030c18280c104120c2c18480b9038e029434e851725b21b042d885a511ce0ebc1f983430dde627c01381ed30ce119c02a8931124a240c4a0ce031c1618bc721490383da240c32591db0c5e440a492d86703da0784492894112062574019894d0ac21c0c8818961042a3a324b0d1db217246b4838836f01da02142e2895f8af65a5a4a6c1ed03c244040198299237247e4779894d218525764af895d1f8d257e381900e92bb39f47d88ff9202600bc4a6c08501da648a481c90300e2281a4a0c1ed03c236644a089351b8e373c6ec8ddb1b8a0dac2bd85c50e061574937494183da380249ac039053237bc72a8df91c5e390c2e28561010a0dac2bd80ed2d2d24c648484ef12cd24960f689311b46374c7258e0500722492498c1ed23c620d480390fb124b0a64a844055b0ce103c492842723ba015471c83bd23512496c3381ed124a01547fa8929313224b4aa283b5053246b2496ce1f12530ef41e1916480ab23d44da8919140e27c44fa81cd00a92496bbc931b1369248e01a92609227236c2fd80c1017a071c28b98b925b216c42d283af088a1744205490f86160d0a485c7f52ebd1e4e06a87930f2a1fd4407835715522ba455c82f51595241e0f686f5064523f622d98aa91e7073c0e688ee91cf17ec3b280c1088a4fb41d748db8bf61d940e3851711b64b6430f40cf83a213e404c80ce91b70c2c18486e90dea0d0a42dc75d2ba5214e2b183808f53083ca27477f877e446a393ce0f076e3852329c3b9078a44c22a5d7c129ad14ee912886688571a3c17143778b420bc4bcd43758a1611f21b9cef71e3e0a64795437183aa4e02194d5c9034506860b08103031d00a6bd2886e803310ac4dc87270ca600642a5853b06e20ddc25981a1125a11f423f8103024a04ac33b89eb14725f2495b880b00520bcc9b940298f521fd44e08853129a152c014934105ea265c09a830106520b7217ac2eb2e99068632980190a9600a41b8837506ee0bd423e847f03421dfc3228103121624c41b988531382241c9a0830b2456243c14482eb03ee414c81b904b209e41244b08f8c86e70dd41bb81d72e460bcc40695cb0fde24a41548b9904c6244c98c8265121d0bd639384b100320dc41bb82f50efe11f423f86450206212c50582f500320ddc1b8847d0c8a11fc081884b09de058cb2e92b710de1dfc0e8837325ca56dc51e484b89de07443a887ae8eff0064b2d42f58efe0bd43af87510eb62704333825b14791dfe00c975c85eb0684333872700320dc41ba837708fe0bd45cc948909be1dfc15b815d0da213ec98c89771362266c3f5c265025e1a1c18b82eb2e2e200217ac72700320dc41ba843105ea285a3bfc1030c8a0dd41bb8b992912137c15b815d0da24c64b2e87a50f5a1ff4463870912ee26c4a4b899a8e4f194c00c837106ea0ddc492847d08fe1914081812512ca07443938667146a13ec3a887af14562e644d282b728e24c64132898c8e4f194c49281d106ee00641b8847f024a040c23e854b0a7628c433b875713d628ac0b18d8c8ca700641b88377023e11fa2a1c30532a5149e0dc815488b3216c1be43358ea662020d0c37106ee150a00cc1a105ea0062193c75d0c2d006629381a10032098c274837106ee12cc2588a1f13de4c644c38687064e1be433385010efe120c50b81d10206058c19a85b114361d6c999433586e20dcccb983de864f0dc41b983272b6e286a193ca230ea2098c98c898712820c9c288872712be099419789a2864f13a41b8837506ee2e644d182652e7a257c322884a85eb0dc41b98377064e0bd419a841b08b23af2193c37306ee0c9c32984151dc21224764445989123ada19ac37106e60dd41bb845885eb108420982f4864f0dc41b98377231612248b542f586e60dd41bb8ec509123b3a0d0c9b909d2152c29d87eb146a0c9c518874d2eda0684492819b0a064c8451586450cee1b5419a89c103ae0be4a0541a1946a1d341ba837703422e6427f89a5142205848ba82f4834306040d0432780321fac1b8837711b6150c4e081d7146a098c1b8837712ca0c9c51588e70c8a0a5414d8483117a066c40889250f5a5f22473ca2b146a572c98c82e91319236e1b8837711b6150c4b248db84c64c644c68265064a26923f5c4e906e20ddc38c850f0a02120c4928a2b020607440b193330ebe0cec4e0477f8efe14342878a228eff248c28589308e4f04a433793208ca70dcc1ba8377238e) (ReplayFast.packedGroup 6 0x7ac2c79839043608847c94707815a6202093c003049a049a261c38507b1062e7de8fcf05263c02093c707000609cc0c588ff144a275c3af80ad28026194274881108661e5c1c2812713f5062e0c58707000609cc26188f911de2384a0085ef09d24f14219859f070a23d2261c18b000609cc0f588d9138a245405685ef03a21d6ca1d89b527ce4dd4aee88730b1e1e5426148d98e0e007c29e81eb0a8a005ca0084e908660e1403f85b7289d227e10e8f928fd7075410a82170c26227444f879710264bc49b989c48317000c13980250a921f5c206818a8faf141c9db4707849e000a326d05522ba085c7ec461183a65e4a2e3c2f90b3a216a261d7d925e10ca69c297fb1b290ba67418e6d042a366a163c1c1049509ce061860730d1095e2f797c48317143421740038e0e24ec12b8905039e000c139893f0316253c1988763067e24e44998161127a0d5c406881110121fbc3fa88b10f5a1ff428582c705d21c6c36886e9062e251c14d829709de408a174c70712761d7c499893d03da07ac32286671296595c4a2970f126e0c34132868129e63ed410b86ac858f24f40f681eb2f92251c37482c70e35062e001827304ae2414305870712761be40c5832b127213ec36b81610ea6073c0d19449281a202440587fd114a0c6495d84c32d3d09ce001825d04e61c1c49d8257120a238c04c82e9129e1d4c0c5832b289224e20c5c94f120a1c1c0c542e98e0e24ec12b8905039e0cc419f89391266596449e989084e7095c27c890484af095c274834112c2253a12bc33d126624f438388d31275000e00182570682241212bc003067e1c1c49d81cf12921d74499893d06b2204443a92e5126624f427484f909de24fc4a3832900061ba438d89490e0e095c49d40038e0e253c3f589050006062e499818b128e1a0c1a1418b8e0e24ec0e782e91016229440888070f5a20343fa893d03d6058c27a86d506ce4c240c784c912960a6c227922b315624dca4289448007253c383893b0fd624140e78943117a203c44c88090ffa20443d6880d11620a3c19489490eba23640f0832b12720584a6e941112ba0bf418489371296167413882730d021ab432685c7000617b4a7a40038f661ed43d087d7046a000c042810d0315171e2e385d50c21250e19481ed05ce256a3f5c7eb127a0cf4499493d8e0e0bcc49d47eb8fd6202c4528949129e0cf41978939127a24fc27b97b0927b24cc383893b0a1a250c434c4ed10d20f9421747eb8e0e24ecae68948865325243f5893d06520cf448243298fd6253c322870712760ca44a388c906cd0ca6383893b12921fac4a786450eba1a0c49c86d709f60ca2464c8c91026068a1b3c4f506cd24f6383893b129e24cc32281d7127a241419789390dae0ba440588a5260613a44b0c4ed12874edc4a342e98e0e24ec0f681eb117a0b9c174932b126d24f6383893b26f6253a3f5c6450e0e24ec4a4875d068224140e7833f12661fac49e82f326f2203445886671296167447395850d5a250c4a2867928dd1fae383893b32ca1faa460c4f928011fae333894a8e0f07b40f5870732be24da383c7070fd60c9449c82650676096c19c894f1292241436b874f29ba1ff446084fb0e111fae3f5833912091fae3f5833b129d241ec8782ca8fd7241c19289390dae19140f5922b126e0c2c3b3832512720584364868d128a25743f5893292170bac485495d83da256e09282be920f252c3278707866624ca341c17d120d0b1e32286672ce6252c49b96572e1e251212bc6e90e621d844a588e712860fc4a3c41698c02092a0b2c759310102c634698ab309e31ac09b847301621d9c35f8c0d02aa07649bd8b04816319bc5ca866b0c8a1a34c278c6b0ea204dc256838f0a2a284c36682e706160c146068bcd2436075c1ac881110ea1e5c42180b118ce0594b9c83a718b2529c5d58b0516a24bfc12b806b25e22a5a0b2c80b114a20243fe880d0fea1fbc50a85bf25062fcc13286d7062e05940b482a72da21c1c0d2856103de1a0c0fe82c6816330343a881d706b2203c44c881110861a3409b84ad071e256c61b946f18b259b40588a97049e2d424adc1d70b3e4a6c9d7885b16a231642f489538186092a058c0b104760e3cb6b8bab108a1f84409929926e62f3460683032df9239e2ce88e6929b0064c2692f28a7714eca6b494185020c8a49ac6072ec524b601f85632a5524a600c86670e6e61ecb3348e783ae17bc42d48dba7d66584949457583ca15d4b1787b68fef0a8c44d803d2491009e00c80b9018202f40e381c10376145c3b285fb004e1fdc2a69897312650a49a4810100560704c4392ff1232120a3fbc7f711b6239a492c8d316e92466022807e92271d4cae4920891cf17ec3b2830b0612187c00c85fb017203040e385170d764b642d885a50b560ebc22285d130e6627c37498c7002e0e344738903aef224b449483b51c51239e4ad89ed136a4a3c50348db80321fdc01385fb0eca02e40e0861f0b62169447383f311b6627a3fbc0270172070498587f711b7619c97f47f780320704c378443060a0c24c55927b0eca17ec013830b05ce02e406080bd036606ec30f93490d8253acc56963d22de067427496d311a62dda013c0b9038206cc013868d31564c2cc3784430fee236cc3394eb08da11c421447f78382009c985868d0616))))) (q (q (q (ReplayFast.packedGroup 6 0x5c48d87db14162374246821f044225144728e811b2e238c7454945800608ec0f6801f03d6005c8228ded20fa238e148807f12a216c4199826091bb09644be82f312a2238c19e89fe891b000c11d88e9091a25f413082f312a2238c19e832b11b9123600180ab03d607b40fc8f8b0696096c19983250672264c4a88979121a17c4149829502c207344618ef51f3e1f7c23981ad31563e547cb848d131523960fc81ed03d6236414f829d0522411c786882b130a11e4470c47b086523662b0803912a24dc419f833d06660cac3e087bd133224344be89790f1a22240d188090ffa504446c80c704ba556c2ed899291b3000c11d88e904c2026430592648fb707e40f587db20991ffe3c3878d24621f0450647db8fb60bac17787ff04b2255c19f833d13ce236412c8915000609744eb85f10b1e2514aee47ff91ca0ccc47747db83f207ac7c980c7141607ac6f282210fb607e400f801700fe23840f681eb07ae0f5482c9069207640c48379063142253e23edc1f903d63a1a162c5c5069600e42b0937127be1ee43e087bd24621e3444495232a4a178436b81610be21d3c94c87db058a1ffa508c817104248c43e18a0daa4609949b84a0b83f21f760f5904c83f307e4195800303ee07e43ee88e3867e280c4cc47dd8fba07e400181f704ba0cf446ec60b051e078450188dd121a25e4a0e88e88fbb238c0fc800304760ccc1308a0b061263d403e87dc9417000c0fc8333067a0cfc0fb853d0a8a23642da8a0b12fa26644ffd37b1219238e0fc800303ee238c501898113260cf419985f10b3e24349e2897c91c714f42a288e30fba27fc2dc4a0b83da07ac17f891a93ff07e447181eb06125f7a471c01f002e1ebe12e807e83f307e41ae88e313fe09744eb875b000607ac0f687af2e1e272c173813524560b944ef86790966167435988b511324a6a4ffc1f906ba238c0f581ed0f5e5c3c4e582e7000608ec13088ef026a48ac172872f0e7e26364ef81d50c3e163c05147eb8bf61faa471c1f90006238c0f581ed0f5e5c3c173922b131a27fc05588f293ff240447d84b32f8526363d781eb03da07e409a82e50e6e1cbc33c922b2e1e0b9c035821d03ae26324f8c06b03a626361ab880d11621d7cbe1940109d226344b18a2f0d5a1914327871b14652636274886901464bfc49584f9278628724b2c21723d523ae921834291c709740f581ed0f5e5c3c91598f52f8621a403e944e90d321a44ff84b313e121a625b84b1145d1ebe0fc835d05ce000c0fb897d0f5e09744c995cd101e2264001801f0a8a0c9c2c7859f130201f43d447af83f20d7400181f712fa254418682e7047623a413081d306ae204443a87af065e0d044bc899910d24a3c4c248699c5a14340b98869131d1ebe4be890d0ebe1ebca5389988f5f1d9433389ad325a263a0fcc00303ee24cc4a888e311d207e410d82f312fa0ce412d833b121a264c4cc87018be213ecae841f99266000c0fb88e311d223744a881f903da007c0f081eb002e23acbf08de100fe0cd448687011fb23e8c7da8e6d010a026404a8985070a3f241c1876f102e09ac3b64701839a0ecc00181f903ee07b40f581ef1372085c04980992136434c8ae898505320a5c2e2838522be3d0c893847308f249843b7914d22ae1c043d7898c866b000c47480ab06720d044be8335133123ae2c7800303ee25944be833904b60c9419d890d11d61e9c4cc4965800607dc47480ab12ca3f3a471c933000607dc12c897d12a20bcc46c825912fa09744c9875d2412203c44c80030be2238a503c25d31ea2362501c1ed03d60bf499549fb81ca18a43f449f5afb637746e349ef84363eba4f6c07d2a6527ae28693c292e325c421649d399fe33c410d8cda938b19bc15f49c1a05a085c84d49b99d06085c75849b5837a274a4bdc1d112f525de29c897691bf074446f49b18ea66192473c2f911cd0c9e2f8832686ef1a041bb49ad8dd24f024d4c1d7251926960e998a6825b04b4c3f494182ea25024d1c2ff32dd267e374971e93371d7cc2344018bfe10024cbc0f33191264600c823b00064d0a2cac595090926360f494aa930f0744999497b8ea244424bbc5412eb51ebe27a87ae92e310cc283840c92df40c410a8df492d313b44e74965842a23ca4b0c0b92471253e0e987910f2a4afc40788c30e420d624a5c68d309d23ae00188eb135248d44bc487d85de234a3eec1eb289d0b163ef87dd035a0b14395423d847a21f24a4c039128f0a64a85494589f624524a1c6d10daa1b5cbab48c99332250c464890c928724344bc83670d06263a49fc1730a064ed249ec03b2a4924ee1f29238927360ec82849378b3a185a499c1ed03d64caa482c13730dd23fe33386ca91f31d6c2f7939d29a923d678482931f8d238e2c78616824f13bca00400380060944093489f9d0e609c73a47eb8eca4fb220cc7630c3d049e0018127113e093c2a48273004a1024139824d0fd623fc51289d7015a50043af897111c610648e147eb8eb623d447787eb0bb6279c1a08331122a267447bc16122e91fae0f5900d20de084c3f548f583d650049ee880f1132238c806906f042e184a471c41708463b3244fc127000609cc0f58a0d143217bc3ad824f11ee075412689bd30ca2044407879711324bc49e7889f0c2d236646c81eb307223860f5983291b3) (q (ReplayFast.packedGroup 6 0x47c78d8ef51e1a396478582c50ffe00e4132831104e254944ba842312250096322818106861a0c01289e71096273a11ec103047a0b1433381810d820aec32282e706861a0c01289e7139e13d42c9895729a20d9c4e5846b3155164e4a187f3114a1d44384436783d63a247cc88e920f5009632280250a92073c1ab880d10161fd445294d10b260d9c51998ab08de11ac9bb8431119a28822c9c0250a9228a4c55846f08d64ddc21888cd01610b1615d864505ce0b14164832f133a26bcae589a70a064c5a164c343122a24bc34195cb124d0b161988341122108f608182bb047a09c4333830f02060aec32282e706860b1413289750dae244c27484ed262e259a162c1ed03d63a04822882b205600dca9296030f1640e43cf846f0212039c81e4271857607b40f58957122a09941a08e81208a20ac4f389bd0a1a4c5c4b49040847b0c3c0c094fe83c30cd4160801706ba1f6c18682b9051e0b9c0fc800303da07840f5870d047a3c6c77a8f0d1cb23c2c2e2855d14224dc4477862911961ee43df87bd1e1e48c442388911112548c32e956d0dae1d3478b84690b263c4a11ec01706ba0cd4160830d05720cac19f828f05ce07e40f58271047a277c51f89ab11b2203440487cb0ffa5374314890101ca237211ec271066a0b0400b835d061a0a3c17381f900060d2c0f681eb0d0217cc74090451f1620ac81582c9030e17149ef82c50fea1d3437d823c8be703942f99247113517ce0728629000607840f58f891cd23e7401b87e5031217142ae810d06223e643cd879f0f42211c40e88a7119619747c7874d08d23e542c9c36f2a2e1edc2f9948a84e30cd4160801706ba0c3415c832b067a0cfc14782e703f207ac48a892b11ae244449788e5000a1d64904864704e21e6c40687f70f963e247ce82290b265562386c1eb0e191f6e0fc81eb0d3a1f6c0c0811f11c61c363868f1c91c707ac472862912023e247348f9d1dea00dc2ae88fb11c654a4b018f991f2a11a47c74901928e232401c8e5891cb07b40f58e81208a3e2c415902b1e1a00dcc31889a8fb71a7419a801703f2000c0f681eb0fb623944808e81208a3e2c415902b1e1a00e42ae814d207e377c1118909207211c423b903d2082189c47d4909810a17141e198f7246a22b2480c69d03d618a44778f891cd23e7477a814d1f2e371401788fb1f3211dc7c7876f0786099498e48fbaada561cafb48ef83d6251c01c80331cb205346cb48e583f207ac83847db866a005c0fc83090fb523767cb8229044e555ca9d47db91c61a741ae82e703da07ac4ab8909039e0d5c40688110fea201ca6889630d1a04dcc5594a9089e259c38687db1cd23a04464c03d128d1f6e0b180370312132439186e12b820b22386c8e303da07ac7cf90471d1a60148404335802e0d7417381f90fb60c14184895111de0cd447188dd12fa047c48681cf06ae20443d6870d0ec226b4be4898e8e1b24344be899911920d0c38186830e1a263a19ac8ef0fb6005c184830506ba07e40f586450d8223ec4808e691f36199c46481d911ca054c035833492031f6c00b86c106120c144a881f903da07ac4a282971202410a4a2c8fb0fb6005c36081f903d63c64480c2230cce0cd63ed80170c8a0d74182897d06120b9c0fc800313321d4c9048809257e4e8c4c488c9066a097496a89930b3e2602464c97d06860c3c46448fb8fb6005c360830503d605340a284791bd24bfc333890d09f62662477c7db002e0c24182895103f207b40f58f9d208a0a5c14c8f1b2102053436097f291d300e40f681eb052e20ac81592c30ede062481c8475208123960f58ef5006e3e240c0968b08ea580c7c748e383da07ac4718f9f052e411a471c1ed03d60a8cb6148dd83da07acb7a8ef48fb71f6c4ca800303f2005c173835d13be236440492bf2746289c0f581ed2e1e237447197c291bb07ac0f6813505ca1cbc501800303f2005c173835d13be236440492bf2746289c11d82611202237498748e3a5aa21a246cd5cd06ae28ec0e9825d12011f6e00b835d05ce07e40f587db12fa0c343ac9209051e0ae415d880d11de23943e588d90452089c7cf86a313e51f6e00b87db11c60a3c15c82bb11d123960f681eb1cd23a0472c88e51d1923be0f681eb1f3a411478d908111cb0394472889a91d307e40f681eb1f2641bc743903b1e2241c49b880e511cb18a4ac748e3802e0d74001823b04c207ac0f6813505ca1cbc39f861f03d607b400b835d026a0b9433c970f05ce163c46e88ef11f6075c75c48dd802e0d74001823b04c2163c0f581ed026a0b9439b872f0cf25c3c17381f911ba253c4f8886691bb1cfc397898d13951f7614b8f0a8fb707ac0f6970f04ba63d4a27825d31ea07ac03e848d90d2607a00bc01703f207ac2468f8d11ba1f6c3ee82f911c60ccc499895091c707b40f5932b12f91f760958a0313291f6e00b81f903d612347c688dd05ee24cc4ca448d83f2005c3ed848d0fba237617582f105de04ac19989de8fb7005c503448d9266005c0fc854d03da14f40f58995091a096c199833b132663d44a886770b3a410c14c82f722bd123600188e9002e26540fc823b0a9a07b429e81eb12fa098417c81d306ae1d6481b8e8320aa4b0440688d90e5217a4458828f0532415c35686770b1e106200bc1f9000608ec0f6801f03d6) (ReplayFast.packedGroup 6 0x28663d98c5f1aee32ac50c8d6d1a8a0ed46aa4cab8a2a145cc704ca999820a5c68f4c979a8a0ee464d4a199ada317c6bb951d021e11bc23d86c10f66285c20781c5036e054cc4e85bb192e28646ab84bd096e354250ccd69096e286264bc60b142e103c3d78c8d998a00f41b581e30a26145c6b48d611a02039c20680531a2a35ec040800f0ac2171444785e08f5f01ac50b838b0a26145c64b840d00361eba63cc19d0ef131d6b1885150a2e352c69f83c72b8a324a62fc10f042e317a5e6d61118992e5601f93629443092c1304a1f870a0f6a50ecc9f191a3274451c48924f11ece9f38a168ef3560427784ed15fd19562898515143e4b3c5108cc68bbb14542898d7f19ce35b46b48d610aca189c24484bd179a11546228847096e228432a410f972a285c2748779021e1ecc6ae410f8ef2177408787330e7613a438d8b95142e159463583852a3a33046ad84710e06355c6ac8627143a195445188891a2255b46554c6badd2285a5f9c56505325fa23bcc5dd021e2c4c6358c7506d613a423e8a1b089e57a43108bf30af6341c67d8cf900820a643bc4bf38aca078c50b840f17e65bfc6a68d1d0532197445087b70b8a343a5f9c56503c6205c40e87b71122197414c8bf30b8a342a63ac10f0bba2c4c1b581e3142e103c2748d091b22353c2bd815b2dfe205c50d862118e931ae0878c7918d6333a63cc10f0e063334635c10f0bba2c4c1b581e3142e103c2748a1b0c4231ac0ad87031a12353c2bd96ff102e31d63db85c51a3531ae2ee8d07042a05346514b139af61ccc39d84e90e362c4c6bf4bcd823e5762589c7031ada2c3628a8513179a31d42778b0d16252f3650b83850a2612c462784ef15fe2c3608f8cc4947f287428a8a3b98aa12c463c4a1d8a2a213e25b84b3189117760878b9519a232ec67b8cf50e062f342ae84e9142e103c2ee8cdf0f67547421945dd8bba079451d410f972a285c2078103021e33dc6688cf50aba079438185dd143a1ecc670884f19be28ee1b58a3a909f285c27497412bcd1ece67b8a1d03ca33d41f2884f0f6528763138629147e33aa427ca1709d215ec66f951d08511ece1b685dd19ee15743d987b7109e228469b919919d657a450e45dd8b8a3352087c10f0ac215946c8410f8206177458695e9143e57a469680e5007a07cc3e087a1021e062465b4b0d82062c32632c44f090117760818a1709d25d04151803d172a285c2078d7b0e0631948cc865f0a5e1a742dd860b0bba54144474c65854600f4a834bf38a2a144c69592cf1b052e565ca8d00979b188431395c719d52e566738b51842e35da586c4e909012c16c8f87c0947f57a466c4a3d8046119a51dc57b24dd28ce929803f2be128b60fa9635043a322a513cd250912347a511ccb7053232a250bca1709d206fc9da4a17942e13a439d8733147a28b250bca170a26289c516833b146a584c51d8a23147e2c32513ca3b142e144c19c8341146231945138a33147f12cccb14a3d8cce1c6a51dc33f067a28b251ccd8505323492517ca2f1b1128d6bc78ae49467532c6374a31981a13b46094a2f8532349a516ca170a2628ae5148b0b09da2c12514c4ef09f631aa513ca170a262896a678b9a9447285c28995fa944336141518cea943f28746678cbb053232f250ecd231a5a0a5c67b4a1ba8ce121250cc5150a2612f4b194a179af6108c6574a158a16199c9924a1385c60b9417e828a942313ac97246638cc61b224e9d67d13a52836343970c94175e2415197808cdb0494c6546638cda198c1624a07adae524a501c0bd01821e2a3bcc563083a1c0c3bc8382800f001c09d84a893ff15a436096469333203c44c874f0be2266430b49f1826a0b924f3c299206d277e27b940093af39b475a82991d25273e1518f2c93971ba4b6e49bd8d1a1b224d7c1d9276a047c29349ab8eb6185a4d3c0ab0d211f860ea80ab0eb617c4422883b0fc21e64449941482cf13e40b3499d88b612a24ccc5f103aa02ac40888090f2e4afca094995867609824c9c33502a5263e032967e931b16bc2d482c493171d6c9e6498981324a820edc1db0a1a2616483819c93034f2c97f497d83b60672138c1a7035209c24bcc1f52622160c0854975818200aa4b4c2032c99259e17e945492c7116ca5485012e85255e0b181d132211a460ea9386800f129ca498691051100060008007021920a6414839692a312dc2588aef31562ba24a2c5ab00aa1bb40bf4943866226b40bf492f863e0d0a495c74f0bb65292493d7b3314a5bf22c2c4f72005046e2c2986a8033006408d48498032212206bc01901ad245600c98e492230064c6c46ed80321bb2486c0193175242600c98cc822f006408b4907803250fa480c019309923be00c988e91d30064c2948e58032627a471c0192fad201600c880491bb0064b3848d98032599246bc0192d1d212e00c94ec8fff0064a7047f38032538a3f2c01929c909f600c827c8fb700649a4478b803252b2386c0191da5191e00c945c8c7b006493645f380324cb22c9c01925b5154600c929c86cf006491043358032487a164c019244500ae00c802a858b00642a84271901a20243fa87fd120d08f6c3a8e7e83f318f4267846683c3197429788d4804b00f4a87401783da07ac0fc801705ce0d7419a82c103c2191415d830d0d8208f433380250592))) (q (ReplayFast.packedGroup 6 0x1cc1118d7701d63b4468182cf292a4c34187823b1a2e3bb465840eb8f560a3c34e86490d4203acb218d0281d7205c42388230e66043c28a8489072a115c22a80eb11a65984cab8b0f04b62ba2074c1c5036e1d040a9810f1ae211dc5178c97071e144c32a810b037e34b466c8c851a4a28fc68e8a270c4e00cc028951f102e208440e8823108e1e1442e8399072a115c22a80731da215dc2bc80ad01d203ac0ea86a10f0213049ad4a2f8e8228bc67345dd876617746bb8cab192a0f0c69f4a2f99360854b1d45138e8233b45178cc9193e144c10a960c8a27043c6b884771a96327c01981bf1a4e1eac2898517192e533440b9231042a088c6828d77059e36c490a930d0036151c11d8d19081a22ac6b147418f560534662810b0e8128be0858d89054633b23a0cd7f0546339a085c10b19cd17761d983c118e9042e2ee8b51021517763a0803d021e35c438c84790f5611ac0df828f0a2e1b042b489ff08ea19dc6928d270bba59543108567145e56f4abd8a27076655da517c10f1ae211e4b244a23821e360250fc05b1b6125e66418627021e585463580511da2115c1ca80730d4203a407580ad03aa520232ac10f1ae2113c235846d0ca91eae3998d328e83043cb0d8d7085ff0ef417f41bf8e8206fa3d2c3bb05fd1d0614b8ce6837f3314673810f1ae211e41318733051e0a6469e8a23021e35c423c84771a9e159c0cd8513037e144437c8d910842232c40d888931d6346a0dfc10f1ae2066c131850b037d1cce17381c5036e055451782f705d60b9c0e287330a2a1d0428985171626040c3648c450f5625e46388c7317ae2c4417197c903ea1e9495f93a3049a2d5a4bccb1305ce0bdc0878d71143e11dc2368c7919d633746358a3912f131e614f82131b0a1224b0547ab96262da417382f305ee1d0439986c9143e311403581030a2a144c28b8aef1846306c61481d12f9212c43d58c050f2a577c9788a8498d733ac2449614988b043c0cd8d7096d30b9c0e281b702b12c4e5898cf7054232ea589c29d053e333a586d2312a4528e60e281b70a2e0564ade8cdf076a228cc578ed0945f043c23c8d70943f362414f8cec94374d1c1074a1796fa13b45c14129842e339a087c10f025235dc1108ce692f3040cb1148e185364d3240ac4fb09da2b0a3d9c29f2a891de616182748e8f00fcaf888148253285c9f381288e77211c69a410f821e34ca33ac58107610bfe24488a32aa2545a094c10f1a66043c3a081c502520b8c39986750e761d1c3bc87b30d9219bc17f47b38cea1d1c3bc873b0206043c3a081c502520b8c274812505fe55ec5898a1a8ef304a439d810f0e820714171877929ce0cec5e34779823e1de23a3c129195633f41098cde8e77043c0db81c502a919d60948d05042633b217fc3b508e611ec9098cdd0a2a0ed467d8d1d1a8e0b0c148848916d104a608781c5036e055417f8129265d0bfe2b48a1e8253043c50b84e90e661d0447086c8821f043c0fa963b021e1cec3a3873305fe25e40fa810b0a2a145c9a28129142e0e142b486c1264e0f6c12893f48bbb347414b8cbe85ff043c50b85150a2e4d14094838505fe0f6a0dfc73b037e0d74bb242ff89d2285c094814d2e8104a608784e90e76071439982ff029a19d40948d77197a4bfc38d87788253043c33a82ff029a04a428987b30bba5df464d83bd1ad91776087867505fe05346738a2f0bba28fa517ca2f0bbb145c289810f059e0bfc90a85470b0656b400d840d18d611c433a85dc945f0bfc6358471021e19d43d9810319ce14542898a2f14722c341de848909da311251fcca70532324250fc4e90a7215ac50d467583ea19d408542ff838a06dc17f81528f6713a439d87330e350bfe094810f03ea285c274873b0e6606dc28982ff021612043d9844f0caa1c6cbbe47b3836e13a450b810f05fe31e46bb42ff85fe121433ac5690d824cba17fd3a1071265ac9974129821e07ac50b8a3f0df20bfc3d9867507160e249978d770252287c02d891903b61de463cc3bb1ad9287e37c84e9036e06fc65e8c78825328fc17f87b3021e285c37c867507124cbc6bb8129029a32f43bc4675821e19d427498408ceb07d43a3873b0e6625e408586750b710bfe28a8517021e4d1450b87330e8219bc36282ff2742287c15c8d6d147e19bc08787330e821b1417f93a1194613a40db86f9037e0ef463c4ca3994e1c0c6514a3f89d21cec39982bb0e3628fa65bc5830b6d28fe50b82b909d20aec2429741055a0a3c6738cb7198228fc6c495e51a4d33060e281b729f932f61dd83bf193d32de5868cc8995358ac91e8bf2991b28f42064c5fabe6103250cc53f27e9043e673810f1ad91ebe12e8918821f32a450c87b318be35dc655810f0d8214542898cbd029a32dcc4e85bb08de32343d78d57097a54fc6224c8d9ad2182c50b840f0a2a144c2448c45097a323265ec1c50a2a06dc289815325fe11cc23d8d471a7e122457bcc4509de2bda654ca19021e317c6bb86c10ad21ecc50b840f038a06dc1bc856706f6205c4118ca91ada32dc0a98473143a014410a8d030b7212242b88398996f285c27485150a26145c0a6989d0756008c2068428995328643d98c5f1aee32ac67e8a17081e159c1bd88210f460de4654814d042a3252654c4e90a2a144c23f83ab198257a406f8ca92c71) (q (ReplayFast.packedGroup 6 0x1d0202ac34f00aa1d2266fcb0f090133769668619259d257e073836d0b86403c73a8f93010e00dc313855d12bd333e24480e70c4e554c4514579896e15e23d7c0e72ea515f63f2802b08ce24241fc8090863f0c2c3b386c884bf05e401540f9808a54d41eb891919ba151422a87af03ba03e4667847709fe109c12f880502a9097e18f85bb04be16ec0a38ceb06190c7e0a3857f0afa0c2c361831f19be1d2218fc1dd063e4baa67bc0d903910c7e39e80d9063e072207cc0452a6a0f5c48c8cdd0a8a115407c4ce18e921c6c66fc34f0685115608f81da81f303e422a87af19ba15fc2be85410a7e0f5c48c81dd2b7a54d40a6949109023384361830b19ee0d0c1a7927f19bd33de4e58c8d085d33861eb8147029a15f448c81dd0b76341c1a88ce119ed341e12f830c9a073c141518297221d33de0228ceb86a233aa07cc45519ba15fc2a2854107ae246402295bd2a6a33dc0ee890530aa1b2439a80f90f16050c05981c90e67023c21740f98902055407c846703720cd41fc84e488ab1ebc66e85830afa15142a083d7123201140ee80c72a6a103c23d846f08ea076c12e85bb24561b0433381550372070c098833511c20a240408cfd25d60c3c127832508aa1ccc674cce9053a0a4479a4ce99e7e0a5c865473399d2340c3998f3e9a0733e4399818922851cce1098cf90e6641ba22ac4551a0633a2682d009031239d222ac4551a07402473a81891e0134067368fd503123bea22acd011cda3f647d184552361340678082931f8e3e847358037236133f61fc84e099d32ae455b8ac5157e33a45524cfb9ed6401c14b90fa99f33a1c1098ea88f5f0f5c48c87af0cde33de12e85ba8f5f0f5c48c8cdd024a160c2a081dd0f5e16ecc44922b29fa33d609897088f5f0f5c3d74ced89f613b457c4ceb8afe15140ee80d91472072446c92eb19cf05e40ba802a99c354d43b18ccf1396120466fc0d90f0933761eb89190ad655ba66dc6c919b31a241444cd589622dea65ec56b07ae63140228cbc99a36284c378cae999f142ca9a44a5894a5162666c08f08153326c1293a4998f5f3ca534cc583b201d43f981c901661f6c0ce494f85de07dc4a74cc186a204d40e444e7804605ec92884e6997f1d5c0ea807132a902de0ee80b7039132f6c5e985e9977116cbaa4cb188b613fca744caf8ad60f5c2dc4cab85f25baa653c13702a9328e2b396fe993f26441254779852a1de264ec06300be072264dc24f0411325e14b9544992b03fc32095a89927159cb294c918ac64d92645c29b2c55104620897f8990f02b42f7943a990b0a8ca204c838812101c2e884e2931f1a3436649618e7e16244b083ac80e701cc4c7411b80e6046a4a6c073129931e6039989a98eb01ccca14c6b80e6652a00cc07300313116039991897af01ccc714bc580e659ea257c073095d2e1e039967896d301ccc4b4b5180e6624a5a5c07324192c6603993b0962701ccc544b0f80e6495251fc0732d3128e603992f28d9f01cc3674a2f80e650a2516c0732981191e0398646945701cca1e4a2780e64da2124c0730491231603988c4944701cc9884a1d80e64a424bcc07325b1164e039859291c301cc92248af80e64a0a3fcc07324811fb6039923e81df01cc077474980e61d220e4c07303911eae0ec968b02a91e1603998972d5118e647786c88a2f01cc4c783ac89832c645154455807200dc77d41b78a8218e49fa82e4825315641c040739ada01cc0db8d77025258ea0dbc1b70a2e56f46aa41c580b62e92087c1f7022101ce08783b5021e01cca208ce6821f35146b6810f08aa35a2087c4c11a8a35fc313810f1ae232bc0db95f91aaa122423b8cc501ce00dc0e284568e831edc92e4733a6e200e4a9745dd8a8214e42db457989662e1a289c4b3169607dc5e244c1944635120dbcb691ada144c6458073098206dc2bc9441192515e6645810f1ae211dc2348c87193a00f431380e7038a115c2448c952c6e54745168d76838b039c03995a6836f043c6b881c5036e15e4649847702a515e61bc85788983043c6b88ca708ea324c2608579876a1772260c4c1191514560b199568a27043c6b881c5036e054c23b85130af2145467382150a2e1ccc03987408f030f6c2c085b48e83510467d4733a68a0f6a32ac5390b6915e669985130af201cc08788d306120c2c5ba457980e6071428a81b702a604945c384b30255144e1d983c7077a35dc6558d54898301cca204455821e11a46b84395876651020dfc56311c1042e99382e481d72e94128932681d34b3c24140738a261d0432a810b021e35c40e281b702a611dc5178c9701d201cc67b8ceb19ba322c2b180350702205c410881d1046211c3c2885d114625e2039c1c5036e054c0878d7108ee325c08587ab051e01cc6a78c931a8e0144244862701d63b4442c92311046211c451839908ae33ec2b88009059e082ca4a823b061e08c468740eb8f560a3c34e82152c8633ea039c1c5036e054c0878d7108ee325c081810b037e1ccc02085670702205c40e882310ba01cc6c282a9194e12243fc8ed10fda01443ab88af073215e435640738ace01040e281b702a6043c6b88477192e0e0440e885d102e208c3d5828f00e6327450e8ed1059e1a74b2040738ace01041c0881d10ba20843c288172462043c6b8819b02061eac1478051042a) (ReplayFast.packedGroup 6 0x139648484e496bb08ec00186050c022454b704b578ba21d22588c29721a92abe35c86bf0e91292e14c8e9893f73fb43518fe8894b04044c8406580ca12924fbc58b13ed257e21c8f0092a30764917488b81e610da426c8ef0b251fa60a781470391126e48381c8893303cc01541a590e221b442a88630932126c39181a509911f468b4955a8f5f3f2c6808fd31fa20eecb22479b8376070408047418ec21cee2a8871a8c5b0cd49314579811e072222bc90909c510e614e82a1201d07fe1478288821f15e4095410d922a18e207cc08f011a2c3a071d2970819036e07c805b003a006c0259535081e0f5c087847508d211dc27f850d084e036c0bf830f2b7a0c6c3a080e303fe10e422b91b3021a468222bcf570ac2039c01241ff9fe646bc0ff8f5881c70c3c1b580e308ae3c048098f95202a3ffc7df857b0aba170c4fd44579ed207fc8e391f91dc2441c2b280e50c5907fe01e856103e61ee43df87bd0fc6224444481ff239209dc87941ff8ac249a430585bb0d3a476ca8690f881c7038c7b5843903fe0dac187810d1e6a3dcc78885c30ac218a4076857b0fd107fe7b28f671cc23ccc9b8954d1a69038e21c80e7007a038c0ff8489238615840f987b9108e34d422b862721ed07fe18790f5239e516c0ff889a81c710e401e80e706d60c3c39d80e30ac207cc31687b91dd23a6c3f1945a8e7710e401e80e706d604342b081f30c5a1ee439d8e9888733c047fe8439021a406a3a0c31b2da5043676e836f021a46e47ae8ff90aca039c316410d810e0dbc244810d1ee247bc0f1803901ce189cc90443986da0c3c073895f1f2239c40f28037010e1dd43e895231f4d038e7bd92031dce47348fa901b01ce0db42b282a30c59036e4a895bd01f2043ca9a842708d211d41eb805b00ae289c06d81df01c610e237fd1e31ed6474c76b91e10f5e401a21cc40f0ad6478c8e991a7237a4784834857b0e81038e07c8951144e053c0879535084e11dc234847501c63b348e191c5237644d47b0855d0d4e0a8401b952881c703e44a880e3144d10de5178288821b4034780895f1fe1038e1b6856b07ae03e402d814f14ea043c23b846908ea007402595bd1476038c8d691db1ee63b7c24480e7010e00dc3b687770f3621340868d3508ae0a3c88186210511038e07c805b2a6a0f5c08781cb01b6077c2b5814f14760db4ade847708d2015c025840f149635948338f69227e47648d28ed505421a9c2e1855d0af6021c01b8aaf04c2182c2f08887111648cc3db876d112256ac311862501c2038c32f8439086e1bfa557c4dd049529d6949922b0afe16e2525c3d701b6053c0ef89512a6a043c213847708ea15ac26e80f900b6015c00f804b081e28ec52587410ae232bc2db98551472174c4774a4b86da3dc476e91470542039c04380372afe4d4a3a0ca3b09ba1d043058a209477078c0f28f9292a356f407c810f2a6a109c2348475081e0d341a98cff03ca01d4130860b1afa354c6bc8d671abe15ec3a049459afa348467288c91985043e07c8075021d138600e801f003616944a244dd8c365d2226bc5d10819043e07c805900ae56f4675861d0c36043c0a6814f19a2135c24084dd0d7625440de84e10f0925461eb84dd19d6187430d810f029e135c18486bb2a6a0c2c0228b190e7a38b467044dd8ad60f5c07c805700b633ac30e861b021e053c26e814d09ae1204ade805919a2007402285b92af615fc233927f051a138458c8d7d1af2330c6908ce5195a253e072975289c3136c4da44dda45633042dc857f1789135e07c83d7021e053c675861b0c3a016c02b856b0d8216e42bf82bd178a330215ec6c105765902087c3d701f215ac08785b9313a33ac30e801b2a6a138451f82bd0dea103421742bd99d618741eb856b021e16e415e84e1147e03e402d857f25266274abd8057003a006c0259535051a10bc20684dd09ae12ec3748b0f260225444278a3a89c333fc698821319c90af607c80592a6a1be4270834d037a06d41a78d791ade38b43818d7d057a0d0a270cceb04b609444d78ceb0c3a0f5c2b5810f0b7228fc07c989d00ae006ca9a84e1085e103426e84d719bd1386ade80f900b2334437c83d700b615ac08785b90afe4a4cabd8ceb0c36187400e804b08f611bc33b8155035e253c25d927f09c20a341f292c912a2292c8978f3f1d52432c89f909306d600dc04280e52bfe34d2525cbc7096212dc5888c71198e2d5a4a8d2c923a63b5c7b590fb21620dbc073958d010a00dcaff494f8df20cac975410f99d6186c07c8059003a007cade95350ad624142d2810f02aa06d40ef81d9129e254430d87370d6e1a24477848108ce0fdc2e949518c36187402a86c90cde0d0a4a7ca150b2508e6c158358821f0f5c07c805b245656f44828ceb0c36187402b801d003e006ca9a856b00d6040c23d8471024a047c0a486c90e864c94477864702ba10bc1f283f70496096c4a78239021e2f245ec8a75178212c429d423996ba2d1c11c8ab4821f043c0fb8ba105d641324a7c75112a213b427d8aeb155e292c568894f10cd25468ee8987280225445714ceb87ae03e402d805900ae0074ade856b008a16ec2db982d120a15fc675857f0a8216ec360830b029a053c361848104c22f5c233835309b62c62675ca2103be0c7c23d81548e83170c1b6855d0c4e)))) (q (q (ReplayFast.packedGroup 6 0x63f25ebcbd72d7e092280acb131a1d404e07997baa023355c2414ff380823fca801c4f915fd40062d0859f185934761a88d1c9fff105476d4ffb8d2e4fd27fcc53f0a6e16da38fc71f0b29356601d8d589fe700e401e8e5c9fdf1cdc39686c48cab150432a4fe383f225e27eed18f27b6405a7e0c59f0b422c6a7dfd17d27b6401a7ddc8dd08953ebe61d859d18713eb6583859d16113ea62ce8a9a9f4f15647d34f29a1120a5c794477d91561df40454fa7ac0a0e021a6c1c5069901563b2805492af13bc4ab4a13826a284a7c8c4211f21002e1dd800a836f19040db4a2989f228a2495c4f112553e8601d960292ef151c4bb4ee38c7e3b8a65ec1d125cd32ee3788cba81b732f406d4f9b8c6e592a67ec17b19f902de1a980b693ff0ac44ff4e658c7e39927ccc3d531a9288e0fa8a229f2f162c3a445758aaa15d2176c1cd05d922b601a88ac9f2b1d5ccaa4f918b8a63da005c55700153e3e3aa94c88e0b1d543824f8b89f257727c2c6992dbd3dee0ec97a084fb5cfc13e4f75a4b60814b9a4f67a93e03127b2d2c523c13d8e2e28eb49ec3157c1bd881b1112499493490ae9ebb3c3c14b90389d57157c7d48eaa9abb005c6ae4f5bb27230427acc2fd25253d5624184850a06119a7a6c01516313d2e4af94f09bab37542164f47885a103479cc4ff086536466c890069e6f304c27d8ae49e670b84b9f83669acb35940f582dc9aa335442dc4f319e623b2417b8c109e633b245bb4f2f9d922ae417b8aee9e5b05e43ff4f2b880a101c29f801b041920f65918b6f16fa20f45bc4f2786624b344c145dfa4b2177a792d147223e10748a14d2f81f60722424cd43076a34ba331c5a50eca21243314f219e42401c14890fa9e43364414890db076a43a278fc3b5225d31f6011817918f93c7657782f1159512be09b94910e8612ba566cacd15f922f63a995eb11793c5ec518ce08e9b1d3432786ac9e0b1bb43214e338d361d22164c2c9095535762f98d5c971b39245c6848495b313dc7824513896e144a566cad915fe0c545664d9f961231bc3d38bf4882738cc6cf84131b5138ce21084151c650eae23f8a2d075507e60fc84849e27133c2414f0d89ee13e45784f058ea24e2cb8e40298ea200a42904f03920a04dcade81589a07340c3a44eff920225e277dc7e5245d3bdec9281dd193a02dc1064ee99ebe0ed47a9432d857e0cb41464ee3863a0a1a770c08f080d3b4e64e820c81c7038c1624ecf863a0ab45c348af915e2392765c179245d3b2617982f902553b1608e98ca82431d6490441198242046275ec1750ffd3ae666096cb26553ade660808f0ffd3ad62af8eabb06a1782752d2d31c190fee09d972700560fec1624e139fa645441118e129d4354c40f94de7843e084c6f340b5aece02d25d9c1f50416288e67f8a22816b2ecc2f940b3816602d43c54e9bab2a350a74bd70f2dae5312744c11b1a453a0e3b2861b0d760152503ca072e1d39de39687390c3d33b66768aff09de313a738c1b901220d9a732c32101f60a32730c35106ce00ac0e480fb05c933364848ccc9cbf1d449c64e558ab2517c2d14e49890a120c0ca84d10a21368e13d8d109693368c5a44e45986a12cc61d44af895e62841624d59807e395a09dc13b1ab1390e8248fc9042e449a720c21b04423e3a710c21320fd26e64dc8e6c9c2b40bc10b90a89aef0d3c0e44bbf977e35da707c66730f1380e39a87450c3d37b639795b89bbf03bc51684829bbb0ad4b234dd5881a13542194dc79fe2401c1de8dd09b8b189c07399229b6f0be46204da383ee2f0a6ccc335005603bc0aa4d97a4fa11dc2174d91ad7a3f826c6d7e71875362606d98ed197928be1a882c518e228bc09e4d85a67a2dda6c1c629201d360671e821f20190ea6c5283a92d1a536a6bfd70f314a524a6bdd019044a374a6bbc12b05f264a26b8cc3d15e613ec6b7d40117f535b661d864f187907e60fc84828d3715fc34d495f92be10e621c829f1ee535a61e183bd2d05359e6708f53078636b26b2cc7105c1358e6388ac69ac307040d981549abf05844c34b4b8bce054a1a6c1df069a4a1c97c8b4a9abb174c1624d5b87e6174a6acc45f0951355e23085108ddf1bcc377898c9aab0e142414d53947e4a8a6a8d32f29b51ace3aa86b299bf0c8c3778cde9a9f15a45a886769697160c5a54d4d82c62f9a5b4cb5116d2120a58ecb1d09f613b458a4d4b8e7e1cc43644d47b29a496a6a2c5813141341e1a78749115e341a08cc119005534fe8f08e3d0786460a3f3c7e72a2d34f67088d378786447a698c7371a6134ce27d97a69a63174c6384d2d8dea5b62695c7370ba5263e3b3898e9a4f496c9f54d2587ea48e2032c06508860722691c073075d348664e8208919b1c4c37498571199347e668832305a61d22668c737063a0b924a0c71319a1097e4a0825e9a3b31c43a44d1b8e6e0c741704d199fb63ed414d8efa96233f645888f449a2f39248c983c523fd34563b08b129a230bf45634d0f9446083a685c749144631c41074d0985ae1d22003d27b000d341e37782c49a0750bc34a82c49a0313ec55e40cf834e033a675d0e3052e3d42670cf051a065cbc80e4cdf8de60b12668c7170e910eb608d83ac995f32bc7a78dbf07723d6a657ccaf078a0edc6db4caf9b6a0efc7a34c718d2e1a4c1624bd98dda) (q (ReplayFast.packedGroup 6 0x46f639b873f0e86340a8ddd4bb236f486c4a944a5837612928d7d3a124360f626bdcd95044a39ea2f0cd7b0bc1469629a853f0a8258246b15173a5da38942118d9ca2db5b348db916d077e467278ecf1d05f20bbc56a5127950e13ec5224cc797062ae45bc8cc71645448e201802a9fbf1b844ab46ab8eae3f7c3ab86aaa2370074a8c451783124b0a039c0730392145c05e802aa21331c49494f2bad82178a3bfc0f3170d1c9e163842a8ca71dfc32987269e4b00740628d2e9c271a2c7094ebf8d1646ba738ca251b09388e2e28d3c9c1b10847114e0b8842382a014c4f700511dfe893877f1c19382e01d95789be31714abc4dc9811a102a6bdd25906fd353e0e08e708cb306cc08b819c82b700d40208dca827f353c6e4815b04a2096cb6b8e0b027e196475f888bb012468232cc13f02b637241288e0b04b6353c4458156827f056c6bd815b1b920944b6b97151c1604fc6a7860b0cb260dc7224659881e19647928eb50b8a3e8c84d82231be13c968938e0d04463f22705c765328a4c145898bb29bcf0944b6b4de58cca19c416244a38906128c8b94dc982b637826a7c15b07c534f62b0927303e5279e7db82951fd922be457829f052a3722457ce0b0522376a2efd0c51f920a6489542ff9a5a14420dac55f0bbe0e020adc2ff115e06d40ad825b04a2055c0928bbf2342279c2b589032db65b5c6f349e7a65e29d2457d141036b055c0ad825b04a206d44458157115e1694128820b1bc9222e0928bbf31e2043c17b82f32ed246820dac1b505ff16941288157115e082cbef41b5836a055c0ad861b0c3a005cc4e8d3d0ad663b423b847b08e24cbc53a84af024a442408782ff111608544f398009a7b34f40ad82511a9e60dc61d84b32fbe04fc61a4d4f82b662748d3861b04a25f7c2c196d7041a112c00d8f469a6311bcb694b0d99da234a517d85b31c121aea3691e882b734c4128861d0c36169c00b85ad04b616c44358157024a2efc51785d102b6469c97c912307a211dc23893351e55056e1c2825107b65b5c207825b0b6221ac0da81570b4e16b41d9861b0c3a005c3058125177e28bc99585bf0a8e582418783311a9e08640ad8eb50bc24b4c4438d9d161a37ca435d1a702ae4be42d385ad04a2182c8dd8d3122363c941e8933508e221ac795c4e31e565f7a792c3b307b63c94b6b91a4a23746ec9e14d3184a2187430d85ad002e055c09297df261a34c42d380170b5a4c345178d07223546ee0ab825108ee448a8dcc4231d51469610c902d1ec63a928b5d1a522d60b12816cfa3205a08546f8512387b65b5cbef4ed394463b4a865d123219538ae23d8e2aa36712dcbe151b1826e524cc50820ea35346a424491d4915f005c3b293190d1e1b2415b8637115d06d60da81c302b146be39b86891ab9469e0d99390a34b0b1434d8b56a347160469151a19d92301417b8b749f1b3e346cd519588da10ca8c9c2131bc53e3675882231cd90bfe7c68dcb05fe3ed2342c6851979261e0d38986a323112c0608ba4a31b451c8c5d09325c63aa28c3c46d0861391e2b5932692a7181c4a94e138d1a0eba6bdce131af6088472351738906121425097b6a2e3135c2e9516b89422d5a8b4cc7105bd116622c84b8827b04f4986516784764c328b1c5590abe45728aac5690b6944e685683e09c2f34bc146465fadae0f6a32cd15d1c2e088c7ec45298cbe14a432c5137a28a38441118fcea26b13b4a6c869110da069c431938e9c8f087c723512da68a0f7a7a2d1611fb20a8c14c8f452d5a4352891d14905323f3a6d9c5e92ba1222e6e58e1905320a8c6fd888b1b654486c008fdaa2372e9400e99048953486cb73986e85ff3f2c17f8fd0894f493490d84a70952162cb73413fb1e20824b6b820b027e6282888c5810b6d443e697828aa2170a2493d9930a21310dc93d80f30901441646e8444a1174f6c805505b890613342424ecd81ca039c8824e919d9a1df47484fb39a8632b42108d7886e70dcc7d982970546422a7bbd10b1eee0a5c80b504fa9d2413a6bbd05b1fca085c8c844d78b2a35da269c433085a134c26b5107980a167460150f9a1fe0a5c80550f7985e13b461350f5980e13b460050758782402a822c2171e360a5c8224e61a0ea39824b2c96520dd43ce386824aa1e316c4add4ef3a3ca41ac10b90089d3f3bcc74f8e7c97eb2fd4a5a8c688987163c26150eb849e53da874d071042e47b2873cffd083640326c1cd831f7905a629f931302d143968c2829921b5438e7888f6f042e3c0286ed9330c3d435e43190c8a19b0b4418d81c8a0eb008c83a81c8a193058c26350c388924d120ccc199032a0722860c447317a17fcb355053890a414c24150bd8dda138a85dc1ed120d42be3378484a15b6544b6b50a58e7e34c2850c53526b9425e1459747170d34be07b8d2ea11f1cdcb49507ba2be0a64869497d82e625f27d9d6e31f6541de18d819506853ba67748ce092fb140c4be4f439e863f5c14b90d2a0eb0b940bc8496a0ab18649664d7789061214c8b84cd2be503eebc3863701f603dc6bb82869f5f04ac2d0859d171531b66368faea0a71344233505196ae102a827d691068541263ae8706a08f173c2e8897931f141067f098fb1ce92d5e2e78b56a07b135cb448b128fa317143e850239f9e3d2ccb44fffa3023ffc8e0501d8e1a) (ReplayFast.packedGroup 6 0xc32200ca3509f24d221fdc1c1020202f209cc01707f604e4251825b029a0f8c0a68763135a16c42d688e90c360c341ed871b06a23474285853f28a2100229fc76308da1c4c4a091f902360ec400d84071d55128e09c83fb0946404c4cb8ecf06ba43c4b85830d05a628e2251c13907f6182c1d9801706ba047c0a6834304a234b4878970b04be0c344f885ad2e1e1a4c63890c30b7e144420792a71d6a4842200c4010f1504e687883fb02721d8c1ae830d06a20b049c28485135a13a424182e7076609441988f271f0a14fc30d8b6908ce037c2518cc71eca640482096d30fee3fcca2080991cba4a2c74a4cc7ada63612251c4a31b0a2a6c54a8ce089473d94b698e04827304e41fd825b061a524c1d28699303a650409a8351002e09446f38f8519a20cbc51c84a307c63d9c03d814f1d9600aa32fd401198d097e0e2865e82730fec12d830d06a2120c17383b3002e09446bb85a70b5a187430d8b69058a347c03b807b038a04e439b82d31d56097c82d834308ce06044f580df1ce25b4c3fbcdab32024104a2087f71e9139c67b28ce11ce1347e09a835107b64bf497f96d71a3e0d0a6bbc25107f6096c1868135090a13a4241860b076637b41ec96d705ca4b3c38f92cd20b60c3c8b78d7728023d6a6bbcd771ec2473477390bf0a9e406a6c2cdab1b093afe4748e769d573afc852830c9b5736ac0954c8d9a7a460a29fc3e307b2017486e44db950213b454344659a665dc2221cbb309b634821fdc2b905fa0c241288483090a0a3c3058017067e0ab419e832b0886169c2d6861d0c363c4cc9d83fb07aa540c5b4916a87f7416c24183b3002e0f6c0a7807700f60fec29f927d07e61194162453f881e3d9c3c28d4328823c247b18cd28887120c242860b0ade0f8c1ec8e0323a6053c0a380770a7e3c4c8e78443327514fe1ec8483076614fc2a0933b073e3aac82d8c8c9d5745bc7559810a4a700f469e4eaba8823aac7844fc780f600aa789c42d202214447898d5c88870724a4f844301893c268148fc7037e3c2270ecf1b084239620fcce251c3a106c6ce4007a926001a09cc3510e9207e409c9252a6bb404c21b4a31946213dc9ae52739cea3b7c1518e62947b28f42054437a4e610da99ed33d14bd4e162858484a7032bbc2598ae8a6f313bc5d453699a5a0b4c93f4f058022007499642ff85fe0d0a725d12b05324312702cf050255374e7258e050532374a067c0cf22e946969fa91a529ed2c7ea518b1f18dd4d8e03b8992952b12cc54a427d85761b049af4207840e09f29aeca3109d630aa512ca25299e13ac5d640cd83a6537c0664f97841660349758f96963f528c27c8b1e9e0b12cc5324d578a22355c78246758cea0f6a9adc21b201544de89b935b1c7608846e8535b844a087c805535791de1b342d4810c8f37092c3cd8c9ea69b486c1ed534989d62baa6a7cd4f08554d0e71c900904464792466c40f11994d068de9738a5df4bbcbd54ecf8e5a3b3a99cc75b274d12660f6849890530dac4144f27867e3c9a75bc1dd1d6d3dd67ba96fc9d9f1ce476740658e860192999c5eb0bda1eda692c60718ff4cb46924b1798fe2c7c2768b16a65b0e8493e5307810a54949838234a64336841118eda98ff13ec2778c7e8643181c0618320a62f0e7491d531180f601dc01551bd8e5e46f297dc1d514bd4bcebd692ef2f5d2e0627c8b80a5df1a9c35491ec8f031e041f152ed83aa5c82973c4f909d62c5a96dc99104c14b666978284a5974b2c9a2824a82df05bc0484ac3958657ea6d5c4b317252b0e27584f91585180e91c84470c060eba6c9cd951b260a8c6d5491980b6246296ac0230202118c20552c583763334223523fa43648ec91f52c389f2290a060c4492dae030212fc25f32394a869508037007a39d2950cf010072398a8dfd1bf201242cc8f492e11ed94a765019238a53738d4802822323ad1c7e809871e9e9b5d847a68284888b1114186529186360d0a947c3512a214a36ad485412b594a0e169831d0e9149f605e844aa1cb43947f05273869e0a12692c02b017a3492497c343069e24ba876cf4f052e4382619cc3918762fec4738c3286bf0d7c3b550dfb132437c1dc90eca4db0a8c65743b7876e37fa497c1c9125e1d22861c47d2186119a931ce27053237f2486c90d29212e8e2598ba2a1875e6424243dda1860f7292ec6a30cad4966167955c907b20f45bb4f379e1a3cda222cc7113e10306223844501825faa92ad27b0905494e80982e4a48f0f0c1de90d8a48b5ddc92283c1078e387a922d181078638ea190c321136a07226f1c2171bc541fe729821520fd490611182171bdd48feb6b8209301a017c226523d89f62a8a4bac7570ea21d6c64040bd817a25d2911ce3f24430854838521fa3da46141e28e3e816706c40ee80dd0166054a90ad59b0aca07cca8a8bf293e327c41865039a37a12aa429c8530ac652e27dbcdfd207208547db52119fc2416410a8e1ea41b08546f9520386d20dbc8bd432183920c84887436786ce0b92085cc710215471e8e39792a3ff4d1c95451f9b15649341864d03826e12ac3978d02a3ef167430951f58b3a4a6a8f8cfed1c4e08548304d038e6e1cfc68151d3a68e08228e8c1d5282d473e07e9816a397376c813821d1f3d472604c80d0a38f4ef43095075a0ea3f828e1c03b1ce9))) (q (ReplayFast.packedGroup 6 0x1f4087814701da1154a99853d0fe6261423481010fca0d740e4833d251d115600b845481bb01cc08f80dc8e671ad4812855d204d1ad62ad85570aaa40a2341c4f9159115262a48dce8b67234c5bf407380e60534059c017016515f646984a28a9b25e42dd45499bfe0a647174513a4020a6488644a399aa2dd2230d6ab075911768f691d7201622ec7b743ada002441a1a9c8d3180d02e67298dbf0546375a039c0dd00fa01cc234807900ea051c0ee80b92602245c39787370e860eb4b3b83532a6614dc29e8ccd12c10d4e2138960817301cc05c82fd060e0c2403e807505ce03b4127820904ba043c23484e906a6438c805972523d90d4e12e8cc7303d02e612e807d021e01cc23480b906ba47e2087c56b094502e603984e900fa01d417380ed04ba0d4c05c83050602005c23083430df2142c22e9533021e14d419b83af1e2e311c2ce8c7088c3077406c88d9198102e61a9835d00e611a4274807d028e0b9c07681dd061a4a3c00b85b308c2599c285972b01720cc428940b9acee02e48604513ada6093c469883c88c30d0c23481dd0b66144406c84270392656c75e435380e601f403c814703ba09741a9835106020b4c230850b128254cc29c96cb016e59dc304446183da07741a1907705021f94660435386ba051cbb080ed03ba4a3c67b407384ba01f4039988905fa0c24076848106a6116c22f833f002e1ffc03c87e503ba01f412e846109821ccc9178d75307e2c5a230c1dd252a3bca1a9c073067e01cc12e807d31120bf418480ed090201e403a854906a633fc6b588690d6a531c23084630afa144c58f4549802e051c076848100e60c2418382fd04ba01f4c44854903ba1ebc26080d9145a072439987fe8a93120403e854d10d21ebc2a4454da02e47ec10b90eb20e5152612e876b00fa01d40ee80d9049e28b40e4878508ce1ffc04786032e8d01ce1ae807288bb33847d792011ef24064af2910c80e701cc2a68d8901da120403c814705ce0c3494782c10a92117422f8683049e281a341c1dd03da0a2c18d8efa8a931be46c480ed090201f412e88cf0a921a0c7d7810f24023de480c8ca922191a0e467807d19c221a43d7882e8a93362412e8af71a3a043a039c35d0a9a3624076848100fa01e40a381dd061a4a3c1a185490a6a14f4498845f00e6524a2a4c0ed09020d0c341825d13da1dac498845d292612843fb854503d615247be47f783ba1fda498c481119e1232341c6830f5d233e0f687af259d15360a3830b060a15323d7c1dd08c6233c3ff454d81da120403e807903ba1ebc29a853d0ad654047f798790686153422f986f00e73cb403947af81da01f412e84a31fde61e4076825d00fa128c7f79501090249ec03a8343049e0824779854d08ba116c22f96d3126231f43ff454da4f612360ee80d91a5a28b40e4846702f215343ff40ed88f611d424687ab04b203b23ced01f042641e2076c79d04ba15b423d848d02ae01f4251847508de1ebc33981dd02aa055c03c856d13da01f412e84a30f5e0a3c15a8b1d189a04d407690eb307503b67568fd32296433c7a080ed25ea454a626c13710d2531c67e8334963b07740aa813502ae43ac77947af83ba055409a81370262070c0dc815700fa0974bc38bbf163a1c543888e890f5e2f367d7810f22a11ebe7a18ce90f5d2c7609881352f0e19dc319853e8f3b09742b6847b091a055c03e84a303ba055409a81310cde199cbc3930504b214fe0dc97648947444406d448d88ea11ec2468f7b091a11d423d81dd00ea01e400b8984891b15b429f879d2a66051c251847508de198433786b90d7e0c2c24681dd068653a400b87f691b305e475e47f786860d3c06c81c9125e10bc0bc88dd2d111e7623d80dd83ba4fdc06e44a38576128a35accff19de085c6c546b1a602245c3fb90388b670774467879d0ffd128e246856d0cee1ad429f847508f609742b690a10b6619dc2a695612c8e0b9c322837903ba0964186844506a204d477b8153037601ac46c84a3021e531c7bf8c470b3e167462a8c4d28322bf2251caf719da2c5c3588b1c891b0d0424684a295ef16ec7bb8faf23f51fde34a96a500ba0fcc4b0448d8cce14fc23a846f08f615b4aa486e92486137c0dc81bb25fa2364a998d890a8a07ac1f896a5122e1232251c6730cce14fc23a846f08f6128c1c582590fed20be57b8c728fef077412e87f7028e01d46c4830d23f20b044178bcd1f5e043c7bc91f320324434766963925ba09d25e6c2e7179a3ddc68ecf7f198f311c2ce859f18e3234c602482f861a07b416782d301b20d4473046b18b3620bc3584bcd998e0b9c5e68d1d15ef12dc2598af6979b265c5e6942718e23132663d83d198e12dc68ed83f2de5331ebba8b1a98e73134b088c7189de5dba626cc4d096231ca4cbd78315dd128e2b681dd2a664fdc97e84a28a7f11d423d807d25fa4ed423a853f08f601f497e846f132e4a5ca7482bb0ada243c33b4997857614fc1c28475098211ec03e92fd2a060974638830b132d31c629f838508ea130423d807d27ee077497e8cc118e20c3264dd0211f020a5c8894c718d824fdc0ee92fd1982054c0998c9b1bd1265e850899689473304251453f88f601f4333853e946b4b9cb094997a6be3bdc6f447f7a7ee077497e8cc1061914fe9fb81dd25fa330433984a384b2) (q (ReplayFast.packedGroup 6 0x64d435486a7204d274e93d94e9294104e612e8138936b0c243379854836306c448b497d824a42ba4b0c5db23ed25762ed861287cf0f9c53549458e9e176cc4549339c9a20443cb88432d76034a498c8a12aa919d633a83e291d7171411b48d9a24a4f6c7ea48cf80765194a1248699fe63562057c0af03450c9ebdf8326907b1d241698c7884ef0a6c13b482f802a007403f47ff95fe13c457943a7874e4d02292c5251f4d1fde16b820a831b073404c818c8fe732744fb41f983f2088c73947e58b3e32023d7c45b09811e4e023873489fb107c74f44f189fa13c457c44cf890a120c5b48511099e116c71947458e5257f239ac56b07191c8e7b791ed0546402a38bd26d22d91bde3469666882750045bb43af8e461ab216ec2dd1ff62b1a08dc11b075d0cd6b8794db076103f67fa8d6901f907e620981f883bb4ca435941c3851e0d0a06ec08707dd03667e08afd0b3a2bea059c55f24be232a03eca0b223240a414b8f8680f3569c9254075848a3422032c0750166077408f8079067a0cbc06c8155026a04c414289af0a1a070c19c897d0682329c03e818100ca0974127801729ee0cd404080dd0e2e17747fc8f550dee245435e8a3e8e2f5fb4063818b3022438cc0f8b9520ea548467c40dd977e60dc06e40d980ea01940c080c701b2350c6568fb3013e1e3c41088cb1af1036605980d900ea051c0cc801719891a0e180932b252618ec75c465fa40e197c8ce855d2335197e2aa8557233d180e1dc8f568a9338fc4a38e008a8b4914a8c89028a7b14f429fc4f70d0514f66808b9a891b2e8c09541b79c7e374414c8e0081fb62647fa92630a920a641da91b481bb16ec5df8c6d1e8616ec7d7914480eb03740db81dd01b2330406e80d904b2037403e80fd00ca077429f80750e861cd43a281c302aa049449794e7091901d629f80dd00fa06dc07e806503ba09740e48b0f245e04c403a853d0bba15143c986030cde5c22301c343051234b22a2d4e70cce1d844c1873f135a1e1203ac1b703ba0724098922f01ba2c3c29f807d00f201d407e806504ba1514301848d0f260ffc38b448d84ba16ecbf686f9067e2efcc1b848c8a7f03f403281dd288614fc3a187350e8a070ca7d892e8a7f019406e842d07ca10cc2749443049e01f403c81b701fa077412e81c9161e48bc098853f0a7a17747cc85950ad219bcba482890896197c0c5cce9031514f609886cb0cde14f229fc53f27c21c5e00b83348a7f16ecb468cc9178e14fa2a2c5bb2b8a33245e39837186514fe2dd9141198e451229ec6cb260a199cbc3853e81bb03f40ee80dc89a30a84ab141bd842641720dbc25901fa06dc0dc81dd29f506de0db807d00f201d40de81bb01fa01940ee825d09a216ec2ee96cb263215142db853d0ad223646cc98550686023cc3c866509d245bca008b7717720bac86545458a8a1a2c46c94e70685199650a94e689a306dc07e84d10d96199c3f944d180ca06dcbf6807d037606e407e81dd02aa04543f986f928861234c1b916f177e24cc75b448d84ba031c7988c6d1d6245747eb9435213506de97c80fd84b206dc15d80b3028e077406c80fd1982072418687430e6a1d14333892e81fb093c05981b70576019403c8075029a1f941a189831e4e199c33280fd061a281c00b890908cd06de12e8065016601f40a3814d03ba03640db828f31120cfc19597ed091a07246a18d6b1f663a6caa28cb919ae4c8a246c4831c92473c21641b7849e02cc06c814d00ca120c0a381dd091a0d4466081b71bbe5b2c5039052891b02cc06c814d00ca120c242825d00fa051c0ee927b061a1a74268858f0d761b0c38b8343125e0bfc1a7848d085a606c4824717890649ec24284e906624e143898717128a072238bd27b136a473c2f4916f2da62e5caee8abc89a305340328483090a051c0ee928f039213443d787170fe70d0c3f2c01711b11ebe241928f2dc262143c244d589aa3b823cecd6f15e613bc61b46b18532485234ac511218518266478ca5128e32222bcca15309d10769f5824b12a65dca087c10f1d823bbc20e8eea821f043c8cd841f2409043e2118421232d04063608fe281db03f404784d918bd01ce19a878b02a90196080807d0af2019403980ed024a54cc29c81dd12ce33d40aa4065820201f42bc95330a6a01d406c8259049e083403e95330a7a14e429b825d021e01e403a807301da0774304811508e21e2c35886952602245c4b081b1199a0192358c28b0d62656a34ac1430d960b745df90cb179918263658155026e04d430445798d2a11dc08a8125020203642bc842f0d6301d403c849903da3adc0479495069e2c3a2bcc24f04b2040406c869508e2050c092807301da097403e810f0d960e2403a81dd08aa2efc2bc93010e5e005c3584579824a1b2c5e6987110d2365c4e985790f151a56080807900e603b40ee8155026a1a544ae832b057e54dc240842710091a5603981dd02aa04d409b80ed04ba040403e810f0d960964304cbbf1e962f3222ad32b143235920edc79d22ad06c6ae296a50d2a4c02080c1dd00e603760d88158816f53a4475407384ba037403e810f00f201d40a38073023e03b40ee897d020207b485d82ad03b6261405b95330a1e14e419c832f251e4ba41439677060a0b4c304835f0e91040606e807903ba01cc08f807504ba) (ReplayFast.packedGroup 6 0x344e15e947c9a1b0af49174b0f857a2c3a51fc2bd147d28e615e8a388c8f0af43234a27857a289a462c2bd118925e615e89788b270af42c948e1857a23823fcc2bd0ff11fb615e87ec81df0af40774749857a1d220e4c2bd0391342e15e8d0a99ff0af400b9275118a3792679c4fb03a2529c95c941e99e30a4414e8f3a99cb0af484b80231e4924ce0e985ef015a24cc3084cd39eb22f42103c58b040d332e15e8d530e2209f23a2c9c90b361d12661c1cd039e32d60328a7a89370af40ec849a995b3d2ca93818a994304d400c47d38fa65432140c01505023cca64cce0f0cce1ba437290c2992f1f5445543d3808a0f4a638c3f1089928665bb8b9717224124531441f883e06246c248338bf652ec8c846a58ad631c2304c35d1d510db601c856114310d3e4f686a51fa50af61a78ce5057a33fc10a8c9886a30db40438832857b036c15e434f9c06182215ec2bd19860d446508cf11a860d3c6659571029a34a469c8291196a55121a7cd4306a20af46788cb52dde363c1a78c971a510d466a18cad00760194aa38d6b0c160f041a88cf319a610846864351842e33fa1a7c34f06a255d2661c2bd1986087467f4cc399fe08546784849903e232a15ec2bd0c130194aa342bd9af20af42e28d12857b350c3048cc31ad6182c67280412ae20af40218c5f1a7a1784790814d109118262108cac857b330c6a18ce5008255c467f8351027e0af415c96410d3a08543044d0d8b8a1782661cd4319fe0d44c098cc3057a01947d995470c163b1469d8df10426343269dccff042634ea762cfb31d8a350a661cd4330260194aa38fb30c16330c762ccd31be233ca661cfb31986350a75ec1bb02e61e1209ec58302792ebe3b28bae888f02f422342c9a37a0b22084d39302113ade1e191e29d5b106c9344e538062394a03cc0e700f13aae4ba85209d3f073cac14d7da38a47bc20d8ede926f157c05048ad9f522a62301c6031b7119762ae865d269e232a1e9c05d07a601fa3f8d2bf0fe249c2120c5f104810ebe3aa8936835b0d4434c88c4830f1c741d741838a825cc410740e1808a35f2026c0850abe0da42e28187030600bc93085e1116622b43a78817019248c4b4f85f10c2e22740d680e1009a5ff23c1c3bd0f053a6e1678f9a9ce3023405e8408896b0e5c25a839a9cc30b046454e5f856a125a108c2c10421394e07286292bc5385e07294209ad31f0401e82a32fa134266b48eda95ef0dbc68447f381862bda3a1c7430fe51a0e0ef868284ff1a4c13f401f803e385a663c73f198d03d602f80f49c9b05e4191473d8e7a3b3a720c1d700ca4bb2719c28f1e8938be00b90f28bc3157c2f04e1780224cb22abc55724b928be2c08a2e9bff0754a6c944b098b1b5427684c49bf70a84bfa4de9834e45d26ebc11f0c59373e06a9355135536fe33585af0d95365e274842f098106f60de8fe89b170a8c8ce4d89a60a65142e94d85806e0dfc41087a3119e00240844911a52e2442653c1d9194d35f602d807e9aef011403f40db80ca036a6bac291220535a620d91c09ab313dc801406980d2339a661ccc32dde35f2695c6d509da397a68fc1bb0366067268ed6d31585107675481891e7d01869f5895300c21072684c1e92ac934069a282de8dcf18043734cfda64e63e48b44cf78eca1b22255cd2b09550fee0328260858f0b1c5c1834115710b1e19f833d06662bc2050c03b0141044e002934b2a1903160998309018a0764cb5832f0d7e0d0408983fb31b633dc5ae82c699ef04cc4c2c065319d0fee032954700ca005c03d8077120e07644c2813306120d04197996b2a4e0c2c0628cf507f62abc123826087f711d400b846b0a0647e41fd92eb2b3d044ea9381f519fe33dc03d9313143a33d4a7b899125d6118c0894cf7a4363dec23a83de99eb076400b807b00ee051c0cc89848227005c0e093f7017e02ec0898fc6838f1b5c2ed93ee826707640aa8157018a1b2cca2996b03820ce467a968b08ea46ba062c065002e076409986c102ae65ac35e80c50b5e0ce4130816926ad04ce0e398db02ae179c185806504c2254c0ec80c532d60cbca818ec525b21aecc6e85af002e5a2c16387390e1a190c23481330ce9071e06281d932d64e840e38d4b067233d60328a20838f019400b807b00ee241c0ec81472a8e0722062c0651ac20c2c06280c304c103160ec81bb038e4fdc5138065065e65ac6b098ad06120c2c3608cf50d860b9c03580a5018a091c63c848509d25b4c2d988d30d22297a67ac0bb04c133be03d85b691c7005c32388e299b7484c66d4ce99c82390a670ce19053237ea66bd20d205d335601c955a999b083c2a08e168fef1cdc3978a230fed331e39782d3086d00863b38303004133161288b3c997302ac654c757096e01c49e44a0b836607045054ca599925a949224a8b952212cc5454c8f8046004c64f4747852603943a34c89827e16ea63ec2a1146531ce17e931298e316041e885b698bf01941ea9858989b4c642dd4bcd8f9e5a7a22ac13508a901fe032807e81b762cc06d4ba38dae4fca5aad2f70c212c7eb7e96d72f652c765b794b516f91b9e37385d282db2c745cb4113822605b258ed66114c52be63ac86ac95ef107491d4a2d8ad632da434c86924cd2866a92943331d5282e021815483b7455cc1881da940f17bc2f88b5493db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc2d88cb900d635149b988d310124afc7818305159e17d47bd4f038cda13a4365815725f223fc2398d47816e13026a2c2e705de620c3478ace99732c2405688f305ce0bccb318abc98d702b43af80712c1e23cc258820d16052eae5248b070eba1c1c580498f896661f23c8c259149109eec36827a8ce70ccc17b8abc8c6b07543a245f783aa095465c8aac84f70934556420d85ce0d5409d8af302ca46cc5844165802e04dc34698ab0f221d9436495c30c6a23946a285ab0bee23143a486ed0982500209dcae500ca2924106806b02762b3ca498699303a0e3c1ea8b0102ca644c17382f9160e570c584420d95ca083458498ab0f2262d42398672841b2b9417c87590d3a019452481d306b22044421820d071e0e745d58b012cda2c1a106c75900ca29240e98359102221d440688b1026e52444ce820d160e4dd427484c104f61f262c783e084f719e425f86ac841b245c339847107b504ee0328a49002e01ac03d82ef02ca2c04a37839d0e7e04ec93e40d784b61cec584807700f64cec00b81370f92083492791b1094e15ec1808d4707aa035c92d899125e60adc13d8c6a8f932c1c39d8b0900d66574567824d05e22ab43f881f70f92640a39dc1df026e0c2c9858f03131d19ce09b815702a64bf417381df15ca234c99d8137123e13a4a1184c10e7619cc3338de5035a0c325d5cb090eb2019452481d306b22044421838f073a2c045d58f7b84a22ab239dc76302720e1c39d4791960e04b6482838f00ca292409b89210f222c049858af31ef60b9c18483050c222af40968ace9ef73dec43c88131efb0194524875d30c93dee0328a490d1a4dd49ff94e709811e463ae966d108a204cc3247218d1a247c3b2874911a64ffc260890130a105960e980ad0e0e4bc40b287210f222c2441d943712093dde160895303ea486ca6889051605149e0d785269d2b60bc8af41e18e060782744d037042e434a72ec21b1f3d15ee0ef81352ca108062bd82009ca321b443987fd0f2a523418c4e4580ca005c09b92b32602055402e95b501ad31de63b89aa9bc7171492943c787820f1c6f14e2f9c5e0f0c1e08e509c5f466c1e38e24990739bc72e82971d29318e23b847b0e3520f672284b1096e318a386c7490dda35e234bcf3f229222ec89f4633b132491c86f46319c7e1c0c71e45f389d2005c27d84ed1486299c3769690871b10dc7448b86850f05fc58c41ed8c6618c451c41b3825612cc56040f780ca03dc19882b71e4d03de38a8637056a0cc414387110ada07b47a282db107a17cc14580f7056e05540ef81b31c5e09820f6c7190ada18dc15a8331051600542f981ed11ba65b40119689071a1c3438a8ce5050e4b34926801d2f1a1a5c07b83e1029e40721c6c42f07191a5e2f987110e2a28fc95245f38c6e0ad4198828b050e4b3415b856d2d961c6438a871103da17cc7a2883d0d2e00541c6802319060f5c0ab4c8383da4c3c64190a48d2f0a1c34b81ed0be62c4c1c285b91bd9107620e91429ecf1a3c4a645b78ad228fc2db4a23944608327b1c2db0b16083c7b0c01d18893d66912987c9e9b08ec001870c9e8b1c543888748849309246cc4b4ba7422d2a64ecc9d041d3d0609a849a9e67456c7ea829921a13cb623892f909c53c9665d91bc9e4315a45a882c49e2f17149834f13947e16e2784c8312a813bfe2aa959c82530f040944efb8076157cad04ef79076218c21f872509913bae36b97a88fb73af482c462d80f601dc3ed862c99970ce4130427d84fa1c546654ee7ac7e09144bc4cf78e062fca47ccfc908423f6244bd6b71fd90046008801b26c51b8e308974b2cd9170601e924903e509a60e9986083fb047c7bd412d901e226440687f50f9601c42cf875d0c26620430b822f045a15840d480a70e5217040f782cb025a09a40fe45c98bba1a2467b44bf8c8a4c921a4c681069216740ea87550bde23e47c7939f2cc248dc0178897113a01b43fa88b1108604b4356874d14d619443248087097e17240fe877b29e61b8a770c64f22bd3a7e3ac95891d3d3b4e360856b1a321d8c767c5b90e2228fa68cc6c10b7512f67e68fd1097a3f524e7cd19139e3dcc14b9102939f0a644e74e678ac2399a766c161062d399e2ae8fda9c8739ecc1c49b99cce26e20dec1bd1c853af6743842120dd33a60dd84d52cd6151c7dd41bd99d206f273dce7b042608848364e7ba6b63e4a734ce690426088483e4e679cce084c1108e8a9cd3409410d8f9c9ccf39ec10d8e689caf396472b82171ccd0af615e8ebc8fd30af43f44ccd857a3332471c2bd11c533d615e8cf481f30af407c44cf857a133a41ec2bd1079046e15e811a9d970af48664075857a01d2762c2bd25b1110e15e84429d130af49414101857a04022a6c2bd0a990c8615e83209c070af47cb4ddf857a3d32681c2bd1a051dfe15e877e9b330af47694d8f857a443a6c2c2bd234535e615e90509ad70af46ef4d2f857a34ba0ccc2bd0331354e15e904696af0af45ab4d43857a405269dc2bd1dfd0eae15e83aa9a730af47444d29857a36624a0c2bd12812da615e8b689a470af46914d0f857a343a557c2bd155d348615e8d2092a30af44a8484d857a213264ec2bd19391e1615e8784929b0af44a64c79857a31e2635c2bd18d5311615e8c44970f0af45c34b51857a2d4258cc2bd1631) (ReplayFast.packedGroup 6 0xd6c9e887528be7145460645cf8e221c5468780751445138634f923684d3349c48d40fd81fa18cc14c91b483330a54735411d8e6e346c17082b30efd040652f8b7f16fa44d45c140edaa8a3d448bc919f25c242aa02ac5a50b56019400b80550d7628e4184882f129a3a0c26e8147061603b4ada80db0eca0d0c08e870d004e5ae40804027804e62fa08ec43309a6009c0cc405580ca03b4293882f0b56169400b84dd04a20714915811d00aa337c1958cd8823b019412881c5245616ac26e80ed105e1d9462289c50b5613740328251038a48ac3b2882f188a096c07680db0b4a005c08e86b704d2164c8b7842d06861eac0c584e90825047603285ab09ba03b4ada882f01b61d9400b98550c7217244de917081db05240a194fd029a04742e480650eca03b4021807f30b2050cc378149144e56d441780db023e250c34a817d31ad0476021807f0292289c2d585a50eca1adc08e854716ae357408f84e0823b16943b28017021b186c79040ed823a01940a6804300fe05245138b65081e016c915805730b2050cc3780db0b5616943b2860b002e01acbb08665021a16fc1f985cf07ee05a4076826904b629942f98d91164e551464645f38cc617cc5b3cb6705de2dd2331d0e5164e3ad4806411d80ca20bcada814d008601fc0a48a2716ca005c08e866307ee0cac0bf4b6581b610b2593c6f121952996532804100723aea581c3092cc529968e18fe084b30964acd8dcd005e39ba50bc0f9023102f605e802b160648e2492c0171e0a25d494e45f38be6249450b8b0b16f22dec1c88b64942f4cf42588a648be7285c58585f314d92c2e0e9835710221e5c9788867164d00de7f98e6f006e3bf2584c6791bda163c74f491d923a3cca1c6c28f071a5b4a583d49f1607023c0e44b018cc223744704af390f621b2572c6f917e52b6e84793fe959f21d4a6c4abd82c2525a556d6d7301a112a507c2cf141d111e03b811512ea111a524d31318e60c140954a0f80ee053c10482430fd224846664a0385e2028a256c1371c8a12b24ffca031ac126c6c8a8e30935346e48a342558416095418649a381ee27fa4ccc3b51a6a4e5ca8d497581f21e2a496c1352d4d03ee0ef857b1ac203ea490c07700f6339a48fc017140662fa48ec2e70de23f0a488d6d3057e04aa45cc01700e6077c13048aba7b6423489492e31d4522a66708dca832f160cc9241938326065c0e448a183b2047ca754877826e508a424ca5f16fe641c59147598ec226b23a9c7590ea632023ffcab9154a2b140e983268fd7062406b47e79d96363a279c749063a2e1a278c4f10ffe13d42798c3c89e330dc2788c4e8f2325d4291472185665ab2378c29f1ae91ace45088a924621f0c0f98ffd11563eaa084c78d0f42062421181088ce71f9c13a465983761962334c1d51b9d17fe05580d5275250aa2fbc5f704263ef47f0900f125a3c022fbd03b20b23c4449690708beb398c7a484211ee114eec749264891f5e1c74443b1903e328a1a4c24530310bd6424888c84f718a40208a0e84d31adc5ab8f2084b300ec01a80411b29083692d83b10b1234020b2d0690277084c803412d8ad6240a06bc0d7025a2b9409d96aa825b096c0b240d781ae2c0c259812c82cb035c581812d096604b434e8fad160e04ec06b8b030cfe1acc45b887502ca263c5244165960e04ec09680d7160619fc34e8fad0d6622e44098f7d02c904ee106813b159d0836178812c827704ec572812d05ee2af4092857a82770be409640d782762b94106812d01ae2bcc09d96af15c904ee3c8812d0ce6035c579812d03aa1d142fb8b0681af04ec12d8065149204b434e891d12422c1c09b80d703be4a1c95981531f5a2b3c1738307246a2af4556834916020e74061923b122e343463a847109b20f7cc7c840a82cb0964572412d82ca0b9c29d8b0716120194182830906162b3c55e8ae510ee04b44068b030fea0bd42fa8f771559059629d8b07161209ec572812d160609a40b28acf0d0e0bbc43b880d10121fd495f94d1251207d44a98aac82cb2c2413d8ae500ca29240b282f3157a4dbc27496630cda19bc09280db09090596584922b04d214ec583827b15ca0194524891f26e626a4469816509d22bcc6df9953161613044cc8aad040a080c48892f900f62422134cb090a762c1c13d8ae5025a2c0c0328a49160217bc2fa8acf2456123c13481f5157a2ab417992c08beb14ec5838b010bde29240ea812f0d0e0bbc43b885b1756203410e920e84d308ec0328a490a762c1c3ad8b01161202b413d8ae5091e2af42a182f31616451c5d5909304d217540379306891f04d4584868f0a762c1c2f78ae5025a2c0c1a2806514921d6c33489a316162b6c4d886d72f862044404884310f6123cb36427b849a14ec58385f5160217bc584827b0e762c0c0ef876700ca1d6c556833b06660c945858abd15b6339436b9319159e07dc175948a8beb09ec58487670a762c1c0328a4903aa1d6c48f824d155a505c19d9375098236fc9ab85ff0de20ff42e9427b80ca29240ea853b160e1d6c13d8af28a77096c2fa8af30e422b9412e8a4904a22ab4038853a8beb17d458087eb16111c862fa8b0115ca2c2439081650fd62bca0b2cb090962059458147218bea2c042fd8ae516120b9c3f58af309621c8458145f584ba29245728b0918d6)) (q (ReplayFast.packedGroup 6 0x392c803804304263dac76b9069053a0714858823b25c647820b2c0db22fa0ecc0b281c5216208ec80396a11dae205c918969f23c1392e03f805b02c936661c28d989c8b0b9c4d74e318c02352c30289148267047c0994e21a572383270bc58f07c538360e784ef2b2537ae2f7875b10ad135646884d522dd37a6b6b8832818b047c0624de785ba53da6d3c4b72edd2c1e583842c9af7242443b4cf781ca0092572c5611bd5156e89b8cb72fbd0e366bd8221043e369a012c55b0049093e127838c83c30a64b43803303e61ee43df87bd2462224444481e11db233dc76e41e185322b9485b81e121652b96776830f15ca0d0a6e2d00d1cea3eac804900f2d3e48a4ab6409d9bce160c07a8fbd1b8a421c74c8f3510560214971969f007205343ea92311c021e3440f8887013a338406380710c160e3477d827d2ada439423b90fc9bcf0b3c7718ee7261937167b89101059e2356bb087f884ef0e342b282a3113600f446a87b90f7e1f8c44882771bce37148808c952c7e55ac8ec4de79d323254b1f956b1da937166e28261261a182c16790871056388a6e2c23b25c6421c645c2cf1dc63b9a13bcc8b04ee0b041879641261a0d0c35d8bf3848a250246ac89b0f821e843dc87e324620a8c6e288d521663b642e28ec32d3e0c3c11d9259261a398487e48d591361ef444487bf11220a8c38191990a522fcc297869d11aa58fc74c4dc59dba479c0c480048dcb3db47b88e632ada3c8a1c6c38d0c361b9451c897905ae0c32372c38d0c3a186c39b8dc50dca42e26e2d8d316a21b047a286768dcb186c2c180f50bce07ac76f866323de379c0c98dc5110e48c4b4f952304760c3c98683431f0a1c4c2a886e90dca15ac8614de7810a00e40f18f7304a24c345d296d7059e012c8d69103222e0dac70b438d84fa3b7c85c91ef04c237a411d82451bce1cb4971838d2da600746d84de984fa47bc76f82611dce08ec6f3911725c5379e13e8edf0cc608ec8f7969f2462221c3ea881f25c60a3c0a68e3f042a41c42f3858301ea09146e289790a9a391c1d98efb230937160c9835d002e1cdc3968dc5029624ba6e2c6f90aa263ac2b59900906b403c6e89007201a39d47d588352d3e079c04287d52462207c443951f2ada3f8480483d108d211dc7f890051b8a3c024e7d00d27b6460a150d0cb164e5b12149c9cf05260a7c1504de3a0fe472a477c8ef0d993776a7b8c6b05b9373e17c859d0b8e0d6439495889b9b08ec001884b1e89372e2ed91e082b305640aa8da580ee25d20d1c1a310ca4fa26ccc4ff25bd365628589291c1d363e3a88de9296135d622798aa9ac73a0474e82171cd5355ea4c921712551f963f28c54821763e40854d45a2e635121b3d0a506cd35166d28e0d1c9d105ec4e932f22122f1a1f7c41707dd004600b80109a6b4db40f6935e9a4f5f7c951944e9a4b526c94946398c720b8a0ebc1d703aa2a1268dc5470d362d5a654c3f508591b3e99286ce835b4cec0d693411bca0e1c09c4bd783aa32a23a1c74317ad34063788ee499fb1bcc2e94ce58e5e3d8a15ec1af057933862b0926499b31d548fa4037b02600da02ac5b100a91d4e3ae87528eb3199c3ac4cd381ee3772140c0230501007e00e801e999b15046ab4cb9829a4692652c03f251500c60189528994763d467e486986f221a25ebcbd71b3132363788e4a8c9b39a43264119802e0462639c3b319490b7609a82dc8a8b0ecc2a2427384e63492635c43705b613ca150c29505423be2634cf0104423dba622c3f101812a6e74a8a9b0442397261bcf3f186e088410d8ef4986f3c1c1098f1885273dcc8818293139d2eae02a932e970f452488f96ef1f9d2d960f58541041e151c31b8d6293af0d740ccc9d70de2066473f4b1386ba3ac254dce21204d2a5600b8921064527169d494d48ed3058c8ba461f89ee5e2a2ffc50d135d17f63a897b48bf302a41a844558c8a19e4356420783ea254a08ec5f9002e081ca9a861d04a2096c0ab811d0f263afc631411daa6a1eac0ab8477023e11c40928f312fbe450c0cb930d0982047482742078bf2187c3a58e77002e1eac721913700b60114103810308f611dc08f847125e6035c22b851518d1081e54a8ded226e0974721891929220e1c2fc861f0ed210643d582071e6245046d5818b2c8e3d2a103d137008a0974721805b1ac2182c00b8a95123227141c385f90c3e1da43d5828f040e3d045e891471e7e3f3c6f19092840f09742938d6100d6035c661825127ea53dc22a8207056a024497983e515362d4c2ff8c5c8bf3186c89b861b0bfa17e49fa8e42952b1eacc76825d04b6379cc598ded2fba28a66698f30944f02d420c49c593fe4cd23d5c9c50f5654d43364a2391c22c4c3a486892e112716b3187ab938a54d40ab87ab138a54d4126876708f661540108bb32fbd27163d5886b8ece4c14c84824d1766390a3d5c9c510d611ec3d59305328a62dc2378527026611d427180d71c1e28a48a190091eda0a7420949c590d611eca9a815690d71b2c51189c52a6a11dcc2a987908e2413c513886b2285289ea0284c0944727145bb86cb30aa54d423b944d30f23cb451249c582ae036c36547ab8f56250ea9a891b8f26055a3d5c6cb0ada11eca9981568e1b2a5454d469fa1c6227c0c48ef28cc715942b091ee8c734cac34996088c67) (q (ReplayFast.packedGroup 6 0x19421780230036004c060834332b6393431e80bb0e5a1ce42c1953881832fcc107409d80ca030400d8023251a02440bc817b035e05bc4fb80130686083c11d824504a207840b4809d029a03a4b3398a518da30cc31896f71c75083e1308ba52fd610620f0cd7d00b20d0c11d824502d225040a68dc50cc607820b4c3431282093a074c9f70216005c4028991047603a4946834304ee2504b85824e81d327dc08580c103ea08ec1738065002e0a3c19f82b90612060c15694bd2542054c107929500d605a429a92eb08ce342c37f845d0e961ad435980e900b2553c6be40e981ae22b466180e906b21c1c4068c5b18ba1f2cc81427793ee042c060928d068625041278471029a63cc1f0424f9a3a46fa085c2bb1e8a0d0a04ec0652c42327c00d89f71322093411d8017005a09f42f398951b62126c17e83050216391c2a9878132b60d0c4a08dc5049e09dc0f0809c8f031954c7c85bb005a023c3fc83db0f020e741ff8a3d09051e066a98405005a1e042b4905a8eff0c148dd89848e1b301457e88c118751a06157877e8cd33b7c5258e748c635f948ef411b80ba046a2fbd37510e61e540ea92f1044a5982086c61d021900363f1964f0c5200343db45b79ba238fc15181b72d5a36e2273c6311c71135e79086bd278d08261218cc11939017e104805f15591356aa192f91a45133e7ba924c888f1d9c47743b78ace4dc42e087c100121e34210942485c70b8c1db8e0885c70ee41e290ee82cb0cacbb240e998223024607939f14f500b601680652a6a45bc46882e302ca008c22398f9081252ecb109535005a45bc46882e302ca008c22398f9081252ec32a8065105e007400b862d132a13342b480e8888f0194a9a802d22de23441718165105e008c441801d002a005c223893512f22384c1b862d099a1d846a1904104261f6a266c9753275111e4c288b885c701941ea8f991ff216ecada969b315505960168065002e54d48b788d102ca17747fc85bb2b6a59ac4418409120a52ec13081df0ece191c2db84d682cb0594a9a802d11a245bc2a3966b0caa14e4820801700f601dc22381331ce260dc58782130fb64e845b2854320210596a9a802d208245bc00b82e327421f6c266898d1aa60592266c02d2a6a63e4468916f2cd6410400b844702c90b8ea9a8a65005a41041d988d122de0b8c2c181c52976135429983490486133cc7c915508121014c8080f9097613343f48f4b0bea01e4642917a899f071402d953511a245bc00b83051a2a238409a8019161e64ea171d22b005a54d4468916f002e63e4b3582e3088f01ec73887e885c754d401687db02cb084cc1b40599d3220ac880402d80b2133c01691550afe15a4993813504fa0b8a016c059099e45542bf85bb00ee15a4b9d98f90caa00b462f8065002e0594a5d8fbb220a03a4492927d258a09840e08dc925aa0d94183927f2a4d059602c856900ca005c0168c5f099e63e448685bb0c8a01ac2c7844709ce09f40b244e798c21c342fb82f10eaa1a0435688b511323e3c0ea84e68bef03b462e416582ca4502273cc5714063172267c0590ad200b462f8065002e54d4035858f0d3a1b0433786610bee03a426786610cce19bc35b86bd0d8215a400b9535263204d4171901d0b06016c0e282431a8624547a086f30dda1444bcb44cf888e0bac88f9141225e3f3c02083b508b2122489f847324f6062a223c44714e103a64ff8fba80b3016409280e8888f2f3c0768bca82db17ac93040e980ca0164074830704c254d4184816d048e0bf419e833f06be133a0b6c7e9067e3922074c02d00b2149c15f8d61002e54d419e832b067e61042419013327654dc048802b00b601dc6a785ba80b300b462f806500b205b407494bb2c4110ae2f8842a81d305345c8953500ca5b4c0a780e9090505b602c802d2a6a01942c7814d029e121424184e902da5b4c074d01312ee49ec1ae92db0fcd01660168c5f00ca005ca9a806b0b1e17dc1508f4b2026040c02c80e900fe25d406b844709ca07442738a9918ce316cbe4939925e1139e3ad851518b203b454b44e589324944272846d09cd17de00b806b172e298c0768b91297627fc2258b250bd210ae055866881db02b42f7866881d300b400b953500b2375c08f81d900fe241c0118d611a1a04cc32a8f5480b301dc02d8059003a00b462f80650bba16ec4828d4b0856617c14482a1172e298c5c28b93325e2e42016ca1900f600b42dd80432a6a358429385f7136a257c0748b851c9612c45c9868d12a204dcbdb848481d3286403d85bb136a61546a58043005a257c2fb8ff9002a004c0329535057e288c3b38261067a08ec6b89917171a03a451784bb1b223a44aa280ed25c6428a4dac07b0b761af42db89b5002e286403d8ff90ad25d242dd86bd309612bc65b8a75005a177402180150512062c5c98b850962392a2fbca19008601ec01685bb0bba0054a9a86670ec21b24c2a868f143a0cb414485f694330b9c03d802d9c9e16ec915869d0bba010c016801514323cfc78098891a320a247b989471e6928662dd922b2a6a397488f904d170e15a450c914130963c7c5a44e5d8b76261450cc5bb2456177402180db2376286468c85691ac25d241254a1980860054032806b170e6224b7282892da62862727c5bb0086036c9d08cb7060a15a48114e4b82ca) (ReplayFast.packedGroup 6 0x41a4831903b1f262664833413b813a11ec00b80b50ad2137464486bd0d6e04ec2c18cb71a0e094415b813c827702d4bef410d8d6e539a075c0b501d607d4bef40eb813a019405a856901b61374ada810d01d6015447084d3005903ae05a809d0ad2137408680652b6a036c00b989d0b762434075410d80ca617c505844a81d715a42dc857f1472627405a84d3081245bc41e813b22810276075847b01d607b438a8711147e027400b80b522aa186c08685d31b4a04fa0f6c09d01d606d62b4812526be07b433b409d8d6e1af42d885a901d6005c0da802d013a11ec1ed8473215a349a0dac6b70d7a16a40758017122a11e423d8b57085103ae05a815701d616c401686b70d7a16a41eb8017122a2d5c21640eb816a055c03d83d507ae01dc1d98569036a169c075825b016a09f40ec82872dfa245c235843311a22f4420e80d6850f096c13e81d90ad2334c05a8d610c36092c00b861d1e422d440ab856905ba346c34d8d5d118a1bb49b6828f085a45bc6cb8a290a22236213ec61b002e187479080b50a4e35846868cc11a52346c04841b5816a35840328569264e5cec510833b06664d7a05ac27d057602d20d6c7570d5a4ca429040b59346096c360830d026a005c2b48d510b4e02d4ab0810c816b15a412d86c1061a04d46a880b5002e23a438c85a71bca33fc16b85bf08f6053437c83b30c1609640da40b58e3215a412d86c1061a04d46a893c3035a096c360830d026a02d40a981cb25fa482c360858f0c8a0b9c38c856904b60c3409a8d510b4e005c4748cff0cf20d5c40688b115f20b5c6f292ff0b7e1be41d9860b036a11bc2718a35289906d695381b5242106b612d86c1061a04d405a92ff0e3215a46a885a7002e23a467f82d71bca16fc0d686f90766182c90593e5050e4a9c0da80650d825f8c9088f5b27020f442378423013246a453f42879b4239d410a8e86816b096c360830d0e3215a409a8d510b4e005c4748cff05ae37940d680b50ec60b9c322807707ae053c03d847f050e1e140dd994706460d9c21983e50682234406b8cc305c22ddc7ad8cfa85c3035c5848357146a21945fa428797b2118c8914033806634f213bc5611d41093e0e981cf149906c605681b083c31c944ab41b18bde4ab49f841799b6a0a5c6fe409d96ae2452033c179013a1fdcb6b833b0ad60d04032826100ce20cc2d68a390dd2015c466879c813b0cfc0bc833b0ad614e429b81eb0362263418682d703c209144a0824f090a160c07a85e7029631d404e424f83d6263418682030f1612120f0c24502f20cec19f81eb0a7214dc0d8898d061a0b5c4a0856b086506c60bc81b104a209142a680670dd205e416b8941067615ac1a088d108661e720d8c33f02f20cec2b5830d24361aec4828245128232620bcc33b02f216b41fd83310a720cfc0f0960902f216b41d981b10df2093c11d856b1f9e22aca20840f218a44ac01686b0849f078429c8331067e582415041e182f216b40ab93e5005905e60d8833b0ad60d040bc8763025a60dca2189ad0f3905e62dd876102f213a40d8833b0ad6019cc1b850b1add06c619d833f066206c42d6806504c208ec0f585390a6e26345df856b03c252ec1ea81572c122b1c3978737049e1bc482093d71e61093eb43821f106907860f585390a6e26342d6856b03c2404c14541e180ca2efc56382a1264a04ac27482f916fe297c2fb8b788363019c19d833f0662160c8d081b1324a09140f098ef05422d9a0f0cce529cd06c629c8761174a4c34363801d06620a2a033c3b3025a28b42c1812d076616ec3b0806700ca56d401693f527420c144e5842d137a649c81e4067876604b42dd876112064fac90d80670b0e350c375833f32ce16ea096c3b3002a160c12896d727ea06c4096932e83630054128930d002e3d9a02bcba51bd2006c2694015802e0ecc30d81e1002a093c02b85ab0b4a240402a88e50e8204fc2e984271235015e1d9861b002a09dc2b59443050e097409f95b5313a093c00b81e10ec626b423e8483081625040a4891f0f1604940d880571d721a6a143c01504ee0ecc30d825d002e0784127989d0ad6510c09f882f2b6a1d8c4d6840b08ce45bcb7e82870e6e1c4c256814909090a1e23381370e3613a4236832d02aa3d2c1b0841284ef0ecc00a87631e261c4c13b843301b65f7a13bc3b30ec63c4c38986e90dd6186c12780150766250c12e813f090a56d441780430292047c143424f8ec615a476780171202238200ac277049e186c1d9835d002a140430d80171a761d8c1d9824f04ee0d7400a87131e2615ac4a081e105c20d6434c833f2c810d6612e83b30906119c00e882f0a890b8630d80171a761d8c1d987131e2615ac4a0857f06ba62740a682b908da240c8fc814b30ba59ac6c24015802e34ec0f087630d9e1c6c99286e9002a121434082b913e10056c4e87930e6a15acc768481002a12bc23342778766186c00b8d3b0ec615a4767424f8766510c769861b002e34ec3b183b3288615ac78986eb0a161cdcc4e835d049e0cfc24092cd13e1093e34082b90889065e0cb82e083c315042a38539109a55ea0bcd3250d9105be130823b2132456475792e31fa905a627c94ae81d304dc98540c18e3a1c9430b40138036008c94689f700260194060809d037618f405d858304c2083c73b97648183)))) (q (q (ReplayFast.packedGroup 6 0x42d48f68edb05f655b4a00400da54215c416081e301b60abc68890a10cc65b4c0f9812b0f721f043de878d1112031c0888275011617140068ede84eb42d485c86a3216104468f78f7123d64d648f0408b8fc609d40f185c51c46003421191db08d247a2027c04b2416013cb6b808b1b723c047918f57043e088c0288f3f1ede08dc04e8f711cc63cd4b698f7326e202143dc87bd15ee22247b484690dc9022e905832d1ba23eac0ab96d71fe201441b581e703ea08dc8068e751f7a021407287770ee2003c3ba82e10f3e20943c4808b20160274b69921c8117223c41b85c506d6079cad885550ae64e8c08887b50fbe106c04595410c5e201cbdc98ea865b0cb41ac823707a10d6689b809d06b10f4619696d724160e3404e83d1052e380411190fe87a3027421393212dae0f5c3e087bd0f1a222406380e507a10f5e9b8926b23d50f46042809d07a238ec71e926b07ae1ee2213d0b5044637d21ebc085013a0f4471d8e2906d615ccaac862f08de38d21e8c1e3044654f48d5438d83c6482c8f78e3f217246b476f91032da602141b580512a964dc2196d20b05460cb40ab889b0f821ef43d0878d1112031c0729638818f440402c90871d323384aad860b018d0cb611b81568623186c30e84f2846f0d7415682cf2c7e4c340fdd80d316e2612027c04f02270e346dc404f87a2012cbef8a3b254e513c04e920b002e044c14796d324e60c44151855d1ba23eac7c985c5010a013c11b92cd07ae0dbc07395d703f60b8211bce831309044ebef944f0d3a4a9c1ae809d2416005c21382371f56403c73a855d00624014209832d0612044a196c30f1d061f44063c0c72c41044e0189005259a3ef41969513022508de331821503e640c48388e870f72171404288c92a1248c497a903b0c4208da213cdf51ba238fc6d085c5010a4dc446495090f724bd47008621246208de06f82ad2c5a08da1e8c04b2fbe513c04e98ed06ce182c1e897e287af401410a906687a34a9c90583d1071a109c10a96f907ad109e7d5900f1fe239d46e38f930aba333c80284130a7610762348d048827108c234900887af5f4c3318215206241c48318e870f06388a1e8d20b1b7237d46e88e3f0b8a22ec1518e3504ee11a4273438d9e020854788436780ca58821b0cd81228d0d668078e3f043e4522196cf011ca63ef2188d223201d0abe6f38e4284bf0b3ca7b420ba1fe085c81d40afa9ee01942bd82608097428c8c1820b1c3e02bc0258fe11d76548c91887b926e2053488f8221053e460404e918484173aec7f080af0096548c91887b9044608549b8918120b2087c147809d0b06447c87280f3059e1cf4105835d1dcd02be7a482af2302097c0578e1e855f012c7f0809d230a0abc44d425f9e920c447f0804b06ba053c75d952324621ee444d9371230a097c1478297013a436cc08831d063658fc35f874286233f847a4803d0096158488f829d03e60abe3dc92312a463aea025cebb1fc2012c8c2809d23020abc110911e855f012c187825fa30a02748c080851fc20d7412f823b2d3e1f543c682231c3e60440a6834900b6090c7a489f70fd20abc0ca810a84bf461415d809d230202147f080390ac2097c7a4831124b25b5c86d9165052e0dac2b981f30f721f04aac878d0c5e0abc235917a86230274c0842af9fc200e48bf88d124ad097e0a68e1f230a02748c080af84463f82025c30f015e3d2402590db04be0abca4a82cf029a484212fc04b21b602bc7a48fe1061e447c14f92e3047603cc159828b292a14e431d863f25260c4451c825f196d0c467f08211a23e08848c0404b815e3d240428fe100720c3c2e2856103c60a64188862903e64b8c3dc87bd0f8608ec3f188892ada45fc1ac911f065a480c8bd87b515ee1de413a85710096084482c435983363f842b081f30f7e22446a082b906ba0d0c8be86f90aae09dc32b85f10eaa1382196cfe1053202bc7a480390ac207cc3de88892ada11b48bf40af9fc20a8c971832d06c208ec1878359015e0d9c4a790da86cf4b34156911f0d4e45f2057cfe111361efc44882a30a5206047f0889b0f7e1fec151830f0df20d0c464830f21b602bca9b82ad05820bec88f43619fc222ec8bd43599fc2226c3dc87e306ba0d8c1b0833b0666447c1ac8d6922f50d667f082a3259a436c072964f05820b0c82c84431c050cb67f082a3160a226a170c08528c65a7a16fca6b293a4dd215bce11225e3aa44d4914308ee11a479f8531227d065e0cb82de850f23d47ec427d853a0a4479e41ed871a3e320dac33b029a010c032882f30b201fc02d811f03da06d403f805b105e0984b348c9e83db019400b82611096327a0dac50b08f211dc01686cb25e63324386417f905e2c64ada817e827b5ffc890413b91f239b2086c5db275503ae37498de813b027405a856901d616042dc810d02ae11ec09f856901d60274888410d8b02317c02a8cee81d7027405a8569021a055c0758bab196d03ae05a810d02ae036c075905920d23a1c831904d1f263c442b383b5053a2e540c4936120d611ac833410d827604f404e847b016a0434644413d813a11ec07580b50ad2010c03f805b0fb629d482c906920c641347c99213076a4f6c148903a8277027423d80eb00ca15a409d8043029213740da807f1632238435e86b700b62f14732847320b2) (q (ReplayFast.packedGroup 6 0xb6c1a6831104c1002e10f90071f56401473a86a70c4e23ec23b900880130e143d5400581ca0b82000c00b0476000c025800907a6036c0128f011fe2402c1b585730062014c7d58065200e00040b78051201a3ef46c1900f2ab224c2000cf0107a63fc406d900b0ae6011402d807f0766401c7e786a90002401400287a1114e11bc80786cb09a214a4234833d070a528c8044005808a016c03f83b3200e036c8058fcf0d520f4c7808ff10ae60004802841d000900062448ed110b2218441187a300020e62029c04b0016002406d80251c863e4c803804b01b6402c1e98ff107763c04022814f00a63ef4156805880a7012c1e98ff100a607941b58f010476039480692a1018d00c606d802520160f4c7f88f01008a0a3c0188e431f26401c1dd814f00b23ef4b6987a508de401202cc059200a024607f92cd24f626447654059999e228c244900f104e15b4669885d0d3a12e2018c23b0006011402d807f006215b4032828f01b6014423a818b0a4e402407d80f719a62ebc04d40319e96283cb69402581b608ec001803100ca0164012809102de0144b694091a1c63bcc15180ae804b00c402c8025012102be23a90e88123036c11d889f01b62594971825e804b019406d823b000605bc04880af0476000c032816f01b6009407280e710a1009601e9639004a1e7c8f587bf0ac207ca048d1e51eda33dc87e40598062019402280db0476000c08490e31ee20d24121805b123205bc79187e9120e016404896d2821300c403280db0476000c08e810905465b4c0b790e8821300c408e8663007a019411d800303ce05bc0f987c10f4258e408480e5220104263d0803d2c7204240728e9883cf047433183d301b62594874981f0e0600f40f987b90f7e208c44891990a5214bc296867b0c4a1a8c35082771ae646ac836923700a617bc25a411d823a00c20b7ca0f123104760b7806501b60d740288965023a082c07292f5113d04760a782bb0ada0194022811c82df15b4032804501b60a3c14b835d029e0144105811d8c6e03dc66996cb175e2c6404dc46f09d20e140628d468123019402881470ada011404886b90496334c23784a481230d742748f45021611bca74809a80a3051c1ae80450476000c1a4824300b624643f489f709362484085404f98d23cfa018c0db1c8600c4022805b07a601fc032823b000609441268051009e04cc23a930501220a3c237904f070a1304083d1e50442450a048c09108de115c04dc3850981013e721856d16ca149c032823b19a611bc33b818b067a11d41c2804f0122463463482211e3a062476d409182de08848f2404f8476000c1608205217a13040274051808a016c03f852707a60cfc1a080f70e321c4438a818b1a1e11bc1c282c124862b0c027d0fd23ba46a433991d48063011406d8e4300b63d2c03f86cb25e604ac0c1891107a646c429382430476000c01880ff259e00ac1c3809108060b1410297088063117411086968013002c11d804b001244dc04e8f4b00620d84b43821f231500c689b97df047600c41288a2c806344dc04e88348013002c11d804b0012013c04e8031020e4012018c04f013a403c6e8900d1e02482c11d836f01ce047401898ed1fe2014404d82ad2592031a04dcdd1013a403c018809b03cd00c6806855d0d3a00c20f3cfbd013a403cb2082c12515026e04e809b201d0476027809d201e3c0414796d30137026c1288f930d4a5f8c7f88dc7199d031e7d582e11ce9026e1ae8c8a809f3744905823b289e013c7d581e7201a3c0473a969f010a1f543c680c7200a0dbc073877b00da014404d8ff11a0a4b1c23a96d2818f0a3c64a8d30809f513c7d581e7201a3c04905823b1cea5a7c04287d5009e401406380df01ca3ef474d810788d23712063c7a1083a041a027c7a106de039c000877a8013002c0258009018e513c122823b009d031e6dc82231edd013e2138111289e031c0278e3f0ada5a1c1478297023a3802027c111289e088c8f6856d009e0a3c14b90ff023b0b3c6698ee3155d04469ea91ea818f0a8c027d2e326410026005823b009602740048113254e25bc02782151c7e0a8cb43404fa0e20a8c9718e868013160c122856b0476000c1289327196e1a9436189790dde013c04e856b264e1a7490585492da602bc331920b03e61f043d087b92462031c8809087243a17140048234818f5b4c057920b128e0e32057cf231ee201669718e62809f0b3c7b095ac801b01648808ce1210d002e025804f008a003478080c729ee016c057807f0af64a841c280db201640342aa8e7504ba016c10790070c1653dc7d583d31fe2002c08e853b046e0bf40c082ff1a09002e21184132012401423a800b201d031e00680db1f56079c1e98ff1201615cc1b58f011c863e4c029900d254239d403285550b8a0214b10860b018e11d480784692bae4012006c0db001a2594088825fa16a085c818411181b6003472180652c42182c44f90e3007a158404590e908ea031e44f8ef30d3e108c29d408b8b8a021403296210c1600f41ae82a3113609dc3dc87c10f7a5d4c37c92310f421e3444480e511d60014063830f03020ab41a1400d808a036c1a494f727ea016c05782c10a6a15c42c5807f0c160ecc20c98b72542003412f8cd325e63d2c33181f30f7e1ef43dd87fb11121dcc2d1914523d6) (ReplayFast.packedGroup 6 0x49cc1588edb069a3a6450f82e5002a3212172c0251d520d3474c82ad0006000473a837914ca182c76b8645029a49cc1588edb00aa398c1ae82e520ee321445d96ef0fd20ecc76a840f25560234c4e969a869b000c0008e7506f229943058ed70c8a0094754814d24e60ac476d80551cc60d7400b8ca5037e039416083b5025a28cc1868ec7081e4aac468833d00ba1332158c6a307821492012ce7505ce000c1108edb19f209440e240039cea00946d0821f000601941584025804a3b7c73a834d06d60a7c0a68ea886d70d34021836b00fe016c73a814d19f10dae73a839500010d360128e75000249cc1ca80031cea0194130857b29ee227cb728cf8804b019401280031cea09841968edb016a071467c432d9cea088430442b1ac423aa2001c32d000600961ac8da08007000473a80251cc63b5c0018ec7076a324c74c832d0c6e0de41a68ea9016a0ac41ec889f2b520d86032882e869b0cb473a822106990cb60008e751dae000c76383b5004a398c6428ede804b000c196800106f200941ac8da10086016c03f809d07b10d6673a806b043e4c8405a8ea8804b3b5c00080031d8e0ed473a83791dbe0d846d0835907b64c84b76802486c3000473a8ed700063b1c1da8edf029a3aa414f9440865b39d4743821519f205346d04003865a000c1accea91cea087c6d04003865a3aa473a800304423b6a001c32d1d5208ec0018e7500021604ade802d07aa1124303840f07e6135c3d98ede865b3b5c1ac8361029a398c19683d50b750cb60008e751db60f04649832d1d310d861ac8ed7000236841e18e75042a3a1c2c692c726424554334944086b30d6405a83052436227a1acc69d1dae000473a856706f2299476f83591b420c24182814d1cc649cca9488c91daa49ec74c435980021a7473a83c3042a09ec74392c71d310096000827b042a3a640128e86869b027476d432d9db6227c11092c71d510b9676c84331dba23443818b9a85ab04ac3a296ce831b0264a22401b80360b9c44540e78bda4ac200dc23b00062f1c173806b01ce080c0c68ca100ca006c1728c0514f2300c5fe82d5273d0b96032801b05ca31440e9835b10221e5c9788db6831b2f1c0c69469178e0b9c0738065031a56d41018119194e0bee5e382e72e22006c926844f05f6300c5718c0132562f7a17dd401067e33b20c6c60701862f1c17388db0895039e00d85bb1cf5015e33f81d5013213e48e480d3044a02940d381a90d5611340c6849d07ca039c6fd842480370d345e391a1002e0b9c20b85690ad6012c00d932b05f60acc1968d8c80372f1c17391a104a2005c20b989d003615a416d895a803715ac2b4833d252628e45d28067003637a402b840922de35c21a6cbc7234209741738ded067e4a4c56391372b6a016c48c811900960bec19e82b51ae20cb6c809041190a17d217dd1a100960a3c20793db0c16273c7d585c514ca1782172c2f915210b560e681d315c50b260798c6a856f29b42768a66855f0a24885911a8347291c53c8a9303462a3213bcee30e3509d65318b8500e2298c5858b7684ab1594572405fa976017a11bce57052e358a105d0f91edd07ee0ec89511b0907e6623845b059107ae1098dee83cf39d48068423201107961e98ff0831741d4803416f86f2000208ec37925a2157c2ac809d23d5042604e8ede820f00ecb1240f5adae390a077d7c31771031e0e4819325220b92057c5df078622a204dc75915d501a677d88b31b35018ebdf861280b33cdc29095db10e617bc44c8c1d12ba3022029d77f186101468108e7908423f9a019ce7d04463bba018c1f91ffd004e4c889070391002e39082a08013047c487400180960004004800b0ad611c4009801700621aec019811f00ca011415c803100a2011cb108115193d014635d835d1d0625341a14045816a1ce430d86431e9a5882019c6bb0d860ae40798065062213ccb10824705721fe4182976080630ae42b580db008e63b4032803101e6331c188973b193e5882018c2b906ba051408f804713e21cbc39b8c632eca0d0c0dd80688027002415c8471001602d42b581eb0b06004c723932f04aa0b3c16b88d70bce160c0f582b901ea052c30e835d1472064c474892e8027002c00485e70b0607ac15c80b50ad61b0c35d80f506ba064c0a58305261a11dc1228741125d002e005814d0011002e004944f05720d74005801303f60c32009c009289e002cb6b8025057211c41ae80171d2e019408f83052c4218c41f08e7708ee289c82794c72685002e004944f06ba0ae400b824300160b541018193008e052c3fc80ef005611ec04780128017002411d82b908e20d74186869d253611ec23b800b1b8a4d0c3138111084e23ec9904025857208dc167824311a9002e80791ed044638fa004c009226e011c721805b00fe047c0a48025037603d41218d210a82162c15794bd2c1211c423d84770d960e14a74800a804b002489b80471c86016c03f811f002e2c3c484847b08ee1b2c1c2800ba5e628d40839008801311c406d97df06c20d642b58025047609442ad86a51c8e002c8a082b70011002e0058dd1053e5a1a012c0db2fbe0d841ac856b013a2e9498696d700c6009415098ef1aca328c2df860b0062002c6e88e371b42380435389488063036c7e78e1122820adc0194025974a007498682b300ca))) (q (ReplayFast.packedGroup 6 0xe1e0328a8286df0194534436b80ca2a421b2c06514ad0d660328a62869b0194521432d80ca2a8a188c06514dd0c1e0328a448603019452742fb80ca29ca172c06515410b8e0328a5485a7019453f42b180ca2a12146c065150d0a2e0328a668513019454f428780ca2a0213eccaf052e06da130c09d0d99097e65b8067813a019a0f5c55f00d104f66f0809d027a38640f58dda827b600409e425d962209f4143425b8956340a0fcc00d0b7507961b4937f1df506fe8b0829921a906de17190e121b20efc6fe413f8cce56ea090c4ff10ed044e05281a92ae50426090835703a62a4207ac1df01171a34256405581162bec02a833b064a0ccc6298bef0f4e2e2a045c33900ab015462580f518a613b404540f5980601541a0983d2801022ea008c0280f30264001405580aa01e4601808b18a603d419c8afa81eb27e44fe89db064a2fba045c0790676300a03cc05503aa1d7c1ad881110ea01e462994a713be2bec3eb8c3880f30d0400b940109d25f0c57d88c1187203ac79c8759085e0e241c583f703f101560328a8e806700cc6d4404d810a10842af804d119d00e60e98062804f417c10b919a804b0194012804302922c6418d95b50086126402d81490286053441782b31a4a377a012c065105e012c207800d004a18dcc098027016a3e6c74d97ed05a60c04509926704c20c3c40b823b246200e480698b11f5500e64b298b104bd009e0258025302618dc032882f081e0274bf69267102e48c40138fcf2a8a0a3c1458003061e451ca919092804f0194012840f009620bc01380031cbe4034b148faa804f5514110829d013a3dba012c065105e103c00680270b76177401289050b29009600685bb00ca012c7cc805d1c264b44001886931560c7c40b8261246208ec012828f1e9600d6182927a804b5514012900c804f012c20784830e3e25dc24293850a1a13fc01a84a1004e00e436592f3095a408c7a581df044204ac08482fa80730194417804b001a0b9c216981b007201541828461075a0f045864055855a0a2201cc365060e0c0421b403580ca20bca49800706560a32013cf6f23da5bbc805400d801a015400083792082374401a900d0c16079200ac1bf1f790036000800300720154128860b06f20034a2781112dae10846648078801b00540068026802b009c00a837900aa0944001808b08425bbc30196d70225022e6e196d7254d009e04e837900aa09440018e3f004e5e7cb6b9220802b015400180150116027471f8eb7004d022e1bc808a802b0de400a808b80aa000c92280390c16044421080798bc21714213401586f201e42d8801480f30de402a8003001a01e42108d3e80f355141bc864500f2003404583b32af60a6409f80f5042a40ea07ac28f01ea5ab209fc28f00aa06dc2db80f581e60b4c188408b80aa0944b6b8902801b01e42b3800300720154128860b01160dfc9ed881b0532222407a930d059e003207ad2a724ca25ba045c07906f20154001842125564a9c468840f04a237a43fb8533147101e61bc813f00ab0974045809d00aa036c02580f5076655ec03c825b029a010c0a48c5f16323644aa2828f2d962c9a12dc0790116036c532804b04b6182caa281e52019096e045825d01ea0ecc417809d051e3d2cb69873d198e28e203cc25d011603d41d98055313a56d406d8a6500960274001840f31f6108495588d132021024b4d840b0bf6617c8ec84bb008617d4151807881eb022c06d809d01ea096c17282b132020a8c0a685f485cb022c07a80db2882012a158c08b01b6012c04e92d114ca0dfc40d88890c160ac48f7926521710ac604580db009602749688a6506fe206c444825b01ea0a8c0a6860b1ee209d69328f2284b7022c06d8a650096182c12d9147306e17842e2909284b703d404580db009609440e2825b053e4f6c1098ebc84b703d40458251038a0274109907081eb022c06d804b013a4b443058003201a410477d881b111249947d5408b8c16000c07a814d2542022c8068001084207966f88faa8213401c0c583bb03c9022e04580f5029a09440848f7123c200044b283c129ee0b3c6499100821303d40a692a10c16083c0848df10001083e00184210001042604580f504b60944858814d1e460974000825f078232141a494f727ea016c10790b9316e0bf4850408ba3d6022c2e290b4811742d480591eb01ea05347b792a104a2182c001808b2af20002045d1eb31fe108c04591e508ea47b207ac00104a204241bc80f519910426001810900020de4c7d98ff044260da084c60b0006042401d800082130004bf7837f10362224084926523d64034110914682133eac85a82212125009e30591ef1c7e3e4485c4025ad3e3eaa00ac2510eca015404e825d002e005409f82e70d76186c1ae894d1d0600948b7842d061231e4013827500125b4a012c055027e005c35d8a391d06253430d87650ba2239401282b916d100960048b68802b0c1402a813e8007005476f80031cea00040128da11dae042476d8e77113e088419683c106923aa4557814d057658fc7318c931d31042600a8108804b00541ac8ede802b000c73a8645002a0094147829f24e619a475480f3198e0c449904025802a368400080250f82207ca8f8ed6804b0004ac88e74802b3b5c32280030c1600041bc8a651cea0094754814d1cc6) (q (ReplayFast.packedGroup 6 0x56740f042c38072163c2cf813f8cce599c09f8a15181d00e61a080ef060a0b9c33387610df21d64161854b264a1c6cb3486c50da21bac2c78e4106ae20243fe881110ea20343e580390b6618144b983272d5612c4706861d0b762af45ea8bd3236e24122ddc5bb17ed18765988abd166d18161ab88110f2e21d440687cb00e208b443380d503ea02941258e0d16b116ce30293790b6518161ab881110ea20343e58973064e38345ce8b290b7701c41b6c207045900e672096ab0962187401c8605158a2b042dd8973120a46dc55f403986ae20243fe88110f2e21d440687cb15a62b4401c80711422094c068836d045d18765708adf12e60c9c4828add236e2a9a302c35710121ff4a4c8265162a5b44394885a8a9713a4a0042c38cce04b4add40ef8a9601ac33387610d921a24347816f02ae5ab403586670ec21b2434789bd07661994025890307864fac8a08f6521f641a416180ee8a97199c3b086c90d1e1b2c0968d4b0df205bc332935d005a3804708804b1c7e38f431482950cba000a265c95307f50fb672086d10dd2152c27781632636256420b895516de01c428e81911ca221b443788730132024c04a87fd10c64adc3ca8ecd0996063c06a92f101ca17341f680a928c1152e145854b16f906360e6818c81eb0c2c07a45c9801a0fea080c531020116ee3ff834c8a6714e429940b191fa02c22d8c0f319b515ce1478cac8ad3053467a443d926610f2296c53916c9118615687e6876f22bc454429b8b9255ea09cc29b1ca504c62b4857281b70cf418c8131016a0c341db807700f60f5406d8551027263e41fd802d297602ec4b843b786324c5418643198262076408f83050b6205bc4c2801116960c64c6e89530ce90c6605a80db13d604e40164131801a02d408f813082e3047c1d9800d02e202d4098c16f0bba009497f98dd02623d5216ac5310e8905c61d9800d07f60b540ec811f03020d040b8830502de0c6494a818b00060004c0f90e3076e0f048f543198766018466442d5867a003408f82d502de0ecc173924500960d84230832f07821c8c24b820a85ab0ecc08f816f05aa012c67d83c104150c5e303860518e50b561978305067a076408f8ec5050a0d849fb426d823e26020b8c33d061a0034173899b05aa075c0b887e5190230c419689a510b601c4c408b630bd208e40cec0a503ea092a0b8c1d703b205c41d68c2d056261b40388c87168a306c4a980c303ea330411681730f9a2b3c614417183ae04ac0ec811f26e6234c408880909d213b43cb87fd130206749db806b02ba05c463d8289146e219ca3b8bf90b3e216c8e38b55062e0c642f685d704da4ac216ac33d001a0b9c2d096af05aa30bc31a828c85ab12dcb57899b0a5a534c0ea88712f460b52296c4170b7650b2138c26504e1118623091de88831104296461b9eb25cda305c36309e518261b18603848a31aa057c6f1015e34022fdc20507f50dc61b8987c8bef4a042f3c1a7295d017e90d805e82b7056c0f78fc884c31d9c13045d1a0aa26c22ddc4e9276e136a0c3c64f116e231c0c393088b2b05bc1ef4563810e13b478483ee88b31d1c7de4025813a005606d800d005a009400a828f2da6001e003871e804b009400683d52b7a1dfc2dd401581b6012c01292d1001a00b4207981324ce205c4119545201e3c046c88ff1002a116424392791f25005606d804b001a00b47808d910e3e0054807445981b6012c50f93a11f7a0b04652402581b6012c7a5800d005a103caa280db0096158cc098f4b001a00b4207858f201e3c048038c7d004a1a9c06f931d08b2188424385948ac70034016840f01b6408a012c6a73026158c322800d005a103c1bc95450766003401680251b05158e2b1800d0cb6229c40f9267081e00b4a84900a8b73003471c802d23c916de4e08fa28b5b3e0c10b8f1a8b570bdc2ce83af0e521d322d3c5ef2f95169612283fa84b7088c6de4017802e096a084c017262101960328108856f019415b41a380ca068a127c065049d05fe032817e8027005c009404580ca01122d1c0171c61111e00b844689cb005c27241d780ca075a2c9c0171b29056600b81588b07005c6bd457f802e285a080c065020102f600b80bc8ae7005c580457180ca21222b5c01712e9159e00b89208acb005c32c456180ca332a2adc01719d1155e00b8f248aa3005c7a0454d802e18b224dc0170935152600b8ce68a8b019454543a7802e0e9a039c01700e5136e03284da8a77019491e453780ca3812299c017199914c603292fa8a5b005c63f4457802e115a294c0171971149603292c2888b005c22244e7802e340a271c01723791386032912689bb005c6f244d7802e337a269c0171a75134603295b481c7005c07144cd802e1bba25ac017109912be00b898c895b005c4c944ab802e24a200cc0170031129600b89148943005c4844117802e045a24ec017120d1206032985888ef0194c2f4469802e4d02233c01711b9117600b878a8887005ca414437802e191a217c0170b2510a600b8550884f0194478442580ca23b220ec06514b910660328a6c882f019452f441380ca2982205c06514b500ae00b802a8813019453b42c5802e0b12201c06514810f5e0328a5087a3019452c43bb80ca294a1ccc06514f90e560328a78871b0194549438b80ca2a221c4c0651539) (ReplayFast.packedGroup 6 0x38da06fccb517f630440388bd701be02ac66240df996a2fec25b971310e61e540ea80d501562cf43ab960f1812303cc469958817b07f4058cf3708021d647ad8137073a2672046c23b0b91015e2e48c0f001e2fec016805700d632d40ea94bb08920e3c1f29959182204b460983d30b3e0004a5f818b096255146058723016262ac2278dfe801f0ecc607805700d632d44dd89bf011a149c05e81090a9a037c06b813f244e1a4404a80930152003c410837d0001023603d8077181e01ac65a814701de051c0a78c0f0eb601ac65a81d5137626fc06b808d01be099413587e91a2605d4606840117c264b49138691134e1b8404a8093015255f4728408d811a01ec607810901f21fa44c885c881f301ac65a817b08021a444d380ad167a1124604408d981e32d41f280f904d60424047808d0fd109ae06b8147029e303c3ad806b04ca1fa46898175181a3f7c5f04265996a02940dd8691027f13a479b937d080103e60a3807b00ee01ac077c49b014a1a442748250817b01ec03b802d181e015c0358cb503aa35842e4800106f20f641c7947b181211248dd855101ae1d6c1f283ff181a255c36a86e118260cc45f0405780d632d40ea8149029a050c0068c0f0eb6045405e810900ae03e4b0797071812505c2248b3c817b00b4607804300d632d40ea8bfb00020de4664838f00ba51eccac8c091822651405e4057823e035c0218103181e00b43ad80ef00ee045402b8f5b260a1b2c23c847308ae17ca077c02d00862fec24098230001015e0168c0f00d6042407c8057182262ac23986ca80af32d40ea859d273e10ac6049317167900e601c813f09d2105c0778ab900ae00345bf80ad04ca2ddc04c875b295d09961d98385027e03bc55c800d16fe105c02b84ff16fa142c5c186d53236113c27485ef039a02b43ad9695071e0b7c1f4816312aa245c5bd839308a2122424a8d87196635242eb81e4827f04fc01c838504ca2e0cbe680ef157209ac2778b7d00ae00e41328b8300be04ac09f8385001a2dfc20b83e507ee37ac2598b7b26760782135c13f007200345bf8057082e099e08982de84cb04fc01c838501de2ae402b8417001a2dfc27d93d905bd00e620b80ef157207340068b7f00ae17bc0568b7500722e0c27d979d2cc20efc348413f81de2ae420b8b770132015c0068b7f015a1d6c0b4411387ca503a02fc4ab1c1d015e5bc80570b92017c0778ab880bf1a74006805f2975040627c80990bce45d202bcb7900ae2dd4089800d0201044e095800d16fe105c59185f101de2ae40e689c880af09945bc805716f660745df405781de2ae409585c90186181c33f83b3001a2dfc20b898f096621c4436887310aa218c44c91f7075e17ac02b8b7724321124089800116fa0f941b893e91245015e0068b7f082e263c439879510de20e495b887110aa12cc04c813f00ad09965bc8267001a2dfc095841701de2ae40e6826b09662dec1ce8137122e26742278b7d09de646c39282650986576a135c41701de2ae40e6812b001a2dfc13581ddab9e5c1c39481dc84d700342ce8b7e84cf04ac5ba800d05aa2dfa132c00d15722df40b1841716ee13e404c93b916fd03be0778b750a6209442878b83127e14345be8b77298600345bf4251823e26bc68f856903f903be20b807101de05c42ff40ef81de094420b80ef015a2de40558b230c0e02945bb853116fe112c1c79959025604b41978b8316de1b5c30f40ef96ee05c420b800d16fe1a441b884f7096e2e0c077812a84a3105c0558251164500e65ba8417007204ac25b971310e622645bf85a716f2166c2b88101820252ea0f0c4dd2d91017e20b8b7f027e02645bb838f0eb614c4095805f16f202b42f7969509f613bc0f0405f82022dd4095859302022dd40958b8309f6529c436886300be0e149fc8f3907ca2c7202fc39f0742099c13283fb12a6017c524807b08921a3c140844084cf05bc654845c84cb055c1fd8953060a017a09fc10116ea0e3c5bf875b082e14c41338b79073a2dec132812b027e2e0c27d92272cde17dc0358b230206254c0ab8305243504fe20b833116de05849dc84ef027d099e4e2966c84cb12cc33f849f0352186a080c101082e00e4095838f197d04061c7841716fe14c4038859f1f2a04ac20b8b7f07660e3c3ad853100e2502425198ab089e116c08041e1970604fe3ac8b7c825b0cfc01cc0ef060a0d0401c813f159601c40968aed0b3e48d40768aa923762b9a096c3410cce1d84096930f0dee2b9c1c88ae8827f1d6401c83411c8203bc182866700e204fc5dd81e109d21c4c13296670dee5b8433c8c1f072212c460b851d10e221cc42a879502260352132c58f025a25e46d98c2683c32df417386670ec24c9438d96690d8a1b4437584d30b1e2f9c6138abd085603b44008b41182e1f2c1b6413f80e21d8401c83b306823904077830505ce199c277813f264a1c6cb3482770d8a1b4437584d30b1e43f40f08b7f07da646c6ba857c83c307a40b184ef273602540f08bb512fe2ef413593ab134e262c3488e5101520b820f0c1e9012a13bc132826717d24eacb30875b0d2217e44ab413f81de0d04720803902c601c4277939b01321c4c161813f025a25e42f495d10a16303a09fc03902c60d04720807109de4e6c04c82c302de199c37c865f027e4eacb3095d10eb6))))) (q (q (q (ReplayFast.packedGroup 6 0xe36b4f87cf1df50d4e000916326ca3cfa185c56b08590bd65b189a706590bc67c489ef0b6d09d66c58f4e84e3012c4688003007604741bf8817246208ec8a3969f21250986c9f9041042e1f6a01fc271007e09841bc8c91103a206c4488889190a000c8208e0b0a5e14aca9d8fbe84e309c47b882610ab2000c17a827484e30de42fa4261804a0de48058723327e55120a0c0db280904be8998299218d002e0058f4a8167091412193130d1624ba02ec38d028201ac02a805d134e2d3c05985e680bb13a4130805d09d226ba02ec14100d602cc5e4805d00aa1d6c1c682e706160c240978c07171e0cbc9b9988104e22fc2097c05d06122e3c2748aff19da356447e8c3d025e31220a0c14109d207f4130cd59187a05bc219412f825e01741c6805505ce0c2c6039373087a203462187f5112a5d7c5f8414180ba0504173830b06a5050602a80b317921d6ca02815715fe040c2f183251abe2fc2059c05d026a0c14a1c8aff0166313c0a08c0702de50046ac8f3918790506182868f04c20c7a02ec0550eb60e340ea8c5505e20fa44278141249a524c22d8c4f01662bfc08f81d925fe50e42bd896700d601741738c07171e35dc2ce88d31b9e471c5aa84232e3635b2178cc5517920bc45e48c55071a01540ea859d0fb207745a7884f0bf601ac9cf91bb188517ee09b838d00aa4bfc57f80b3189e26741c7921b12a6643462145f9881e49ba1f4c38d00aa3154b89887910261d6c0ea941732160fa45a740b3871a015427785f3169e02cc2f3c5e7179117ce3ad91d1325902ce0b184ef00aa1d6c1c681d50be602ccc8845f3871a01543ad992d10e622643ca8a09140a1c9436e86d9018218542aa8591049a49bc6039383044a4722059c0553236113c92680b287d3093460340b387ca0e3402a875b325a21cc44c879510da20ec030923b188600041f394d531160fa405945e7849a178e43e8c068bbb1c940608eff0c29174e18685bb840611722dcc59d06d514ae2f085e30a56193c72a40f984961722006c00d01f1132e00684ca8b4b00342d240b1801a02c22dac00d0bf5097e006825e80ab003402a424f801a093a0dac00d036916ce006877e805b003401645a7801a18ca2cdc00d0ea5162e00687908ac300342b04589801a31422c3c00d1d55031600680c48b03003462640d9801a0362246c00d09190eb600683ac8afb0034623435f801a0d7a2b8c00d21ed154600685dc8a9b00347fc454b801a1952298c00d31f11396006988889ab00344cd44d3801a32aa261c00d264d128e00685b4893f00343b54495801a2b12248c00d16e1115e0068b428897003460c4387801a0e1a1b7c00d06dd11060068aec885700345de4429801a30b220dc00d17d1105e0068c2687ff00345af42e5801a0b92171c00d05c50fee0068bb087db003455843d9801a2f6a1e9c00d13a90efe00689d8876300344b543a9801a25b21cec00d18410e4e0068b1a872300345cb438b801a30ba1bec00d16c10db60068c8086cf00345d44327887a12443714321971e0e145cd431d8bd22502065cefb10362224410878f102e48c4210855d2c4e041ca91952531d6032ca384319801a0d9a162c4290ba60b12176c55f24be0e0a16ad1cb2482378a166c1611a990b0e0dd97648503162c9fa4277adde4582135c0a901a9099699283312ba9092681f83c11eb909066bf83a8841b3a0414b8e58840f083490d41fba80a39020dbc23b049a57b4119417b84760c3c2944175a0963f3410b913a81bb106c06e4151ad3e0ec43ea413fad3e335449e80ab048207349d94133a4b6050434c8133063a18fc4938321163d04ce92d81410d321d24124858706365eca07ac73b01e9015e328805681f3003c06b805507161d7417640ef852206da05ec4d50b02162436640578c9249ba007c00d196a015c0ea8c0f0eb6003c058852310da20ec05e8c090bde59b4b4080df871e1f2205ec057001e02f460880ef01be04cc18c859481bf015c05e8c1101d2302c65a8c0f0eb60754058852310e21fd40468b3d01f20c241828039177204bc06f40f981ae023459e80ef24760f9405e8c110c0e32d402b8c0f0eb60754058852310e6226400783b3137626fc3d581570b2a040c2c785af0b52573c30980c10bd617b44ab8c0d07fa12d41628c131e6e18842eb85f703ca4ac485340ef80ae02f460880e9181632d4607875b03aa02c4291887110aa0e3c59580ef177102f634e80b100ae003c6078cb503aa16740ee82e730123cc2058c057001e023459e8c0f0eb632d40ea80bd1eb604dc45080d701f20e74058891724762674290844f07ca303486b886c81f302f46088057001e303c65a8c09015a167400092af06f22dca05ec057001e303c65a80bd181202b4000837907c60f6c2c7838f255d02f602b800f011a2cf4607875b196a07540748c0b0cda00e40778bb9025e02f429088710fea037a05ec057001e13a405e40ef80ae003c336808d167a303c3ad8135060a48ac98c92ff02ae080c07980d70206048c22e85f307fe139206fc68705d6081c16640598a1e07f202bccb517f601c402c800d011a2cf46078bfb196a037c0968c130ea207542cf8c87023e05c460494bb00ae030c71d815103f501660068c0f17f632d406f812d18261d440ea8f3700e2167c2dc80590a22015c47e8c0b0962) (q (ReplayFast.packedGroup 6 0x95e01c81b303b60adc274875b127e14fc564853d04ae0b9c1778ab7263248ac2e8820507ca0fdc1f884a5157e1b2c2c781b084af076c15b81d50c2220444078797108622649e98abf02ea4bc4a6a825700de158a0d9c1d5056e00e40ed812b068e0d04274875b069e2b0cbe1836709f20d540d943678256076c3ad8dab06ab373c25f93fe869f103c1a381d50072076c09586f90eb65f0c9e884b7101e22642e38dcf23ee17ac2ae85e5111a207c1bd8000868f04ac0ed8039056e07543ad859d1d92239c6e791c701465abc3818ba700ba61dc5d042eda60a0274c2a42b7849a4dbc01c40e78dae039ca0f870b25ae4aec33e867b256109de9ba886f114a4adc43687fd03aa1d6ca0f870b266e4b5ca6e809501ca5a7ca9687d481cf1ff43ad941f0dae537438594f525ae1c14981862901cd09ae2858c6484cb0d0402f8aba83c301b413541db83b600e419d81e107f505a604c816884c30f9421641e187620ea41b78325067212444ed849483b707841fd93dd102221d40ed41e184c204ac3af97c327ba500424684b7102204dc02a8875263e07841a0849483c313e4c96839106ce32ec1c281e084c30d541b793dd28022044274887503b60fec096805f00a9076e1b781d529b2529c2fe8367092a1f5c1c841b99b9a19c42ab417d889200041f283f507e60de4c8884e926ed05ee27493b7056d05de3ad81d510ea1e5c42185230a424bc4b368a6b09d228941de83e5281e5df20bac34d092a29ac55f413f804a055a077c0731c2103ae077970280f3014421196d480a703ac61882b10852014c57794a70eb6075c03c9417168901e60758c310852014c57794a710de229443687fd09f61d6c11d807909fe04fc5f587a725ae2e8c36b8cf31d9a5a7c2eb87d30e1104fe0758c3100a62bbc27d82b10852225430c8c1b07ca0b7a03cc2b100a62bbc03c800e80a703ac61884290fae003c02984f70a06479a075c1d7056210a40ba850501d62bbca01850918360f9453588450f324bc403581fc81d70cfc07581750dd204fc61193ff19761cbc9eb84e2827f0ac42148b450fc202ac0ba8505027e306cc0793bf07ca06e209fc2b1168a02ac21485f102ea1d6c0eb94b3027d03ae0bd818102ee05d407585050dd205f4611845b27fe32ec26f84e70ce209920bec175056210a40be81db180a64bc9e98c1a83b705d4282940e8373503c602417d82fa06e40d7817501d61414158842907ee0fc426c8c1b325e30149fe838502b265b4338847f0ba611120bdc175081e1be4214875b03ae0ac44f089dd133e65249f183e5183602b42f78deb14d620ec42088930662116c5f58c23068e05843d884930e56030436d86df311615542c8926e82eb003c1a08aef066210a43ad82b111ee2faa09fd43b180900fe0258073029a00b4bf683b321c6000c130841f11a6003a01ec03d201600fc4af8072807f00f40b7834f0e660ecc0258f01201a338c807803f26a25f54306860f0e061bec3118b9515e6262a01ec07325de00f4039822123bd00f603982211ede01cc1d9816f007a10e4365812b057e09540f994410f721f0491987a110be4d4c25c84870442466c8c492cf0976416c8bb80dd1d8101ce09f83b300023f3c0398f3f06f205d404e983704ed05d67598f3f0002546c41087c3102e48c444d9441213a19348f7828f04ba02140ba830f064a0234118417581ee549c16c94390af60d0a09fc3b300023f3ca8d88210f8601cc79f813f113651040bd915f1e86426c2e2817482f701cc012413f876600047e7951b1036222409f817b19c2424a0bdc00106f260da09fc00106f260dc7e78217027d05d607b86371f9e0ecc0009441051e546c40b923100e603ec49685c9287206da09fc06b00023f3c1d9951b10421e3c40b9231212604fc00140b1ad3e0ccc0464073808600041d98077028605240398fd92a36514ca208817246202c48b0829921aa12640ac8081227a072484e8eb30c9a17342a7817b046902c61d9800100e63f64a8d88172466050c0a48473229e056423c913d213a10448ac407380020ecc2af80b103b60dec40b923300ee05d40a48143008601cc0ac847908e602047e68fd5097a0fba0edc00106f204ea0bac17500020ecc2af837b1036222405880772b1615ac7e6417580020ecc2af837b103a22440588fdb228205d40ed86cb13da04aca8682b31f69076e03b800106f20c2c016417581623f6c3818fd500020ecc2af837b103a21748a0864f0c9605d41ea8fcb1da211b47e8417580d600042af837b10321dcc40b83691fae15d411387cd1cda3e8c43a94a71f4102c6000855f0292050c08f807700860de48a083b30082546c40e885d28a601cc0ac8ea730164f6c2f082ed0162072436581750972121c0ed847d281e3374a51891c83b71be4040810300d613a423681db07d214445cc8d9e87d313a43a784ff11a614543d38c29064a2fe20edc3010142489a0e4d3f9005905d62ce8ee0816305240a18077008601cc000837902b23a9c020980b05da0ecc04094532a36205c42392332462047c23984791c5600b406b81750a5a02c40e485672c1214a411d969d212242648419607212902c637c8115008618f405890a082eb076c0ba84f507dd02c608f8149028600041bc81591d4e38ac06b802d228236fc6c48447030a02c2191c5490645) (ReplayFast.packedGroup 6 0x8fc04c80cf02d23e2c29093ab0bee06a439488710bb2040c3fa88b102ae0b9c05186ad184a04e4c0e82cb1781015e0e88757002e167401d84fb294e21cc43a889900ae00e4092980925fa0b9c17e80a301ce258400740e78b3a13eca53887500ae00e4092887311323364436886310e222c40738b3f09f60b4cb3091bb1829039e27d859d0242039cbdc844f260211546aa41338daa5ee4981844f0c8a3552073c28716825984c3b8c1680af0bdc0c34017870e0f4c1df8429002e01ac071844100ae00e417b80e70716276c357864f083612cca0c839d082e32c46c7800e81cf00ec00b806b01c611041c380030132081202bc01700d6038c2208057077e0f4c1c389db0656106a071c33d04d9005e01d83870852005c1ce84b32e2621bc45280e308820d041c58251065e24fc19e84e91dd64c2401c40e388520e1c00b839d09665c4c43888b10cfe00ec3ab80e305ce039c01c96c70716033c10240e7870e12ccb89887111620b9cb2b864510aa0bf4092842b141a113c0678d55001d038e1df83d3070e03bc17b80390656106c3428057867e0e2a00bc03b08521d5c09b801701de50e426982f708821a64c0e94690072368c22582cd00ad005e01d84290eae0e1c0ea85c9002e1104067800f30ee0e14071844b25e2015c3ca830d10e6610ca53838a802f172409b88a115b6036c0ec807b00ee1274009849b1c5a008c22f80c3048e101c8fc911d002d038e0b08163083632c420b4057870e02b4a349493249a105c1c7844f325a13bc77b886c807704cc07381d501c600e417b83ad014607e40b5803b02da2ffc8a2830d28d2015a0b6c1d505ee028cbcd8cbf0e8a19e41c794910739015e60090f509de0d04571403b83aa0bdc3ab852110e221cc41687cb11621e5444c91eb007605b402a89b3136e57442d587290bd617b402b81ac82db01c425b83ce807707540f082f701460774068822d01aa4bc401d80ab02da5e6c65f83770cfa0e6c3e3820083bb01c4037816d80aa57442d5816c82d70eb40fc800106f264fa099cc05075a039c071803903aa10a43ad8c8700e261b45a28c1b03ba05c40ec805318520d04197849f18622faca3b84ed02d664444a983e5247e04cc3f941dd80a630a4214875b03aa27745778997325a1a4491395dd275621bc05480950e4a4adc4ab815f06a1038e07383ad067a3904071842900a63014577875b30da321c614899700e22d1460d992d0d22489caee93ab1702181c0618871014e0254392882d12ae0f94ad7844d24660e3c40b83830795038e19e8e41051e039c1d681f90516015457181dd056e2edc3ec8b3b23762ff4000900b01c64f6a15bc2fd056d077602a81dd320e006c59d42b780aa5daca349711249a30045ef844f32550a2e073807103f232fc25b838f2e2621c44168b9f06f23322073c2b105160cf41c38395096e3904b83886d10de21cc95b88a511324ce4195833f08120c1c1c3875b084e0a3427080e685170ac41ca838700720bdc14582b100720bdc1ca84b702e24502145ce410e89099697190a884af043c1118d44847f0a340718c1c84370cf401c4205a7ca003a0fbc1712809076ea5d85c8837f0a5c70041b99c822bbc4408ae883671434a0741af8bbe32344f3418d9c5e345a0bdc6f1037d05d6320837482cf0afc149803880ff016c021810900fd04ae19f8038824f1e9c083c3330071038e0c693551f1d037e03580de8073038c01c8167069900e60ba80e303b607440938039049a0f5c2f8812b0676106427d94a70b0a4eb4aee886d0bae163c2cf92bf3212102c0fb823f020e0002095c1db01c6049c01c824d07ae17c40e8812b19b2167444996812bb61fc429b84ef081651a41454127824e05ec76488d282f7038c093812b26f610640c084e90a4a13bc1ac828b2f8614dc25b845b026e267465d841327fa0e8c26e412781c64dec20c8759024e0a2a0bac1af01c6059c1a6817b26f610640ba940111825f0c27484ef06b214dc145896303724c920d7c0e303b605d4095817b02ce0d340e883d70be2171a0bdc0e3007205ec19d841882f705d409580e302ce0d340ed94a710e622641268cd907ad05d60718167069a05d420c8cf3083a0c949bd803882eb038c0b3834d06761d6401c828b1c42597a0b3c341067200e4071817b2801038e07185c9067206bc0ba81d503b61d6c19d8ac902ce2e6ca0b986d26ea0c84b7441af81c605d419d8b2c82eb038c0ba81db06722a9427d832504ee2c820bac339035e02ac0ed85f103aa1d6cc36817515761f7c44e88c325320ebc30b821d04362adc095830301dd06be0ea81db02ef1d6ca0b94a682eb076c43a884326ea529c274817702ea2052071c24d01c505de19d853c82eb05d4a078aba82eb0f941f8817481c7076c01c82b709d207543ad81b302ee06049bd84ef04ae14f45d680e300ba321c9e98ba081c70adc27781db26f62eb40c0853d09d24f4c5d088fd174e038c19396aa81c74f4c17382ef1b7e2db409a93192456174410283f707f205640d780e284af1d64096805f171105de0d982b709d205dc096826482ef00e40d981db056e13a412b8a252ef60d9c27683470c2220440bb835517410d9e15b8a25007206cc0ed84e9068e18444088177173a0d56303834f8aca076408f9367290e092c0b7996b249e0eaa1a3c4e91c89))) (q (ReplayFast.packedGroup 6 0xa3414380ed0051025e014802f30fa21b441d8863012e037461580a3001e28c41f38c1d0186181c49d94b5065e2fb2051c9eb00ad025e014987d10e6226404380570766060404b840f0146029c068c001119e000a051c37100d64d9a04bc1d5001e16142ed872515b100a602b83b3030200bc26a83870716105c2b881d50daa038c1c381d529b221cc3ca83d30052028c0684029801e0754a6c88730f2a07841d9809700520002090c38703aa53644368863296a0cbc20d4029a9b221b443186d5082a10842628b6b005256cc93b4057805e135402b8121001e28c4000851b10da21cc4318795113204c41c3838b082e0754038810d01aa10540d38b6a826361142ed8421021a0a32090c057030200bc20781210ae2136cc3e859f00e221c44398371105a1e5444c80a7079e043449b98448243103c02b8181005e135428d887110e620b43ca88990242105c61582870b3e021c038810d06e20f3c05380a08243135428d886d10c604840cf81d502de0a341308b6a8243103c02b8181013e000a086c07101a1027e26a851b10e61e54438882d013e0e1c1c580710daa4bc406a844b014a069c05580a73222115c1f28607089a0e3c1e683c90b32028204fc4d50a3621cc44c886d10c6167c99c98452d0217bc0868427084a0a3404f83bb0732021c3c39233266656ac262844f08a20b4c2538952821b167cb4085eb0bde146c4398899018221c4416807106e20f3c0d380a73222509441892bc80af060401784d5072a075402e90f518021b5402b80e3881e020a043c5970bae184a041c001000604744678083010e644202bc12100a900be02b802f01c60754038805500ba04341978bdf0dae1f5c30f800e821b01c402e8ae309f6363c00784ff23b9001627d897b266e4b5ca6e800519e5038e017805700d60e1c1ca859f03ee3904183968101c617c42f7800f021a0eea017c003005e172206ec4d507160a345a391d130f900be02b806b026e05040178f0d0132110457885db2e0a163c036c16f07c500be26a81371c82015c0a0852310e6226401784bb001e4f4c036844115ce04c4578406d89aa04dc72080570282148c43792b700da08ec017809301ba0f4c1df838b13b613ec20d832b0072057c3bd87d5046242c206ec1370282024c00793d300ae390401784bb09aa058c60e85ef10ae278cae785c301ba165c9164163a7a61354720852310e6226443788a5256e015c0a0806d002e01ac27d81612b9e0304b3085ed1386271cc73816b0bd64aec0b1803882d70cacc6581a117c5058e0af864b2661058600b806b0b1e08948a0830507c2486c4f94141802e015c1c3828d060e138465e80e310e2003c3fa93d3073217bcaee8225043a450418288fd06225344169413981c60c1a09bc057014701ac051413183aa17bc42b89e3128a3c2406e40a382de05041f1405780ae028c2e4893f09aa583c2208ae715e24f4c090cdcb001d043e007820f23c1028e02b828d060e05cc05185072769028e19784090dae0e1c00785db15b1015e0c08057070e0a342708cbd10e62264071800f01460e542cf93392bba0eec2f7810da7a60e62071c28d0b7a0e1a051c3b300ae0a3465e8873113206042708387084a109c0e8840f0b924f4c1cc85ef13c626ac2eb85d50b220e1427f80a306f6205c7ee87b70da6192cc7340a3870a13fc8c7405789aa033c007800106f23ce2029c15f27750056337866d1606049400a403b81d20e14a038ca907b613341d0813108ba4bf438f9764802f005c01d805700a60ac40eb875b1852028c61894d910de505c4528b4501c603b6495800e81c7014c61481d729b221cc3ca886d10c620ec27682b101be306c22489eb07ca4fa457740dfacc259b406f92f08147015c00b803b06822bbc10280531852058c3ad91750561015e0b780170b3a015c05180e3001e03b408785c900ce254a076c0170b3a015c051800f09d2143c72092e510e62264107861280cf019c26140e788921722071c00f00024aac468993f0a0214c420240a380ae142c9e1803a80af028c00b803b00ae01ac03d807701c6039c2328e410eae1674290887311323364086828d15e230ac5a380ed0182058c0be8c1c821b005c051803b00ae01ec03b80e301ce11943ab8e410a4221cc44c88711162103c2ce83b30b5600e4092802521160002073c49d1c59038e051805700d61d5c00b859d001e00b451880e30bb634241468c2b07ca075434895d1034e1c94c8840e3805a005c2ce91ea814700ec02b807700f601ac00b80a3127e3904007806b002e167479b92e510e6226430985db051a2e0457840a389420ecc20783851b3213fc221893f0b3a390407180ed183a305457384fb0145038e27082d3014712cc05182f71fb9015e00b859d0076015c073800f0242038c5788f3702190486071830681cf1d5c2ce93671c820c1c57880e702ae4bf417380a315d2048423285212cc2505c57398771551039e1838e41024a048c01c8f2f0c9e06e409b80e709d234cc4ce83a50b05039e2ce95d10e5206b202bc757002e167401d818103a2015c14680e7001e0584092803905ee028c612816b25f204e20b5c125002e0a3401d830d23f26074a34846d183a11941334161851a07440c0815725fa0b9c0518c250273048461584650be659845a398771839039e146859d09f2) (q (ReplayFast.packedGroup 6 0x1354002805f08822bc457484b115c636641c28ae712fa17bc133803901060f9453581b1107e211441d87ef0f32224c978988b279e087411286fd0e060a9ca45826326322b2a041c4ff281d017e00b88fd005e00a4002805f1b3251cc03784fb010e12c4038839d17ca269c0414087a94e13ec0ea84d500aa2f7ca0b80838f4e09da037cc250962017202fc4ff11fa017c1c58c25183a12c402e838504ce25f401c81130716075426a8a6b036220fc422883b0fde1fd43cc889329aa4bc49e78189043a089415294d104c64c645e0405f89fe23f40ea94a710da21cc41d879500be0f4c1df89db073a112c20d84b125e21864ba8805500d60f941fb8385087612bcb8c405f89f613fc47e803b182a12c45fe838512fa00e43d38be30dea34b430c94e92ea251fc4e980ff07ee042491584af225900ee07682de805f00a40028017070e0a34017828700760e5402f806f0fae366427f83851c820c1c270839912fa17bc01c95db0f4e163c20486f51a5a53a4a3f89d301fe0424896922a80df00bc1438029001e24fc09c405f802e00bc47e8286807712c401d845b05a500be0028017005e0c1c02f839509620b4c0ec81710115017e017830713d600bc1838029051a005c0078387067a00e4197811f03b21024cb58d57062100ee258803a805f00a414681d129b221b441d86d509aa255c1f283873236113c43a8005002e039c1cc85ef005e00eec5582d2805f1224245843f035621fa014c017068200a4183833108121d6414386e1070e1d6c28a991b0206113c0b789828053005c1a08029005e1d6420b402f81361d6c096802f0202003a017c6670ec2272c2c98c008053005c1a0812d1c820cfc19880390052110402a841b09de164c0078989100652642a1842a805304b4333875b00522b8c5ef85150ed21b84081800f04d6646a014c75b00be164c25584e9001e4dd443694170ffa20ec1f3876915ae2aa457394990c0e34545654005800a005c1a08e4100520e1cb83833f066221b401c84090ffa1d6414392852932098c98c83108053001400b83411c8200bc014806f007613bc007850b23b900ee007812d007501be37c84eb0a3a21b443987fd0f2a034c04c806e805f00a425d8017000a0d0472086f9034e00bc00784010a3a21b443787fd256e53bc037c2c706622b5ca4c8543159500be00b8005068204b4017803b8b262b8a017c017000a04b41a08029014e02a405581a71c8213bc28e819110da21bc04a87fd10c64adc27783411c820cfc198803902be00bc4db89b317be1deca5a8c9704a500be2c980168053001400b83410cce1d84014802f034e02b42258c1715ce1d6c4e59175001d00be0148017000a0d0472086670ec200bc4e5810e805f105c5758c170eb661f4a0b833f0662150c6f5816910da00e45f382cd17761df43fe83128053001400b83411c8200bc09686670ec21be401d89cb0dd2003cc3c84e90a3a21c443987f50f2a034c04c8028807704b420b8c0130fa0cfc19880e90a8621c401c8be7183e242c5dd402f802e00141a08e41034e02ac0178b410a8646ea017c12d0cce1d8437c89cb0dd2003cc3c84e90a3a21c443787f5256e53bc014cae3058e0cc4074854315ae2ba456582eb2ebd001604b8017005e00a47208083013e305c00280a709aa119428f841710e62264615808713a22734575879503c221bc95b803b1702489c04a80150072057c3b6881724ce000201dc1a70192237a002c4d508ca147c20b941713a227346158aeb10e61e540f0886f256e21b43fe837102d201ac0378071001e0014600866d00762f9a04fc083086a028a041c4d50052390401784650a3e21cc3ca8017012e078443788a510da218c04183d3077e0e2c22086d527d25ee4227809f089653541f5809531560e74229876d1a564aec4438eac813f020c1c584d50052390401784650a3e21b4431844127d20f940734083812e13540148e41005e119428f886d1076020c6f583e707ca038c00740838106030404b84d50052390401784650a3e21cc44c879510da218c438882d01ba0434c22859f00e20f3c21088cb013e205cb0e93e881bb13540148e41005e119428f88730f2a025c0f080dd1046205c00091e10bb664da06ec397110a15dc63b40838b9200a47208097026e135401784650a3e21b441d966d0182218c0418ae727d20f948ee80e30a21020e06086d5005e00a42328e4109aa11241f2895723c2176c04140c1812e13540148e41005e119428f8873113221b441d89e913ca2bc406e8141184a0584b3681a5183a114422483e512ae00048ee91e101821b7408e85110b2217e20b0c0dd00522bc426a8e41005e119428f88730f2a025c0f08899071e0584643960f2cc2017403587c882c30e3c4f284d5183a48ec1f2895701821b6436e85970b22167c4144141812e00a4017801702820e3c482414181ba135472084650a3e21b441d966d026e3074c3b805c826f01c4a5f40a3805e00a420b809709aa39042328c17190e583cb3081611801025e1468387005200bc2328097001e14442ed91fc812f00bc1438029060e135472084650a3e21b4431828d00af03b49f4402980ae060401784d5012e0a3414384db0a3621b44318029014603b61f280e3ae660002051c40f0daa0ecc5b5819f010500a626a802f012e136c28d886f114a) (ReplayFast.packedGroup 6 0x10cc3d78dc51c72087c8a14071849a0bb42548721049601c40dd81192ec9025604e80871a9616a42d784af099e12a412581c12e89021e003824d02de0f6c04e8d4b05da024c2d485af259611248dd868f1a2a02542578087013264f4299827f050502660b7847d2e6a065a04ac5471ab6025204bc16f000e024c12c8005013a352c17685a90b5e0ecc01c8199035e4cfcb73819325f25d9417986f9085e12d434485bf300e38ca04ac3fd0d29024e0ab8007813a05bc1ea802d012602540038166812b01dc1854093805a05bc216809300ee15fa049c09d02ce00b41ea816f120a1c7a045c14900ee01cc0a182f3160e046401c40879952025a041c4c30a621112038cc8f0b9101be18d805e80a3014403c84fd1fd5017e31c949480a70edc0d783b900a61bc4097405781d6194a029c8972d6a0a547dc403b85f2640a00bd8090071003e00780172366001200bc3b3002e003c2d0835d03f24512017c1250071005e00782f7020d003e0078057005e00ec00b83b303f205c48a2402f801e00bc01dc3c1000100be02b80050766014c017800f00be15f46d393d1278a203440885e90f961e5c01d82f300de12c41c4406f80e203540ce822c80770ecc007857d00ae0014029802f27a220443cb8875101a1f2c6d393c50bd207e4031823b00720cfc043807101aa4724052883d049601bc79c81f501c200ea02fc057000a014c017805f067e169c4088875010e01c4041408785ca0c0429d92e48107169c408879701aa0294037845b27fe129ca0d406f8b4e204443a859b162e148202fc005076607e47649373101a204441687cb10ea45148fc830d08b6524c1c7805f00e223cc11683cb014a07d41bc83170495017e1808e0d0511015e1268053801e172419c805300ae0ffc172839300e2073405580d50f2a21cc19d858680af014c2cf875b00ae0c0455981d530d9015eaee85f106ca01c419d82f5024e0c9459c405380a60e4c27d833b06d9014e3ad851900a60c04c368ab280a71d6c27d805330da01ba029c33b0659003e00785c900a6167c02b805f010e0cec29d81cd0105021e029859f2bba074428e87250bd217c4503886d10e60d94431879500e204dc8e48371071e2d4c052844d18e20f9494f8b5a810713ecb4085f100df0cec5b1405f8602641c5594057801e1582029c3ff05ca02ac03881d501aa1e54439833b0b15003e126800e807701c4086822b25c637da017c24d03ad00a68f78dc10546376200fc9530669005e00282f30435005623a83e2801f5f0c002c02f03aa00a402f8005001e005461584170b0a1c9430f4015805e0754002802909aa017c518852110da1ff400b80830072003c00a838b1b1e1104197811f03b2106ccb59499085500560b7802f000a003c01484d500be28c400a8017003e022c01d876915e100ee2ed8e172755007e0ea84d50a4221bc452886d10c60cbc08f80c50906113cb96892b17d9005601781d5000a00a426a805f1462148443988990f2a21bc452800f0002005400f805d1256015200fc02900be0014007802f03aa1354518852110e61e5444c8001002a01c4098810d019e0e2c20a8121088100566008131082d001602f802f0052001400b801f007610d400a80530cd619bc3308467007201bc6158c0100ae025448283a715d60fcc67e87a717cd01be00b803b002a19140028029005e017c00f843500a6024c258809508ca021c22798ab00de5064574409583b2521c0b881548127005c01d80150cc219ac2338645003e017c01781d50052135487a805d00aa1484a0c941715c62cec286834e8077007c02f802f03aa00a426a800106f25c6c232852110da21cc4318795012602545fe803b00a90256000837900e24bc460e82610135024e6008417190e305a00ac01f00be00bc0148005002e10d4029816f0029014e26a8103023e11940298087089e62ac28a809880a7119426a8c01082e2bac03889870d21005621a801f081e017c01781d5005213540028017090a120c274850d089e1484438886d10de21cc4168863256e1e5444c81e1013e24141c780871802105c4e689d115d601c4086859f308a024c04a83cb002a0e0c0298038810f075426a852110e622643ca886d10c6021c02e97b915c5021e038810d01aa069c043409f80de015cbdc809995c612c45744057980212c460f401f80be00bc0ea8029002e0e1402b801f082e4dd4436887310761e5406f8c1701d2076c0738ca9073e0fcc04b8015094a1c7cb698038803f005c014805f070a015c00f4097822a117408497f080af13a423280c526d5007e1c2802f03aa00a426a80170a4221b4439883b10c61e5402b838b282e037c5a38c1d0c0e030c07389eb1952007cc6183e507e62bc422e84a5012e432202bc02f03aa00a426a852110e61e5443688630132027c22592f100d64d9c02b8440813f075429088730f2a21bc452886d10c620ec06f809b07ca06cc5738515020604ca04dd3e9296a2b9c1978be28133005c0ed80e707420e7c1f283f507e6131422e84a5012f113c6aa4087a71e132426385dd0715017e017802909aa017c007893f1e1a021c6c7809902d20e2c0d393b8810f075478680868117075426a8f0d0a4221cc3ca806b2392021e2208af10bb6161439293ee81070c24336802d2cc5017e3eb84ff002e23f401781d50052)))) (q (q (ReplayFast.packedGroup 6 0x3a8c89480b12119019600c8d9d1c4a02c46f9405b81e6010c0a4845d11c6016c037405f860a4952013ccf11e85007e0a6803a803305bc00f80270032009401dc36109a2010c0a480c1086d006600f803b22820004020816f00320a3cac887c1103e551409497948033009c1b084d1003e02f401c801f00764504035800102de009c1b0805f0b92001479f852705460a5c00c8065276a07d405183c104e100662748039003e00ec79f82970002017c2e4823b0032097484196b11d25006600f802706c200ec035800100723cfc151829700be019402d81f52282172400288bf02aa00640e580a3013e0f04408805510ea4b92032c9b90c9a2a6c74480952c52125a01dc05f004e001417980391606026a013c05f0b92007c002816f00d60ecc077822105e6009ca20823b0155009e002802d0116009200fc14d029e017c0b785c9003e0bf415d802700b6060c94a82430fd246bc1b09052804f017c00f828f0612003c0a6816f05765104002833f0b360ab42e4823b028e053c4a98027005a14c45838f46804f4b4401380a71c29007e00f805f02de00ec032830d029a053c04c8d2f1d965e4204cc5c900ca58fc4a9830d00f6264407f994f0e1e027407b90a12b3d01962e4814d060a49ecbb08ee30fd2091c55784828077007c1b08cc700be17240a7816f00760c3404c849701ee3b2c1238064813307e41b08cc70b9205342b789771e4e3d34032c49f09e500ee1b0814d060a5e1c92a401f8072017c2e48147029a053c173816f00d60264cb5801f013a00ec11b964d014a02cc002800f0b9202a411d88f3015900ee0a7814d013265ac00780c300aa00e400f864503e2017c2e4823b02de00dc173800500d6078c0fa805b0b9e019402e880d10221f2c3f788750f2e08b401d859106d628040ea80c9019e17142ed80cd16aa07841549307020a0b82067c1e319d622f41c085cb0da64dfa066c59116aa0784958826f05c103261b580551e460a5c7479085083e4dd2054cf290152085c3ee40c38072026400f809d00be17240a3816f0112132cb8794db2b3d02ce2d690452e9d02b6b4f87d50f1a207c66a8efb10560a5cc0a408980ee173c12187e90ad2159c1a1401f829e0534cb5800f03e2017c2e4823b02de00dc0a382e7000a3d4c03e838106e6205c2e292310f8a5a7c11a8081011202b403b8109003e090c6b5401f858208ec106801f04023d7a056c06b0b02162402a8337019a16e204cc0390132053488b409980be05bc04c803f861a031403d86670d7e17240a3814d029e0d0c059856709962a54696991d0fd21ce405d879b081a11ac1738431007d026602f830d0cce1afc01c85c9028e05340a7816f01320d2494a824301661fa40ca82bd08fd026602f8667013a19142e4823b029a0b9c002816f041607c40f18217208a08347ae809904920f0414b8f148133015402e8efb0b22175440b81e524621b4cb4f8913083e3c2a02fc35d00be0d84083828f015a163c10b822101863cfc15182970132032424790568193041c147809900be0d8406495f5262503261268de68187163c1b084d1017b01fc72140ad80be0d842688107051e077c0b780ad008610dc03f848103761a0cbb080c10186084c05e40c3800245048699131053226648af847322990306268802d013a07e42a68dd51a9611da056c05f020e0a3c0568f3f05460a5c06090d3013a440a060c00106c203042a893948183457c589915d092e0c3c3b7909a815b017c1b08107051e084c148829d087202741b18f191e760d243048ddc80bf041c147806b06ba03bc1108291053a017c21c809d01f63cea02fc16f020e0a3c1ae806b01de0884109829103be050c05680bd02b2017c0e4830f037a41f4745876f206502f614886f1013a410a056c36307660a3c1a480ad0592379c84490e11d3a445411d838c815b09340e240aba336099476040a9a056085c84440a7800a17149718e571de2358c44d80e50c521ee43df85c12462224411991992891028e1169829013f0d5cae6824e81371724007801a813309340104097849a014a038c60d10f5014e03880530b920ce404b82e30b7a100a04bc5c9064a0ce4029807109ee363c55381c707d901c604b80710b91025e2e4833b00a617241be875b0672040455a4093acc600e2038c33b07a1014e2e4835d0b920ccc2e48021007201c404e80530126025c03981f881270c7c344800a80a71724010803900e202740b7833b03be0ce40ab92b525f2024c3b3832505da001c2d88d3900a62d3c55587a71669024e0b785c9013a4b4498682190072003c04b854b02b63a94b56837f13ae205cb7d902c80e317240ef8071010e024ca7b92f91a41024e01c8093012e003c2e4833b013602641928b2f169e0c5459a409b801e2d3404cc0731bc1025e17b82eb1665024e2e481df0ece03d40b79305176626e40de864d01263bec40b92312d3e02562db82f10442084c8194093927205bc0de83b3076a0f0405e90652262084c7fb408786661722038c5c90666008609a81df02aa04d494382dd31fa00841928638804303cc140860a800f02740498007067a352c1978339033615840b7811708fa092c9668096800f027404980070b920ccc3b38021007216c4150400782de001c1ed809d1a96024c2d4823b010e26f41d28761012a151c038924d08da) (q (ReplayFast.packedGroup 6 0x194003809b27b60842032c01900c2566c04580570766103c05e828f27b6084404e92d100ca07ca063cbcd03d502f604580630072009c02b83b300c2040c0268095049a047c0068123022a09cc05e809d00ce05ec0cc81af2bde02e205ec00d00320f7c9a38206812b02542e4404d803204f414c829f0099022e00c8061081e015c1d980bd051e4f6c18c823b0572482c15d92d103e61ee4918808b05fa08549a6801919ae417cb4f8e84817b031c2d980c7017a015c207803900c20c6411d80b5018216bc35d800d0b26002469684cd12f239340229689230d033e00c89f52fee5fcc4d08328818f018401c840f001a0d7418c830d047602f405a808301b614d4060814b018e019c1018209019b0d0c065c1230a9103260069087053242e2063c40f0072018418c823b017a02d4060835d061a04d4006964d017e02ec22e40c3801a00647db829923e1030600696851ea60dcc03e8f730532054472d40bd80ae018400c83e2814b00348768223014902c61af892e8157003400c9263044602aa030c38500af015c03080193011015e00c816f2b3600e4030840f001a015c02a81f100c602c404d809d0de205ec0cc81af03d6205c410881b24621e3c44480b92d3e549466a870131d502e600686f1213e0a64841409b80c607c400c959b042207b4435837f000a172440b82f3047648c404d40b18072018c0f880192b3607e41088de103da0dfc40b92310162093404ac01925f2077c04a40b183f217248d0823b013702c48ae405782de00e4030800d0032003c0578645013a04f402b82692435018e00c822104463842030c2e706ba0014031816f016a026c030833d05720cfc24284ff16190186031809b03f21a7405a816f063208ec20780390172018420783190476018c0b780b503f21a7404d803901720d7400282e700aa573440788991022210c403875d0d76163c00680550866066c05e831d0c2d02e600696851ea60dcc03e8f7302a209ec72d409b89ca07e405a816f0632003400c80391ace026c030c061232a62aa04dc00d003203f2031c3190476103c00c809b051e0ae415d920b04aa07cc3dc923102de02e49ed806281730c24007409b8632026c03080b902de0d7400280c1001a10cc21684e907ca5c6c4a583431a5a030a05cc0c10632026c030835d001a0c34120924d2e1e1a6430380b9003209b40028433085a3114274894107ca030e9b781a2818300640b79244817311c423780b881370c641ae82e7003205bc70d80c10af2001402a95cd1022210c4038039001a10cc05e819b0416088c04d40c186ba0014173801902de386c02a95cd1022210c4038319001a09b4a2180bd868634b402e8055085a52ec1f281a314d62bd49f48c3e8153003400c8dd3044602a205cc0390167003400c8dad04460cda058d69f213502b64158e5a815700348708299233902a60068512804f0034149809d004d029e00686f120f50296006801902f1028e006801904f9026e0068019037e36e204cc34303b23b12006c16f001902569438d2080c700640458223015500a64c887f8803b152c0038550801b007415980f3003200a439e835d0b9200343909761061a15043fc8247017e25e43d4400d80520b441ae85c9003a018c014835d0b920074079800d012a152c0a581231322118204ac029059e48aa006c01907c60074159803900520b9c081826306ba001404f880d0fde0aa4322856f0b920b3c4a982d101e61cf4663922b001e052c0918c9f13221cc47a686010fda031c38d89ad02ba5d640ba84e922de0032031c117032500a600e82b300520c941268021292900a600e802924261c842a0853900c6025400384a2812b006450d8de080c7006414d913680531724002801d056600e4079810304c600a403183b3000e047c2a582f32c12027c198880d0fde0aa4026849f0c05013600c8e112b3601341748219019640b2031c029013a163c2e48005003a0acc00c80390206098c0fc868f32a6168c0fd86c90e960d6c40687ef0e4e07d4179823922820aa469b805500ba018c38188d2805300641f1801d05660254239924d0c6e5b2c00c864500721724002810304c6018470d80550eba00a412182451456072c1ad880d0fde0bcc1544095803a0acc36585c901e600a412182450c060b6416d8193012a0cc424f4095a59a0d0c4a0847c805300646f0401d80de0d7401480b5056a006400e805fac7e513a00ec06f005202d415a80190d7e017c7cd8ee3003a343ca27405f860a01ba026c0191d4a4b4c8c94029812a01bc156803906ba017c1d980990b1e1724002823b068a00a410a8c8b0099026602f83b300de0d7404a82ad007200641ef92c70052088c10a809a80bf01bc02f8098809b013470e8e591e360544785404d85463a34840804d2069026604c806f06ba025415680390052088c10a80a30137006416a8c851e3100a62e4823b005102660378095055a00e402f8098805300640148d931196205c918969f1b5e0a8c6fc409980320264963818d1f8a487c21096ef01360f141e18f788137006490f96ef1b760f1c05c409580de0d741568039012a088c10a85c904ea322c04d40a3992a120a02fc2ad00be07e204dd06105463c3a04cc0190e2d025600c8db50546389a032c7b924620192045cd9d1c4a5a7c6f9406f8032055a032c065043e) (ReplayFast.packedGroup 6 0x5340b780371e4e0102013c01300220064013830500aa00143ae82e7051e4824408887506c20d0c01497871a5a39046768520805305bc0a6803700470c1401140278012004c00c828f061a004402a80050eba0b9c904880d0f9601742e4814700d6009c02b81f5044d009e0048055000a1d74173920910221e5c40687ef00d60a3c131963f054e132c327800c80270d740098171023e05bcbf68049002a076408f8181095a02040684023851e120c93d8040802b002482040138012004400c828f05ce00142e4809f101a1f2c3f780130206051408a812305560a94014899103d2098c314816f2e0200544b4830d004e008c015c4e911a5008e00497010062001200ac009024611742508549011e0d0c73997cd0f39004e004816f05ce001404f880b114a20343f785c900220064147970100aa004c32282a704c6008c3338b5d155e01741a186d10dea0052011c64500aa4fdc97e82e7000a027c40588a50b920c3409a808b2c9a19c42d2805d06865d9424f93690da200566769302802700240b79701241600641478041090600d402f401186ba002400a85c9047601ec0a6814f0022051c00c828f0056132c019818113d6004c49f802300063eac950900d080e439c78b40338012005400c828f0056132c03d8147000a0534173809f101a1fbc0198645054e098c023816f060a00fa023c00905ce001404f880d0fde191415382630b920a3c18689f129b6593402b873f0d2602ec4c88671058a1e6c23193e5080d00ce03d814f0b9205341d9816f051e00dc2418091008100ae0a6814f002217241a4824313ee02243f485690ace0d0c4a09741006500561ae8014804f00ac2e440158032009c02381d9023e054cb45801500b20a3c08f93f703b2054c09a832f01320604194807d06e63e840b78f52808f076408f8153026a00440b792a880830024147823d1ea601f41b980411df61be440b8343246256fa020c009047a3d4c03e83730842587a019c0092012000c78081e70fd500ae5ae824a804f513c1ae8019004e00cc147802b0b92090c2d2830d0296330416b820312820332019c35d0b4a009c019804700821ae4557847502160f7c379858d0949011e963859480835b4c00c40338b4a009c00c828f2c7e0c3416b8941280e0bfa013c027005705bc18291fe804f0d742e4824300320a3c18680270ff200ac1f140318012191402882590e6607d411382290062406c0198feb1f621a8c042885326f60282018c0090c8a0144399803106d2586440b881b111214ac2c8859d0f6e17544294031801219147f289fb1fce39bc47d8fa4805703c42e4820308e2011c015808f2271009e004835d00320a3c97e920b061a0b5c160963f05ce001404f880d0fde1f2c40485c904860d142d281f50766089c11496d30c8a042c0458f45054e0aac18781650aa615b42cd86d1004e00cc810841f1fd5009e00480e500f2009cb0c88170fc609e4297862b00e23ad2013c00919063f9c28b8fa4803300e4199800502de0aec173833d013e204443a833f0612166c199984109d23904290400d86d631040e992f0801300c41478009001a0064013816f013a02bc0bd81af25a25a140208199017201342108efb010a17144678817300e060491886f9036e0252013c009003207b40188063014e009c23d82111bc2491404a823b049a0014179915d21365e540634031807204940378009801200e41848009001e5104000400980c2002405a816f06ba172414780db0296051401880a30032026c10792a681471b0c35d835d048616944bc892f0956097a04dc23b0032030c00180c902a24a9a018c14502960d7406d828f0061015e1a1964d19a20b0a018c1f906ba0c340b785c90062090c2d2806705ae02c2018c00d0032254cb87964d017e19d2004c09b02de0a3c030835d0b9208ec00282e700ae003400c811f02960514922809f101a1fd405186670d7e1ae40528009006234b463a8d78814700641479245023e0d742e4823b03de07c41868479015a033c12185a505ae080c3fc80cb0215026e0b7856f015601841ae85c9047600141738057001a006408f9245013e20343fa809b2632029401880ad0146090c90d855b0ff10296006931903de07c417380570032033c0fa921b07be241461a94d11785026e0308145029605bc055835d0b920a3c00c830d013600c463a85bb01470064bf984210651026e1ae828f061a0b9c0028061023e027c40887ad003205bc02b9245015215bc08185c9047607bc0f880d7019e073c12185b504061fe40ae818f09d2048c23e8549239e0d0c373846907ba20f2030c09b02de02d4030409b813602cc322835d00ae003400c93f725fa02943339319014605c40fe80c509d235bc107811081470d742e48005051e0b9c006801906865d9469686d10e72092c90d80a307be01742788912814b0064059809b27ee0294024864506ba172400281ef051e0b9c02b800d061a09b409a964d0b4a0b5c101810b1e8a0c8c69682ff0da2130405689131efe326c795859d18dd02b600c82568137015c14780b308de15b41ae85c9001a006423a93f725fa07f405b808b061a199c2608f7f0446096c14b8e0681170d7409a964d0b4a16d416b84d70215019615c803880c30034b42807d06ba3dcc2e48299047602b406040578116015c1d9840f00c2))) (q (ReplayFast.packedGroup 5 0x1c4046800a8027001c008836109a2003c02a81f9001a000c0a480430286047c0da807f00b6120402e932b00260c9404b8acd02fe24e40e884fb286226742a2401380e2070c01f8001008258a401e40118022001c0fc4011801e001c001800d002201c4009401180064be4943809703be018c6f0400d805e0034001813e801b041c01c812b0436000c0038093000a003c00d805d0092061406c400b86a600fc01e8bcd0081000e001809d000e15440fc835d02de017c06d830500160d840a693a103fe132c01495bd1dd1002e001816f013a4b4400381f906ba036c02f80050aa2163c173809f002a203440787ef1132002c0818035006e07a4314804b00ae009c1b488b300aa205c3ae93330c2d002e0b78259060a036c003805f0046359c0298902800f00340088007002e0cec083806f003a025c010800a802f0034008801700e60094018802d02de10b403b807a802f005c006801102de0ecc018803f013a399c00c4017802e00461ae8011023e0044015800d0d76040c1738065000a027c40687ef006e098c2d78033008a023405a846d00f900ce2d785a90d7610bc4bc84cd038500ae008810305ce01940068005013e20343f7803704c60234030814b0106051429a802b00b20134027845c8057023403380810066032c0e14023816a05bc0114011801a001405a82e702de00ac242400d801a0ce4006806d002221aa036c06d0022003419d8073010e025c01082f705d62f7417d83d915aa07340bb4087820e0032042c263006d00e611d80870071016e147805a80430a3c11d802081070a3c0414053851e0aba004c0090315006e029801b00710206104805280fb00246e2407b8afe00e203cc28f2ec901d664f805280e30a3c8d0406f851e34d2035c0091b2101a611d94f680c708ec6904061851e590202fc4e500710166b26805280af0024b6d40518496014a027c0bf00a5013605d8052809300247eb4047851e0a12020c0091cd900fe0048fd8807b00247d1403780120a9201ac009055500ce1018052804f00246e8400d804e00e4006800300e600c61798004804f0494001800d001200f4039816f20820ad41d98009000211640274019801200142e482f304763f647d18e6d02763f24b4f87cf00d1004e0048fce801b44dc001c003001205bc0c54003801a0ce40088055000a1d7417392090012004402a800d002601ac173880d0f9608bc2cb818102de41040018fab2abe012a006c35d00260064013800d0cce00a2006c00900260064147830d05ce00140088055004e3904bc988110f2e20343e585c900d600c4388871500ea132c117859d001900c600980270032) (q (ReplayFast.packedGroup 3 0x142007c00500f20bcc0424001800e0d84005800d000600041928097004205bc4358047013a007c0b34001811a001c1b084d10016000c000804302de00ec03f994500e90006005800d0006001c6b0800f0002199c47f8d4b04be03e2007c32f03b265ac2b94001800a070c18782f3007e003c0004009801205bc02b40098016000c00382ed00220024021816f00761204664401181ea1d9c08d816f00d50026012808d000635840058007328a01440708008801f01043b7803c8017001c0078055002207e400680030026149c6b0800b06720cec2bd8325012e077c0348acd137224e46868c3703a20624a1885448017) (ReplayFast.packedGroup 2 0x1000e002402a800b001a000c002833b00ba025c3a7834b004217c4435858f013a459c10c813d063e1bec33c9236800b0004004800b001a0234002800700aa000c176940525f2469c0ab81fb02064f4440687ef001e199c47f8d4b04be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39481 : (runProg 6 (evenMask 217) (s39481,get4 s39481 0) p39481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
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
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h76 h84 h86 h88 h94 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R (R Z7267 u82 82) u108 108),(R u1 Z3 1)⟩,⟨Z943,Z4583,(R Z7847 u108 108),Z943⟩,⟨Z1913,Z5712,Z1913,Z1913⟩,⟨(R u127 Z2847 127),(R (R Z6811 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3774,(R Z7397 u118 118),Z194⟩,⟨Z1273,Z4854,Z1273,Z1273⟩,⟨(R (R u106 Z2185 106) u108 108),Z5872,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3025 63),(R Z6919 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4042,(R (R (R Z7616 u40 40) u104 104) u118 118),Z455⟩,⟨(R u76 Z1426 76),Z5157,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 Z2380 106),(R (R Z6268 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3191,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3191,Z3191⟩⟩,⟨⟨Z671,Z4430,(R (R Z7751 u40 40) u104 104),Z671⟩,⟨(R Z1736 u42 42),Z5540,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2623 113),(R Z6656 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3347,(R Z7168 u118 118),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z7288 u82 82) u118 118),(R u65 Z27 65)⟩,⟨(R u20 Z985 20),Z4618,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1943,Z5740,Z1943,Z1943⟩,⟨Z2912,(R Z6843 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z272 u22 22),Z3842,(R Z7444 u85 85),(R Z272 u22 22)⟩,⟨Z1304,Z4901,Z1304,Z1304⟩,⟨Z2229,Z6018,Z2229,Z2229⟩,⟨Z3083,(R Z6970 u70 70),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z499 76),Z4155,Z7646,(R u76 Z499 76)⟩,⟨Z1492,Z5419,Z1492,Z1492⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z6422 u40 40) u104 104),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 Z3234 63),(R Z7073 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4476,(R Z7774 u118 118),(R u15 Z728 15)⟩,⟨Z1798,Z5565,Z1798,Z1798⟩,⟨(R u20 Z2667 20),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3418,(R (R Z7189 u82 82) u85 85),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,Z7328,(R u1 Z45 1)⟩,⟨(R Z1154 u24 24),Z4753,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2015,Z5766,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z6869 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R (R Z7482 u85 85) u108 108),(R u79 Z344 79)⟩,⟨Z1341,Z5109,Z1341,Z1341⟩,⟨Z2312,Z6136,Z2312,Z2312⟩,⟨Z3112,(R Z6998 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),Z4336,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5459,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2531 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),(R Z7113 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4520,(R (R Z7800 u40 40) u104 104),(R u79 Z751 79)⟩,⟨Z1832,Z5607,Z1832,Z1832⟩,⟨(R u49 Z2701 49),(R Z6746 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3495,(R (R Z7222 u82 82) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3732,Z7361,(R u65 Z127 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4816,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2115 106),Z5804,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2994 106),(R Z6893 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z408 1),Z3978,Z7594,(R u1 Z408 1)⟩,⟨Z1390,Z5135,Z1390,Z1390⟩,⟨Z2343,(R Z6204 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4392,(R Z7687 u118 118),(R u15 Z621 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5507,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2548 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z811,Z4547,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),Z811⟩,⟨(R (R Z1869 u104 104) u108 108),Z5654,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2776 u22 22),Z6767,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3543,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z4587,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,Z5717,Z1920,Z1920⟩,⟨Z2855,Z6815,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R Z7420 u85 85),(R u1 Z206 1)⟩,⟨Z1285,Z4859,Z1285,Z1285⟩,⟨Z2191,(R Z5962 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3045 127),(R Z6928 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4134,Z7622,(R (R Z481 u12 12) u42 42)⟩,⟨(R u76 Z1436 76),Z5163,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2384,Z6292,Z2384,Z2384⟩,⟨(R Z3200 u30 30),(R (R Z7051 u82 82) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z689,Z4438,Z7756,Z689⟩,⟨(R u106 Z1755 106),Z5546,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2634 113),(R Z6688 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R (R Z7173 u82 82) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R (R Z7292 u82 82) u118 118),(R u65 Z32 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4674,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5745,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3849,(R Z7450 u85 85),(R u15 Z305 15)⟩,⟨(R Z1311 u30 30),Z5091,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2237 u108 108),(R Z6052 u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3091,(R (R (R Z6975 u40 40) u70 70) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z504 106),Z4172,(R Z7650 u118 118),(R u106 Z504 106)⟩,⟨(R u94 Z1530 94),Z5426,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2511 49),Z6438,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),(R Z7079 u85 85),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4502,(R (R Z7778 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1812,Z5578,Z1812,Z1812⟩,⟨Z2681,(R (R Z6729 u70 70) u118 118),Z2681,Z2681⟩,⟨Z3454,(R (R Z7194 u82 82) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3699,Z7333,(R (R Z87 u70 70) u82 82)⟩,⟨Z1174,Z4759,Z1174,Z1174⟩,⟨(R Z2027 u104 104),Z5778,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2969,(R (R Z6876 u108 108) u118 118),Z2969,Z2969⟩⟩,⟨⟨Z354,Z3879,Z7570,Z354⟩,⟨Z1363,Z5114,Z1363,Z1363⟩,⟨(R Z2318 u47 47),(R Z6152 u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3120 u108 108),(R (R Z7007 u70 70) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z602 76),Z4358,(R (R Z7672 u40 40) u104 104),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5464,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6549 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4524,Z7807,(R u79 Z757 79)⟩,⟨(R Z1840 u40 40),Z5616,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2717 49),(R Z6751 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3508,(R Z7228 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z139,Z3741,(R (R (R Z7378 u40 40) u104 104) u108 108),Z139⟩,⟨Z1239,Z4823,Z1239,Z1239⟩,⟨(R u106 Z2167 106),Z5809,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3004,(R (R Z6901 u70 70) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z421 1),Z3998,(R (R Z7598 u40 40) u104 104),(R u1 Z421 1)⟩,⟨Z1395,Z5142,Z1395,Z1395⟩,⟨Z2348,(R Z6210 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4404,(R Z7736 u108 108),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5515,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4551,(R (R Z7829 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,Z5660,Z1885,Z1885⟩,⟨Z2806,Z6775,Z2806,Z2806⟩,⟨Z3561,(R Z7254 u82 82),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R (R Z7278 u82 82) u108 108),(R u65 Z19 65)⟩,⟨Z969,Z4600,Z969,Z969⟩,⟨Z1929,Z5723,Z1929,Z1929⟩,⟨(R Z2881 u24 24),(R (R Z6822 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3823,(R Z7426 u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1290,Z4866,Z1290,Z1290⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨(R u127 Z3056 127),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4142,Z7627,(R (R Z485 u12 12) u42 42)⟩,⟨Z1465,Z5181,Z1465,Z1465⟩,⟨(R Z2398 u112 112),(R Z6316 u85 85),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u94 Z3210 94),(R (R Z7061 u40 40) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z695 u30 30),Z4452,(R Z7760 u108 108),(R Z695 u30 30)⟩,⟨Z1770,Z5551,Z1770,Z1770⟩,⟨(R u20 Z2654 20),(R Z6712 u118 118),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3392,(R Z7179 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R (R (R Z7300 u40 40) u85 85) u104 104),(R u1 Z37 1)⟩,⟨(R Z1044 u22 22),Z4688,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5752,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6858 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R u15 Z320 15)⟩,⟨Z1318,Z5099,Z1318,Z1318⟩,⟨(R u48 Z2247 48),(R Z6080 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3095,(R Z6979 u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4188,Z7657,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5438,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2522 49),(R (R Z6466 u40 40) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3250 127),Z7098,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4512,(R Z7788 u108 108),(R u79 Z743 79)⟩,⟨Z1817,Z5585,Z1817,Z1817⟩,⟨Z2690,Z6735,Z2690,Z2690⟩,⟨Z3460,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7338 u108 108),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4799,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2095,Z5786,Z2095,Z2095⟩,⟨Z2980,(R Z6881 u118 118),Z2980,Z2980⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3884,Z7574,(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,Z5122,Z1370,Z1370⟩,⟨Z2328,(R Z6172 u82 82),Z2328,Z2328⟩,⟨Z3124,(R Z7012 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z612 76),Z4370,(R Z7679 u108 108),(R u76 Z612 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5476,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6572,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7135 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4535,(R Z7813 u118 118),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1847,Z5623,Z1847,Z1847⟩,⟨(R u113 Z2743 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,(R Z7232 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3760,(R (R Z7382 u40 40) u104 104),(R u20 Z160 20)⟩,⟨Z1247,Z4829,Z1247,Z1247⟩,⟨(R u106 Z2171 106),Z5826,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3008 106),(R (R Z6908 u70 70) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4007,Z7604,(R u65 Z437 65)⟩,⟨(R u20 Z1403 20),Z5147,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2356,(R Z6222 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3164 127),(R Z7035 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4414,Z7742,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5529,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z6640 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3319,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z879 20),Z4566,(R Z7833 u108 108),(R u20 Z879 20)⟩,⟨Z1899,Z5671,Z1899,Z1899⟩,⟨(R u63 Z2815 63),(R Z6781 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R (R Z7284 u82 82) u108 108),(R u65 Z23 65)⟩,⟨(R u20 Z978 20),Z4610,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1933,Z5729,Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u40 40),Z6828,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3829,(R Z7430 u85 85),Z262⟩,⟨Z1297,Z4873,Z1297,Z1297⟩,⟨(R Z2210 u47 47),(R (R Z6002 u40 40) u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3063 127),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4150,(R Z7632 u118 118),(R u106 Z495 106)⟩,⟨(R Z1471 u30 30),Z5186,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2467 48),(R (R Z6332 u85 85) u108 108),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u94 Z3222 94),Z7065,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z713 94),Z4466,(R Z7764 u118 118),(R u94 Z713 94)⟩,⟨Z1789,Z5557,Z1789,Z1789⟩,⟨(R u20 Z2663 20),(R Z6718 u70 70),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3399,(R Z7184 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z7322,(R u1 Z41 1)⟩,⟨Z1049,Z4704,Z1049,Z1049⟩,⟨Z1990,Z5758,Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3864,(R (R (R Z7473 u40 40) u85 85) u104 104),(R u79 Z335 79)⟩,⟨(R u94 Z1326 94),Z5104,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6102 u82 82),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3101,(R Z6993 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z550 79),Z4322,(R Z7662 u108 108),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5452,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2527 113),Z6482,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R Z7102 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4516,(R Z7796 u118 118),(R u79 Z747 79)⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨(R Z2697 u84 84),(R (R Z6741 u40 40) u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3488,(R Z7218 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,(R (R Z7355 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4812,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2108 u42 42),Z5791,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6885 u70 70),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u88 Z385 88),Z3915,Z7588,(R u88 Z385 88)⟩,⟨Z1381,Z5128,Z1381,Z1381⟩,⟨Z2339,(R Z6184 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3136 63),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4379,(R Z7683 u118 118),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1629 u30 30),Z5500,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2544 49),(R Z6584 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),Z7139,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4543,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5642,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2765,(R (R Z6762 u82 82) u118 118),Z2765,Z2765⟩,⟨Z3536,(R (R Z7236 u82 82) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3764,Z7392,(R u76 Z178 76)⟩,⟨Z1261,Z4849,Z1261,Z1261⟩,⟨(R u106 Z2181 106),Z5862,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3018,(R (R Z6913 u70 70) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4018,(R (R Z7612 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u20 Z1412 20),Z5152,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u48 Z2363 48),Z6244,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3177,(R Z7040 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R Z7746 u118 118),(R u79 Z658 79)⟩,⟨Z1712,Z5534,Z1712,Z1712⟩,⟨(R u49 Z2608 49),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3324,(R Z7164 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u20 Z923 20),Z4577,(R Z7842 u118 118),(R u20 Z923 20)⟩,⟨Z1906,Z5700,Z1906,Z1906⟩,⟨(R u127 Z2837 127),(R Z6792 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3579,(R (R Z7263 u82 82) u118 118),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R (R Z7270 u82 82) u118 118),(R u1 Z4 1)⟩,⟨Z960,Z4584,(R (R Z7848 u108 108) u118 118),Z960⟩,⟨Z1917,Z5714,Z1917,Z1917⟩,⟨(R u127 Z2849 127),Z6812,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3793,(R Z7411 u85 85),(R u1 Z199 1)⟩,⟨Z1274,Z4856,Z1274,Z1274⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5886 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3031 63),(R Z6920 u70 70),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,Z4046,(R (R Z7617 u40 40) u104 104),Z459⟩,⟨Z1427,Z5159,Z1427,Z1427⟩,⟨(R u106 Z2381 106),Z6272,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3194,(R Z7047 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z676,Z4432,(R (R (R Z7752 u40 40) u104 104) u118 118),Z676⟩,⟨(R Z1737 u42 42),Z5541,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2624 113),(R Z6668 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R Z7170 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7289 u82 82),(R u65 Z28 65)⟩,⟨(R u20 Z986 20),Z4620,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1944,Z5741,Z1944,Z1944⟩,⟨(R u49 Z2914 49),Z6844,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3845,(R (R (R Z7446 u40 40) u85 85) u104 104),(R Z273 u22 22)⟩,⟨Z1308,Z4903,Z1308,Z1308⟩,⟨Z2230,(R Z6024 u118 118),Z2230,Z2230⟩,⟨Z3085,(R Z6972 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4156,(R Z7647 u108 108),(R u106 (R u76 Z500 76) 106)⟩,⟨(R Z1499 u85 85),Z5420,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z6424 u40 40) u104 104),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u63 Z3237 63),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4480,Z7775,(R u15 Z729 15)⟩,⟨Z1799,Z5574,Z1799,Z1799⟩,⟨Z2668,(R (R Z6726 u70 70) u108 108),Z2668,Z2668⟩,⟨Z3420,(R (R Z7190 u82 82) u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,Z7329,(R u65 Z63 65)⟩,⟨(R u88 Z1161 88),Z4754,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2016,Z5767,Z2016,Z2016⟩,⟨Z2961,Z6873,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R (R Z7488 u85 85) u118 118),(R u79 Z346 79)⟩,⟨Z1343,Z5110,Z1343,Z1343⟩,⟨Z2313,(R (R Z6142 u40 40) u104 104),Z2313,Z2313⟩,⟨Z3115,(R (R Z6999 u70 70) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z593 76),Z4338,(R (R Z7669 u40 40) u104 104),(R u76 Z593 76)⟩,⟨(R u94 Z1549 94),Z5461,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2532 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z7115,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4521,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u79 Z752 79)⟩,⟨Z1833,Z5608,Z1833,Z1833⟩,⟨(R u49 Z2706 49),Z6747,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R Z7223 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R (R Z7363 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1235,Z4817,Z1235,Z1235⟩,⟨(R u106 Z2116 106),Z5805,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2995,(R (R (R Z6894 u40 40) u70 70) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z411 1),Z3990,(R Z7595 u118 118),(R u1 Z411 1)⟩,⟨Z1392,Z5138,Z1392,Z1392⟩,⟨Z2344,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2344,Z2344⟩,⟨Z3149,(R Z7026 u70 70),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z622 15),Z4398,Z7733,(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5508,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2549 49),(R Z6612 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),Z7146,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4548,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5655,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2777 u22 22),Z6769,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3553,(R Z7251 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u1 Z15 1)⟩,⟨(R Z965 u84 84),Z4588,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1922,Z5719,Z1922,Z1922⟩,⟨Z2859,Z6817,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),Z3814,(R Z7422 u85 85),(R u1 Z213 1)⟩,⟨Z1286,Z4862,Z1286,Z1286⟩,⟨Z2192,(R Z5964 u82 82),Z2192,Z2192⟩,⟨(R u127 Z3049 127),(R Z6929 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4136,(R Z7623 u108 108),(R (R Z482 u12 12) u42 42)⟩,⟨(R u76 Z1439 76),Z5164,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u106 Z2391 106),(R Z6300 u85 85),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3201 u30 30),(R Z7053 u85 85),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),Z4446,(R Z7757 u118 118),(R Z692 u30 30)⟩,⟨(R u106 Z1756 106),Z5548,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2635 113),Z6690,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3376,(R Z7175 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7294 u85 85),(R u65 Z34 65)⟩,⟨(R (R u20 Z993 20) u24 24),Z4676,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5746,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u49 Z2927 49),(R Z6851 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R (R Z7451 u85 85) u118 118),(R u15 Z308 15)⟩,⟨(R Z1314 u30 30),Z5092,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2238 u108 108),(R Z6068 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3092,(R Z6976 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z512,Z4182,Z7651,Z512⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5429,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2514 49),(R Z6444 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7081 u85 85),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4506,(R (R Z7779 u40 40) u104 104),(R u15 Z738 15)⟩,⟨Z1813,Z5579,Z1813,Z1813⟩,⟨Z2684,(R Z6730 u70 70),Z2684,Z2684⟩,⟨Z3455,(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z7335,Z88⟩,⟨(R Z1181 u85 85),Z4763,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2028 u104 104),Z5780,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2972,(R Z6877 u108 108),Z2972,Z2972⟩⟩,⟨⟨Z364,Z3880,(R (R Z7571 u40 40) u104 104),Z364⟩,⟨Z1364,Z5116,Z1364,Z1364⟩,⟨(R Z2319 u47 47),Z6158,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3121 u108 108),(R Z7008 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z603 76),Z4362,(R Z7673 u108 108),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5467,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6552 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,Z7131,Z3264,Z3264⟩⟩,⟨⟨Z758,Z4530,(R Z7808 u108 108),Z758⟩,⟨(R Z1841 u40 40),Z5617,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u49 Z2718 49),(R Z6752 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3510,(R Z7229 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R (R Z7379 u40 40) u104 104),Z141⟩,⟨Z1241,Z4824,Z1241,Z1241⟩,⟨(R u106 Z2168 106),Z5810,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3005 106),(R (R Z6904 u70 70) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4002,Z7599,(R u1 Z424 1)⟩,⟨(R u20 Z1396 20),Z5143,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u48 Z2350 48),(R Z6212 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3154 127),(R Z7031 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4409,(R Z7739 u118 118),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5519,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R Z3316 u112 112),(R (R (R Z7153 u40 40) u104 104) u108 108),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4552,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z5661,Z1886,Z1886⟩,⟨(R u63 Z2808 63),Z6776,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3563,(R (R Z7255 u82 82) u118 118),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R (R Z7281 u82 82) u118 118),(R u65 Z20 65)⟩,⟨(R u20 Z972 20),Z4602,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1930,Z5724,Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6824 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3826,(R (R (R Z7427 u40 40) u85 85) u104 104),Z249⟩,⟨Z1291,Z4867,Z1291,Z1291⟩,⟨Z2199,Z5992,Z2199,Z2199⟩,⟨(R u127 Z3057 127),(R Z6959 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4144,(R Z7628 u118 118),(R u76 Z486 76)⟩,⟨(R Z1468 u30 30),Z5182,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6322 u40 40) u85 85) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3213 94),Z7062,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z703 94),Z4458,(R (R Z7761 u108 108) u118 118),(R u94 Z703 94)⟩,⟨Z1782,Z5553,Z1782,Z1782⟩,⟨(R u20 Z2656 20),(R Z6713 u70 70),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3394,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7304 u85 85),(R u1 Z38 1)⟩,⟨(R Z1045 u22 22),Z4690,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5753,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6861 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R (R (R Z7470 u40 40) u85 85) u104 104),(R u79 Z328 79)⟩,⟨(R u94 Z1320 94),Z5100,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 Z2248 48),(R (R Z6081 u70 70) u108 108),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3096,(R (R Z6980 u70 70) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4314,Z7659,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5441,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2524 49),(R (R Z6468 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),Z7099,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4513,(R (R Z7789 u108 108) u118 118),(R u79 Z744 79)⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2694,Z6736,Z2694,Z2694⟩,⟨Z3464,(R (R Z7201 u82 82) u85 85),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,Z7339,(R u1 Z104 1)⟩,⟨(R u88 Z1216 88),Z4802,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2096,Z5787,Z2096,Z2096⟩,⟨Z2983,Z6882,Z2983,Z2983⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3885,Z7575,(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,Z5124,Z1371,Z1371⟩,⟨Z2329,(R (R Z6174 u82 82) u85 85),Z2329,Z2329⟩,⟨(R u63 Z3125 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4374,(R (R Z7680 u108 108) u118 118),(R (R u76 Z613 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5479,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,(R (R Z6574 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u63 Z3268 63),Z7136,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4536,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u15 Z766 15)⟩,⟨Z1848,Z5627,Z1848,Z1848⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6759 u82 82) u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3522,(R (R Z7233 u82 82) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3761,(R Z7388 u108 108),(R Z163 u12 12)⟩,⟨Z1248,Z4836,Z1248,Z1248⟩,⟨(R u106 Z2172 106),Z5855,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3010 106),(R (R Z6909 u70 70) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,Z7606,(R u65 Z440 65)⟩,⟨(R u20 Z1405 20),Z5148,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2357,(R (R Z6226 u82 82) u118 118),Z2357,Z2357⟩,⟨(R u127 Z3165 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4416,(R Z7743 u108 108),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5530,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6641 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R (R Z7157 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z889 u22 22),Z4568,(R Z7834 u108 108),(R Z889 u22 22)⟩,⟨Z1900,Z5675,Z1900,Z1900⟩,⟨(R u63 Z2824 63),(R Z6783 u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3574,(R Z7259 u82 82),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u65 Z24 65)⟩,⟨(R u20 Z979 20),Z4612,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1934,Z5730,Z1934,Z1934⟩,⟨(R u88 Z2892 88),Z6839,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z268 u22 22),Z3830,(R Z7431 u85 85),(R Z268 u22 22)⟩,⟨Z1298,Z4874,Z1298,Z1298⟩,⟨(R Z2211 u47 47),(R (R Z6004 u40 40) u104 104),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3068,(R (R Z6966 u70 70) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z496 76),Z4152,Z7643,(R u76 Z496 76)⟩,⟨(R u94 Z1479 94),Z5190,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z6348 u85 85),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R Z3224 u118 118),(R Z7066 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u94 Z716 94),Z4468,(R Z7766 u118 118),(R u94 Z716 94)⟩,⟨Z1791,Z5558,Z1791,Z1791⟩,⟨Z2664,(R Z6719 u70 70),Z2664,Z2664⟩,⟨Z3412,(R Z7185 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R (R Z7325 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1129,Z4722,Z1129,Z1129⟩,⟨(R (R Z1999 u40 40) u47 47),Z5759,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2953 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,(R Z7478 u85 85),(R u79 Z340 79)⟩,⟨(R u94 Z1327 94),Z5105,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2295,(R Z6104 u82 82),Z2295,Z2295⟩,⟨Z3106,(R (R (R Z6994 u40 40) u70 70) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),Z4326,Z7664,(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5454,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2528 113),(R Z6486 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),Z7104,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4517,(R (R Z7797 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1826,Z5603,Z1826,Z1826⟩,⟨(R Z2698 u84 84),(R Z6743 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3489,(R Z7219 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R Z7357 u108 108),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4813,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2110 106),Z5793,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2989 u42 42),(R Z6888 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z396 88),Z3918,(R (R Z7590 u40 40) u104 104),(R u88 Z396 88)⟩,⟨Z1382,Z5129,Z1382,Z1382⟩,⟨Z2340,(R Z6186 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3137 63),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4382,Z7684,(R (R u76 Z617 76) u108 108)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5501,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2545 49),(R Z6596 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7142,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4544,(R (R Z7822 u40 40) u104 104),(R u79 Z786 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5650,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2767,(R Z6763 u82 82),Z2767,Z2767⟩,⟨Z3538,(R Z7237 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3765,(R Z7393 u118 118),(R u76 Z182 76)⟩,⟨Z1262,Z4850,Z1262,Z1262⟩,⟨(R u106 Z2182 106),Z5866,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3019 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4026,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z449 65)⟩,⟨(R Z1417 u12 12),Z5154,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u48 Z2364 48),Z6256,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3182,(R Z7041 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),Z4424,(R (R Z7748 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R Z1733 u42 42),Z5536,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2610 49),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R (R Z7165 u108 108) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u20 Z924 20),Z4578,(R Z7843 u108 108),(R u20 Z924 20)⟩,⟨Z1907,Z5708,Z1907,Z1907⟩,⟨(R u127 Z2840 127),Z6806,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3585,(R Z7264 u82 82),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z5 1)⟩,⟨Z961,Z4585,(R Z7849 u118 118),Z961⟩,⟨Z1918,Z5715,Z1918,Z1918⟩,⟨(R u127 Z2850 127),(R Z6813 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R Z7413 u85 85),(R u1 Z200 1)⟩,⟨Z1282,Z4857,Z1282,Z1282⟩,⟨(R (R u106 Z2188 106) u108 108),Z5902,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3036 63),(R Z6922 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z465,Z4130,(R Z7618 u108 108),Z465⟩,⟨(R u76 Z1430 76),Z5160,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2382,(R Z6276 u108 108),Z2382,Z2382⟩,⟨Z3198,(R (R Z7048 u82 82) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z680,Z4434,(R (R Z7753 u40 40) u104 104),Z680⟩,⟨(R u106 Z1749 106),Z5542,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2632 113),Z6672,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,Z7171,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R (R Z7290 u82 82) u118 118),(R u65 Z29 65)⟩,⟨(R u20 Z990 20),Z4638,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1946 u40 40),Z5742,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6846 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z300,Z3847,(R Z7447 u85 85),Z300⟩,⟨(R Z1309 u30 30),Z5088,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2235,Z6026,Z2235,Z2235⟩,⟨Z3086,(R Z6973 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4168,Z7648,(R u106 (R u76 Z501 76) 106)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5422,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2509 49),Z6428,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),(R Z7076 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R (R Z7776 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1800,Z5575,Z1800,Z1800⟩,⟨Z2678,(R Z6727 u70 70),Z2678,Z2678⟩,⟨Z3451,(R (R Z7192 u82 82) u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z7330 u118 118),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),Z4757,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2024 u104 104),Z5774,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R Z6874 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z349,Z3875,Z7568,Z349⟩,⟨Z1357,Z5112,Z1357,Z1357⟩,⟨(R Z2316 u47 47),(R (R Z6144 u40 40) u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3118 u108 108),(R Z7001 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z594 76),Z4346,(R (R Z7670 u40 40) u104 104),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5462,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),(R Z7116 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4522,(R (R Z7802 u40 40) u104 104),(R u79 Z753 79)⟩,⟨Z1834,Z5611,Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R Z6748 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7224 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z7367,(R u65 Z129 65)⟩,⟨Z1236,Z4820,Z1236,Z1236⟩,⟨(R u106 Z2119 106),Z5806,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z2997 106),(R Z6895 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z414 1),Z3994,Z7596,(R u1 Z414 1)⟩,⟨Z1393,Z5139,Z1393,Z1393⟩,⟨Z2345,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R (R Z7028 u70 70) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4400,(R (R Z7734 u40 40) u104 104),(R u15 Z630 15)⟩,⟨(R u88 Z1650 88),Z5510,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2550 49),(R (R Z6629 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),(R Z7147 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4549,(R (R Z7827 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z5657,Z1871,Z1871⟩,⟨(R Z2778 u22 22),(R (R Z6772 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3557,(R (R Z7252 u82 82) u108 108),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),Z4590,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,Z5720,Z1923,Z1923⟩,⟨Z2860,Z6819,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3816,(R Z7424 u85 85),(R u65 Z233 65)⟩,⟨Z1287,Z4863,Z1287,Z1287⟩,⟨Z2193,Z5968,Z2193,Z2193⟩,⟨(R u127 Z3050 127),(R Z6931 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4138,(R Z7624 u108 108),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1442 u84 84),Z5178,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u106 Z2392 106),(R Z6302 u85 85),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R Z3202 u30 30),Z7055,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z693,Z4448,Z7758,Z693⟩,⟨Z1761,Z5549,Z1761,Z1761⟩,⟨(R u113 Z2636 113),(R Z6702 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R Z7176 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3654,(R Z7295 u85 85),Z35⟩,⟨(R (R u20 Z995 20) u24 24),Z4684,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5750,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2929 49),(R Z6854 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R Z7460 u85 85),(R u15 Z309 15)⟩,⟨(R u94 Z1315 94),Z5093,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2240 u108 108),(R (R (R Z6074 u40 40) u70 70) u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,(R (R Z6977 u70 70) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z524 15),Z4184,Z7652,(R u15 Z524 15)⟩,⟨(R u94 Z1533 94),Z5430,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2515 49),Z6448,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z7095,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4508,(R (R Z7781 u40 40) u104 104),(R (R u15 Z741 15) u47 47)⟩,⟨Z1814,Z5580,Z1814,Z1814⟩,⟨Z2685,(R Z6731 u82 82),Z2685,Z2685⟩,⟨Z3456,(R (R Z7196 u82 82) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R (R Z7336 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4765,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2029,Z5781,Z2029,Z2029⟩,⟨Z2976,Z6878,Z2976,Z2976⟩⟩,⟨⟨(R Z374 u24 24),Z3881,Z7572,(R Z374 u24 24)⟩,⟨Z1366,Z5117,Z1366,Z1366⟩,⟨Z2326,(R Z6164 u118 118),Z2326,Z2326⟩,⟨(R Z3122 u108 108),(R (R (R Z7009 u40 40) u70 70) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 Z605 76),Z4364,Z7675,(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5471,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6564 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),(R Z7132 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4533,(R (R Z7810 u108 108) u118 118),(R u15 Z760 15)⟩,⟨(R Z1843 u40 40),Z5620,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2719 49),(R Z6754 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3514,(R Z7230 u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3758,(R (R Z7380 u40 40) u104 104),(R u20 Z147 20)⟩,⟨Z1242,Z4825,Z1242,Z1242⟩,⟨(R u106 Z2169 106),Z5814,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3006,(R (R Z6905 u70 70) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z426 1),Z4005,(R Z7600 u108 108),(R u1 Z426 1)⟩,⟨Z1398,Z5145,Z1398,Z1398⟩,⟨(R u48 Z2351 48),(R (R Z6216 u82 82) u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3162 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4411,Z7740,(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5520,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,(R (R Z7154 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4554,(R (R Z7831 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,Z5662,Z1894,Z1894⟩,⟨(R u63 Z2811 63),(R Z6777 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3564,(R Z7256 u82 82),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7282 u82 82),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),Z4603,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1931,Z5726,Z1931,Z1931⟩,⟨(R (R Z2883 u24 24) u40 40),Z6826,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3827,(R Z7428 u85 85),Z258⟩,⟨Z1292,Z4870,Z1292,Z1292⟩,⟨Z2203,Z5996,Z2203,Z2203⟩,⟨(R u127 Z3061 127),(R Z6961 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4146,(R Z7630 u118 118),(R u106 (R u76 Z489 76) 106)⟩,⟨(R Z1469 u30 30),Z5184,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3216 94),(R Z7063 u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z707 94),Z4462,(R Z7762 u108 108),(R u94 Z707 94)⟩,⟨Z1787,Z5554,Z1787,Z1787⟩,⟨(R u20 Z2657 20),(R (R Z6714 u70 70) u82 82),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3395,(R Z7182 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R Z7306 u85 85),(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),Z4692,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1977,Z5755,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3862,(R (R (R Z7471 u40 40) u85 85) u104 104),(R u79 Z331 79)⟩,⟨(R u94 Z1321 94),Z5101,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2250,(R Z6090 u70 70),Z2250,Z2250⟩,⟨Z3097,(R Z6981 u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4316,(R (R Z7660 u40 40) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1538 94),Z5444,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2525 113),Z6472,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4514,(R Z7790 u108 108),(R u79 Z745 79)⟩,⟨Z1820,Z5587,Z1820,Z1820⟩,⟨(R Z2695 u84 84),Z6738,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3465,(R Z7215 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z113,Z3719,(R Z7341 u118 118),Z113⟩,⟨(R u88 Z1217 88),Z4810,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2104 u42 42),Z5788,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2986 u42 42),(R Z6883 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3886,(R Z7576 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,Z5125,Z1375,Z1375⟩,⟨Z2330,(R (R Z6176 u82 82) u85 85),Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4377,(R Z7681 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1606,Z5486,Z1606,Z1606⟩,⟨(R u49 Z2542 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),Z7137,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4541,(R (R Z7819 u40 40) u104 104),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1854,Z5638,Z1854,Z1854⟩,⟨Z2755,(R Z6760 u82 82),Z2755,Z2755⟩,⟨Z3524,(R Z7234 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3762,(R Z7389 u108 108),(R u76 Z172 76)⟩,⟨Z1259,Z4837,Z1259,Z1259⟩,⟨(R u106 Z2179 106),Z5856,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3011 106),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4010,(R Z7607 u108 108),(R u65 Z441 65)⟩,⟨Z1407,Z5149,Z1407,Z1407⟩,⟨Z2358,(R (R Z6228 u82 82) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z7037 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4418,Z7744,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5532,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6642 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,(R Z7158 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z917,Z4570,(R (R Z7835 u108 108) u118 118),Z917⟩,⟨Z1901,Z5678,Z1901,Z1901⟩,⟨(R u63 Z2826 63),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3575,(R (R Z7260 u82 82) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R (R Z7286 u82 82) u108 108),(R u65 Z25 65)⟩,⟨(R u20 Z980 20),Z4614,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1941,Z5731,Z1941,Z1941⟩,⟨(R u88 Z2903 88),Z6840,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z270 u22 22),Z3831,(R (R Z7432 u85 85) u118 118),(R Z270 u22 22)⟩,⟨Z1302,Z4892,Z1302,Z1302⟩,⟨(R Z2212 u47 47),Z6008,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3071,(R Z6968 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z497 76),Z4153,Z7644,(R u76 Z497 76)⟩,⟨(R u94 Z1480 94),Z5191,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6412,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u63 Z3232 63),Z7067,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4470,Z7767,(R Z719 u70 70)⟩,⟨Z1796,Z5561,Z1796,Z1796⟩,⟨(R u20 Z2665 20),(R Z6721 u70 70),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3415,(R (R Z7186 u82 82) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,Z7326,(R u1 Z43 1)⟩,⟨Z1145,Z4728,Z1145,Z1145⟩,⟨(R (R Z2001 u40 40) u47 47),Z5760,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2955 113),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R (R Z7480 u85 85) u108 108),(R u79 Z341 79)⟩,⟨(R u94 Z1333 94),Z5106,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2300,Z6120,Z2300,Z2300⟩,⟨Z3108,(R Z6995 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z555 79),Z4330,(R Z7665 u118 118),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5455,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2529 113),Z6492,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),(R Z7105 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4518,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u79 Z749 79)⟩,⟨Z1827,Z5605,Z1827,Z1827⟩,⟨(R Z2699 u84 84),Z6744,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3491,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,Z7359,(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4814,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2112 106),Z5794,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2990 u42 42),(R Z6891 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3923,Z7591,(R (R Z401 u70 70) u104 104)⟩,⟨Z1388,Z5130,Z1388,Z1388⟩,⟨Z2341,(R Z6196 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3138 63),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z618,Z4384,(R Z7685 u118 118),Z618⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5502,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2546 49),Z6600,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z7143 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4545,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1867 u104 104),Z5652,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2774,(R Z6764 u85 85),Z2774,Z2774⟩,⟨Z3540,(R Z7248 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3767,(R Z7395 u118 118),(R u76 Z185 76)⟩,⟨Z1264,Z4851,Z1264,Z1264⟩,⟨(R (R u106 Z2183 106) u108 108),Z5867,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4028,(R (R Z7614 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u76 Z1423 76),Z5155,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2368,Z6260,Z2368,Z2368⟩,⟨Z3185,(R Z7043 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z660 79),Z4426,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 Z660 79)⟩,⟨(R Z1734 u42 42),Z5537,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2621 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R Z7166 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u20 Z925 20),Z4579,(R (R Z7844 u108 108) u118 118),(R u20 Z925 20)⟩,⟨Z1911,Z5709,Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6808,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3589,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u1 Z9 1)⟩,⟨Z963,Z4586,(R Z7852 u118 118),Z963⟩,⟨Z1919,Z5716,Z1919,Z1919⟩,⟨(R u127 Z2852 127),Z6814,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R (R (R Z7416 u40 40) u85 85) u104 104),(R u1 Z201 1)⟩,⟨Z1283,Z4858,Z1283,Z1283⟩,⟨Z2189,Z5960,Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4132,(R Z7621 u118 118),(R Z480 u12 12)⟩,⟨(R u76 Z1432 76),Z5162,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2383,(R Z6288 u118 118),Z2383,Z2383⟩,⟨(R Z3199 u30 30),(R Z7050 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z682,Z4436,(R Z7754 u108 108),Z682⟩,⟨(R u106 Z1752 106),Z5545,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2633 113),(R (R Z6681 u108 108) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R Z7172 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7291 u82 82),(R u65 Z31 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z4642,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1955,Z5744,Z1955,Z1955⟩,⟨(R u49 Z2920 49),Z6847,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R (R Z7448 u85 85) u108 108),(R u15 Z302 15)⟩,⟨(R Z1310 u30 30),Z5090,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2236 u108 108),Z6028,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3087,(R Z6974 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z503 106),Z4170,Z7649,(R u106 Z503 106)⟩,⟨(R u94 Z1529 94),Z5423,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2510 49),(R Z6432 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3240 63),(R (R Z7077 u85 85) u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4494,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u15 Z732 15)⟩,⟨Z1808,Z5576,Z1808,Z1808⟩,⟨Z2679,(R Z6728 u70 70),Z2679,Z2679⟩,⟨Z3452,(R (R Z7193 u82 82) u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,Z7331,(R u65 Z70 65)⟩,⟨(R u88 Z1165 88),Z4758,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2025 u104 104),Z5776,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2966,(R Z6875 u108 108),Z2966,Z2966⟩⟩,⟨⟨Z353,Z3878,Z7569,Z353⟩,⟨Z1362,Z5113,Z1362,Z1362⟩,⟨(R Z2317 u47 47),Z6148,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3119,(R (R (R Z7002 u40 40) u70 70) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z599 76),Z4350,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5463,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6548,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3262 127),Z7128,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4523,(R Z7806 u118 118),(R u79 Z754 79)⟩,⟨Z1838,Z5615,Z1838,Z1838⟩,⟨(R u49 Z2713 49),(R (R Z6749 u82 82) u85 85),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3505,(R (R Z7225 u82 82) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R (R Z7377 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1238,Z4821,Z1238,Z1238⟩,⟨Z2135,Z5808,Z2135,Z2135⟩,⟨(R u106 Z3003 106),(R Z6898 u70 70),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3996,Z7597,(R u1 Z415 1)⟩,⟨Z1394,Z5140,Z1394,Z1394⟩,⟨Z2347,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4402,Z7735,(R u15 Z631 15)⟩,⟨Z1659,Z5511,Z1659,Z1659⟩,⟨(R u49 Z2551 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),(R Z7150 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4550,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,Z5658,Z1873,Z1873⟩,⟨(R Z2779 u22 22),(R Z6774 u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3560,(R Z7253 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z4592,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z5722,Z1924,Z1924⟩,⟨Z2870,Z6820,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R Z7425 u85 85),(R u65 Z238 65)⟩,⟨Z1288,Z4865,Z1288,Z1288⟩,⟨Z2197,Z5978,Z2197,Z2197⟩,⟨(R u127 Z3051 127),(R (R Z6933 u70 70) u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4140,(R Z7626 u108 108),(R Z484 u42 42)⟩,⟨Z1447,Z5180,Z1447,Z1447⟩,⟨(R u106 Z2393 106),(R Z6312 u85 85),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3203 u30 30),Z7058,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z694 u30 30),Z4450,(R Z7759 u108 108),(R Z694 u30 30)⟩,⟨Z1765,Z5550,Z1765,Z1765⟩,⟨Z2647,Z6706,Z2647,Z2647⟩,⟨Z3380,(R Z7178 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R Z7297 u85 85),(R u1 Z36 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4686,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5751,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),Z6855,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3859,(R (R Z7463 u85 85) u108 108),(R u15 Z317 15)⟩,⟨Z1317,Z5097,Z1317,Z1317⟩,⟨Z2241,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2241,Z2241⟩,⟨Z3094,(R Z6978 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),Z4186,(R (R Z7653 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5433,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2518 49),Z6458,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z7097,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4510,(R Z7785 u118 118),(R u79 Z742 79)⟩,⟨Z1815,Z5584,Z1815,Z1815⟩,⟨Z2687,(R Z6733 u85 85),Z2687,Z2687⟩,⟨Z3458,(R (R Z7199 u82 82) u85 85),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,Z7337,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4766,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨Z2978,(R Z6879 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z375 u40 40),Z3883,(R Z7573 u108 108),(R Z375 u40 40)⟩,⟨Z1369,Z5118,Z1369,Z1369⟩,⟨Z2327,Z6168,Z2327,Z2327⟩,⟨(R Z3123 u108 108),(R Z7010 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z608 76),Z4366,(R Z7676 u118 118),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5472,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2539 113),Z6568,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3266 63),Z7134,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4534,(R Z7811 u108 108),(R u15 Z761 15)⟩,⟨(R Z1844 u40 40),Z5622,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2738 113),(R Z6755 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3759,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u20 Z153 20)⟩,⟨Z1245,Z4827,Z1245,Z1245⟩,⟨(R u106 Z2170 106),Z5816,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3007 106),(R (R Z6907 u70 70) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4006,Z7602,(R u65 Z434 65)⟩,⟨(R u20 Z1399 20),Z5146,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u48 Z2352 48),(R Z6218 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3163 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4412,(R (R Z7741 u40 40) u104 104),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6638 u40 40) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3318,(R (R Z7155 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z878 20),Z4556,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u20 Z878 20)⟩,⟨Z1896,Z5669,Z1896,Z1896⟩,⟨(R u63 Z2814 63),Z6778,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3566,(R Z7257 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R (R Z7283 u82 82) u108 108),(R u65 Z22 65)⟩,⟨(R u20 Z974 20),Z4604,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1932,Z5727,Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6827 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z260,Z3828,(R (R Z7429 u85 85) u108 108),Z260⟩,⟨Z1296,Z4871,Z1296,Z1296⟩,⟨Z2204,Z6000,Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R Z6962 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4148,Z7631,(R u106 Z492 106)⟩,⟨(R Z1470 u30 30),Z5185,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6328 u85 85),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3219 94),Z7064,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z709 94),Z4464,Z7763,(R u94 Z709 94)⟩,⟨Z1788,Z5556,Z1788,Z1788⟩,⟨(R u20 Z2660 20),(R Z6715 u70 70),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3397,(R (R Z7183 u82 82) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7320,(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),Z4703,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1989,Z5756,Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3863,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R u79 Z334 79)⟩,⟨Z1324,Z5102,Z1324,Z1324⟩,⟨(R u48 Z2259 48),(R Z6100 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3099,(R Z6992 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4318,Z7661,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1539 94),Z5449,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2526 113),(R Z6476 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z7101,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4515,Z7795,(R u79 Z746 79)⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨(R Z2696 u84 84),Z6739,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3467,(R Z7217 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z7342,(R u65 Z115 65)⟩,⟨(R u88 Z1218 88),Z4811,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2107 u42 42),Z5790,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2987,(R (R Z6884 u70 70) u82 82),Z2987,Z2987⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3903,Z7577,(R (R Z379 u24 24) u40 40)⟩,⟨Z1376,Z5127,Z1376,Z1376⟩,⟨Z2338,(R Z6182 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4378,Z7682,(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5497,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),Z6580,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7138 u40 40) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4542,(R (R Z7820 u40 40) u104 104),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1860,Z5641,Z1860,Z1860⟩,⟨Z2764,(R Z6761 u82 82),Z2764,Z2764⟩,⟨Z3525,(R Z7235 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3763,(R Z7391 u108 108),(R u76 Z176 76)⟩,⟨Z1260,Z4838,Z1260,Z1260⟩,⟨(R u106 Z2180 106),Z5860,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3013,(R (R Z6911 u70 70) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z446 65),Z4014,Z7611,(R u65 Z446 65)⟩,⟨(R u20 Z1409 20),Z5151,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u48 Z2362 48),(R Z6232 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3175,(R (R Z7038 u82 82) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4420,Z7745,(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5533,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2606 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3323,(R Z7163 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u20 Z922 20),Z4572,(R Z7836 u108 108),(R u20 Z922 20)⟩,⟨Z1905,Z5682,Z1905,Z1905⟩,⟨(R u127 Z2834 127),(R Z6790 u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3578,(R Z7262 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z7287 u82 82),(R u65 Z26 65)⟩,⟨(R u20 Z984 20),Z4616,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1942,Z5738,Z1942,Z1942⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6841 u40 40) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z271 u22 22),Z3832,(R Z7433 u85 85),(R Z271 u22 22)⟩,⟨Z1303,Z4896,Z1303,Z1303⟩,⟨(R Z2214 u47 47),(R Z6012 u108 108),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3074,(R (R Z6969 u70 70) u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4154,(R (R Z7645 u40 40) u104 104),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u94 Z1483 94),Z5192,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6416,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3233 63),(R Z7069 u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4474,(R Z7768 u118 118),(R u15 Z726 15)⟩,⟨Z1797,Z5564,Z1797,Z1797⟩,⟨(R u20 Z2666 20),(R Z6723 u70 70),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3417,(R Z7187 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R Z7327 u108 108),(R u1 Z44 1)⟩,⟨(R Z1151 u24 24),Z4730,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5763,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2956 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3871,(R (R (R Z7481 u85 85) u108 108) u118 118),(R u79 Z343 79)⟩,⟨(R Z1338 u82 82),Z5107,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2303,Z6132,Z2303,Z2303⟩,⟨Z3110,(R Z6997 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z556 79),Z4334,(R (R Z7667 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5458,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2530 113),Z6536,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4519,(R (R Z7799 u40 40) u104 104),(R u79 Z750 79)⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨Z2700,Z6745,Z2700,Z2700⟩,⟨Z3493,(R Z7221 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,(R Z7360 u118 118),(R u65 Z126 65)⟩,⟨(R u88 Z1228 88),Z4815,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2113 106),Z5802,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2991 u42 42),(R Z6892 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z406,Z3934,(R Z7592 u108 108),Z406⟩,⟨Z1389,Z5132,Z1389,Z1389⟩,⟨Z2342,(R Z6200 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3139 63),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4388,Z7686,(R u15 Z619 15)⟩,⟨(R u94 Z1645 94),Z5506,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2547 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7144,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4546,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1868 u108 108),Z5653,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2775 u22 22),Z6766,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3542,(R Z7249 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3773,Z7396,(R Z190 u84 84)⟩,⟨Z1265,Z4853,Z1265,Z1265⟩,⟨(R (R u106 Z2184 106) u108 108),Z5868,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R (R Z7615 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1424,Z5156,Z1424,Z1424⟩,⟨(R u106 Z2379 106),(R (R Z6266 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3188,(R Z7044 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z669,Z4427,(R (R Z7750 u40 40) u104 104),Z669⟩,⟨Z1735,Z5539,Z1735,Z1735⟩,⟨(R u113 Z2622 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,Z7167,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z926 20),Z4582,(R (R Z7846 u108 108) u118 118),(R u20 Z926 20)⟩,⟨Z1912,Z5711,Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6809,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3591,(R Z7266 u82 82),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39481 ok39481)
