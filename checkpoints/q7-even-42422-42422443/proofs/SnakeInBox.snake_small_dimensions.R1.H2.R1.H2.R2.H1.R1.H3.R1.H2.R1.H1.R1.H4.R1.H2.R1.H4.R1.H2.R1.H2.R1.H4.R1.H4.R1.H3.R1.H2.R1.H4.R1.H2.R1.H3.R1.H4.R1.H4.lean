import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s24404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740904289386524) (lf 57349) (lf 57349)) (node (lf 128654538793098) (lf 117661167468602) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698602707) (lf 81370840530964) (lf 14698602707) (lf 14698602707)) (lf 1958079)) (node (node (lf 81000833945388945089052676) (lf 1080969473886650432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685058197) (lf 860290892853379092) (lf 12685058197) (lf 12685058197)) (node (lf 1990851) (lf 1062947375842918450) (lf 1990851) (lf 1990851)) (lf 3408175)) (node (node (lf 99516071190675) (lf 9298023790048298139676) (lf 99516071190675) (lf 99516071190675)) (node (lf 1135012671898730676) (lf 1099008064269221996) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1135039063399366860) (lf 134148204068956) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3195235)) (node (node (lf 6936696433977169445004) (lf 1135026961187029036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314784459) (lf 9002812825677532119052) (lf 129207314784459) (lf 129207314784459)) (lf 974965) (lf 131954818023491))) (node (node (node (lf 1597587) (lf 112160387203116) (lf 1597587) (lf 1597587)) (node (lf 11745452175) (lf 1135019269706186828) (lf 11745452175) (lf 11745452175)) (node (lf 135804116164807) (lf 1062952873400696870) (lf 135804116164807) (lf 135804116164807)) (lf 3449251)) (node (node (lf 1140973575) (lf 119861129969754) (lf 1140973575) (lf 1140973575)) (node (lf 4362543157) (lf 105014769418282) (lf 4362543157) (lf 4362543157)) (node (lf 7047274567) (lf 1062958370958917688) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 3691175943) (lf 9298239962830412316700) (lf 3691175943) (lf 3691175943)) (node (lf 1441187619047669792) (lf 6979633160) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 1974385) (lf 3482023)) (node (node (lf 1564833) (lf 1135017068938100782) (lf 1564833) (lf 1564833)) (node (lf 59928551710733) (lf 882782498953134092) (lf 59928551710733) (lf 59928551710733)) (lf 16980599003) (lf 1080947483117223952))) (node (node (node (lf 2617319431) (lf 1135002773810544686) (lf 2617319431) (lf 2617319431)) (node (lf 92484965266054652776169490) (lf 1135026967227105370) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 999919527894007962) (lf 93464662835242) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522833)) (node (node (lf 1224988445433233416) (lf 1134992876326191132) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548349) (lf 122608700391480) (lf 1548349) (lf 1548349)) (node (lf 7181262891) (lf 9002893916859104002108) (lf 7181262891) (lf 7181262891)) (lf 3293511)) (node (node (lf 10738671764) (lf 981883680853491756) (lf 10738671764) (lf 10738671764)) (node (lf 1459221259480481796) (lf 103360267517960) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577896691) (lf 3473789)) (node (node (lf 532513) (lf 8855301945472603127860) (lf 532513) (lf 532513)) (node (lf 13758931085) (lf 9003074034455920082956) (lf 13758931085) (lf 13758931085)) (lf 14020088513050138345532) (lf 6862999522521609830416))) (node (node (node (lf 11476770955) (lf 981884784526180406) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 105012756152332) (lf 64325255864371) (lf 64325255864371)) (node (lf 23623073824) (lf 97863514652722) (lf 23623073824) (lf 23623073824)) (lf 3522847)) (node (node (lf 10134659219) (lf 8855247889082935050268) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311901) (lf 107764958167108) (lf 68723839311901) (lf 68723839311901)) (node (lf 68727060930637) (lf 8707773037675025088580) (lf 68727060930637) (lf 68727060930637)) (lf 3195219)) (node (node (lf 51129237069837) (lf 927847081589604396) (lf 51129237069837) (lf 51129237069837)) (node (lf 127008023109831) (lf 7453151215494289850380) (lf 127008023109831) (lf 127008023109831)) (lf 16443662517) (lf 113262785134670)) (node (node (lf 10847144907794593103878) (lf 1080981570393604148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893181585) (lf 891794094777892884) (lf 13893181585) (lf 13893181585)) (lf 1007727) (lf 918844284810657808)))) (node (node (node (node (lf 548869) (lf 918820096091717660) (lf 548869) (lf 548869)) (node (lf 59927477723179) (lf 9298077849736501100602) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698569875) (lf 846770192460890150) (lf 14698569875) (lf 14698569875)) (lf 17248952513)) (node (node (lf 112710479093899) (lf 119860190445658) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 1098983322371915796) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 909830483788398648) (lf 7852597349) (lf 7852597349)) (lf 3195187)) (node (node (lf 12147925139) (lf 1080973872201596956) (lf 12147925139) (lf 12147925139)) (node (lf 532543) (lf 846753699786227720) (lf 532543) (lf 532543)) (lf 7584211023) (lf 3342691)) (node (node (lf 846763051944411276) (lf 7527082325669036064814) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 129207314768011) (lf 945832893065134092) (lf 129207314768011) (lf 129207314768011)) (lf 958521) (lf 702645114417414160))) (node (node (node (lf 1409359877) (lf 131951596797996) (lf 1409359877) (lf 1409359877)) (node (lf 1433745) (lf 138552828035196) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 1062957271447273510) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761)) (node (node (lf 5301723143) (lf 1135026963066355802) (lf 5301723143) (lf 5301723143)) (node (lf 67623924949035) (lf 105015306289202) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 1062960569982206008) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 14429659287) (lf 918829986595848236) (lf 14429659287) (lf 14429659287)) (node (lf 565315) (lf 97862709297160) (lf 565315) (lf 565315)) (lf 202317723713640) (lf 3178869)) (node (node (lf 1564827) (lf 7084387492795500675124) (lf 1564827) (lf 1564827)) (node (lf 59929625468941) (lf 891789698207891468) (lf 59929625468941) (lf 59929625468941)) (lf 16846250203) (lf 7084252365015470014480))) (node (node (node (lf 13355901063) (lf 109963243618356) (lf 13355901063) (lf 13355901063)) (node (lf 102816619602099) (lf 4228317192) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241869901) (lf 7231970447087142141994) (lf 6241869901) (lf 6241869901)) (lf 3277077)) (node (node (lf 9731956877) (lf 7527055294175667142684) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311931) (lf 129755190755384) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726059) (lf 909830485801779260) (lf 15906726059) (lf 15906726059)) (lf 3244363)) (node (node (lf 3959644179) (lf 918834384642424876) (lf 3959644179) (lf 3959644179)) (node (lf 13490495621) (lf 107758314094600) (lf 13490495621) (lf 13490495621)) (lf 16577880275) (lf 3441023)) (node (node (lf 10805780625) (lf 981894682009878580) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 81370840088596) (lf 1695823) (lf 1695823)) (lf 139105067180221) (lf 7600869285471334072336))) (node (node (node (lf 13624369291) (lf 109963646271546) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286613) (lf 1004410478438940684) (lf 33538930286613) (lf 33538930286613)) (node (lf 942187) (lf 846774593460338738) (lf 942187) (lf 942187)) (lf 3260711)) (node (node (lf 12013723795) (lf 7527091322972686172188) (lf 12013723795) (lf 12013723795)) (node (lf 68723570745373) (lf 122608834805830) (lf 68723570745373) (lf 68723570745373)) (node (lf 68726792233005) (lf 1098986069003305028) (lf 68726792233005) (lf 68726792233005)) (lf 3391835)) (node (node (lf 51131384569877) (lf 113263120072748) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486430125394151096454) (lf 846753699786440716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135041812513980596) (lf 131951596797987)) (node (node (lf 25841543503883) (lf 900822192269770806) (lf 25841543503883) (lf 25841543503883)) (node (lf 16174882961) (lf 81370840236052) (lf 16174882961) (lf 16174882961)) (lf 2105591) (lf 1080973871396290576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949682677350428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139265865949226) (lf 981894682815184960) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 16443400341) (lf 103358120001574) (lf 16443400341) (lf 16443400341)) (lf 3195139)) (node (node (lf 702640716170477700) (lf 117661435625548) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407757334) (lf 14965735462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564549) (lf 1062952873400696888) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 12147957909) (lf 8043699236229295472668) (lf 12147957909) (lf 12147957909)) (node (lf 1581247) (lf 76972793364488) (lf 1581247) (lf 1581247)) (lf 16175194347) (lf 3178861)) (node (node (lf 221207) (lf 9297969756748374245422) (lf 221207) (lf 221207)) (node (lf 8634058123378647646346) (lf 1098955282677432332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8389615731) (lf 819738704729260048))) (node (node (node (lf 4630683653) (lf 837765198403551278) (lf 4630683653) (lf 4630683653)) (node (lf 1974465) (lf 8043708269816829296716) (lf 1974465) (lf 1974465)) (node (lf 1794139) (lf 134148203970598) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 11745222795) (lf 837755296490553372) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648923) (lf 122607492628530) (lf 103916399648923) (lf 103916399648923)) (node (lf 7584161895) (lf 129749620588600) (lf 7584161895) (lf 7584161895)) (lf 3195205)) (node (node (lf 14429642887) (lf 1080959575597105196) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 107756703383560) (lf 1614019) (lf 1614019)) (lf 1974511) (lf 3252619)) (node (node (lf 1826967) (lf 8043618184630142189620) (lf 1826967) (lf 1826967)) (node (lf 12249124504285601103884) (lf 8707773006888699510796) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 68727732084845) (lf 810727101253910544))) (node (node (node (lf 1188959098322862084) (lf 981883685014552628) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816619585683) (lf 107764957872136) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369933) (lf 882798992432857130) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 1319057) (lf 9297942725255005323292) (lf 1319057) (lf 1319057)) (node (lf 33539064438813) (lf 105015977672764) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846250155) (lf 103361073086524) (lf 16846250155) (lf 16846250155)) (lf 3391821)) (node (node (lf 12550643867) (lf 109963645501484) (lf 12550643867) (lf 12550643867)) (node (lf 1468229558850871362) (lf 129749620588552) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 16309182643) (lf 10200907811)) (node (node (lf 352291) (lf 8043699249423435006004) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 801722101290909716) (lf 13893198023) (lf 13893198023)) (lf 139104664527037) (lf 9297969740255699828752))) (node (node (node (lf 15944059559947) (lf 981886983549435962) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363716799950966136882) (lf 105012756545548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1925349) (lf 9002893911361545863218) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 14161436819) (lf 7600896313666168111132) (lf 14161436819) (lf 14161436819)) (node (lf 103916399665309) (lf 122609640112210) (lf 103916399665309) (lf 103916399665309)) (node (lf 139104396091627) (lf 108858631225414) (lf 139104396091627) (lf 139104396091627)) (lf 3375457)) (node (node (lf 85837127663781805736280084) (lf 117661435002924) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490503876) (lf 76972793577484) (lf 13490503876) (lf 13490503876)) (lf 7986896951) (lf 95662008287276)) (node (node (lf 90068884478223274941366282) (lf 1080973873946427446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131955221397648) (lf 8707709960891962720276) (lf 131955221397648) (lf 131955221397648)) (lf 2056439) (lf 1080981567977685008)))) (node (node (node (node (lf 1597573) (lf 100065759117356) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 9298077853035035983936) (lf 1433647) (lf 1433647)) (node (lf 16376283284) (lf 134148203675686) (lf 16376283284) (lf 16376283284)) (lf 3293443)) (node (node (lf 918820095354028164) (lf 117661569843278) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135252682399894) (lf 14966030374) (lf 135252682399894) (lf 135252682399894)) (node (lf 16443547845) (lf 107759119401016) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 12147925125) (lf 981902376980660252) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 846758097832804360) (lf 1581121) (lf 1581121)) (lf 16040911055) (lf 3285391)) (node (node (lf 10551816850932691550222) (lf 9297978763947629002798) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 59928551710789) (lf 8707709956493916209164) (lf 59928551710789) (lf 59928551710789)) (lf 8255332411) (lf 918817896531591184))) (node (node (node (lf 1220741) (lf 927837190951125038) (lf 1220741) (lf 1220741)) (node (lf 32439284441139) (lf 9298140910026889052236) (lf 32439284441139) (lf 32439284441139)) (node (lf 12765696388745191374874) (lf 9002812842170206535722) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3375377)) (node (node (lf 13892968591) (lf 927827290380140572) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029098) (lf 1098983324385181746) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315742795) (lf 7453367414664683094076) (lf 7315742795) (lf 7315742795)) (lf 3162439)) (node (node (lf 87971199107220) (lf 864790088797028396) (lf 87971199107220) (lf 87971199107220)) (node (lf 1613893) (lf 6174474248) (lf 1613893) (lf 1613893)) (lf 7852679251) (lf 3219847)) (node (node (lf 4362346525) (lf 7527136372163099492404) (lf 4362346525) (lf 4362346525)) (node (lf 130305886871749) (lf 76972794019852) (lf 130305886871749) (lf 130305886871749)) (lf 68726792364093) (lf 6641611572038928285712))) (node (node (node (lf 5033271307) (lf 864791194214334518) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376486105234) (lf 129755190755336) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1827035) (lf 9003074050948594499626) (lf 1827035) (lf 1827035)) (lf 3522845)) (node (node (lf 3422724115) (lf 7527082315773431414812) (lf 3422724115) (lf 3422724115)) (node (lf 35738221977629) (lf 1004413780731969604) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930667) (lf 9003074060844199149628) (lf 68727060930667) (lf 68727060930667)) (lf 3457359)) (node (node (lf 12550627467) (lf 1080966172666970156) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 666609713215078412) (lf 118211393167559) (lf 118211393167559)) (lf 8389566517) (lf 107214061895726)) (node (node (lf 15302295684) (lf 8043708256622689763380) (lf 15302295684) (lf 15302295684)) (node (lf 13893214409) (lf 801722104512135188) (lf 13893214409) (lf 13893214409)) (lf 1153060609606910140) (lf 900822189719633936))) (node (node (node (lf 42333143965709) (lf 918839887301017664) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460787) (lf 105013292875796) (lf 134702859460787) (lf 134702859460787)) (node (lf 1990887) (lf 945853784457363506) (lf 1990887) (lf 1990887)) (lf 3391789)) (node (node (lf 1243022086335799314) (lf 900825489059872796) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 139101174472885) (lf 14966128732) (lf 139101174472885) (lf 139101174472885)) (node (lf 139104127590605) (lf 1098989367538286666) (lf 139104127590605) (lf 139104127590605)) (lf 3490145)) (node (node (lf 103914386186381) (lf 1080977167783411756) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291233316286277107722) (lf 765688909446594572) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16577781975) (lf 14362894380)) (node (node (lf 129205167055019) (lf 7600923351756606799930) (lf 129205167055019) (lf 129205167055019)) (node (lf 1522279352254488642) (lf 8707745989688981749780) (lf 1522279352254488642) (lf 1522279352254488642)) (lf 2023663) (lf 9298239956233342550032))))) (node (node (node (node (node (lf 90117) (lf 837755302798901276) (lf 90117) (lf 90117)) (node (lf 128655344099466) (lf 981894682412531770) (lf 128655344099466) (lf 128655344099466)) (node (lf 16309215443) (lf 1062930883168501780) (lf 16309215443) (lf 16309215443)) (lf 9445859000902036996286)) (node (node (lf 81000834017446539126980612) (lf 1135012669415194688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443220149) (lf 882810540257738772) (lf 16443220149) (lf 16443220149)) (node (lf 1089999768121016514) (lf 1098976173398753330) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3506479)) (node (node (lf 10268876947) (lf 918844285615964188) (lf 10268876947) (lf 10268876947)) (node (lf 1135012671898730652) (lf 1099008066416705644) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1957999) (lf 1099008059235991644) (lf 1957999) (lf 1957999)) (lf 3228003)) (node (node (lf 720662262378037388) (lf 1135039055815114796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410282221707) (lf 846753699786588172) (lf 120410282221707) (lf 120410282221707)) (lf 974953) (lf 138551887888419))) (node (node (node (lf 873778601320824964) (lf 113259898847276) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16040452267) (lf 1080977173689270350) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 909834881834975270) (lf 118211661586583) (lf 118211661586583)) (lf 3482023)) (node (node (lf 3154255887) (lf 131955757875312) (lf 3154255887) (lf 3154255887)) (node (lf 1405158271937331252) (lf 882810541734133802) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 7047274535) (lf 1098987168514752568) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 10268893331) (lf 810743593928343596) (lf 10268893331) (lf 10268893331)) (node (lf 12953559201) (lf 93462246801416) (lf 12953559201) (lf 12953559201)) (lf 62129856946281) (lf 3506545)) (node (node (lf 1826977) (lf 7600977388355065577518) (lf 1826977) (lf 1826977)) (node (lf 59929625468997) (lf 882782499758440460) (lf 59929625468997) (lf 59929625468997)) (lf 16980598971) (lf 1134990678645768208))) (node (node (node (lf 4764803079) (lf 819754098428919860) (lf 4764803079) (lf 4764803079)) (node (lf 92487031319406406334308386) (lf 105012755791880) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1126021967331868826) (lf 93465468141610) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3522835)) (node (node (lf 1224996691971784716) (lf 6641611578635998052380) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738222026805) (lf 115461539381304) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040960235) (lf 891816086486958140) (lf 16040960235) (lf 16040960235)) (lf 3342663)) (node (node (lf 1269787) (lf 1080962874132037676) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 103361072824328) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16846332147) (lf 3506557)) (node (node (lf 10805813401) (lf 9298023803242437673012) (lf 10805813401) (lf 10805813401)) (node (lf 15906480269) (lf 801722100888158228) (lf 15906480269) (lf 15906480269)) (lf 14020088509751603462204) (lf 7084360451406527102992))) (node (node (node (lf 13624254603) (lf 1080963976328511542) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834773) (lf 122604942196748) (lf 33538661834773) (lf 33538661834773)) (node (lf 876645) (lf 1062947375842525234) (lf 876645) (lf 876645)) (lf 3162407)) (node (node (lf 10403094675) (lf 9297969746852769595420) (lf 10403094675) (lf 10403094675)) (node (lf 33538661785629) (lf 1062972120760156228) (lf 33538661785629) (lf 33538661785629)) (node (lf 68727060930605) (lf 9002920942854914785348) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 18143888187405) (lf 1080969471201902636) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151111) (lf 666609717644263436) (lf 118211393151111) (lf 118211393151111)) (lf 16980549861) (lf 14362542115)) (node (node (lf 10847144912192639614982) (lf 8855419039062914973748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16174932113) (lf 909808493555810324) (lf 16174932113) (lf 16174932113)) (lf 974959) (lf 927851484065415184)))) (node (node (node (node (lf 155655) (lf 927827295346475036) (lf 155655) (lf 155655)) (node (lf 59926403964941) (lf 9298086856935755857978) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 882798990016725030) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 141304157569216)) (node (node (lf 86321394720901) (lf 131954818351216) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772796967) (lf 105014769303590) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258181) (lf 945859281344233528) (lf 7047258181) (lf 7047258181)) (lf 3227955)) (node (node (lf 99516339658901) (lf 1135017067730141212) (lf 99516339658901) (lf 99516339658901)) (node (lf 516155) (lf 882782497342062600) (lf 516155) (lf 516155)) (lf 7584210991) (lf 3178857)) (node (node (lf 846764701413179532) (lf 7600869301964008489006) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8634058124478226456770) (lf 76971988418572) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 860217) (lf 83572547747856))) (node (node (node (lf 4630585349) (lf 138548666662956) (lf 4630585349) (lf 4630585349)) (node (lf 1974447) (lf 1080983770759037018) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 1098986069003108390) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529)) (node (node (lf 5301985295) (lf 1135039057694261360) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 122607492333618) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 1098989367538040888) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 12282159251) (lf 927837185984806956) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 97863514603528) (lf 581699) (lf 581699)) (lf 202317723697256) (lf 3277173)) (node (node (lf 1826971) (lf 900822192135553076) (lf 1826971) (lf 1826971)) (node (lf 12249052438445024641036) (lf 891789699013197836) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16846250171) (lf 900805697044971536))) (node (node (node (lf 108861718642823) (lf 918833290231250996) (lf 108861718642823) (lf 108861718642823)) (node (lf 100617462112403) (lf 12818251784) (lf 100617462112403) (lf 100617462112403)) (node (lf 8389369947) (lf 846770195413827626) (lf 8389369947) (lf 8389369947)) (lf 3293461)) (node (node (lf 1187983) (lf 7600842270470639566876) (lf 1187983) (lf 1187983)) (node (lf 33539064504365) (lf 134153237332024) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040943819) (lf 8707773033276978577468) (lf 16040943819) (lf 16040943819)) (lf 3260747)) (node (node (lf 6107389979) (lf 1080963973643681836) (lf 6107389979) (lf 6107389979)) (node (lf 15369609413) (lf 1062957271447273480) (lf 15369609413) (lf 15369609413)) (lf 16577880243) (lf 3506559)) (node (node (lf 12953329817) (lf 1080973873812209716) (lf 12953329817) (lf 12953329817)) (node (lf 1504245711217672206) (lf 1062930883167961108) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 141304224719085) (lf 963869285967888400))) (node (node (node (lf 13624500363) (lf 918836588766134330) (lf 13624500363) (lf 13624500363)) (node (lf 64325524332597) (lf 1004413776973873164) (lf 64325524332597) (lf 64325524332597)) (node (lf 942115) (lf 9002857882564526833714) (lf 942115) (lf 942115)) (lf 3309863)) (node (node (lf 14161207443) (lf 7084387479601361141788) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187765) (lf 122609103241290) (lf 106115557187765) (lf 106115557187765)) (node (lf 110016824881924623630630988) (lf 1062957271447568452) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490139)) (node (node (lf 51131384569869) (lf 14362935340) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 882782497342275596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023543) (lf 131951596798019)) (node (node (lf 58827831877675) (lf 900825490804703286) (lf 58827831877675) (lf 58827831877675)) (node (lf 131955221430472) (lf 1062930883168108564) (lf 131955221430472) (lf 131955221430472)) (lf 2105583) (lf 1135017066924834832)))) (node (node (node (node (lf 1106053) (lf 1134992878205894684) (lf 1106053) (lf 1106053)) (node (lf 1351139264859291660) (lf 1080973874617516096) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 16443285653) (lf 107756703383590) (lf 16443285653) (lf 16443285653)) (lf 3219847)) (node (node (lf 7526974222789667537028) (lf 981896879154085964) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104465887019158) (lf 105015977410598) (lf 104465887019158) (lf 104465887019158)) (node (lf 16443613413) (lf 1098981670956531768) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 99516339626117) (lf 8855355975473992138780) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564859) (lf 1062926485121237000) (lf 1564859) (lf 1564859)) (lf 16175194343) (lf 3244397)) (node (node (lf 221199) (lf 6863008546213539004462) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 7231970430594467725324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8389615707) (lf 837753103238774800))) (node (node (node (lf 10000375941) (lf 864786796167823406) (lf 10000375941) (lf 10000375941)) (node (lf 1974417) (lf 9298086866831360507980) (lf 1974417) (lf 1974417)) (node (lf 51133398278219) (lf 129749620686886) (lf 51133398278219) (lf 51133398278219)) (lf 3326217)) (node (node (lf 13892706443) (lf 864776894657429532) (lf 13892706443) (lf 13892706443)) (node (lf 103916399583387) (lf 105015306682418) (lf 103916399583387) (lf 103916399583387)) (node (lf 7584161893) (lf 134148203970616) (lf 7584161893) (lf 7584161893)) (lf 3227973)) (node (node (lf 14429905047) (lf 1135002771930857516) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 108856349229064) (lf 1630403) (lf 1630403)) (lf 17248952557) (lf 3424633)) (node (node (lf 8191210140627507527822) (lf 8855274923874838855732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13758980293) (lf 9002920912068589207564) (lf 13758980293) (lf 13758980293)) (lf 68727329366109) (lf 109960826814480))) (node (node (node (lf 145136138895364) (lf 1080962876816883764) (lf 145136138895364) (lf 145136138895364)) (node (lf 837769598330101906) (lf 122609103093768) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 6241755165) (lf 8707746001783609655338) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 1204243) (lf 6862999529118679597084) (lf 1204243) (lf 1204243)) (node (lf 68723570860077) (lf 105015977771068) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772246187) (lf 1062952873400959036) (lf 15772246187) (lf 15772246187)) (lf 3490125)) (node (node (lf 14698127515) (lf 918836583665713196) (lf 14698127515) (lf 14698127515)) (node (lf 1468216364241534982) (lf 134148203970568) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 9224480056519836713138) (lf 10201096236)) (node (node (lf 417827) (lf 8855355988668131672116) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 6936777493816350752788) (lf 16040714439) (lf 16040714439)) (lf 1153060609606975724) (lf 7084369458605781860368))) (node (node (node (lf 24740152582155) (lf 1080966175351767098) (lf 24740152582155) (lf 24740152582155)) (node (lf 11363716799950966136852) (lf 122604942589964) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1990885) (lf 891810588928819250) (lf 1990885) (lf 1990885)) (lf 3309867)) (node (node (lf 7748434236364146507923) (lf 963872585308127260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021045) (lf 115461539561554) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104127639757) (lf 111057654480970) (lf 139104127639757) (lf 139104127639757)) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 981896874993221676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 1062926485121449996) (lf 1663051) (lf 1663051)) (lf 7986798647) (lf 98959536521251)) (node (node (lf 90068884532266470469812234) (lf 1135017069474971702) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131955087179920) (lf 9002857866071852417044) (lf 131955087179920) (lf 131955087179920)) (lf 2056431) (lf 1135024763506229264)))) (node (node (node (node (lf 1138823) (lf 102264782405676) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 1080981571198910528) (lf 25841409253391) (lf 25841409253391)) (node (lf 134154513055892) (lf 882808885621522470) (lf 134154513055892) (lf 134154513055892)) (lf 3318163)) (node (node (lf 918820095555379332) (lf 981897978665713742) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35737953558581) (lf 12818645030) (lf 35737953558581) (lf 35737953558581)) (node (lf 2007269) (lf 1062957271447273528) (lf 2007269) (lf 2007269)) (lf 3391803)) (node (node (lf 6641530511650192507012) (lf 1080981568782991388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11806208975238779568160) (lf 81370034634760) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16040911023) (lf 3375473)) (node (node (lf 1319067) (lf 9298023799943902789678) (lf 1319067) (lf 1319067)) (node (lf 42336231399437) (lf 9002857861673805905932) (lf 42336231399437) (lf 42336231399437)) (lf 8255135803) (lf 927825095786348560))) (node (node (node (lf 1613957) (lf 117659422359598) (lf 1613957) (lf 1613957)) (node (lf 30240126951443) (lf 9298239989218691383372) (lf 30240126951443) (lf 30240126951443)) (node (lf 12765696388745191309338) (lf 846770192461004842) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3408145)) (node (node (lf 7600842263877932630150) (lf 117658213515292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029082) (lf 105015977410616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742763) (lf 882808887232200764) (lf 7315742763) (lf 7315742763)) (lf 3211591)) (node (node (lf 87971199107220) (lf 109963242799148) (lf 87971199107220) (lf 87971199107220)) (node (lf 1459221259950268482) (lf 6979780616) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 7852679219) (lf 3375485)) (node (node (lf 270365) (lf 7600923348458071916596) (lf 270365) (lf 270365)) (node (lf 112713566560397) (lf 1062926485121892364) (lf 112713566560397) (lf 112713566560397)) (lf 14020088513050675347548) (lf 900815592649768976))) (node (node (node (lf 5033517067) (lf 109963377836086) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322962) (lf 134153237331976) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1827031) (lf 846774590507515954) (lf 1827031) (lf 1827031)) (lf 3359007)) (node (node (lf 5570207763) (lf 7600869292068403839004) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311925) (lf 945863686705791044) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129722712141) (lf 891820485338775620) (lf 62129722712141) (lf 62129722712141)) (lf 3490127)) (node (node (lf 14698111115) (lf 1135009369000722476) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 666609714423037964) (lf 113812943986823) (lf 113812943986823)) (lf 13724936101522781798452) (lf 107214464548916)) (node (node (lf 56628540203047) (lf 8855364995867386429492) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174932173) (lf 9002812830075578630164) (lf 16174932173) (lf 16174932173)) (lf 1139548161054703804) (lf 900825488254566416))) (node (node (node (lf 42334217707533) (lf 927847086555775040) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170901) (lf 860280997248581652) (lf 12148170901) (lf 12148170901)) (node (lf 1892547) (lf 9002956961756329164850) (lf 1892547) (lf 1892547)) (lf 3457325)) (node (node (lf 1243022085866012676) (lf 7527136358968959959068) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 139101174472861) (lf 129757338239068) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135039063399416036) (lf 115455700992082) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3514795)) (node (node (lf 88521223348365) (lf 131955757547564) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 9002776796880513089548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781943) (lf 117660831875124)) (node (node (lf 129204361715851) (lf 8855301948771138011194) (lf 129204361715851) (lf 129204361715851)) (node (lf 1522266157645053970) (lf 891794097059708948) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 2023647) (lf 85772107874332))))) (node (node (node (node (node (lf 155653) (lf 864776900563173404) (lf 155653) (lf 155653)) (node (lf 1053944579064422538) (lf 1080973874214862906) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14430134419) (lf 1098959680724336660) (lf 14430134419) (lf 14430134419)) (lf 17249050865)) (node (node (lf 81000834017453136196747268) (lf 112163609051212) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16443154581) (lf 945860935041040404) (lf 16443154581) (lf 16443154581)) (node (lf 1876069) (lf 9003074055346641010738) (lf 1876069) (lf 1876069)) (lf 3522863)) (node (node (lf 99516339626131) (lf 117661167222812) (lf 99516339626131) (lf 99516339626131)) (node (lf 1135011022429913244) (lf 666609712007053320) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7584211051) (lf 1099008059235991656) (lf 7584211051) (lf 7584211051)) (lf 3260771)) (node (node (lf 846764701413228692) (lf 7084360467899201519662) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 129207314800843) (lf 882782497342423052) (lf 129207314800843) (lf 129207314800843)) (lf 958569) (lf 138551887888451))) (node (node (node (lf 1089541) (lf 14362542124) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 119861130362970) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 107758314094630) (lf 135804116066455) (lf 135804116066455)) (lf 3514795)) (node (node (lf 5301739535) (lf 138552827641980) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 105014769811498) (lf 1531963) (lf 1531963)) (node (lf 7449927719) (lf 111056849027128) (lf 7449927719) (lf 7449927719)) (lf 3440961)) (node (node (lf 10268893319) (lf 819750793317302316) (lf 10268893319) (lf 10268893319)) (node (lf 17248559293) (lf 846770192460890120) (lf 17248559293) (lf 17248559293)) (lf 1657386792662171752) (lf 3539313)) (node (node (lf 1269911) (lf 1135024765519495214) (lf 1269911) (lf 1269911)) (node (lf 51132458639373) (lf 8707745985290935238668) (lf 51132458639373) (lf 51132458639373)) (lf 16846315739) (lf 702640709660016656))) (node (node (node (lf 4765048839) (lf 837768496938434612) (lf 4765048839) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 105014769303560) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126021967331803290) (lf 1062942977796014122) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178773)) (node (node (lf 1224996691971784712) (lf 7084333436405832597532) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35738222026797) (lf 12818645048) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846266603) (lf 8707755018878469062716) (lf 16846266603) (lf 16846266603)) (lf 3162443)) (node (node (lf 3959660571) (lf 1135006070465789996) (lf 3959660571) (lf 3959660571)) (node (lf 13758963909) (lf 1062952873400696840) (lf 13758963909) (lf 13758963909)) (lf 16443662547) (lf 3359103)) (node (node (lf 10805813393) (lf 918844287226576948) (lf 10805813393) (lf 10805813393)) (node (lf 130305886822541) (lf 81367618863124) (lf 130305886822541) (lf 130305886822541)) (lf 139105067245805) (lf 900818891184701456))) (node (node (node (lf 11476787339) (lf 1135007171857055798) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 860290892316508172) (lf 64325524299827) (lf 64325524299827)) (node (lf 876647) (lf 1098976173398360114) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 12013707411) (lf 7084369465202851627036) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810925) (lf 1098986074036666436) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129722466349) (lf 107759119597636) (lf 62129722466349) (lf 62129722466349)) (lf 3342675)) (node (node (lf 33537050976269) (lf 1135012667535654956) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 8707529812508821061644) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 139104664461493) (lf 14362894488)) (node (node (lf 1400875) (lf 9298140896832749518900) (lf 1400875) (lf 1400875)) (node (lf 16174915785) (lf 945837291111645204) (lf 16174915785) (lf 16174915785)) (lf 1720442135784570942) (lf 117661167124496)))) (node (node (node (node (lf 286727) (lf 117658214400028) (lf 286727) (lf 286727)) (node (lf 59927477723149) (lf 1135024766324801594) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443400389) (lf 97860293378086) (lf 16443400389) (lf 16443400389)) (lf 3162371)) (node (node (lf 112710479126669) (lf 138551888117884) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258023) (lf 105015306240038) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852630117) (lf 103360267518008) (lf 7852630117) (lf 7852630117)) (lf 3277107)) (node (node (lf 10537345173) (lf 7600977378459460927516) (lf 10537345173) (lf 10537345173)) (node (lf 516151) (lf 909804095508938760) (lf 516151) (lf 516151)) (lf 7449927727) (lf 3211625)) (node (node (lf 270363) (lf 8043591159733843034158) (lf 270363) (lf 270363)) (node (lf 8043708269824413548682) (lf 76972793724940) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1693418338862825528) (lf 783709907710230544))) (node (node (node (lf 1409392645) (lf 810743600639279150) (lf 1409392645) (lf 1409392645)) (node (lf 16174669969) (lf 1135026966287581274) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553853078) (lf 6980075558) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227913)) (node (node (lf 9731956875) (lf 810733698323677212) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550600218) (lf 882810542271004722) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 115454895603768) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 14429642899) (lf 117659421491244) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 1098976173398310920) (lf 614467) (lf 614467)) (lf 16175194349) (lf 3309941)) (node (node (lf 1237135) (lf 7600896326860307644468) (lf 1237135) (lf 1237135)) (node (lf 12249124496039062568972) (lf 909804096717406220) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16846119099) (lf 7526974222785304559632))) (node (node (node (lf 1188959098322862084) (lf 927840489486008372) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133602945179827) (lf 14965735432) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241869853) (lf 9002857878166480322602) (lf 6241869853) (lf 6241869853)) (lf 3326229)) (node (node (lf 10805715085) (lf 963865988238262300) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504349) (lf 134155384815672) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943787) (lf 945859282015502396) (lf 16040943787) (lf 16040943787)) (lf 3293515)) (node (node (lf 10537361555) (lf 1135007169977434156) (lf 10537361555) (lf 10537361555)) (node (lf 8412634141899923931268) (lf 1062960569982205960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846315731) (lf 3539327)) (node (node (lf 864779649611399312) (lf 1135017069340753972) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1504262753983479822) (lf 765693304271880212) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 141304224719037) (lf 8043591143241168617488))) (node (node (node (lf 7453250302387237781643) (lf 927843788020891706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 105012756447244) (lf 64325255864341) (lf 64325255864341)) (node (lf 106994141370981130044981282) (lf 882803389674061874) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 12013756563) (lf 900822190524940316) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187741) (lf 1062960575552520266) (lf 106115557187741) (lf 106115557187741)) (node (lf 110016382146554406048989228) (lf 1098986069003403332) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277149)) (node (node (lf 85835946946058649289785356) (lf 131954818023468) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 891789696731234316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974963) (lf 117660831678492)) (node (node (lf 58827831894059) (lf 918844287360794678) (lf 58827831894059) (lf 58827831894059)) (node (lf 113263389507728) (lf 1098959680723943444) (lf 113263389507728) (lf 113263389507728)) (lf 2105567) (lf 8043699229632225706000)))) (node (node (node (node (lf 1138821) (lf 95667712540716) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059404) (lf 1135017070146060352) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16376283332) (lf 6174474278) (lf 16376283332) (lf 16376283332)) (lf 3260675)) (node (node (lf 918813498284261508) (lf 1080976070956417100) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135252682399922) (lf 107764957872166) (lf 135252682399922) (lf 135252682399922)) (node (lf 15906676933) (lf 909834881834975288) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 10537312389) (lf 9298077833243826683932) (lf 10537312389) (lf 10537312389)) (node (lf 1564855) (lf 801722100888010760) (lf 1564855) (lf 1564855)) (lf 16040943823) (lf 3309933)) (node (node (lf 188431) (lf 7084369475098456277038) (lf 188431) (lf 188431)) (node (lf 1679437) (lf 846753701934104588) (lf 1679437) (lf 1679437)) (lf 8389615675) (lf 864774701003046928))) (node (node (node (lf 1155205) (lf 109962840965166) (lf 1155205) (lf 1155205)) (node (lf 131954281660560) (lf 981902380201885772) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626206978123) (lf 134148204068902) (lf 67626206978123) (lf 67626206978123)) (lf 3244301)) (node (node (lf 11745222791) (lf 109961632120860) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393259) (lf 1062954527366152242) (lf 138001394393259) (lf 138001394393259)) (node (lf 1621357445551800420) (lf 129749620686904) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293509)) (node (node (lf 7896026202252887867526) (lf 819754091852234796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 111055640920072) (lf 1663171) (lf 1663171)) (lf 1974509) (lf 3449251)) (node (node (lf 1318945) (lf 9297996781644673400884) (lf 1318945) (lf 1318945)) (node (lf 15906480331) (lf 945832894541742092) (lf 15906480331) (lf 15906480331)) (lf 68727329366077) (lf 117657408208912))) (node (node (node (lf 1138699) (lf 1135006072345428020) (lf 1138699) (lf 1138699)) (node (lf 1089973376620331187) (lf 14966030344) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8389369885) (lf 9002893906963499352106) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 1543675923) (lf 7084360458003596869660) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860061) (lf 1062954528037240892) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224444023324234301610) (lf 1062952873401057340) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055)) (node (node (lf 12550627475) (lf 927843783054671916) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 129749620686856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007157) (lf 95667712540707)) (node (node (lf 1482885) (lf 9298077846437966217268) (lf 1482885) (lf 1482885)) (node (lf 13893165199) (lf 7231925398996240449556) (lf 13893165199) (lf 13893165199)) (lf 9445872513900345131196) (lf 900819990696345616))) (node (node (node (lf 15944059559941) (lf 1135009370880311354) (lf 15944059559941) (lf 15944059559941)) (node (lf 12685058227) (lf 1062972117002059788) (lf 12685058227) (lf 12685058227)) (node (lf 1876163) (lf 909824987438334002) (lf 1876163) (lf 1876163)) (lf 3326251)) (node (node (lf 1220629) (lf 8855274910680699322396) (lf 1220629) (lf 1220629)) (node (lf 139100906021021) (lf 1098993770618060882) (lf 139100906021021) (lf 139100906021021)) (node (lf 139104396091621) (lf 1062960569982353482) (lf 139104396091621) (lf 139104396091621)) (lf 3440993)) (node (node (lf 86322065875085) (lf 1080976068271767596) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081294923) (lf 1098955282677284876) (lf 50033081294923) (lf 50033081294923)) (lf 16577880279) (lf 98960543219756)) (node (node (lf 90068884532267569981440010) (lf 900825491073138746) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 7453367392674450538516) (lf 1728595) (lf 1728595)) (lf 2056415) (lf 8855419019271705673744)))) (node (node (node (node (lf 1204359) (lf 105563317338156) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 9298239982621621616704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134154513055892) (lf 103360267517990) (lf 134154513055892) (lf 134154513055892)) (lf 3326211)) (node (node (lf 1171471) (lf 1080977170468044878) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 129755190755366) (lf 3825655861) (lf 3825655861)) (node (lf 1876165) (lf 1098986069003108408) (lf 1876165) (lf 1876165)) (lf 3506491)) (node (node (lf 1237015) (lf 1135024764311535644) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 81370839941128) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040714415) (lf 3408241)) (node (node (lf 1319063) (lf 981894681607225390) (lf 1319063) (lf 1319063)) (node (lf 59929625469003) (lf 7305793435686459179020) (lf 59929625469003) (lf 59929625469003)) (lf 16980599027) (lf 117657945899024))) (node (node (node (lf 1105927) (lf 981880386479669294) (lf 1105927) (lf 1105927)) (node (lf 63225878454323) (lf 8855419053356566134862) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003407790235) (lf 882798990016839722) (lf 138003407790235) (lf 138003407790235)) (lf 3457297)) (node (node (lf 1187857) (lf 981870486713892892) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 122608163455032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449960491) (lf 882808888037507132) (lf 7449960491) (lf 7449960491)) (lf 3227975)) (node (node (lf 10268885140) (lf 918833285130780716) (lf 10268885140) (lf 10268885140)) (node (lf 1459208065340948484) (lf 129749620293640) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 7718199347) (lf 3391869)) (node (node (lf 4362346513) (lf 963875885453672500) (lf 4362346513) (lf 4362346513)) (node (lf 130305886871693) (lf 1062926485121990668) (lf 130305886871693) (lf 130305886871693)) (lf 14020088513050675347516) (lf 963865987432955920))) (node (node (node (lf 9597722763) (lf 918834389742878774) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 860268902083624972) (lf 1482805) (lf 1482805)) (node (lf 1827023) (lf 882803388063350834) (lf 1827023) (lf 1827023)) (lf 3440927)) (node (node (lf 5570453523) (lf 963869286773194780) (lf 5570453523) (lf 5570453523)) (node (lf 35738221912093) (lf 1004418178778546244) (lf 35738221912093) (lf 35738221912093)) (node (lf 68727060930661) (lf 909834883042984004) (lf 68727060930661) (lf 68727060930661)) (lf 3539279)) (node (node (lf 14698373275) (lf 109964048203820) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 7231790286609372577804) (lf 127008023060679) (lf 127008023060679)) (lf 16980549875) (lf 107214598766646)) (node (node (lf 56628540137479) (lf 9298086853637220974644) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893214353) (lf 846758097833099284) (lf 13893214353) (lf 13893214353)) (lf 1153060609204256956) (lf 8855301925681393827856))) (node (node (node (lf 42334217805837) (lf 117660630319168) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443154611) (lf 105013293023252) (lf 16443154611) (lf 16443154611)) (node (lf 1990891) (lf 97863514947634) (lf 1990891) (lf 1990891)) (lf 3506477)) (node (node (lf 10182836931262867980292) (lf 7600923335263932383260) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 139100905971869) (lf 129755190755432) (lf 139100905971869) (lf 139100905971869)) (node (lf 1080994218402152652) (lf 1062964968028962898) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539297)) (node (node (lf 103914654638229) (lf 138552827412524) (lf 103914654638229) (lf 103914654638229)) (node (lf 120410416455883) (lf 801717703244398604) (lf 120410416455883) (lf 120410416455883)) (lf 16577650871) (lf 837769590745808950)) (node (node (lf 102266259726474) (lf 9298023806540972556346) (lf 102266259726474) (lf 102266259726474)) (node (lf 1522279351784587282) (lf 8707754996888236507156) (lf 1522279351784587282) (lf 1522279351784587282)) (lf 2023615) (lf 783712107270357020))))) (node (node (node (node (node (lf 286725) (lf 109961633005596) (lf 286725) (lf 286725)) (node (lf 33538124898317) (lf 1135017069743407162) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309248211) (lf 93462246801446) (lf 16309248211) (lf 16309248211)) (lf 17249050817)) (node (node (lf 86321394720907) (lf 14362935448) (lf 86321394720907) (lf 86321394720907)) (node (lf 1098981675319574676) (lf 105013293416468) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7315726437) (lf 882808885621522488) (lf 7315726437) (lf 7315726437)) (lf 3162419)) (node (node (lf 10537312403) (lf 981894680399265820) (lf 10537312403) (lf 10537312403)) (node (lf 1135012671898681500) (lf 76969572139016) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 7584211047) (lf 3309923)) (node (node (lf 846764701413228684) (lf 900818893197967406) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 120410416439435) (lf 909804095509299212) (lf 120410416439435) (lf 120410416439435)) (lf 7852597305) (lf 119861130322010))) (node (node (node (lf 872488965) (lf 119856968712236) (lf 872488965) (lf 872488965)) (node (lf 1581231) (lf 131955758268528) (lf 1581231) (lf 1581231)) (node (lf 1108007568553951430) (lf 107759119400998) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3383707)) (node (node (lf 5301723147) (lf 1080983767537811546) (lf 5301723147) (lf 5301723147)) (node (lf 33539064487979) (lf 1062954526829281322) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986798631) (lf 111057654333496) (lf 7986798631) (lf 7986798631)) (lf 3473729)) (node (node (lf 12282175639) (lf 109962840096812) (lf 12282175639) (lf 12282175639)) (node (lf 1153027620231151776) (lf 97860293378056) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 202317723713644) (lf 3424627)) (node (node (lf 1269903) (lf 900819993112264756) (lf 1269903) (lf 1269903)) (node (lf 59928551661581) (lf 9002893890470824935436) (lf 59928551661581) (lf 59928551661581)) (lf 16846315707) (lf 6641530507245635469328))) (node (node (node (lf 13355835527) (lf 864790094702706740) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319405306755432466) (lf 122607492284424) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956382669815962) (lf 1098971775351849002) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195157)) (node (node (lf 1224996691971768328) (lf 900815593455075356) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35738222026781) (lf 14966128696) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726091) (lf 909830484996472892) (lf 15906726091) (lf 15906726091)) (lf 3195211)) (node (node (lf 6107144219) (lf 864791188308672556) (lf 6107144219) (lf 6107144219)) (node (lf 15369576645) (lf 909834881834975240) (lf 15369576645) (lf 15369576645)) (lf 16443662515) (lf 3383707)) (node (node (lf 12953329821) (lf 117661167419444) (lf 12953329821) (lf 12953329821)) (node (lf 1062962225558880396) (lf 882786895388786708) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139105067245757) (lf 7527082309176361648144))) (node (node (node (lf 11476885643) (lf 864793393237590074) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 882810539720867852) (lf 64324987412501) (lf 64324987412501)) (node (lf 942183) (lf 846774592655032370) (lf 942183) (lf 942183)) (lf 3227943)) (node (node (lf 14161191059) (lf 900819991501651996) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810909) (lf 1004413780866187334) (lf 68723570810909) (lf 68723570810909)) (node (lf 68726792429613) (lf 1062957271447470148) (lf 68726792429613) (lf 68726792429613)) (lf 3359067)) (node (node (lf 51129237020685) (lf 112163608428588) (lf 51129237020685) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 76969572352012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980549813) (lf 119859854901338)) (node (node (lf 32438747504683) (lf 9298239976024551850036) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758963857) (lf 81370034929684) (lf 13758963857) (lf 13758963857)) (lf 2105595) (lf 981894679593959440)))) (node (node (node (node (lf 155659) (lf 981870490875019292) (lf 155659) (lf 155659)) (node (lf 1351112876580225036) (lf 117661167517760) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14161584277) (lf 1098976173398310950) (lf 14161584277) (lf 14161584277)) (lf 3187075)) (node (node (lf 112710479093893) (lf 927853683625541708) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 12818251814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693637) (lf 103361072824376) (lf 7315693637) (lf 7315693637)) (lf 3375413)) (node (node (lf 10268876933) (lf 963882480912924700) (lf 10268876933) (lf 10268876933)) (node (lf 516143) (lf 76971988058120) (lf 516143) (lf 516143)) (lf 7449731119) (lf 3309929)) (node (node (lf 270351) (lf 8855247898978539700270) (lf 270351) (lf 270351)) (node (lf 8634004080183119200394) (lf 1062926485121597452) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056315) (lf 810731505474502672))) (node (node (node (lf 4630618117) (lf 819750799894036526) (lf 4630618117) (lf 4630618117)) (node (lf 1581201) (lf 1135039060915486832) (lf 1581201) (lf 1581201)) (node (lf 9076798001593970114710) (lf 129749620588582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 9731956871) (lf 819740897712635932) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648939) (lf 1004410480989077554) (lf 103916399648939) (lf 103916399648939)) (node (lf 135255904018630) (lf 6980075576) (lf 135255904018630) (lf 135255904018630)) (lf 3178821)) (node (node (lf 12282159239) (lf 981880382318559276) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 103358120001544) (lf 680003) (lf 680003)) (lf 16175194349) (lf 3342709)) (node (node (lf 1564823) (lf 963872586918740020) (lf 1564823) (lf 1564823)) (node (lf 12249124504285601153036) (lf 909804097522712588) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2072701) (lf 9297861653864642740240))) (node (node (node (lf 1188959098322862084) (lf 117659825012788) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133603213615283) (lf 105015977410568) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725718605901) (lf 7453367404769078444074) (lf 68725718605901) (lf 68725718605901)) (lf 3375389)) (node (node (lf 1187981) (lf 8855220867485170778140) (lf 1187981) (lf 1187981)) (node (lf 68723570860085) (lf 882810542942093372) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846250187) (lf 945859282820808764) (lf 16846250187) (lf 16846250187)) (lf 3342667)) (node (node (lf 10537361547) (lf 864793387331960876) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 6980075528) (lf 1630279) (lf 1630279)) (lf 16846315699) (lf 85772107800604)) (node (node (lf 319523) (lf 963882482523537460) (lf 319523) (lf 319523)) (node (lf 1504262753983447054) (lf 7231889370199221420052) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 141304224653501) (lf 8855247882485865283600))) (node (node (node (lf 1155085) (lf 117660227665978) (lf 1155085) (lf 1155085)) (node (lf 64325524299797) (lf 122604942491660) (lf 64325524299797) (lf 64325524299797)) (node (lf 1892581) (lf 882803390479368242) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 14161240211) (lf 7527109337371195686940) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472891) (lf 1062972121162809418) (lf 139101174472891) (lf 139101174472891)) (node (lf 110016824868412175078228012) (lf 9003074065242245660740) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 138551887888428) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13490512069) (lf 76971988271116) (lf 13490512069) (lf 13490512069)) (lf 974903) (lf 95660598984739)) (node (node (lf 90067113590792198824411146) (lf 981894682144096310) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131955221430416) (lf 846758100785922068) (lf 131955221430416) (lf 131955221430416)) (lf 2105535) (lf 9298077826646756917264)))) (node (node (node (node (lf 1204357) (lf 98966247473196) (lf 1204357) (lf 1204357)) (node (lf 1351139265865949196) (lf 8855355995265201438784) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14094467220) (lf 129749620293670) (lf 14094467220) (lf 14094467220)) (lf 3285391)) (node (node (lf 918820095555379338) (lf 1135019266484961356) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974220161174) (lf 122608700391462) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1941733) (lf 107758314094648) (lf 1941733) (lf 1941733)) (lf 3178809)) (node (node (lf 12147990677) (lf 9298086840443081441308) (lf 12147990677) (lf 12147990677)) (node (lf 1564847) (lf 81367618715656) (lf 1564847) (lf 1564847)) (lf 16040943791) (lf 3342701)) (node (node (lf 516111) (lf 8043600166933097791534) (lf 516111) (lf 516111)) (node (lf 51132458688581) (lf 846753702739410956) (lf 51132458688581) (lf 51132458688581)) (lf 8255332443) (lf 109961364504592))) (node (node (node (lf 13221601413) (lf 918829991696367662) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1135024767532761164) (lf 1466419) (lf 1466419)) (node (lf 12765561280206010400794) (lf 801734195918815274) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3326221)) (node (node (lf 13892706439) (lf 918820090991181852) (lf 13892706439) (lf 13892706439)) (node (lf 7010609527555859234970) (lf 1098976173398417458) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925227) (lf 1099008059235991608) (lf 1925227) (lf 1925227)) (lf 3342661)) (node (node (lf 87971199107220) (lf 837768490630152236) (lf 87971199107220) (lf 87971199107220)) (node (lf 1728707) (lf 115454224302088) (lf 1728707) (lf 1728707)) (lf 2105585) (lf 3187075)) (node (node (lf 2214830097) (lf 900825490670485556) (lf 2214830097) (lf 2214830097)) (node (lf 13758980237) (lf 8707809035685718540300) (lf 13758980237) (lf 13758980237)) (lf 68727329235005) (lf 1080943082922672144))) (node (node (node (lf 2885787659) (lf 837769596450062390) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177462849682) (lf 12818645000) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12839492372788972978204) (lf 1062942977796309034) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3490077)) (node (node (lf 1812111379) (lf 900818891990007836) (lf 1812111379) (lf 1812111379)) (node (lf 35738221977645) (lf 909834889686761540) (lf 35738221977645) (lf 35738221977645)) (node (lf 1941613) (lf 1098981670956892220) (lf 1941613) (lf 1941613)) (lf 3408207)) (node (node (lf 14698111123) (lf 117660226895916) (lf 14698111123) (lf 14698111123)) (node (lf 1468229558381068294) (lf 134148204068872) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 8389566579) (lf 95667712712750)) (node (node (lf 1876149) (lf 963883582035181620) (lf 1876149) (lf 1876149)) (node (lf 8781650092016033906830) (lf 801722103706828820) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153060609606975676) (lf 963870385479532560))) (node (node (node (lf 24740957921293) (lf 109964048924736) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996995733) (lf 1098983321835044876) (lf 103915996995733) (lf 103915996995733)) (node (lf 1925351) (lf 9002920932959310135346) (lf 1925351) (lf 1925351)) (lf 3375405)) (node (node (lf 1243008891726479364) (lf 9297996768450533867548) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115557138589) (lf 12818645084) (lf 106115557138589) (lf 106115557138589)) (node (lf 139104396091597) (lf 1062960569982451786) (lf 139104396091597) (lf 139104396091597)) (lf 3473761)) (node (node (lf 103914386186389) (lf 1135019264605519916) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291179273090748661770) (lf 765688906225369100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577880247) (lf 100060054863916)) (node (node (lf 102816082649227) (lf 7527136375461634375738) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026183699) (lf 882786897804951572) (lf 63228026183699) (lf 63228026183699)) (lf 2056383) (lf 9298140877041540218896)))) (node (node (node (node (lf 1204363) (lf 13423018028) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594819598) (lf 1080976074177642572) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376168596) (lf 103361072824358) (lf 16376168596) (lf 16376168596)) (lf 3416479)) (node (node (lf 1140973579) (lf 1135020365996589134) (lf 1140973579) (lf 1140973579)) (node (lf 4362543159) (lf 134153237332006) (lf 4362543159) (lf 4362543159)) (node (lf 1892455) (lf 108857825738808) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 3691175955) (lf 9298140883638609985564) (lf 3691175955) (lf 3691175955)) (node (lf 1441187619047702560) (lf 3758407688) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 8855513644349823500462) (lf 3457393)) (node (node (lf 1319055) (lf 1080973873409556526) (lf 1319055) (lf 1319055)) (node (lf 51132458688525) (lf 7453367388276404027404) (lf 51132458688525) (lf 51132458688525)) (lf 16980599019) (lf 981868291314892816))) (node (node (node (lf 1543577607) (lf 1080959578282000430) (lf 1543577607) (lf 1543577607)) (node (lf 63225878437907) (lf 9298140911126400680014) (lf 63225878437907) (lf 63225878437907)) (node (lf 1126021967331868874) (lf 909820588183715882) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3490065)) (node (node (lf 9346855575561) (lf 1080949679992438812) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227823600260169882) (lf 107764957872184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255266859) (lf 8707746011679214305340) (lf 8255266859) (lf 8255266859)) (lf 3260743)) (node (node (lf 10738671766) (lf 117659824193580) (lf 10738671766) (lf 10738671766)) (node (lf 11953940561512599404548) (lf 134148203675656) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 111830139851395719213236274) (lf 3416479)) (node (node (lf 270353) (lf 8043645206227906461748) (lf 270353) (lf 270353)) (node (lf 15906480325) (lf 1098955282677825548) (lf 15906480325) (lf 15906480325)) (lf 14020088513050675216444) (lf 6715425569931664982032))) (node (node (node (lf 10403029131) (lf 927841588997636150) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 105012756004876) (lf 31339638579221) (lf 31339638579221)) (node (lf 761889) (lf 97862709346354) (lf 761889) (lf 761889)) (lf 3490079)) (node (node (lf 82814444134824463330082835) (lf 8043591149838238384156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 68723839311917) (lf 122608700588100) (lf 68723839311917) (lf 68723839311917)) (node (lf 62129722662989) (lf 909834883848290372) (lf 62129722662989) (lf 62129722662989)) (lf 3162451)) (node (node (lf 1286173) (lf 918839882200645676) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 7305577262904345001996) (lf 118210990497927) (lf 118210990497927)) (lf 139104664576181) (lf 107214867202106)) (node (node (lf 10846928735012479320070) (lf 981902378591273012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16174932169) (lf 882786895388934164) (lf 16174932169) (lf 16174932169)) (lf 1007735) (lf 9298023783451228373008))) (node (node (node (lf 80999653353768227677749252) (lf 981890282084319296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702322573461) (lf 122605479067668) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925315) (lf 1098976173398655026) (lf 1925315) (lf 1925315)) (lf 3359023)) (node (node (lf 1243022086335799300) (lf 8855301932278463594524) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 864795044787683484) (lf 134153237332072) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1135039063399416012) (lf 129749620686940) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3162467)) (node (node (lf 103914386137229) (lf 1080983764853276716) (lf 103914386137229) (lf 103914386137229)) (node (lf 113813212455051) (lf 801717706465624076) (lf 113813212455051) (lf 113813212455051)) (lf 1112522164304265398) (lf 131954818023459)) (node (node (lf 128655344124075) (lf 918844287629230138) (lf 128655344124075) (lf 128655344124075)) (node (lf 12470512453668770955282) (lf 909808495569223700) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1958111) (lf 810733705034629148))))))
set_option maxRecDepth 524288 in
private def p24404 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186a366c197014602943668b6109492dd63a3871a96c312741ca802700520094004800303de07642c28b75050a0ecc5b08ba716b12dd61ca800900060ecc5ba8bb3174f1c0425c83770cca1ce43634b5d8e6e1b12252c4a503dd1b363668b5d004a009c01481ef097e162c5ad44bf893a076420984be96bb00ac0138029004a2d745d38b6b850a1c3624d81d88d73183c35c4701800e000425181e08d9b16140f744bf822e12fa30fc7370e1512fe26b828102221fec40484e509d2204440986050bb907be0f784be8b631cdc33641978b62065c0af80a3014a02f430f86cd0d191b8e0038003097607c2366c15f004a0f0404d46bb825206ca346c02b0052009404d809100c2018c5e38395004a1a340ec82850502302c6118c2b18360f0c26084890c3630a234bcc0b0c3700240038003041207c433686730c1e186c38886cd09de0ddc2da8ce28d1b126c3138c2a8d1712ec25c8c4e8c4f161c60946178c2e1b8a30fc1970b62187c012849d03b2009c0148b5916ce0a142c38b748c47184c386461f8056009c5b545b1832e02f425f815f004a026c1e0802b184d12fe0138b70897b185c346446386de2eaa151c6130d75065e05180a5017a065c0af84630946000400381e10cca184c363802b0546009404d809100c2018c1e083950012000c62783c306ee12e462942a389460024000800703c219ac30d86c106aa199430986c70d12198c3078697004a129424e81d9093a0cc40138029004a002400182a316be0dbc1a6839507660efc5b08b65094f12e41bb42a384ba09ec14282810b0a2e6c5c88b81000e001414582a3058e0902252c02b004e00a40128b5d170a129c0ec82850949129e24d84a58b0e2e9a231c02b004a07bc04d809100c20f0462841ef804e00ac0148025000e001400084a51a4e09745b18285171a2efc0f5c28b0a76077c12286650e721a220cbc0a3032e001c001800103d607bc25181e10cc6199430786130e1619bc23181f0893f1b1439b871083df07bc0f5815f0146029405e802b004e00a401284a501360244031849f09821a2a24fc007000607c4339861b0d9a16c211ec7390cc907be0f5815f014602f40c9818f004e00a40038003000208f40f086630cca183c30986970cde07c40f784bb054e05b4328861f0d4600ac23282a7017a00ac01380251a5a076412e8d2e88cb127424b8cea847b001c001800108ca07c433786130cca077c145823c85530f041a641eb8146065c003800103d60aa425181e10cc6199430786130e1619bc380849f08c7118c25d84bd097e12d4293871b0c4e1d142c185e4893f028c0cb8193031e009c0148009000e000c0fa82d102da193c32a86270c461a6433d82ab042e1664243846c855307ac05180070002127c0f086650c2619bc380815f014602f4015802700520094003800305520b440fa84c1094a026c6948090894b336c69342a982be028c05e81970326063c0158027005200940048007000605b432786550c4e188c34c867b042e12ec0fa82ab0b3211b424282a903b1127e0f5815f0146029405e80070006119424f84a9094a0b440fa86730c361b3401580270052009425385b119b72dfc13d8b628b63009400480031a56026a252c4a9093e07ac0af80bd0056009c0148025094a129a2b6c61b0d99129e69381d9013602442398475093a006c00f8ae119b62fdc637811b1a26095c2be81290531129605e802b004e00a401282a98552026c1e08cbd05022fda154cb7f172e09dc5b1423d8056009c0128d2c83d7028c0cb8193031e009c0148009000e000411e84a50946078433186650c1e184c38587011a660a9c15481eb02da193c32a86270c461d1433d8217090e11b425a856d0a461792252c15f014602f40c9818f0056009c0148025000e000425281e10cc6199430786130d2e34cc1538d30894b028c0cb8193031e009c01484a5094e16c415382a902da193c69ac6270e8a1792699c6890cde001c0028003048e11a40fa4d3182da194430f86a31a5a34be0cb818f05160c7c1514d2d971a026c1e08c989a570e5404883771a53018c345c3c119bd194e39b86628c43127466f45b188ce119400380050006091c0fa868b051b1cc4338423d8146064c0c780270052001c001800105c605b432a86230cf6085c25d828d03be1994309866f03ea0aa411e80010146001c0ef86650c261c0412e8025001216c401382e30052064c0c7816d0c9e189c3a28197094a129c2f245b188da12140ec428d804e0b8c0148193031e05b432a86230cf6085c25d86530c421a44328861f0e3a193c313874504ba028c003800300020a34145823904e607d4246866d0cde183c30987110cca078425184a51a5216c429484ea8b63065c2d885e49a53057c05e802b004e00941ca809b1a4f076424e8ba29a4b031c691c6f71a431c8431e4501838a022c0c1412d825a04c401144ff8a0211c427f4d1f825e04ac0114d1d824a048c0114d1b8b42054c2214d19832e064c2ca82ad0b821a643a3873a9a2f0c2418f4d158a16028c0df84610de21bdc31386230dce18f438f843b01860e84293485985420a7442c4d1386d60f641b64d1181ca343e2a382569a1b06740d281869a17342c64b839b1949342e1cf83a5192934266848ca9074e3252684c3a10736326a683c19f034e061a19ec3290679) (q (ReplayFast.packedGroup 6 0x19341a04d4b88b615e41ae842c9a930dc41e8836c9a8f00cc25342bb86260aea33ac69f0ce904ee09d81c3034a06126a2c5eb09861762122c1d30489350e2d182ba8e2718143894d418c0e0c9a69fc70f0c631bbc3184b758622072c17c83268cff2dd433f4d3d8146087a69dc1c505ea34da15ec313057934e618985a3057934de0a881869a67134c03582029a6315642df4d2f893609f40ec4d2d8a36145c2414d2b83a2015c0f94d2986e20f4c1b647e18fc2240c03b89668c1f082c3074bad9a260dc25cfcb9f175a2e841cc8bba975b2e7c5d6839717492ec62458340975b0e745cfcbb1175a0e8c5cf485990b2210c14f88469a4f00e408d4d11825210aa671c39f0736339a66dc02f068533060cd81a5027132562a284168687123c1a1460f874e123c25d832903a2015c017860e8d6b1bbc35a4c6f8336069409f4745893615a2325c6ef0c9519c601a81d88ccf124c2e885688c9b1adc31ec69f0c99163e1d183a5162515c630385d8828706fc285830f01460a9437886f70e8e1c8432d867f0e8a18f438f8c55043e030c06285270a520794251804100ae009c25d848703e619cc33886ef0e6218643818667002211b40f1811f0ae206642f281430b1e0af262ac50b061e028c10e4c538e7a1cfc38e431f8612070416f831e98a3142c627c4e30a4d30ae24685b509dd1a1e29d80d901f6091432281418e6e1a1a09ec13d033a0502614c0f108150a3e186828e984f18ac3584b6186122d8219fc02b067d3096031838c9847116c0968023029a06ca60dc7470cfd05be230816f18171bcc5fec73f0ca12fee0e58bf9825204fa5fbc509079e14a45facb750da925ce2cf859d0905026e2268972812f025c00a809a979f018c1c74bcb899e0e2c2d284829793064c0614bc7828e10ea5d9c06307212eae2d2840708852e9e0e08b6116cb118435486f98df61be25b0c1c106412d7e019800300452d660938a97839604fa54ac59b02960aaa39cc3130b561c4e28886028e03116418985ad0c05062e2a880f104ad06260c4819b03151b8e254804506ad18ae39c862a8da7033c04a46cd8b46180a363c6050ba51b162d983a909dd0cee194833a8d2f0ca41a1413b838604ea346c33f09de1a2e359867d8e621c4a336c5b50ab5198e331866c8c1f07cc336860f0d5e0d0a337c57d02660a5a332c6c50cc71cdc3574649892200c41a146278a9e16b412c462581b603f230fc57d026610aa309c5bf018a1cf439f863a8bbb1c6432445db806e0d3225fc5a10885129e0308090894b0cd4269806b071d07be5ee828317d907ae141827517b5065e2d582b8813b046c00f8003019a0242001c0e301c206ca000c09d017a02940518197000607bc01481eb0782009404d809500c2009424e81d9004a0cc408b834d06de000429a84ff05fa159c25f4001979600045fe41eb805600a42ed81eb094a0f0c5fc44a58056009425381d9050a0f0c25244a78056129a2edc1eb004a00ac04a8061013600a42ed8a8317f2125c29a81d909fe13f417e84c3044a08d430381c7064d176e012809500c2026c0bf8025094e076414284a5097f14d427f84fd098a130c2eb85ef0c0e089411a44a78936125c252ccef0b0e326a232c61f0cc507ae0158465005600a40128bf703d612fa0f7c4a503de129c1df8025093a0764013802916ca0a142c28bc0894f12941988025093a0d341b780270052129c5af800116b1129e01284a5093a07640158027022e04443fd87fd1012202c18b851d08ba0f5c1b983ad0da6189433e821303ca0892001c1970146029405e809d00061b32154c45d0a3a0f5a0efc5db0bce1772004c0490045001e13f8d10800700a40ef8003000e0f04012809500c2018c004858b178900262c58bcd17c612e42534003805600a400480030552189c1ca83b717ea12e41bb86c70c2619943808bc68c4f00ac0148025012a01840318bcf17ea1a2c2538bc68c37049c09b44a7890e002400184a30e02198c332860f0c261c2c33786c7096a1b8c2728376855300ac012868d03b20a04142800900060aa41ca8a95094e189a154c487004a025434b806100c61a2c1548c0b18362e9c30d468d8936121c015800900061a3434b8395152b0edc67184b906ee1b1c30986650e0230aa34bc025013602540bf806100c633a4660868b18aa2d84671468d804a00ac34b84a70d1a05d40bf817b01122a5c22e83d908ea2a5460d8c13036609ac68e81d710912a5e23a8a97152a306c60981b304d634740eb884c894f0e5400480030e02199430986c70b0e0edc2538c948d2f0094243809b012a05fc030806305522e9c345849b0d2e306a5d3cc25073a308a154c7010cca184c3378587190e30f410486e283bf00a401281df174e0cc424e82a903be001c5d3c02b00522fdc0158025097f12fc0ec828519d912fe24d8cec83bf00a401281df0662127425f82a985522f241b7800117f512fe0ef80078782009425f40018012001c00084a903c20d54360c66b0dde1b020efc02b005200945fb81df03d7076413d8c99004a076412e8007000a000463781eb184d077e014802b17ee2e9c1ca8009000611cc1db8c990c4212e41bb86c70c26199461380070002077c144828b18de039413d8256974f00ac012809b012a05fc030806319be1a2c246855519ca32f46288b61873a) (ReplayFast.packedGroup 6 0x315470180c28d0f052c2cd86869c2317a42f885d89c1f18dc38b4d519aa210440c24e0d8aea180a705c3751c13143c1e6454b8a96180a703c50f043938160e38d369c07082c2934e01807207626ffc5ab057937f620084430be210aa6fdc0a30a162e9a6fccd730185143616a850c9bef028c0614df588aa11826f9c5a30ae137c626481fe8d77116c35d4def9a2e17046f6c7090d4537ae2d08dac9bd3079c1564de7817208926f2c10d0279378e2d08de182a6369a6efc10d1982368a6eec1c116c9376e2008d109bb3023c08a81829b83142c6e04dd780ee374a6eac5a11b55374e05181e7018631546e8cc1b0c71373e0d681369b9b166c1ba843a9b9702ac1e74dc989c62e9a6c5c4550ae51cde0dc845516c91c462d684468ae706ec03b8d671b161bdc0c98d21018514362ca8145061611540dd86f10de61a645fe8709055a0aac0b881730b8216fc39b8057097614ec06c807909da1c442d881410cc207c412285730a1a34d26c3c5091b0d371e23982569b8b028c6e1cd171b2a030a6e0cd991b7f1c942934dbd82ba11126ddc14b0b360ab26dcc1731ada030a6dbc55d0ba536d60a5843a9b67049c14c4db186fa11026a4cd4908c136be6ca8d169b5b054c2224dab880210fa6d4c5930875369e1be84449b4b174420f4d8b8376362a6d1c1c3021a060a6d0c37f00d9365e6cb8d669af31654628850b03ce1c6c60d86991af2087268cc5950b82346439d8c1b0439367e1be8d9d82ba16b42224d9b837611826ccc1b91a2d365e37986f70e121c642e085e10a4d365631f86a89b27116c2008d1a9b23345c10b867b0d4d363e27c8d8d8ac6174a6c5cd67181605ca6c4c60d0c8a03ea6c3c0a50799361638c85289b0705140b94d8182e6302c2304d7f8b421112392c6ab0e4935f630686ae9af701f427282169af3064c1564d7788c235d637c87228e9b1d340624d738daa18e26b8c74d0a5135be0b980c71adb348432a4d6b8b2610e26b4c1ad027d35262e08d3d8e121bca692cd671a4603125b2cb651a2d34565b2831a9a271be42304ce38d6a197266dc1bf00f62ec25e5c6190cb92f265e48172976334946b34ba78186149c3a6c6410e491d2e04480228e930d642164747814a031239fc1e505591cf6078855104b11cde2df848d0b81050e1898142813b00cc04e4735866a3522346c3290d191a1e2248d1483a7074c343416f837605ba398c02901f51b1624686c48e570c245d347278742338a390c3a719b51c7e0158bb08e27167c38946fb861e34f21a1c32906850cfe194833e8ddf0cd45e541eb850207aa120c1d304810c861848320843b0c3c10e41f383a207ca0fac1d103e907c60e881f086f70cb41bd435186560d421abc32b06ad0a46186829083c7073c0f141e1839e078210fc30f043d0dde1968376848f074c123424383a6090a18ec30906390c6e184831a8dd70ccc68946ad80620cf21fec32f07f90d4e195835286ab0cac1aa43f9865e0fe21fdc32f07f5196e356865a81bf1ab406f46ab8d5a1aaa342c6ad0d091906356864083331bec0cc46578df6195a36dc6fb0db51a7e37d86ea8c7f1bec31f40118d3e004231bc69f0c6d18ce34f86328c331bbc30c47198e421c7a36cc7210db119ee390867a8a7f1cd429f46918e6a1a42384c73f0e791ba639f86e88da31cfc368469b8e7e1a6a33cc73f0cf118763a3861c8dcf1d1c37346d58e8e1b5234cc7470d311a4e3a386928e0f1c6439546ed8e321bb2364c7310d9118d639886348cc31cdc330460d8e6e183236fc7370dbd17963a685e48e0b1d2c2f247038e92179229fc7270a7d11b6382846c8dff1c0c23646618dfe11b232fc70908d91976383846c8333197c0cc465b8cc20662321c65d0331187632d819881bf190c06f40118c3a004230cc6190021185630a80108c231844008460d8c1a0042328c1bb08c21bcc39f8651028a05c439e85950b7e1bc43a3869904ce0aae18582aa855b0c2c1564379865a0de21ffc32f07fd355e22c8d568a270c4c28944bf88b212fa6a0c3111a8135162f98d449a23116c6884d438626350a69dc08d1a75359e0df8460984b0cd46124c298aa230a25d9c335176519261948648952b0c2c54a4bcf866a2f3a371c32b0dc5176e19885da975711645d541978626065a112c31704490f5e22e83d6869b0cc41a6443f88b210fa1c9c33507250e3619a838c87170cd41c54295862a0a5214cc31505310afe18982be85730c4c15c42b786260ada205c33708150dae199836a885f116c217442d88b610b2215c45b08550a4e18a8292852f0c5414b436d86660db21b4c33306d10d96199836486cf0ccc1b3438f866a0e3a1c8c3350721109e22d84268853116c214432786220c9a223c459088d110e22c844288831164220444588b2111230fc45b0c3d19be18a866e9acb043409c4d6396ce305c1058c069ac300c41a04d5f81b6353234ac7350d29357635a872c9ab7088403282009ab3192c39644f189e213d42414d5782b612fa6aac5a30b3a096a6a9c0b50162008a1a0c329068135462d085d6968304a46a5465983761bf40b886ad0cb12c6e0e481368a27168c15c45118a2614442414b19862a049c14947338e6a1cca582cb19163605a40b58b0496372c6c0b28b0e96332c6458481671681353e2f485f10ba53536194803101f6))) (q (ReplayFast.packedGroup 6 0x14e454e85b514f6156c25d87290cc2128c54341db865217bc26b85f70baa097418a858715e614e43128a9d154a2b4c10485b503da266439481db053e2532312c03114ca07b4396864b0c4a05a45364999862a0c5c188899b053e2662336c25d1dfa396477f8ed5151219b46a64a779dfa3c0453b8a9f16013bf618983151df93c067808ac90b0e2bf2780ca9f1e02298272cc313062a09ec72c4f018b0e29c277fceff091212445704eff86260c5476a848b15fe3bf62a3827d04a93b5611b8ed504fa2b9277dc017003e025277cc01b01293bde1ca80968127005c00f809295eb1ad434b466d81a62bd2026c041009907b629c866c83b71c340e78313062a0c444a3894f03b607b43304ef5853e20ba717c3bd1c5d3bce0678eee8d8b12ec3624ef188660de2777c317062208d269fc0511a7e12d2776c05906ed3bae775802b004e299a775ca51005e290a57ac0db06260c54545825b0a8e2bd2774c05700b22a8c7698ad69dcf00ac1a08c2700a13b9606c8a7c9dc71abc1a04ee180563b7e35b8edd8c66014a76dc46f08ee13f25e7c4c7179d3b6602180529daf11f42b44ed586260c545728ec715593b4e1898317040b134c03582049da312ec3304ecf89820dda766c477071d1afe30b86be9d970a8c3084ec98f220a7c3ca4ebb8bee06a420684429d6f3adc2c5858915fd3ade5628585159538be2638bb2953f0c5c1888535019e08d254dce2f02e12a4e1e884a4951f016c2608378951b0b544a74a8b86260c5453cc0f10aa2096a52fc3c506991c36547870d1536297c53c8285153d297e52f8a9d15162a3c38681af0626068418a80f51d6e3aec13e8283151a2a4c15381371d7f0a7c42b4a9f8b0e2a7a75bc0f514be2a7454581af0626068418b8311026e219c41981e710392a7618983171d69297e547870d14be0a0c75b8a9e94bf297c547870d034206a418a831115262a7475d828514f206040b288af053e22ca75dca9f151e3ade2c38a9a953b08341038a9d1516363618983171be11c363868a791b1a2a4c76481af062606841888137108e211416288169b1b1c3475f8313034206a41888eb71d7617dc2f78d8d0ce13b2618983151d913afe53c8313062a3b145498ebf1d9309bc1318a9f151a3b1e2a382549d7f3b0c52f8a791d8a2a4c0b281a1035206041888ebf11a93b167618313034206a41888eba9d7f3b0c18981a103522a4c75f818111a60b144564ec3892e19c275fc313058e0b7449b470d8e1a0c541898e59151a00e42fb85ef062e0c440ec8471092e07fc54e8a8b1d7e3b062e983009d7f135c54f85f7062617bc54985d504ca16d415389b49d7b015c042470d80721c3275dc18305fd3ae646a88d30592238a75bc31306220c0275ac06103f93ace250804306ad3ac629e80dd07f93abe428844b10a93ab628585269d570b6c18d4ea9837a370a2a5c54f0a9517062ca85c09d4f15742b18d2c9c1302ac7044ea5825204e2729ce530b753a8e37c869f08c2063421d4ea1808200ac0298c27067900260d980eb00113a7e0ae85ad08853a7605680af00453a6e6ca83209d33112c2304e2d837e38b274bc3c309fd170e69e85c29d2b347c011824b052d3a4e284852696bf01845af4e4183763902148c56f05213a467488cb50b123412748c5850b1632da4c0ce91130211344604e918896115445e4e8f89c6170a217c133085d3a36225881299bb164c6a440ef973e1c9c66e83a719e903ae07780eb0365247e22884530892247a745c82b09c220a2744c4e511553a1e20084269d0b3a14228845510113a1644b845310253a0e08b81809d030c4c0a881b29cff054415e4e7d82a60e04222414d9bb205340114e7b89c6164c22585c09cf3071c6a04da1829e02cc6d04e7783ce36ea73ac27b1c011a6e34d86a29ce70184738c4c90401388617a8e209cdf070468b42ad8d320ab26dac59b1b6939b60a88d429cd706f462a8c1b0d420c82734ce4902ba36f415e46818b361a02720c1450b3611341568e4102e52f260db863f0cae2f22732c0791cc9399e0528e65836e37d66fa8d239a46030a715c1bf1c55398e081810f00453986200842a9cbf01040f14c51837637d2313c2590c4e1544221474d81461d3462846d98db21bda0a6c14d020e060a72ec2391529396e11c82aa9cb303941294e57826610b272ac129085934660f38d189ca734f42304e4b9c9610042f884429ca30cdc19a84409c9f054c083840903060edc220468183ce315434082ac9c9b05440c2474b834a04940918da31bb21d2a725c401088210ac1c1812c9c930e0c723c15b0889391609f813d021e3472721c077174d35b60628d6d02e1390632b869c8d031a6c3404d9789c6365a5e5c04109462f2a71fc0330121194622a86509c7b04a43a44e3b8802187a0a4c1490555020e0418e398c6e1ada71bc6230d6138d616e8e309b4f16846d34dbd840207f42698dbc9c67125c0ec46e98dd21bca718cd1702e638be32b86a89c5b02940614e2b8a1202945d34e2989c237ea611c08b1845389e33f85269c4b05340a780229c47054c0c346d78dd21b5a710c1511a71387e0e18d649c3b070c0868e1b9982060270cc509014a0f3c1a783709c2f053408381849c2b19941a04e038a16028c36e86d50c821a1438d8e029c27142c05186f10dee306c69087191c07) (q (ReplayFast.packedGroup 6 0x1b6c3545005822204f2080c101026d400e23c847d0a3d22c645888ad058e24da458c2d9058622c27e0c1590401190e7e08642a003069425f4fff884e3ff620683709ff711fc28f4ff9868a107a7fbc359084d3fd6019811a9fe7130c27d4ff182a20bc412482ba9fdf159c7c04fed8be617ac2eb4feb898613f228ac5190a293fa612782ba9fcf22fc17089829fcb3f7c2414f8d85ce22ca203c4071f193f8e7538f809fc317cc2fc84030ac2154a126c24d05293f7e19b8333084d3f7619b855109053f6e2cd814b08713f66096842c9faf100c6884e0b8806109a05dc0bb036537360dd87a88daf373436b8e0a9fab207415088169fa70abc0ff4fd180f222d22e1c55908aa314417385c28cb319642304f6380863acc7b180509f9f0bbc17c82589b0701f42298d828c57069414b46118c5618426c1c1bb05a2360a7e6c00302693f2e6848b8f170a0e645c34fc98b7216d46594fc782660a627e2c2f50bb13c362548f0c99ef33dc5de839b19d50ac607682b09f87100474f4fc18d2a3e4a3e9c7d3053a1f0a7dfc4e309ca28827dec15d057d11962518eff08ca12d2158c2b104b13eee20084149e73004c79c4fb98c6219ca7d7c0331f5d3ede14f88189f6b0acc1014947853a0a844a34fb381ca095a7d8c00302353ebe0bf811b003e0242075c0eb0815309e0158051184e0cfa7d6c1510575149637b87190a493eae35a8f949f533ea416d82c312b53ea64a782cf12c93e9e03080949f4b25dc4a982c912bd192e32580fc9f470af473f815901313e8601580411dfe3e7e7b380509c6f38dc34b468d891e1a3266ec44b19b939a62d68e688e9706743a54d7985a635e26e2c1bd1b891946167865083a7099c0e94f87837e3e1a0b9c44d02e51b3618986cc9c1702ac7054dcd829637326c5c2e91b152d960df8b6483e3082c0f84f9d825e0a627cdc2dd1b313e6617b8e788e430ca4390471f86521c7a5bac60716e9346e22c8d1a9f2f0c041838151057d3e56245833e83e3015c25d81f09caf15f472b4f938ade0a3a7c8c4610db20f3a7c7c4011f1b054c2214f8b80920d9a7c4c1a5033a060a663c047036532ee2a582588ecb1d942414cb999720e8c1cc8cc6997332ec1ce8cb88a2b14542414f878146348e6918d669c6b06ec71a4f85814a14241e74f8380c2080a7c0c5eb0be6174a7bfc4491acd3df60e3832682e7051c0b94171837605c20b9c1bb02e53dee29d8244946b116c22c8453089a28d248cc45b08b2243c22489189ef30d144034f778896225a7bac54508153dce2a385689edb124c2648f6c8ccf124c33385d108fa13ea784c01503b13bc62198f091de13dc612e8f369edf007c00b80909edb174427d46478c56191a7b5c4a31523162c5484f6981ea29fa7b3c6530c513d96030820094e73d845394f638c661b0a7b0c3c308ba14d47af4a5f892a00dc52f422d845a02527afc0cf07dd2ec60df8bb09da307442438ed09b8f039413d8dc71ce93d7612b82be9eb7033c2534f59822e025a362c3290d8a1a2c3904b038b0a2c0a6b6c1b71ad93d5e264820287ef18341fb866094ff29fc2f685850bda162c5664f5581ca09627a9ca99008229527a8c4c909f529fe2f68b6b0b1629fa7a7cee10d2d3d3624d828303b109fe2a380e504fe09627a5cebd1c720d0a1a8c6b90dbe0ff41fd846706ea0d421aac04509520d527a4c0cf07d93d1e12e8e009e8b236422689d09e8711e412b4f4184ba3cfe24e803b03b11b1610586c49e7b116c22c845d071a0e2c00f847d08152a0654086b69e77151c12c4f3980360242054c03b093a0dbc1a640a7814e02a43064f37893619c279ac2af06013cce22d845918513cc615782fe9e5f159c2eb4d599ab2156a6e1c1bf014a370a794c5671d1b3a34226845511512be6430829f10fd2b1e441829f10c917b62f6845b034611645638f2911422be4226844b101a22947978567109e0a8443e82fb064d3cbe2fa85ed08b6175c17e82fb109e0a8443e4f2d8156381a795c3ed09ee0fc2794c1b1034604fa5b5c03916d5042e0858e009e4706ec79184608c9b193407b4f278a1206f46c2cd8506413c966b38f239aea14a26c2cd850d4d3c8605e83f09d5707042c9844b05b63aac6f685be94e729cc2c58a629e3f03946934c29866e30a278ec4971c013c6e24b8f198502380278bc45908ba3c56263838a9e2716b40ae82bc9e230b8416a88669e1f0bcc6a14e8d9d1a203a366c6050d9938de71b84b49e1b01140f04f0b8a6a13fa778c059073e3bc2784c46907fd3c1e36f86449e0b168421f4f03899213f2780c4c7071d3bfe251804103c12a1602c84b915093b56250804306a938c625c8376960312ec1058d2a95e7168c2ea4ac38946397a544c23d0c212a161d08376950318f407d4a7b874e1a5a217c57d085d29de238846f07a20da400d838e94db18743504a65837238c252ec0cf012d266e1458ac8848f003c1234999859224e2396c2e112b519b623382448c97183432246258bee17bc2eb41db86260c540ed81ed84a6095400b847303b1076e53b8e591dfe2a2c12e82750cda076c53e8ac3157614e406d81ed0e521b7c1fe41db8cda09d412e8a771dfa396477f8a8b0e1a073c0ed8a6715b62b3c54e832f0a7207b45518729097619842518ae083b7097438681cf0652076c5428a5d1502) (ReplayFast.packedGroup 6 0x73c18a8a671dd63ba43be89950c320cb43bb8ad703ce3b4c551499595c2264c5568995157d1df65338ee91dd61c3457084a313262ab455f828b14a201040f1866b039e0c4c18a877d0c32265606c8a8316d6161c572499395322afa492c70d0bee0c4c2f78315062e0c4455f899315322ab41458995124a0b145678adb1e360a045b58ec095b706bc0d08315062e04dc4174a998e1a0c4c18a8a7903b63bf472c8adb1dd22b94541832f01b600b41368a51039e01046c44993957e1c340d7831303420c5418b899305162ab44188e59026d257e0168165010925264a4829f12bd295625184b48f2312ec277469395d22b7c53f80310bda122c1a08a550d5e2a641ca8ae915be116422e869300aa0e34575839b07321e4252acdbf14a91a4e5748adf14fe00c43498329039e3d4c3064f6983a2015c3064dbf95d22b7c57dcea11b7d2ba65748f690362116c0d1813915e30d144434ae9893a00ec1a68a5514fe1a4c1b78ae914fe17b40148af11e8203ea578c64515631ae47594a6f819e38fa3c8ca6f1ec22bea349c0db01b22ac47998af081ff138c84a80fe8d1f1e443c982390f1d0ffe29c83fe83230a7411c85950ab20644347827083231a4c34c8190a17b0c5c28d8602888f056c22350bb8b5a3e3a85cc27d057542de2d28483070a111285ac15d0b5a0aea223c15700450e2620085751d0e10a42f88579034a04b42418389088d42ce1c0843e8e23057438845a58b4a16a424150b18d7e0d4a857c27503b142b601a8090a1571314263843ea15308cc04b50a7877a429603180948a7b12541df834c848b14f4122437989720de2851c02700a13b860208ee09a2b070468a464381ae035406c8642a1430bf40ef4fd180f63f4284fc5790859427619b84051aa515362a685490c05150e2a185410c050afe2d182bea13706f416f8d169c8706dc7215099820e04546a95097820a044c6a950958bc216f274dc1bd1d360312147c23b051d424e17b8f7c870f0e1c1eb5091838a060a847c2831e6d3d2e1d38f4aa11b044c0478188a11712b430150899a36168420885d29eeb061c0a7839286cf107c7ba8416808f011c1b35087837a345a33fc50b0a4e19fc10f468383ce1a0a842ce9b0185420e84189b705be2732841c2d705ca2852840c50920c536be6d780c6a0ff04340c2499988de11dc27d4937926e26644a2507d899e0e2a83dc4c509f541e617c9074a0ef19bc39e861ea0eb159c0ef46839e5a382436d86829b7f2a442f640ff9b7e0c7207cc0ff000a03e2837c19307994186199906ea03300a41a0404d805201327ebc52d20c13c7e13e90189c1709ec78f424d8aee09322bac5751c15372e2878dca880f1694203424f8b4e093a7e3c5751fad39f62be8fc69cdb16a473e4e5185ea39b21fbc32f07ed002619980089c9739447254bada08a2eb2694d0451a5141ce088841ea0e328ac2268908a0df12ac2414ca18dc63282836c423082941364af904d116d41ae1ac8e5688870694221409980c60ef404c4d779aee149a834cdbf064114962928460a0cf12e425d8c3ea0cb37744ae50639b7e345a28fc51f1fd541861df90609d9f016c7674f0191ea258a6abcd571e01418624a8fea9e5f0be4797505f8a72156a332c66506ed417614f885ea0b7347409f4b6d808601045b65057a0ae23e44ae82d113e9416636c8e08a0af415c16e82c712a1415e45a82c511d941560888cc0a0a707540115051828e0514501504d858e0b744a9504985a227da47ad049117e0b1447a504b8ace174a7fdc1e71e593fbe7fd8fee82e3051c2268170a08f0a7c42e4d759aea14aa7fdc4c30be617ac11782290466411c06880cf20a20f741f383b51ff621dc82581d503fe4132823d04705fa414c0469042a0a708cc82382fd098613f42b28feca08f08cc114822f0986135c2f985eb01a2033c82883dd07ce0ed47fd904b03fe0754823904d99c204dc14082850bad411e8168503208e413435350518466130c827c1d709f9413638c85271115411e68b9047100d412e2f985eb05e6175c13e8fc0a0930b7416389589f83144c7e08d42a08f0b74163881aa08b0ccc19883709fcb03c420d4d819fae3f9269ec45108c133860d281ad00da34720c8cf9303220aaa5cfc1531b451c9e0df8d8081df2e7c077872707520e946704d319a7a34c26c0c07908a63602006c00d06ad011602281e2a087045c0c45041859a0b3c4804c89990e32441cc8c888fa71e3c15087948f7f1f4c150829f0f7d18ae124862b05750d8e1b1804aa07f039c20a503d8e7a09fc20b4db78be617ac6db503b900a40e614f88009d7f3afc4335037872e0e945d75035996a2e341d38c98a06713846a45031815e012a817c863053e2202816c1c103762012815c9cd08962722814ce57110d409e00f8258a04b12ac1b2451f88de147a811c01b0026347c025426384c63192810cc9317ba099c62d4fd99fbe3f6280fc2c305b20b6c47b501d85422122694cd2909560dc228fc4710a3d406e46182e113213fee23d8ffa91a30b6416d88d0a033151c3a2501780be01740d95015806e0242266c4cd0401404e03381b2820334740808022a02309d415f500f80260762806c417083e15142b449d188a2112c4e8500b899a07fa804c4e309ca2752253c035094d3eb6229816e849f0bc41278faca00f)))) (q (q (ReplayFast.packedGroup 6 0x114463e4f0d8052014a255c4ab21151b063608f0c8033006485b45a5803216921c4c0190711111e00c8446a047006484c4c238032308a712c0191c49407e00c9096a027006482d4ce1803233827fcc01920a53f8e00c902282030064080451580321452753c0191fc53a7600c8ea69d2b006474e4e6380323a52722c0191cc5053600c814c96bf00645af4d2d803234b23a5c0190e95347e00c8e4489e300642784511803214424b9c01912e5347600c8d1e8907006468e412d803204b2011c0190045113e00c84828667113c28484e10b260ccc3a185ba9fd30f9c27e4e35889a38d211ec1a904793ae61698eb8851f16842e9411f823e0a3a063c4ad018d090e0958242869b0dbc1a64d538032354a32cc1bb0cb11a060a586809fbf34341494ba780f613945d34bc7889a2f1a713c50b1c4e31527e8c1c320fd3f3614a82930bd23ede0ce83269c47071c7114f7b839635027a7c3c3208535c62848d711c5939661a283c69c9b159c85042bf857e0bfa706c117030537ee0de83209baf06b41124dbf837a42026d7c1171ff136a62848ccb8382418a65cc4531bb92e8e27185bc953717c42f482eb1cb20aea3c3c2ed1e251dee15d82b709a23d923bcc1c10a1236123b6c8530ecf138c42a464d806219341a047658e5626da3b0c2db12291d7e0f38239186d1d760df8dfa8eb70f5c1f8475985e207140468d368e0700ac7a7461185de08d22b5cd0b171515a62f885d68a1f33945d1839f19bd120665c8ccb197e0e5c669447f8c22014a23dc1ad07ad11d60e5843f85de3502217c72700f209a40b7433785b60a8418e43358c12424a199c6db0d3e0dd48378da886630bc47264021856e0ae40cd85e7064d0066010833100320cdc23a8dd7082a105c23f83370662105c08b8e0d08ea375c1998337085e120401082571ca20cd43288858866b0ccc19b847508523f7c6eb85f9066a06b41eb87610be210fc08e856b085e1d743b3875b0ebe0c342cd82391f261a54381850f1b5e1d6223ac7650eda11ec0dd83370662105c088877b01ea105424084750ad236fc3c38147089a196417187788ecb11ec1988337021a105a23fc285023511ee240847508fe11ec3b245258a121492532ca9b210d1a2603c8f86848b01dc532423d8356180a022c28b048a1a2411e80449ea7054415b4f3b80221b3c1bd4a9984920a5414985f115313cb67708f948953123c10584ed0d160cfa022c4a900893bae1418ee996d60622773c5f10ba91b5e22486d69daf028c0df80c29dab06fc6914d1985a63462769c50b1aed36be1148dae9c73348471c4ecd8a1235da760c1bf1aed3ae627185c09cb3066c1934e0d890211d41988337082e383420a4651838e0bec6a0450d98a219442864e398dee11826d7c22b1b5d383608b85689b5f36bc82283f09baf0ccc19b8dd1825210a26dfc335066e3c126d7c51d06660cd405c83d69b1306940ce81849a93079c682ce2d1ba23cb2154c0b90551336679d873d01da12fa64ac1c705ee061263ec4e11aed31e60dd844d0cb131d6614828695db0e9c1cd8aec98e711540dd8d48869b0ecc1a644c3898613143014c6d8156143c7c840bba02e02ea626c2dd0f5d154e2f38552988f11c476b4bd7880a105a5e7c86310a60a6c4404af38c0e2bca594d08f083d020e390802f01050ef61de8bce95d70ccc1ae8fc709052ba60178ae58916128c71b4a7782660db2123c2a7048e07ca374c1470dd126560dd86e5889a1182361c4e508a635da24cccb7132a2e42235c04100a50d5e1d38357075231b2233cfd10f6510c603584d304010d5e1d48c7d06ae0ea45eb84130b0a31fa1a6ca7707a20d3400980151d9a0da21abc431002a0ea41ca846718fe1264206834d16520d5c63c446787522ba2218c3a915d610c41d48c788863311c218847108ee0e841d4839506ae0d34009804f18e60da41e88c74809f036c197802d009d0d5e06d832f005a0dbc639804f80861b94235846706ae1b0c31e8633002203dc038804e8dcb036c016804307fa2b943724c4787522ca2218c3a9086231e4575c40d18fe2ba62c28c7c88630e841d4839501b631d41c8838f08620f241e88b2918e6010c85883fa95cb18f431980f700f2013a570c6b91da92b7e0de82dd00ee36ba56dcd9501812b5e30382fb0bb11ba60dd844d08c21ba421c4acf992a15a255fceb9203e410447541dd8282073c29d80d90cc218340ee8f7a955b116c7064aa39a663cfc1e34a9d88a23522212c54b04b5063e0ab84090881031e212836c818303040c780c69533069415d4a8988c21ba421d4a838b4e3fa210bc07d09d2085a533c04114a3122c7734a099aea359a4cac20b188d264e66c820b18990646167819080cb07f4032901292a706dc6eb49258542212a122c0dd04891df65de858717811dde7e681b2810338e404046698cd225dc16489528cd30b7c1628a088c333edc40e44bd891e122c2488d048487092c1494241807612741a641e1951207820f1c70d13262ab45708a51157e128c020828b03c619a425e87770c32090412180d90a762a0c5b58ae48c33186455f8993155a09741308f3715c91dde30c8a9d15461c3457084a313262ab455f828b14a201040f18669097a26541538acf211e2b941308f7a8c331c3457084a313262ab455f828b14a201040f1866b124a) (q (ReplayFast.packedGroup 6 0xacc0325019898613ea611c0871845405e14e882e856b134415a4fef89aa3b427dfca7908393ef62d68fbc988f124c62384fa856b0ad40ff4fb783fa07fc00a847103b13ec62a187449eef01dc4704f6b82720daa7b3d07d01dd3d86768860281e703cc0114f5f898a3d2e2d3844e9e932ab42bc844e9e7b115446c4f3386ba12ba794cf6700a53c5e01a8fa69df30e541f7408180b20202778cb8f170e0e745c54e898b0a2e32274c4e91d110da625583689da315ec2bb844e9d63111c22244cf899e180a740c1f9089d0ace15981b29c6f17242e7860293d70a744f54e0d9fde3fca4fdc8ff05a227ea6e7cd610b16162466b4d599ab203f2048c1510121372603e807b0f55359603b88f89ac3324c2c28c8e9a9b12bc4b94d3f9a7209641494c4d857a16ac22d409180c21dec0fe405f80be0242577c4971ea11ea662687a8949b2bbc5cb43bd949a33521ddc3bb0779331e6208c3d072e30fa662c1f908b7075c22d4cbb834e067c0c24b0399762c0c47c4cbb85be0b744854c4d85be3132326d0190c9a1adc00586331e191ea63d482e90fbd325648482dd142531e62e58542984b0f5c1f74bf1892a0efc27e4b5f8f560ba43f54b0385d2285257dc48b1c6d176e1e085da95e301042518d3e95df161c5cd4ae78e3e0252571c0e50045033606680c903652b760e2815103052b664b985d2926b251c49a829f12712b36036802295832f9c2078cac957b097412b454b8a96095a558c3011c1a0c0a557c111050d074e14581d2955716942224a5381b6059c0168a530c8a03f237fc73d1b3a30a21ffc48d09720cb421985390dfe11b4364861707fd2a461c1844095071154225890682ab05640aa8022950341646284a7f833e373a53ac315024e06ca315c24905d618aa539c401216529ae157873c94c7354c1124a4d97e233145a28a4d156218a2526c0431e1928e62488d6092cf28e44b6896709c225ba51ccfbf143e13a451741398272331a255c1390955247e09c8fb0817704e405d44c38272130a3bbc1390eed019609c8064884b04e42124861827242f239cc13919751c7e09c90168a9b04e42a645438272150a366c1390d99152e09c854a801304e4004471382723a02349c13916bd19c609c87128cc704e439c40038272000a04ec1390139180e09c8602836704e40d940eb8272153407545fb8272331c1b4445d923e11722f6c14718f1116e541844e88b314e476841b18cc60d020d5cee10e3d04e609c86928347082c7a541398bda162c5268a7f034603d40d584591e6617b409c834503622b04555848b01b219346a6816702d2099c5318abd211e2b320d8c139068a03d40d584591e6600a42f68395036218bc31985dd0d6e28e406c825f01f506c6014867100a5068e07a81a3036204dc22d888688b3068c0d8813702720e5422d8afb15e22b720d5c1a3036203d409b83f5083206ac219845902720ecc20b445982720e5422d8afb15e22b620d5c5fb03620a640d180f5026e06ac22c886114d6060c746880f0ace059c428829d14c529ae24d81a30356116401a908f030a3ca40ec4a5396ba1b7c7784a3581b228d2356c03115021ab235fc6e30d7e3ac2523c941089625121ffc379001e0ffa51cca471f2a2aba38bc63d0e2d28d63248031150124662848d8717ea149a48ac03f08fd244605285091b9118c64928878827318c409c845b1121232608b8c948fdb1fbc22587ec8e1f08ac464467180822a42318c9190362068c6b245ff9eee224a22ec45d122a112c488445d889a115451c43ed93a227521f4c47d08e613f209cc3ed02720e7c53983e907db3c5c51a413987d206c40d181ab08b23d845358a7f02ce03d409c81830892203a1f4c3e908ba3d7c53a43e988b2117429083e9071617fc2f6853514ea2bbc0678c25090e0fb41b78ae714a6010c2f68f6b096a1c3c3188f0d14fd17fe2ff845d08b20fa41c585351e9229d22ffc535073a117422c83e907160e5c571836f14ea17fc2fd84af0bda1274338844f0ac22c0a1f4c53507d117d60098ef887d317fc2fa8a3509aa29d41f48c2515de0e5c5714c2587460e7456c43e9806e11c42ed83e91f4d29d66128a75073e2bba612c3a9073a29aa51ac45908ba3cf46128a3514fe29a607a8418946b28d420981ab0346060c48c4a35946a2b8c1d48a68946b0e8c1d28a74923328d448c4f1188a21caa703c0a51c0d2a6e788880305922012315ca9b0c560a5c2f38fb6a12f0a0c85c509588a2345219ec031072e0cf2123c53b091a16d425d855b0e5216c40a08246a11705742d68f13057610c40c58710a1030f6c11a507f843a17846f44a9d89d206fc54e4df580ee37d26cac4511bb91a1614785e91ce519066ca8df687c7028c1f140c5837e028c28586dd0daa380c34286410de21c6c62a821f018a030c2308ead0a52010401383a90976121c27787150c62014a344c4530d11127e3c8849f151d41be2008428a0b7120c09c4cc78092331a754c0771d513cbe664839d19a138be3038f2e9c3738bc1c884cf0bb135460e18e1a9a37071c30382fb02a6354468d505388723b8e1fb8ee2a08b02dc011500185ba37727e8c1531fa139ce20090011cc134960a381bb15110f8e0df8d24845b0184739822d1e050eee03180370776025424a84c707c613f2820c5a10ba91b0e0dd86c298fb) (ReplayFast.packedGroup 6 0x11c443c81c105ae0c6c3528d610d223ebc1398a190b5e0a3c1c585d3056a432c19d85850d6632d433e90d697eb223c6e588369433105420085ff0e551b365b58281022e025c89e44d58a623ccc1b8822b0a42135450c8bf5082e10843668fb7228619c48a3cfe5083d3c461f28bf506e208c42908f11104240d48a091449e2342947fa884b05ae21e250cc4d50a6214dc1188a191a2b0c041898fb1083d286626a837106be39f4298853707ca0f7c118822b0466148450c88211a2a3f2c54991431f62440c20d4d1580de025c79b80350a9638943bd8d149913322401a90c8943328648528bf59e6e107a50ccff510960b9416b8a1889ab2fd41f2823109aa208440e8f111055135626a90118506107a26ac5311e66075c1198561089e07541b8853707ca0f7c118822b2022451c64490a51e2e025403184d50b4a44c436b50a59f962a4c8694c8999124294864514793ee3fd2808d0110cc53fd65978c871d42304242dc29f10b5024e0498ff49fcb15742b1844e8a97076c7f2854aa28b326c64b83a917094506892912306821ac431184b5094645045b345618ac2100c20d514383c629845508ac90952292a653cca70b0a32aa881c4010842440a8a0c3a7182d44fe6e18822a27b44747445111819e444286cd0d906e118260e58609064d44ee0d081af027d3e2e19282b50c053cc613b8f3083f707ec1124c6d88a631b21b2ce7d06ca3e2c2568298a2733c0c7f582249f573bfc7d0866b00f63eaa89bc295018e0a4a19fcee1067d44d628e8de6a2670edc04a513185be0b1443a512f892e3c0a896c603095615fa889d11306e144ae1b88886a253200c6bc87fca24f3b4414a51258916123c65a5123805600c458b5121912a138c44b511f97d62f341058b5aa23b373c88dc20d1d21434e83e90d3171d44661e18a5ca22f0f6444c51159116138c4464edd8786025a074c0e904b52fd62b3841e8c8f191c07c46ad9d262fd47c2400b8d5a1adc0058edc9d133a245c8409d81920272889c3e106d937e67c280a51bf1133611184cc9aeb35d4230511187b2025a887c72b103937b616f8ddc81ff2d846f680fea21b2ce42d98b3c81db03b415e510b8c123df2813c0e904b13fbe23e90269e0328542258a109a9b34b411248d99f0235323b0c7611372236417089d48d371a6c6dd47618ec2286417388fa8ec30b643b04ea98b9617147b04437828e10da5a6c1a51d5127ee2fc8fee81d303a45a648f591ea27ec78051099f1a13fa87bcf3312e53a1e7438f8f8be23e3a848c153212115ae685856b21ee0e5c5c35107871e3f2a882c4930986171427d5103899e0e2a86dc0ed01d2436c12a5003a006150a267c4cb099d42e685c881ea2033d744e1c2e905ba270a7f2c0e51fc943f653083a7159143de6858b849bdf17846f750f3a1e625727b0c3151ec1439613a8292a1730d14410502788e613ea7c6c4930b96130c27e4ea9833a060251ac2671469383616e8ea89a4b1134692424784ca091a6b4c19f1ad12ca60bf8b2889530e9c25448b19c1a22c27aed0b91f19383616b90e494e708cc706421785d2085a0d1c02f034516a62d48a729523056c5484ec59e363b12063c049018d080e13a82af08e611c481382029e770cb479d4a65836e29920f0c1cf03c110be229842e895312ec25440ff85be03fa321c30d0c85091616e8244994b3c4c61442979a3a0a5a43fced105311b5e43f886710661b5c43d49eb854227aa5a6c0ed0365056600f81591eb9288659883a7167927fe1d08ca493db27144ff8a21032227b2556caad11ad2c4e096842a961b144485b4aad91da242c0c888e689eb13d45868399162513d61d3839b169913c627a860509e225cc5564f499e92180a7d4c94521fa24e249bcfa9126d43c687b881c9f1b43c47c689649a2b207487b8d14871b01a41c650ff810e022c01150f5a1ea2072611c1311845345687c8d148e5b0b1c39650fd85c222b287dc5f30bb143e64158451104143de41582c91035044e0828113004543d641582e10ff543ce4b782e1116943c616d82d9118143be5fc896a857f0afc18350ed97220ea4659417982f2033256ecadd06012a0e541890b089a28b2223c447088143ae0d2806d1a3943a685c88d505be238a873c2d111a923be16282dd11dd439616282dd11a5438e18a8d1d004606cc0768296a1c315e425750df8aea43762278f338af23cca86dc31303654366024812906d9435e83384ea9897082c62550d5960605448604f7384f23dca869cb7704122e0a868c25d05fd433e1a28890a19b0d7c01149fd89a207fa47bc9fd11ee23ac1698900964b2c941058b08a197326c5c2820b18792de6106820916f141f683e820d040e311283ecc91041630ea7decb2304162cf215cc27b05020ae47de907ca19332445c183a7190d431e3378886a18b04a42bf4abf93fa2afa47bc2c505be23da54dca9b102527de33489f705a628624fec2dd05d20b444fe50c380963892860d0bf142a0b4c4fa50bf85be0b1450350bd90b60a7c43b50b985ae0b8c1728900820307540805047a08e21e2808c421082d3ed61819011060d019e0338fb4a02f405c41650b789aa113a859c067040542c643188ab032221ca84cc801053a1ffa82cc06307ad239646a829d11c93d2e2718cdc8cc70c4c30186631e953fbe2f88fee8567))) (q (q (ReplayFast.packedGroup 6 0x2cc1eb46d78e561b5a059c0b3208915a62f48568959b355c78a4a8186c24382215c58f0855281e036812c87ab0fbc1ad83d507a22b324b4c9730bad153e2a78e7e929305945dc49378be643da331c66306410e6e6728bb9073633ca477c15308811ece1da875a8e7317c42fc8f488e4b062469b8f54818301e406046638e4a14aa2c7c5f10bf217f47a44561a1b6095a254c17b15cd0ae62c78b4b07522c2a0d5c2d105d2281a049c1ab012604345f941ab8a6a06ac1188093057204f2233ce111b650da6477904911f50ae65b58662835714d40d58369046608c42b0822b0572119c87989270f6637144ae42b9812625a439c82b9012604f46378b6b07be03bc21884a91b9e401449b4739929239f44b846efa20243a22b0c231012625a404982b906d204f45b5911d060716242c58bbe83570ae41e3837307b60f941ca80930e7208c41158a8308620c0c2b08b0303550c0e18185ad0ddd1ce615c8093046608c439c90f320c91ce65818739189225a6644813c8ec306fc6fa47399bba2eca377cc8919823ed22b0c92712d222d4540896e86d30da411885370a620ae436685210572024c2b090051f620c1c3b08d6086d308ac11882b90a420e5437783c707ca10c45f98c8906d241f487942b98a6a2fcc1188b6b0572198e33181de8c830a0432042b997e6024c119803300be08c464480970a6214dc1f28d471ede44ec15c8bd3163236cc13d85f1057a1ce25e9cb6b17a641cc49a4bd396d62f4a644c281060d2f4e4d38b030502373a15ccbf3046638fc5b58231012e018c1f283950a420ae45418d9d06062f4a5f9c13d01252f4e82b8dce93d727ac136826117a527ae5f9825f18d5120e241804a934f27ac4d3829f136d31d6047808909051d2e086874b026d1f8638f8e3e88cf119c3f04b4990b62d244024c6d825e4392624cb9316d22e5c7968b08859343044ae8951059225ba60bcb0321e5119e6e48466981334340c38d0721852f462b386c6957f2afc49b4bb39aca1f6a2dbcfc9196e16dc6584b4985be204a048ceb50122129a5a2c8b505aa2542594c3b7099e2eca05bc131016d2c961d38b488d83407443b436380ba416205bc0b706c50d563608354944328845834afb80ee40ea574c27b083d2b962288e52959310c41e346ef8dde2e3254dc26718b9286614a82931da206b426390ea93ef06b4875485b85d20b7444146ef960e2e1401586ef16cd1dee0cf902303051bbe2518b8d15f62e1215ccc97195e2ce415c8c148d9b451436683a5074e32c2366cb8f07462e2a331c2810d8e19062d182fe8ac31c340f18ac515d229821c6cd391e260e32254cf131ece0af20d5c4a903562c9410580271812312477083428a9717c4257866289ab0a640d28299033a061a132c26504de2f4225bc9f71f4912a666a8cbf168a3cb46104393820e05d409c802286d3323c5978c8718220ae60158ae4812714d411880930572221c43b8e7d10b50ae6119822b0462024c1ef8371069e0f94139838b06d20ae41c58273069e0a0408b827b012e0e4c89b8ec9207201ec16e81aa872740b443d883318da20121c5c8251cfa186215cc23101260f941398371069e0f7c115823305720da642c8e7d06d20a8442742b9a0220ae40ea823101260f941398537045608cc1c9879d00f60e2c0d582df114a159c8208c75083506ae5c98b9716d206ac584438b84e6025c04a814f00c6107c2b3827d0ef60e2a1c9c23305720704118809307ca09cc29883711e6639f41af85611d9201ec1c984a905ba062481c44a9972637741d18d90872707540eb82331e2e025c04a8e2500c631345868973071744c424042b98462024c1f2827306e20d3c1ef822b04660da480882b886d31e7403d88991c5a18e436a8dcb10650ae6118809307ca09cc29883df06e208ac1198f331cfa0d7c2b08ec900f60ae443d88330b1634145cb820917790ae60ea81d704663c5c04b80951c4a018c6268b0d0b4a1b5a139d0471cfa2242049c273012608c4115823310ee207c44281c10f2e20d403d864116c109ce0498231045608cc290888710ee207c0e083db0a6e14c415c884905ae0c6c352869106d203d45b58e0104e635847d78559111a363c15a90cb0b0a32d459d8b8d0952310a1b4c3951fea34542d78417083e10042e38f4d1e6e004c00a83c708620e4c8659143096e449419d83690d5e1acc35c867d09d6328460b42b987162dac140811703be0ae21c5d011072a3fd41c5904320ea2c0a1c5d075083e42fc86a827d0ef50ae65818d6081270dc41ef83e5012622441198825057200e436681d908de11c41b6801b012a441a15cc093104a0f9444882330f3a01ec29082b907162ca404b438ba06a45045c242b9812608cc118837107ca22444128f1103aa404464490a51e2e025c04a814f083e159c13e82b7017744c444182d310cd024e298853707ca0f7c1b8823104563ccc73e835f09aa2dac1198a19057238042388093051e0e2c7e58faf03bd024e700847116d61bbc64480bb126e422c1c58fcb1a123c5c04981750a960ada377cfaf06023f2c1899103082902ee01c8b6b214a322478b809302ea05ec04a8063082a331c2118209159202ea15ccb6b03ae0a0408b86cd1912025c3c58fcb1d122a4c37780790572175454d4a1996d603d4119852110421b34700884b090a) (ReplayFast.packedGroup 6 0x1fec72a834f015a1e9445a81290e9222e47c286dd0d5604444568bf9039622cc1508dfa89ef14ec06c8d58899722d43fd84f7117202b43d280a5037e3b4426580c289ef0f243fd88b90bf222d471e88ba899706fc03780a50ff617cc2f585030bf222ec6888e551f8e10041a788bd079e3e4436a844913021c6c45b83451b1e13dc26590609da3029428185f90c721b541e7834f0ff6395445d44f78a060f1c26b84f70a4e22fa6ebc345116d35862d781cb1eba42544594d3987ce221a67ec00302361dda0f9c4bb03e533b60e0887899d70c540f1861921f933360e68776999717ac87d4cbf86e6361a2a6c54d1e92102a625c5351ddd31061b0842c969b0d842524b1b98963352585cc211f5632fa04ec0ad0139154e2f4855295bb13441004aab82322a9e22488a0951b142c83149f9878a077a4d4c9991ea23582458c35f116104d6024813492c30704423495d95ba0c1a389cb4d0e26019247ec50909c6332a389cb4d0e2513a6056823309d202b4119912091e33f9c4b141c98392257447882c511f9257616882dd13f1253e6bf8999155522c60969030859f0b3c40d441b9162106c4a789a891b32a344b245df8ba6353c46c45499f3e2b0a256c421095a15242bf458d840e0834553450f8bbe163227ac4ab06d50e6e27a8b0a87230104597423d873640dc287406980d20e4411e4955897613ba345ccfb176a0ea467e464196362572123cc5f188232cc1238cb086ef1b3c1bb438f80d20e3a21ec5d30c82077a1c8c43d072107264b088b9058e2552056c0cf015a04340e48ed0897b12f43458ced091a33aa345c487091233ba277c48d09de1a2c32449c39eba270a5a2cb1b116a257616c895c96370b5c17188f88c37186c2288ccc8c373cf44ea40af936e272449d8e3511ad02b6067861b035a02b40578e451635186e30d8abf827a044478e4a759e223d4230dc13d16d608bc09e811114ea186c0ef8abf1b9d270e4e18fa894eb04f40888229039231bc53a861b21162d1415d85a703922fe46eb8ca0968b3ecc2398e7483572d140d5890b05a623b25a2cb4512dd1aee1c183c68c3740146378dd7039208bc11486bb1e360c1c2e8861b083a062c15f8b4b9ce2125c78446bb845e0bfc1898307045231bc6eb81c9046604f408781031c022dac74a846f08e629d435d8257057e10c45a583e11a712d2e1e38f6b1695253e4a782cd11653e0611291352049325664a896c9ecf08a42184f5f819606ca770c5f10bce441220dc41b13513b467c4813e9c3732bc5f48167171938161a38349027a04440ec4dd7827a36060888f3e999b114c4714cc389fe3b6c4b44cad8a161b0a5a5c3eb1f020f5a512c905089a28925a3c1c119592c2e5a58b4707422c2a589c01f080a2c4a4e1c9c321d132b60df879498cf125c80744a9812e00cc254411b82ee046a568d05d10f51fbe22a84530fdd1ebe3d684510f5d274637f841681e7389407947f788ba2b421f6c3ed13a211244f247ed8fee1fb22d2c603095e169260ecc67199a330c35f8c1c8fef114422487f6809f013c65643ff873a0ffa252c58f1b010e36252838c848f08241234da181123682213c579084d2a061768e048a33146454041fb816207ea579c2ef15e5077613381dc9b7343bc40f4cc5836e36e2626ccc5189936be0318e1a9a7f433c4434c49840e3102526c44d10e1094e12983450211094e08483d91892125c1b88a4d09ae34fc6d78fbb04a63a346ab4daf869e375a69fcc49092e29340848371069e0f6426b8dd71f76094c2c585891d1a3402624c497021223ac69f81d506e20d3c1ec8235092e135c624841514c613246d78dd791461e746e4c6ad113136be20190dc9a7f039c526c1091b5e3722503cd9d0b4239247ab485b90b640ea49bc1a5035a281a475cfed1fe518ae125816b02d22d6a2a7ca4d1705106e17188b1059623aa1eacdd705310da64a284551159041e08a8107004503b612b80ed04a9094e18884f31fda181c49b424b97ba32340b38b8281cb03947d9854f04a504661b4904c821313fc73f841b1a8206740cd82271dc2025c76d824b0c0e34fc08c810909fe181c18883e907aa3b443158df09e8b0aa411a4f1189923f046f84ee18496045c20d43d39df6025c710825a8497125c27e84c709fe3fac1258e7f1a82067c612424b8836075476d84ff092e25cc781828707d239fc18886510c0e350404b819b07a6092c1ea4ed187a617c42d083ef0e92328220dcf1d08350f4e1b883ef07a60d64896441b89fe39fc30383111db60fa420d4d3f892a25a220dc49703b23cfc27e8f03002e130c69f857f083610841b84d3f9a82066c0ce8d3e9cff125c78183ef226a08d24d4c8b11352439c49c4df580ee24f26e6c07b0f4d37267618f1d0311371622488a895c32b84357458f8bd2163a6b2c1bf1b9935867af82bc87ab0f541b849eb93d640826abccb30b0a32ba69cd0d9027d3386670813e884f0d742134d15829e01b2684cf450892114c46f4c25984a0fca682c4530f4d331e1b78e5695cf0dbc57383ee984b0dbc61247398bd21ce425686ea99431054624840a992f18f407c4c899fc6438a1c9c17b0725312681f841e8907120c01146478c8e014a5f9c5e11aed24de49b8f4881cf107c20a80e71a4d06060d3819f0301268e28489a297a7001c0c5841695cf)) (q (ReplayFast.packedGroup 6 0x25c79c8d2700ba018c5b58e0108e611bc0728bfb025a10f40ef8d4f0bce0bfc6d98158825b0c1c4e18dce81cb3cfc6508bad0dd63ac42f98093070e0fc2070c0e5059e022479f80330776347409680e1026a44aa1ddc08902f605fc0ba8f3f071e00cc0d98e17072602cc1b8809307e10b3e072808902f600cc80940e5821a00cc04a8063071e12a4761817f1e7e2dac20a81df1c0211cc2028133084603941dd82cf06e227b2167c2cf09010eee79f837110910b3e1dd82e5059d0eee1dd882a880b077c4128891109e328424082e51e260eee1658874877317fc2288dc4872f123c381439191222a9c36b438f9de608cc049838d87823d6479f431b8b6e324c64685b3192105262cc823f02910b1e0568233222a207a146c1bd06361aa431f80c3014a0a346ca844b14610a365198449147d03960a880e5056d046e0fb823481c7038c08d40e7851a0e34073428d8ad208cc1f38edb092e39d40ea828d12e610641638eb11b3a3e7453c42c78ad230a416381a5085a0dbc57440e78c4a08cc1f383e9019e02b4074819b034e409c2b087251b3a0e3c6148cc701cd0e3e20c80ad1c150e361f384c707c20e3c78a8acd071a1024313428d8466131c7f441eba076113457c40eb87223042074c2c701d61894067823307ce125c1f48cc309fa3c0c1f08607098e37fc6bf8ca106920dbc056823307d2328479f9043205a135c06880cb036627dc0748397050e03d40f58aab1b9d07ae60e828d0b1607aa163c0eb0c4a15a4067823307c239cc1f384971e2a3c0c1638349126e2c4c74a842d00da4332163c41506e2108c16343979e7e103c14340eb84660f9c06780cb092e3c0c27e84c700da03ac78d8da508320d2479f840511623fe2075c23307ce125c27e84c71afe0f84114851f019603442e78f1b08323adc07542c781a23d7a146cc1518be2b0435f8c9e839323d476681c883d723d429281c88133131c04c41e18a16138c68c410b889e34b40fd410582ca132a04ec16901f1026624a83b909f901fe1df8535006e297c1dd8efb1fae2b9a02ac17f013a3eba005cb2d00163cfc638805517023b0c6428099074631fa02acc83165a002c79f8c71181e3cb41d28c7e801701545c0800b190a01fc635820d18fe077c2dc816b2086230203fc1eb18fe2cb4607804100aa2e040b3802d04ba191a02ac0cf00aa01fc085828705ee08d45ed8b2d0052303c0208219020a320a085c11700ff2cb404b83951906303c1e08f2d18e1015602a806b8782024a02ac05517b6097404b815f165a303c01480410c8d015601a800b190a0a046358055012a025c78b80632216428463f8f5318ee0e7425b4055822e08c40058c85050231ac6a38c390412132c01a805f056e002c642828118d608241ca805513f231fc2dc895b058e259202ac00b190a31ac10484bb0a4231c42478c8309da1c5435a8f951659002e005828700aa2e04035807f18e20f147ac407f965a01545c0806b006a429c63b807f0133303c7968c8280ff0e5c63f406b80aa033c5c0400b965a01545c0800b18e20f1403584ff05fa4462035c0551702002c63883c503d600a412e8233012e057c3238041181d002e0f58055170231fc01a825d00d63a5c11990a7001501ae0f58055170231fc01a825d05fa0264005cc77072e00a4005833c80ab097402a8c3900d6081c63581eb165a303c03f862f0bba31fc06bc16701f101fe020802d00a501ae29a806b165a320c6078027008201fc0f580d7046a0864082cf291dfd035e17b810a80ff125c29a806b03aa0154635828718fe23ac0b584cb020a298c11a8651181e320c596853509fe0e54796828c80d7015461c8ab7045e08a45968c0f00d60a1c03f8117099501fe635816b18fd01ae0208027015a02f402b81d1058207ac0268753103a2054314862d0436183431a80d501ae01fc0dc8a6d1b31015629a8055092e3d4403581eb05fa042e265816718fd01ae1438c6b092e3d446328055099201bc63f816b0996042c686865110fe186202ac4c915b631ac033849700aa39c47ab822b1e1e3d4202acb2d181e010464184a315b631ac0f584c900ce009c24b8ab900aa007c0358c77065a14bc10c822b044607847a880db0b9e17246bf854c8a5f01ac63b801f15b631ac0f584c900ce125c12e8ab91be20ad478784fb0a6614bc63f844514a615362a68c7a95b7132424b82c119062b6c29a8a7495b7303c596821904563eac827828d877e31c2042c057051a18d433e8b01010a0b543c849818a6a3a5a4adc4d70b72077c4ad426595b637ea131c26504c62fb245fc82d054220ca45ec973216d22ee7ec8b13219922e62f48ee68b47168c7e248b79f020aa245acf37031122ce6a68234915f061c0a78106915b308c68646018bf218047f68f8d19951fee32882348f4b3af4707879085b30b6416b84ca88b3033c11a8efb14c50cbe197845889e302b41f944cb91761fec45a84cb1ba213c436ec40f06e113c609e87fa89971fec09e88b50ff61b7445f81291a9602b42658111115a2fec5fc913b07ca22cc45b80970542358446084f106de1b3236ec8b50ff61b742be88af17f21fec09480ad0f4a072c459829f0e5637ec35486a70c7e1b6c4c088b906b241bc1ec88bd089222da4c0c7190ff602b43d28f851c5a3a4c1a783a91bae0dc236ec7fb027a) (ReplayFast.packedGroup 6 0xec2fb85ef0a7a412a09fc051034206bc09f8315062242f20f1c05909722f2a09ac53b0269076e29d8bca826b13042ad4051809a00ec0288f4d1d6d014602681a900a212541df853509fe312c01d81d901d3159c0744051809a0d14026849d00760c4c0d081a906220764028813516d6061475d856711ee1fda09ac04d093a00ec0ec85f70bde175409a82871516106209ac3130622045c47b8dce80a344ec2fe804d06de06bc2168824809b013452b804d040a0c54188809314963bbc05688590506161c52d404d840a078c3868315062200ac02080931dde02f405681db00de01342458051184e18a431986530d6e2b0c09a88591d8a43f209ac2750269013677780ad017a1c34562838f0b1a2a1c02685490c662acc35b8efd0c922bfa2c6c31506220a0442c45498e1a0a2c18a825f146a210c1418afe83b708140498eef03c6076c2a480cf14e1152605680bd0e1a010401583150622014431486330ca61adc561813510b2033c53041358e1a0a0c1408549026a2b2a2a4ca390b0e29f21c7c3a515ed0c5e42c80ad0f7d081610281e31b1a024c77780bd015a0c5c1c78a4f148a081c54f8a42871f078c10280931dde02f405683171b1a0ca438681cf005601042a48ac515422aec7d0820703d201440ed8a610c522aa41c78ee50c1915260f182051b1a024c77780bd015a1c34020831714a22b4c552820703b61c34189831515a616345524317862a0c4418b85490c322b122c6cab305160a9c42b454994ce1c3218bc31506221522102c315062218940498eef017a02b410283170a9318645254317815a02f438681e309160c440208c27019e33aa102c1e30e1a08140ed831714b216dc01580410a910c5e245870d06260c5c2118a43149e3ad41048a44840b122c3868205041a108c527420586260c5c56a86210b1a0814576462595fa2b4c18a831101262b1477780ad019e29c410686188c431c347968a588b6f1c344cd8ab48b330fbc1a283f08a67036400543a1874214ca2b0c209041a2dea2a6ca390d6e18f42a6455b865a016c5e5454d81b21cc2299c20d097201646158e0f12bd149610482a700b607ca277ccd11a0216d467f416989de05a40b38b9689df25246684469926e10b484f85f11619118e231846909dd012e0258ff88a3f125c276c4c70a6a0ed427e4463891a156c6ae8720884701040158af109ca309a0c0c1810e250fee1ae837087f3402c2114087810e05d468e80cc86eb211441681e7102d087e285821e86a7113c4b984c30bb1001600283a906a20d346784005872a0904231837509ae2c44002841316c600a41a94005976a2c445dc8bbf0a72010c1fc8053000a0ff437082a30dc62dc21fcc6290dbe11241fc4375881a2efc2c48b8c86a710345dc868b01b6112422983fb1e0e03da1a8c4ed07420e745dc8351211e0dd21a8c4ed073a0e64672839504820dbc6788b4f1e5e0d4c600835119f610341bacd010b1232ba1a8c04301b60d443148f0c86a70e741cc8ce5072a2d3c120836f19e2010c209840f1a0233ec24685b50a720d4c394905f04d6355a1a9c6b90dbe0d4c1ba83f88a2f033c00144ed89da2ebc1d48cf289db13b466f83a319e513b61ca84ed17fe33cc2098cf90b660ce412080030c420dbc0568395006e135c22985250a5e145a276c395006e0ce426b80f509da33cc120862106de147c67c85b30a5e04f4292452fa1423cfa292c3b90712229228fccf301ea103484788ef1b1204ec2148aa68a2f08cc056881109ca132a276c0cf1ded13a61ca84e9015a08cc74544c9805611aa25bc0b9116d12a61c78692893f2b746de4131826201fe067807e89030bbc6f944718af231020fdc51703f5007e119801e88b3070481680ad1ac90e4e019839288470c447c54415969243d2202c37d07b623bc1ddc401144d0e360cf8dd901650e1e0c98726848f091c49d424b80ee3642033cd9f1505007e24b8f5100ce08a47888df1225e34ec00f80ad077e382c20f40678992019c12582291be23f4c7878aee849708a45a542018c56092c5c5816517cd007e1c384931ea2363463c84c91d523db41148a75040209f400f8256870f124c2668a731e110b3e0f382d11c810ade27c89731e91091e3e2807711ad003e016895f02ca003c07b422d806a06d6067805c82ff0f0c1f94019975600620acc433073a127a096c12d180904d6145800a826300d44c091190786125c11680931fd6194422c412d8b162fb2070c0431d963aca04dc4cb08a6026a063c1890995011e89a80471f010176031913280070e34049812d1dba0e345b58415000604b4140827b155e38fc02e803300be129c15b8f39012e0e3c0ef813107e2038411381cd0fc20dc40638423052a3332098c3d9025f06ac6e740e1800609ec1c6812d05022dac55783f11dba025c1ca8e3f00ba00cc02f84a7056e3ce41c7806f06e20d3c11a8fcd025e392c3bb81b51b9e077c09a8e91026216e4070413583be0c6c098c825114620ec3ce8e031ba63e14505412f83be373c0978e8d048d04be74680e18b120382096c11700050396097829281c32d4c6188d011e5a33a2030c0bb21e1000e0708e0108e23d94253817b02fe05d47c1806108e63cfc5b5838f0066000c6a98023036610541c98fe30262102c7d990b48007356c00140e19d8600cc0708f6f1c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x42340438f9d1cc60224821408b8a8e001c0458d3b20ee34e2045c547000e022c17a80871f3a095426a408b8ca21f4c5a38fd5000e0e542a39077109e221c69f887d12b6345c04586a904561b6c4518e19222d022e328854720ee221c00383e50469001e2a3865101162d1c00382c105ea0bf431887d31faa01ec08a822b117e37dc69086a71cde41dc43e4115811604543288e7e822b001c160865101160bf42a382f50c62045411a8d4f05320a540ce81ad0e2611f46db83d51a663e0c61280ee822b194411a8e7d12be02cc14a82930bf206b41128d331bd605e2003c08b0a8e194400382350c020454043ce11010e15a208acf9d0229001e29a81df1c22001c14a411585320f540ce81ad1a1a12a46c4408b8af63934045857b0a8e1944318812b058204542a386510cde071414a82930bd206940678183211205e643e8aa71bb904ae2a88e111f39045617a80191a9e3e74712811502f204ac87f4115838a060c7aa84731e31022e2a380130116045428085511f120bf414982b108fa11cc43f457b8466151c4af83e9003e38842bd82fd0b46005c045811504b24244337840b0831168e2a3895f0af60bf4719457b8ad23e742a8c1c51c2e43fc45781888a8f194442c854185fa41d409890428a370bf432890750ace410c08b82871976107c20c8551093a033c1e28f171165144617e853520e90fae77a883287a7257c1294393828a079c83f41bd921e240c1c981bd10110e4e40481cb17f2243a15bcc4f05ca314c7474297882204f20dec8fb037a0a7c73e88e8837b02b43d681bd06421aa436d82b7069e0d6414b890d1f0a244a15bcdd10dba04f214bc0ad0f5a06f419086a90db60d3c1ac890d1b961c3a13fc82300ee202a057c9c9015e051c46b425b9276273427189ca84ab023c04482970045094649b8ace82f701ac854417586a23352078c4130ba503363f787ae8033158c00c82790ba223045e9903d055e0bbc07880cd126e15f40ba40cd81e209e4460903d05de158c2a380cc82eb17e42bd89fb012608d411280b50e6903c6460827917a600642a382b102ea15ec078417584f2230400c8bd31cfa24dc7ce8d2881e30dc406880cb07c204e453b81b2803309e400c88c117a500662b188c102ea24dc2e882790a8e40f415789fb04a217342e3857b01e20ac47b08e7501260d9c00c838107d505d62b18175118209e42a385111a5a184481e417581e202b444340f184f2187c2a380f11f9e17342e38e57095615f449b85d10562158c74e85fd0a2a17ec0688234827f44d409f411b8bf236ca066ce9d1291032640282a10ffd02ce003854705fa0bd412c80171e99001e2b180070c0a168c05990751d8d02ce00386050b4609fc6c48e110531001e7088e7901660624003827f022a38847ce811b15c502ce05983c1016608d404780891c220edc0648221019a05ec0038393191103360598235076e03246658547019a07e4227856702ea0fc4154836113a105d679989d0819b3624708854720ea0a6412a40c9846a332c2a38e2104fe32ec28d88bc816738442a380b31c423e9c00b80331b1241d414c8256816738442a3827f1b1202cc7d380170532096a059cccb1c22151c32882b707a5023605687fa810f174477485350a8217444cd817b02ea00cc05980c9019a0234043872d1db615fa059c99b006614d424983c307de3bec05989809337033c29a83c309263c0c2e88cbb0a82172c7be88b292bf17444af8ee89303194489c823492bf159c761495b85960b5c43349519e8a0fba4a4c511046924de2e685c70c0515962af85650a29247e2d4858e91ef072c75245db86de176a47ac2f90ae123ae24985cb09e612ac22748d980f6132a460c2831e7d14b62968fea916f125c29a8f0287f30efc120417f8a6a05fa0ffc48f14f501960ff83f900ca11dc23e8127218905fe067817e916305441768184915b37ec8038f8490af043409d4843837a421241dc1c317f11fde2718d768fc3384425783528f7f159c79f4777996e161465a47398c322bec764451b8a36089215bc3d50469013602682b6810f01340434353809a0d4a02ac04d00a91cc60268cfc8e5b01344564181809a060227ac04d09e9169602685a48e4b013439c4393809a0e4a38fc04d16511c56026912c8e270134813470d809a406236fc04d1dc1133e02684ce8daf013480146c7809a442235fc04d1c6d1a4e0268f48856701341594179809a05e2338c04d1ed5191e0268fb0819b013406645fb809a17ea09cc04d027112ae02684aa8c6b013448f44c3809a130a032c04d00c9109602684248c57013438f4543809a150a004c04d0011180e0268602836701340d94625828e38d2310c37d0551110e7308401088517f602686c70ce23f922fbc25f001517be75a8ac88b6f3a845b3458d8f8a272c46b89ab12a6261a2adc55b12d915864a8807711d9156e03b89088a9323dc265872d11b114f611388368983089c4c4449580ee38b2231c2370cdd0e3e2af8565089d0a5e00b8251052d0c5680d8984862709bc1d385b508c5017601b805c86232fbc2c58bdc835f159c0d4c585025906865a2893b136e0b7446b413f87ba4202028c56118b2081c5e0404d809a00ec24e81d9027e0c540d7805103420c4c0d483111562410c60b8aba862b01440268205893a176a0d7c051009a) (q (ReplayFast.packedGroup 6 0xf8444785090ef211842c182290bca20dc21a8e08851b08bc43c427389ae1204435405d846209cc442889110f22d843508c1b0d521b6c31f82330f3214d41ef888f1c5a01bc115883700ba2fd470481e5069e0dcc1b8857506920d1c234413585be2082054c4e3104101763cc88371c0e223a00bc241015212742988499084608c479f88211122437c02e8e57208e005c268803b071221e43958bd108b9017624c823104e608cc02e8efb007609040548531026a3cfc04b85111f4e01bc24e82310932108c44888790aea0e2486f8f33161a16ac2f886691ffe355c14687ec89333814120445d88ba377c2ff4423873a09021fec895111e36a443c4393827a207c85e80ec865f0a8442a426b91020a8442941e9963215dc7aa41db88de11dc893413587b20f7c1f08ae6825714e41fe411598361a641c940ed802e14d40ed812b03b62dac01b80170a6a1b7c01281350a3e108c100826b022a30ec0e8805701d607a406d80d91916316c2a2827d01da07fe73e86fe83d30ca401686150bba03da08ac32f03d2081c08a8c4283b7005c29a8025026a076c0ff826a8847312464641ff83b604d419781ff03d10cbe5918207165d07fe00b8535004a04d428f8d0b1d4107a660382071821078e54d8c9c83b7005c24b8535004a3c6420f4135802e3a240488b85092613b42b585b7160d024629a802581220fe200bd0d3002e00945c288c11d11009600b8b07004a005c5c7848f06522ddc25d81d1005604d488f8b6b0932358c25180410512078c5be853b0cc218a40294135804a00ac00b8b8f091e0ca45bb81d121a604d424c8d630082076c5be80d905123bfc0f4860d0d5e07fa144c02b091e19ac32986b503ff1c2c34b84e514a9076e00c8f1e826b005c01281db16ee2e3c51c86af03fe2df409a8d6283ff099c2a641dba1a609741418275093215345be4025971a005e869832f093223041418f4d16d6432c00b8025006e358c8928fbd03b6310c1058cb483b70ca402081db0ca62b0c1448d0f03fe082c7b480d918c5076e31481da83ff01040e78329188a30dc21181ff01b201cc6be432f8aaa1ddc10585851885078e6e382891586358a0edc6af214601ec34b41358ca6128c561832f0512062c5c4405ba1a63cfc46083b304ea0a046b18499006e073c09a8b8f160e2e345c38b7716fa419c2468029065a016c06c81da826b073c01681350416310c5918c37187e036429d832d03c504d60e78b3d196a31146318ca90912036409a45519f1e376a2a3c1451cb5031e07a8167018d150e1d481bc8a67410c79f451b8bf212b41eb4123827a048c05680028247387409142bb807204f2091c1cb17f240145ac80ad044e3dec28d8a9702460aea28dc96b0fca2ab46c58a288a0325ac0888ea48577072c19385eb0bce182405681a5035a0af4218875a82472fec0e583270bce17a46d98a97034a048c15d8f430ce1078e013848703c513f636d870489ab09d453544ab89f2172c2e883b50956157428a83d7033e0c9a255c3b51e8905e62e281788953062458281bc88fb01e446c4433837a3734265426b990e081c61e426984d609a4096439f82ce00da1cec535012106ce1f8862107e505de0bb817d036507261d98370823304a46fe41138226060a073c6df0b96150c4754099845202441f384ff019e125c27e84c7045e3b6c05680990ad6001c07481192226004c0728e3304fa09d40734119815a08bc2b580071cfa03a61f58619207632b4817409981220f841f384ff092e026407480ad045e13f4263801f023206246838d1511220d7c0834119815a208426b81bd19da225443c82dd1b82268c83140e99e36369204cc3710123125c26b809906de0efc5f8912f09fe131479f803b200a159c717851b205a0e7405e83e1019e03a40d2822920623ac40aa80910ad2039c14c8287081e07246e781eb1d12329c1cf81188393072460e4091a05a159c26b8f1b04ea286404883d507d63b4c81743d5806e327c59c8caf171600b47b1409183d600dc7448ca702ce02421cecf3f17e213141df84ff1c5e0dbc04c8950867f12ac1b8433b8e22108438042b1805a00a458441ef93f60a520ecc1511191050601480fb8516036407d86450ca605043368e5e835f069c3bd409d8b0a0d447484043967e32cc01b8029008609041fc820507662e44655816700b20cb404e8f3f1832097413a81cf008214cc325409d806e32cc5c8816703be0c6c0c4813d102502461cf81bc80bf033c02f4043806e0dbc6518043196600a4786862f0bba3cfc12e80fb013a03646498275001500de5f48b17006e2d6c0488bdf17ce2f1408ac48b074a0cfa048c49d0076024429a83bf17d213fc0d781d8812300dc5ad8beb0122083401d849d03b204540f7409197d2024446081a8812300dc03fc201018d00de5f3803717be04c45f583a3045a2f8c5f484b900fe448c3468115012204b203fc5b30b7201fc096409197d600dc5ef8be70746123c19d80cf0d5e194c01a908f1a5e2f745e28209162e3bfc5e68219012101fe8478bdc806f08145f3825517c600dc03f8bea806f2fa41b78be1162e3acc1e0839d019e00dc7d38bcd17d21af43648a8f08662f9420681a884ab018c1e080370da505e62e5860282570a0c33341158b0a2fa2045c1c71161021e79f8092800f001c2a3808b05fa) (ReplayFast.packedGroup 6 0x1120dcc1b90dc9000e29a8002845703d409e41eb9f361a8c33c82dd1af507a62c58d70801f0e9c00741e181da207a0e9cc6706d505ee00d8f57008d05e615d8e3282e3147c2b5404d815a221c056857d009a159c1178858809b353c2bc857d015a001c2fc85e9045e08a402680e9815a08cc0749046808b25ec41480451b0204f441440c19c720302022c8291076132c0e9882902f607844bf8147008a07a468883f502f2107c07a81eb09f2077c16081710c9e2ff437386a31fb639bc4ac82ef12c507ae414812903d210b40bd80ad0f6e08c423b84f315b2077c30382c114ca258a0bcc829025210b41a78d1103a63f1c0bd80ad0ac6159c208894303d608ac0bc82630b3e15c44b182a10e55098e0bd8563105202b4118caeb169a0fc2115cd4520c107ae2b385630f6e06fc12880d70a061454498897901463e420f4c17b0bd217c42fc857d0af201346c7894b209638442e9894308c60a7439589630902256411c8c5e808b132c0bd81e112fe051c0e98829015a1edc4ba804507e60fbc71e83590bd217c46e889950e4e0fd437882c10dce15a42ec8fdb0ac6159c5e98f030a2625620f0c82902520464200906f02b6105c722835f12d9074e414817b1076132c229844d12ea25fc6ed85a91f7615e47f2417b9052260c0bd84550896132c2a8897e82f705ec0e9896311e237720e9cbfb105105ee41d882882d710cc1e983e082830c8c11a410584c627aa07dc4970e1903e63d087a30f161e4c0f0878c81af3a7449b40cd870e3992049c679041d021e13c8fbe80d7081c1068e2680870ae4021406387de0fc41e08370808b0fbc83583f280872c3c5928b50802f1cfc112400b83d20a62002c3d1078d000e1188093010e018c02180050b16000c5888b7100162e5c29985491532005c0018b970a92075c73a8111216a07ac5dc40178a6601ac5cb400b84ba0a0413a8b6302822dfa002c04300c6021c12e822b012608c400180cd02f6009c0028c3300160a0413a8c0301f63202005c02719aa30cc12e846b200a18bc20a85dd02be045c07c8c02800b09740ea8003001634bc06b840d07ca005c002868b06ae0ea40228c2c81af2dac7a68003046609042998395027a1ce473e8d3e8017000c0bd802704ba074c06b82750b1230d400580fb0259035e00180d7020a335a06bc25d0a4212340b5831105162c6c2188351199212e466885b309d61c5c06b428b8622031c668416b841a0a2c04a84cb02d63002145c0030a65074e0eb8f191cea074c66884ef041a2594415829f163225320e9ce75000608cc1d4801707ca14cc55790c70e7105ee0eb81d516aa2c840bd8b5703a63c6473a8b4316562d3c2da820d02d60a2c4a68fdf0995074e58e802d056a09d40e98b2a856b2c745a18189012905ee7a68b6b16862c747758094820b04b42998094819b162c0214095841a0412021c063010e024c118809503aa000c11980431e9a34bc2068b6b1dd6080480284cb1ef2005c120847d06de1ea40668c1c8087075c001817b196e010c87681171e32005c6498345182d05ee0eb825d000605ec0138585195e32d41d485b3091a005c15a80371c3613dc6308275200a062440942b5868a045c78c8c17191d05ee59d809d8b0a2cfa04ac063010e075411880031d123d345b58eeb170601ae09e841480c7021c11580930462000c031860503ae159c82583450a2210f483a85df056a0f6c1b2839280c718140eb82410ace0dbc2ef4003826208cc01a806b012a018c7d3808702f60cd4001806f0a6214dc049849d0bb640141158363013a0e4421282cd13f6362414c439185e209d40f782cc813b01ac0498017046600d404a806300060e44847809d00850e46043806b012608cc01a80950a6212742ed83630456401429b80631f4e05ec19a800307d60e44212c54b1f450e4604a836300c617d477d8425050e10346c4844708520e421f5c9fb1cfa2a642d28390859b0fac30c8ebf1d9235245684269859a151a063c06f018d0266119809884c709a41314069899e01a2231c0191ee502ce4af80b288bb1b5c227443d96d610f2026c4f30099038619580e0886b082c3d24085841202121fec15f0c810926124829287c337d43e343d3886611f403e87b0861337bc83142e980ee361c146cd731c5909c66c18c0b1b3504d62d08e2e81531144819405d84e2225c02e889501520a3443c8271112e04d473786a70e321a8c3848ced00ba2254831852b0bc216142de428d8a7a2084138889700ba225411787991b1606f4271850b1c4e35e476081e510d61e1c1dc427385d206ec22a84e30fee1784639413584e204d444b4271910a09c4410827310f233b41468799061206f416e8f9b1c1a01dc35481930c4a224432b889302da1004534428d84e2208402e827310f20a340de82dd1f361aa437c889107c20ff44ca84d70d0a224a138c56704e618c444288790aaa212c448882105ae39bc35486db0d4a1a4479f849b1e6e09c411b866f10ba08e443583710aba0d3c1ac835d01da3a045fa4273845e1e6402e8895044e208441b86510a16028c0de8e4312a609ca184c05d07a621e417d830887a701740038b610d42224434c8d9311260c2416082fd05ea212c4358e5d152a118c42e430987a6077a146c28d000e017444a830903822d8435486ab11221be436d8d931126))) (q (ReplayFast.packedGroup 6 0x18cc5a184c9183d034e04b8175197a0e8c668409781a60e5404b822e81a705fc06980f7827a0172069c175197a05fc1888cd5076a0f0c6688cc902d2034c64b80f681a705fc66a83c3062205a41da8cc919a205d465e80d301ef1adc19e40d382fe0c4412f8c6904da335c0ba8cbd04ba00c431e80f701a6036c68781ff199d08be6688175197a05fc1888b9702d206241d281bc82eb05fc188813d02ea08140c48169100d05d60ba839d19a905d60bf813d068a01740ba8b97075233420bac17500b908a62098dce82ff2dac66b85551b9d025e66a8535072a007c0bf809719ad05fe29a8395003e1554084817e82eb04c411681748407080c85740658396019210bceb11b5a3ce20fece4b033a37620f0c01f0fd1071600f87da82ab055484b41a39ff209ec072419983ae09ec893418198da3fe20a7c1071cfa053c50782a1138d056e0a781070d82049c70f414f820e39f44438107024e2c641248e1f20ae075469782751b9d041e85e9005134d033e13a8f3481771f3c7bb8044815b1f4422587cc81330d2c2524081828a0662030cbf31ca500ee4688314803f007c05680bb00b9007e00f806100760262030c0bb019e02041178061015a001c49280c919720b6406482dd102d02ee05680bb07ba0f9c11780610779033e11780ad019e01741f38876819f02b4117881d04662204067880503021b0a067c081003e00ec05680070131020604080cf020e08bc03080ad0c620f9c11780ad10ed041e083808100c202b4119805d07ba053c42a876d10a6213416f8da8829f02b4040805d07ba041c067822f00c208cc14d82d7029e2f3c43288fd10bd053e056808100ba0f741f38240820f0204056810700b9033e056808100ba02ee083803b003e033c1e38f6701d902060308081015a215404080bb0452018411780ad12c208cc07489c1130a114428587f681d30b7c6ca40bb80c208bc056808112c208cc022894518fa142c11489228103020405d80ad0466053c0ad82d709d222ac6ee822901d1056e056822f1105053e05d822f015a08cc0a7888102b6060628582291065056e2288589056d053e05d82e51b2902ee030822f015a3f540404099819e1b32026c02b0681007e067822f00c200ec24b8e01003e36944ae401f80c2125c700803b083e018424b8e01003e00ec1198c4706c6033c117801f01320184056804d03c1020601d842480c302ec056881f045e21dc030880705ba366435486f90102159c443803b132a3eec44440d189ca35d205dc03b010202640eb8567083e3c6483a4081845e053c03080ad205a020405d815b07ba060406884cb05be36a4405418190562d246d4889e82b701840a78081017602b4816815b0302068c4bb84531aee142c1148932834702b4742900083030184056902d029e020405d881302b7034426581bd05be114418440d188aa0b8418440bb815a0cd2040c233008a018404088ff143a284c62883e70de6285c33c8216810308cc0408921079628bc65c83e7147502060568233082a204439b888080c308a40e280cf01a202b404080070302135c117806102b602ea068c0ad0102001c068814f87220f9c1634107815a0f9c40f40d181a2053c083822902b5041e0568081000e08bc0678061038a02ec1788e82817708bc0568233017637741148107110103460568081000e08bc0678061038a03440c0822902b607f46ee8c571066079c433418185e234da0adc0cf015a0204003823302b622ac22588a7022e42420adc0ad038a0204003822f019e018406880e91066220c6bc845110ce1d6402e40e9815a07045468da9108220e422883dd00b903461608d37017501860e280ad0466011440e8229038220540308a8c810302040e280cf01da36e4067803b015a0f9c0b8805c8103007c0af803b017a033c11484311f96034464d8cb5171e32a4017848b01021a5a068c229019e071406882290862033c00f803b05fa0f1c1c840d1822e0602065cb3d1662068c583405b858a1a6a01dc22f007603a41ca80ad217100ee1148365007603a41f38413078202b479f8eeb05060804403403b81d20efc1e0836500b607941f380ad0196034401d849d1e7e221c43b872b16c21a8c33c839f0566410c7468e4b02b6127a159c1e505823c64159820f006e3e240b38806873f3cfc24e852f20ea201c1608f19073e083a1b2c22f06ca03a41f380ad21790d9607483e707ba0d940569028877b2164120c3652051041e41988831af2219a074c24101320ef4748839104820dbc08383bd0132077c11480cf045e331c05e849d0a5e3c64074803707aa3a240b38542820f02b4119810711210ef63df88c1086608bc209824106de0264056841507220ef2219c0cf1182104c0c44425819e05c21a8c35119ed0fae086800687b7361c36c8d66879708cc022892105ba28721c9c5370c150e4605684e900b9020e1d38082809b02b442c804d052905c60b886cc870f159c12981de81cf159407384aa86c7062c20b410791461394412404982ee012408343578b42392219ac883103a09cc4024061858234dc03042cd8a1614a20d1c1a316450ae605f816c856b362c286429f88a2336a145c4511a45098e2d088f483930f2c1a781c8812f13fc4af809680a3098c0288b9a84f3072c670426380a2264a0c5c18b0e7a39f465242319b16) (q (ReplayFast.packedGroup 6 0x4c444381cb14fe04dc660812500da0402179c0e70a6a3fbc04d83bf076909a610080ed099505ee29a823501ce14d43058fef1332092c134857f048605ea134c53501f505ee29a8fef0a6a125c0ea8d530a05039e07385c90b9e09a404d853502f20be41798235017214741ec851302f613d2073c26901360f64134809b060614d40bc80e71fda13e4279851303aa0fa423c896906d6181c00d801d046a298c7ab845b20aa221a1f4c09b04d214d40bc80e707f20ed60238ca084d32afc1348535057e094c27842bf8ace05e2134c1790a6a0b0417c82fd08b20afc0228a1b008e14d468b86a90df209a429a891a857f05e417c82bf200a21f215fc2c109ae36a40bc9005113109a615f899504d10afe03b8e0d014a189451e4047808e026c1a281790a6a135c80283d906e20d3c4518dc90611012e29a900504a5011e023804b0246221a025c04700960be40bc404b808e0c9404d8179057e131426390ab098639242228409034a069c025818109590cfe403807707a90afe29a849709f5011e04d82bf0a6a08d41da83571afe281c0d281a702ae011c0258178857f14d47f78aef092e140c27d81a7098e253a125c53515dd074e5878b6f17723cb45d0418b98de043415f41799e7e3c7420f81790a6a199a0bcc1790136124c29a818b07d2181c2798d41033a089c12584790a8a1b5c21581d30955092e249817901360fa42798d41033a062c2e28123089e23ac84f8886831705e429a8f3f188e026c1ec82270a6a1b7c249860709e60cfc22e41799e7e0fa40bc818b09e617142e5833f1fc905e61f4895f03420fa44af8179205a135c43b8807103e092c1ea43e98a6a311a181c535033e02e46a08234847b268449383a71b16231a0b8cd51000d026e78588b7092e05c43289119013505c629a852d056a379c11a410986063a2204dc535019a125c29683e902121afc27682b5116e108c210823d02e203b404d88211e0a25c46b48e3b0a3508f62c5823d157e0172210cd570b16162468043e98a6a03340c5c53509fe159c2e585d109263fac36386df07d23c0c5b587bf06e2105c2108715056a062c89a8fcd046914de2258d96886305bc0c98ed481a710c4069453394de105a298c30f0146196a297cccb0fc1056e7c38922803f007c0ad40b3803e02ca056c01f015902ee00f80ba842f007c10b40e7803e039a1c3c01f070d018e00f806281f3007c07c4247803e091a0a0c01f0281148600f8ef88a3f007c5af43d3803e0f4a1f0c01f07c105ae00f816a8957007c25541b3803e06ca28ac01f0b31144e00f87b28a23007c2c6450d803e4052281c01f116513c600f8f2a89df007c5a34253803e094a084c01f021113ae00f8d0489d3007c7b744d1803e2eca267c01f2159129e00f84a68993007c78b44b7803e1a3a252c01f0fa5127e00f8ec8846b007c11a41cd803e073224cc01f0f41123600f87c088d7007c3e84469803e1f0a223c01f0f8910fe00f87ca887b007c3c74433803e1ec2212c01f0f15101600f87d887e7007c3c943f1803e1ee21f7c01f0f350f9e00f87a287bb007c3f543d5803e1e5a1e5c01f0fa90ef600f87e68777007c3f143a7803e1eea1d2c01f0fad0e8e00f87e4873f007c3f8439d803e1f721c8c01f0f910d9600f87ce86c7007c3de434b803e1e3219ec01f0f690cd600f87c6862b007c3d34309803e1e72170c01f0f110b6600f87aa859f007c3fc42c7803e1e5215ac01f07dd0ace00f87f28537007c3ef4269803e1fd2124c01f0f99091600f879e8483270c0dc408186160202119cef1075227fa118c01f07e108be2c5809683ff138c00b41b98372025a00bc003002d07861948ce30e4105fe0bf81b98b162cba0bfc3a7090e1c0c020858b182105d62d68ff082b71eac0dc87e6827720d40f38868826b34c423040bd80f60a2a00bc0bd002e048c44540bd826a007c3f4855b008a04ec4e5801f0fd202f4515813512120b040b986551a4238b4511864f0dce1a6400b888b039641c40ad8a2f087e28142cd8e41059e09a454a8db503ca267c4f8823706e619bc25b415b817a28ac09a8909058205cc5fe86f303763a6209dc0171116072c0888ea5144d04d609a84f1111504d600b81c70e96222a00bca13017a28ac00b8a1f089237740bf8a13002e02f45158a1f08923774160872b192a001c1f5813a802f007c3f48a1303c204d4037817512da08d40ad8b610d521a8431f86991c5a288c05c851d002e28141e180b2802f02f451582c50b36052c00b40b39ca20bd405981de826b007c3f48a13017a28ac09a8ddf1115078605e8a2b145e112c5098ded12d905d600f87e9142602f45158135921241c40a382450089033600f83f2817b02f41178a2f026a05d450981e1037e287c69e8451019a1bcc484870903fe0bb450289670b8102f60f080bd07e208bc51781e10efe1e042028d9f12120ad4502422f845e31bc445422f877612fa09ac175142608bc5178d1b026a24244e582e3008908be16081e103fe08c448441ff9fa2222a0bfca2f05be01120bac17505820c644458fd1192905d60ba817f145e07fc4848cb9143e0df41dd8f0483ff364c513417f82ea07840df8d170d521be46288d951212101450f41759e4207820b4c2732251034e6ce849f13fa391a04bcc8f02ea32f404b80d302fe0c4401883430d6e) (ReplayFast.packedGroup 6 0x2c0a01fc9950dee1c6469086f10d32306c37e8147089a06fc2858689014614c410f8c551dae0f8c7568f25007e128c2438142808f023c04488ba8007000c02342778006144205dc003017509ae001838680c7000c03140f9800603e20a0c00302810116001804484d3000c2904267800609aa12dc003216106ce00181b284a7000c28a42518006096a046c0030119092e00189e08483000c5134235800640ba119c003046908c600182308457000c24c42298006238210dc0031365082600188728403000c4c741f3800620fa0f8c00313b50786001889c83bb000c1cf41d380060e720e7c00306c9073600188fe835b000c42941ab8006228a0d3c00310c5067e0018810832f000c16741718006279a0b3c003119d059600188a682c7000c3b4415980061daa095c003110103f6001891a81ef000c49040db80060ad2066c0030199036600189d28197000c45540c18006287205ac00313c5029e4e6834513a902761b88d290e29024668e8292810b073431a40838536259403b890080b3114c060405787d605c2025c3b71b3900be1838240805b3cc4157827707d60c0200ac2271341003e22c8de509dd00360078b31001a024459e400d801e2cc459d800d166e103404e400d805a2c1c0078b310782132459184bb093a176c599832b1676121c017803701b6003459f908f167206e42dc820902b20052016c06f0059003629c84a102561b8430b82a3001a11b2016c00f16622cec0168b1e805f003c59880f71675003e007801d1679003e19c800e802b08b459a400f9662003c28b9123045a2cd41cc83430d5e1adc2d8863d083e145c01b8035211e3cdc69781b904ba2c9c06c852501fa2c8c0af8f5a801f2cc458f8b070e421abc35c800f0dc62cca007cb31160e1c8435b86370c7a1abc59d8b1f0096135c51084a3039e015c29185830b0a2cfc5b58037002a06e4106800e802b2dac01b849b069e2cc45248f4d0506118c0098015164e133406c802f166a2a4c269872504a100be5ae802f091e0ca402c84b9150a0de40f080a70b2e13f41e74057963e2cec25186b10c462cc424784b4809702145988b071646082c0258057091e135c51087210c1e032c04186af0d6605940b181670b6219f40f8879101461654309408580962cfc5b5803680972c7c5838b2300ae12ec1058b31005e123c19484d7144202d40f881f304360a94042804b0c9225540dc80cb0d5e16bc0af81dd060a09d4593408596462cc458386c500ae082c017848f09ae288439080cb0d6605140428d6d010502d62478af50ce500b658380f7006e128c0e784871672065c1d98b35005a2cfc2068b371e82294a016cb3902ce0ea401684d7221a0e841ff80b5086a06e459b8b2709aa2c8a0cbcb0716720ea425488c1013903de209809c809f067c027819f01ee104c0c48201032d03de20980f6809f135c1d4823308260d342068037009e327a0cfc19f09ae077c18d81a7075210820d3c20d12ee0d144b7419f84522e0c64683a9031208040de8197827a3de20bdc03d0e0505e6020814282ab142c05181bf1f0a3e4422a80c4828712ec02b802700a611fc314862d0b621984042814903e504060aa819711aa05ec4db89c1028604020aac19711aa11a44dc807902f205520cbcde5108d05564dd8847136e37944de8359025241bc1ec815482f7211c4db8de511aa11a41f283df137226ec03c817988a6029476a4155937211a446a8079137e051c7d6822b108d040608089b68287057c1a788d508d224e403b813113760d644de4131851a3e12097c5e10dd104960a18460822b124482f4113803a353a07dc01d03bd03ce00e8ad68167007405940e784ba05e205ac26709ed02c616881148137158420240879be217ba036c39507a5012e1068312804b069c1c6401d803a021c025809b0786009429a8aef02f20efc20f8283045e09a200ec0870096026c012853502f20efc20f849720f6075400e806d046202dc0aa81aa810f009429a8aef00da125c27d817900960a1478d827b032e04ba036c179200a14d403682851e36094a036c535004a00740bc81d501360efc1b884971fe62bbc5eb8a6320f60d7c20f8155069e0f641e184fb0b524014025839509ae3a3407c81d304fe1ab4052804511561d84408404b804a05e429a804b05e2054424b89a8809714d40bc809b009608d417b8f4e8097009412580250a6a012c2fc85eb01f5012e00e8e7d02f2026c11281a7033e02d4058901f022632ec1e2808f203e02c405a81ad213a021c07940258a6a00942f9801d013613e44b98f33026100960bc809b09e6007427c858f0a6a01b411a80e7024a173c025809b09e6007427c802508060afc2274025804a04940bd82bf8a6a04c400e417b82f2026c279801d09f2163c29a806d046a039c2278e750aa5009609285350b9e05e404d84f3003a13e42c7806d046a039c143802502631464118402589f213cc29a8fdd004a1072092c179013613cc00e84f90b1e14d4036823501ce1a4c2eb8d2d04ea3f82073c5cb0b8a21841c7406d82f20be46a0819f013614d45ba860709f2007415f89691fda094c28983610461007600e8178808f22ac1698872803b14d4073899900da011c04d82f3050a0244375801d06cd01b604d806d02030d141b8406d8a6a05ec0738aef092e13ec26382f3050a)))) (q (q (ReplayFast.packedGroup 6 0x10f428481c3021a313c0c2871d02a2054c384848d015a3ae206cc0ab09c6036408082df1b7e0f6442640d98156029c1ec80d91b2e06fc012884d1d5e24440378e2281b306fc113884d105a01ac48840ab8156138c053801d01b204648158d9705be081c0808c5715022a8a08cc01d20562eea06cc0ab04620f241ca801d00de08141db902b01af138c0df87f7141233d476a8bb119ce141404f86651f2902ae11880a7004a00741be80ab011239b46cf8f830012071c09f40ab82a60a8c0c440a7837e007405388e309c602ac46d8911123201bc1b98e59046102ae14d80a7814e362c1ec8014814f362c03b839513ba38ac0988251069e029c1b84025858200940af80d904e602ac23583050ae6186c22689e51b3e36744ee837305d102ae055811902d6035c0c7833481af035c177816b091a00940af84eb04e1063e1be8f05080210fa0b5c1190156035c177802502be0b042b98453055a05ac13b8c6f07b201720b5cda7055d046606b82ef01b2009416081190ae611344d88953044e263208cc2c1091a09240a2859b132a1bc434c8de903e102ae06b82ef01b20094160816b044e02ac08c8390815702ac03b8573014a38b42268639136202c44c640ab891a09241f88995015602c4378416b81ae0bbc012801d02d601bc03b807d07c20e4424682ad07e21a0c22383731cb105ae06b82ef004a0b040b58391091a0ab41f880ab0162079c33b820e82d7009406c801d0b42035c19285d305de057c113827702320ba40988373069e3ff47824119935a254c4c540d9804a035c1138201039e028c0af80bb0376362c6fb81710c720bbc058821a804b05ac0e780d7045219440b882c105da086c2ca8a9d01b209fc08c8323044e080401280b5089639dc689869c801337842f981531b620df46ec818f001105ae06b820b02d60c54328846a82d7082c13f811901ae0c8c160801d02d6194417689b5044e264428580a30d02374c5d389e500de27540a9837d0546060a0b5c0d70416238c17788d304fe0ad40b58dd3048d0ad614d8118841709fc08c82c10b5e138c66e820b1b2e0ad446f83051b3e186a15ac2c10416365c22884e301ae0c8c15a8227021a377c037875d131231d409b42b581ae0bb4160820b1b2e114413f84e319ba046419182ad108a35e44c4898d004b37841be815301a617cc220818f1bb23684004c02500120f5a156c22701ad082e06b831505da082a13fc0d7037e073c18a865105da11ac105c27f03e3089c1f8411981ae0b0408c81cf07220c54284865105da11ac2468c4f0616165438d871d1a6a1c242c08ba2823304640f880d7064623745fc87fe83e3035c32882ed03e2082c4ee89ad1af2089c4c5420b83e2082c03780db02a6035c3288323003a368c0c182a306e61d9c48c42a38882103c1e3420b83e2035c1768651037e24444da8dd3044e26420f8c0d705da086c0f8820b00de38b431c8c1b1ff6089c100420b82a6368c0d64119837e035c16081190546194415a821b03e202d40b885950296029474c844b19ba1bc476a820b05590ad615a89dd0a6e276215ac50905721c8c15a8c4f13c90ae60df801d0df218fc36d84611c5a361c1f6806f06e6396481542b58a121c8c6278529136a0c2c2cd85830e090a8e06b81bf02320b0411488df11a61a04123c2271185046616082ed05de08a446f8f4b11c5035e160801d020239bc35486f90c7e1b6c06b82ff1bba0a8c08c8d0902ba0c5446d82b51c5a0dcc0378e59048d05764ca8249092a276208cc1011cde1aa436d863f02ba367474f8373056a046403b82b91c5a07c208cc43d023210fa15cc2e90802275a15ac3150452361c46d42a38582040406b8ddd1cde1aa437c82ff054605746cf82af1972237408c87fe855f273c08c884a85473424151899507b22722151cd0905370f6446b40d78582040406b83011bba379442790bb1d5d035e16081011cde1a8434c86a90df208cc06b8293938e20ec42440d785ea0b0400e80691bd63794149884f10a2211474e80d70aba158c6dd857903ca22f2149cdeb003a213c21e88511efe353c4258047808e3962146c22702010a161ca80cc84ff12346bc843284f73bfc0208f2880332c646d980191a9d08b635d8022835f0e041c280da830f00dc2c4812c81f303e41f3844b048901a61168069046600747538069046608ec079c1af044901a600e81c705f6181c68d80f31c2201a42cf871f07b23dd2034c01d05f638446658d1b0c0e071c6d78069030d08ee0598d3283ff058403b881309c6067a0b0c3e709c608aa099c1ff0029006e009801b2025047e10c8232820f01bc07640818cae051415c8080802b041c514888d0266187c2008a2d002a0582083c9f3023e0a74083888d139a072c13d411f823e27ca090c0050199047e13f89a1023e089c50a411f8ade0f745b0888d0d4a1a8451486950252047c0ca8f9312de048456f81619c3e242a090c3dd0142027c3c287830002401423f823b1399047e1ee872b061a06fc3c287831d36210c0138e1f200a242c4e6807102c2047c30e812108fd09fe00b83dd037e1e143c1850b014609fc50a8b610e563a6c6c2884320d239ac35083a9096212cc1058c1b0d3205e60bc821e84ff28a45fd888c84f704447528a28802b057c1ee81bf089a265437b8d2112de01dc2b98df7002a) (q (ReplayFast.packedGroup 6 0x9bc258850e80fb01b423e8449072a297400e8bba80db029c163807d00da0b84800842480fb01f4122806d089a0b82053c42500da0b8403e8245028e08ac00e899504e61bc41f3869909020fcc2cd82d11bd2029a03ec42500da0b84115807d04e60f9a03ec07d003a159c6a78e73061101f605783e700fa01b41ea8345016a12fc20b81571a4d02d6200830880fb0074212806d05c208ac02e8a5d00fa13942298bba815f109403682e104e608aa036c3d5045602bc01280b507ce1564036805d09c2114407c82450b260ccc57285bb07de06343a1869f1d4635ac1b9830907ea0d647fb84290bf211ea07cc0b507ce01b402e84510456138405780250ab2007420387451a0501b6184806d038e02d41f3801d01760914225842502c233fc2c58cb08177054c05d406d815e009405a83e70ab20b1c25283371d561aa418482450df2054c0368dfd03fa017205dcdd91c9502d618480070ca213bc16383210d421a64057802501660fcc1618d93048a2a5411b866f096d02be05a82c7084a15041f382df02c202bc1158da907de0f641ea40b5844e3e640e3811711920cc40a980f8815f109402e80af05fa0bdc1f380e9058d02be00e80af20ea0f9a057c11700ba109407482c7015e0b4c04583f2815f08ac228801d09ca334a053c227069501b62778d3c806702940f48842804b00940198816807f37942654033814e009401f8941016a10cc019806d1ace1bdc38c86f10d32306c3b987751246056c28583e318aa1bec166806f094601042598b9f08fa050a01fc025086600cc3b98775015e132c053803f1245029e053828c816b0094219803300da359c37b8719014e040475680b48097138426c804b0cbe1974319856d0176399c76a809f1c6102ee6b386f71a421bc436a81bf00ea3bb47c28ed90e8d02be012810d014e04040e58ea5127d01b60538101004a02bc0368651148d01b605d80af004a01b205dc025102d02d61138922815f0094265836908a611344a08025127a009400e80a70202181c1478563127e247c73940a7804a205c0128433063200740538b650e560b0442b89c308ce24d2053c025015e029c4a0844d10ae132a053c0a7003a02bc70880251bb624fa057c319004a24fc0948e1f09960bfc2268fc31281029e0128a4706d201b62a8893e809712c42838f2280670114012c04b020200cc0e78025003a01b411480bb1b1618940b880b504961684708844280db00cc0d6802510ad012e01981cf004a06b47bd817110ae362c114403380da10f4036884f00da0094019804b09ca0074424884b03be15742b183451c220fec7ff83d906a60d3c4268607014a2fdc080858b115901b60368115004a00cc00e80a700ee04bc46e40a7804a00cc08c806d022a02bc09f88dd07b2275c0528e0d014d04fe019806d015e04a45a0806d022a00cc012801d03be38442b18e731c7a10b44b9834f0ae204c408089d90c4a236a057c025003a271c118812903be11c4708856312e639cc2b880ae825f077c70882971a21046601280330096139400e89c501b6273c0948e110e910456012811510ae0c5208ac04b09ca0cd422380250066007421f8b4103be158c7f289730b5215c41248101089a4002053cf7b020101b6012803301f6043445a4033806611ac0259009014e009442b885480970094036804b022a215c025803310a9012e08c806d004a0074708804b109e39cc428844d08921ffc425804780d2011a025c12f0a561c8c31f86f9004a01b400e80971c22046442b813f087e237403b899508a60b445de89df139e012c4d7413f9caa38f47398149069e05743568314825f009400e806d1c2204642c5845f025e04048348b610a121aa437c863f027e215c0a489d711ba0f640f589ce829338f4739815d11b504fe427884d1ce60f64428844900b904be012801d044e3dec240843d105a0dd4713411980da009400e81191c22271c4248d1108022724226829311ad04660198014822b00cc23580a70c3501b60368115037e359c7098987044e053c3b2406d822a359c37e86ab1d8214240df8e13141201b42c58b61020204641ec84c0823321345fd89d6822b00cc012801d08d610fc21e81df1c22215c6888315082223dc800810080db00cc01280ad022a01bc0368e1d0879045601980ad088e04541fa843f087a37441ac8268822b00cc05681150492046418a843f107610f208cc12f0d85045601980ad08d60e5400e80d914ba2eea06cc0691bd502b60df8d671d82282403d8cdb0dea1bc437986fd1c26178c2f085090a0e141476a86990dce19e43688193032a027c0508001075e0ec4196848b01b2037c21c837b1e761b3c2b680ab0cba08fc0a480ad0a7d037e7718e1506f503660e88212815b122c19680ad0156084c0e882a7002203641bd86cb16ba1c1c35781151472037a06cc43907ee1ca408a40ad8d9e1cbc1bd8115087102ae33a81f5042500ce27180ab015a06fc06c80331ace365c7608a0900c21bcc70982d30a0a122433c86d1098201ec14f80bd0762027c0008213036207d2019c5af004a186c1f681c702a6388c0c283270066179c0da821681b302b405585af02020b7c6cb8d950c360fb40a982ae815b0094139831510ae10f2055c0ad0b5e02ac22340ad87b202b42d78025014e215c06c40ad84e616bc0128391062a) (ReplayFast.packedGroup 6 0x84433d86790e821c74293852b0bc216145d1400984e623e2002c015044e0024066806b000a08f45418e6900cd00160358009019a089c00a81c71efa179c6f080050116112c0524005803a145c01c811718123cfc002406b801203340998227014e08f400a8067004204cc00b801d19a62eec035851e814f0e540538f3f040a410a004c0cd064a089c00a800921260bac11e8067802e35e413988ec8013089c16080150266005c03382ed0012029473d844b19ba164c39d8d97031a1a641d38de90809029e00e8c2f19fe339c7968b50814b005c4ce8d79140500267db8da102820022033c025002a005c11e83050ab2142c03382b6811f0f645684089811e0224011407d850e009202fc23106fa033202ec04300b9008628b805f00420bb452e83c1083d017e84780218042145c04540218a2e13a425380351e26008402f8d2f057a37fc2f885e70be6169c193819d0532095c22d84af0832102c1b0835d04610046036800300fa01bc00883c902620d3c031407d8086017400e8651038e000c0368a81014a210403e84e302a6060c151837306fa246441c40a580860174540801d00da06fc00181c71c26380c6b380a5089635e4438815303060a8c1b9837d1b0e21b2052c00300da010c02e8a810ca206fc0e3804d10ea01ac34088a901762292008c04300ba19440e3806f01120edc1e08011113e0f644464011803a010c02e800300da138c06b875d0022002441c404d809a01b203ec06d037e20c4420883d05a63d2a026c8411ba621d2008c06d0eba112c41e40038086011402681650022067c03681bf00fa032c2c9844b1d321bcc37e87090d56426c09580a5000616fc0538587012d000e06582e50006076401240a7808a01340b280430022067c03e80cb089601b40df8e990de61c2437e86ab213604ac64680a58b260b0417b85bf0ab2009203ec043008a01340b28011033e007400380b3041201a403e82fb05fa052c2cd812b063a1a8434c82ab046e009472e81a70cde06aa03ec045003a010c02e804d02ca00440cf8e110356011c00b406985820b2c83a8024802300740368077028e1134312812b002207840528e67198a01a40654011803a0f2403680770c4a04ac2268147037e058c0ac8d8b019601a42408173198a2f246b782090c9e027c05080010d3a166c54a8dbb0dce2f1c76784390d9e0374008404d808a010c02e806d00fa04ac026819f00ee0b7484386a90c7e38b405481e0809b013403e812b008a010c02e80a701530f6400b40a780ba029c0658d930355029e03681e1014a0c7c35486db003a094c11883c706e6072203ec04300ba01b40df801d008a013400b834507b2396435d81e106e6029403e819f00ee362c06180cb0c7218ec131806909021a6436a8bfd004a082469983cd028a03b42f082ab04be05b203ec1531502346c0e388c9029a393c012862701ca096a026c04300ba0f041db81ab08022a444778532808700ac02680cb0086114c224819f02ca364c06c8240808700ac02680cb0086001c39586510255010e015804d019601b400e804500f60e540cf8a5d200204ac0348b9500560114036900102560134065807b05de08240a28043198901a617182d1004a08242b38af2809b01b401581bf008a01ec074828b0256010e051822703e500c67cc80248057010c036803100f601bc01581bf009a20ac63e85e10152089c160882b103a0b6c8218024809b01b4018807b0056001c026881d0e56112441380d9103d0136113804380da00c403d87510ea600ac0df88150a1631f4415823305f6346c41384490d0e049440d403180da00c4272875d008600ac119804d0ca22102026c06d09ca1d743ab8755037e34f422880bd0fee018437980d11b2e027c2838505091219e416980ab0aae197a021c39501b600c4272802b072a010c066835905520dcc034839500da01346b38e870771013637986d1075a0ce41b840438062010c45288870ec600c4272806d1c5600ac0df80d9114211247bf80d119b63b5476086f10de6064c04f80a10002178428385050dce1b4454484390762122c06f404381d2089c43e403180da06fc1ca8031105643e42708d3d1c521bcc40a86d1075e0dcc14280a700da06fc018882b1a7a1bdc38c84e11d26208a018c02b00da0e5406d80cd01b201a441384491f0e029c40a402b80da0e5423e8a5d0056137c27284cb0d12114c6cd88150de61b44057837307560ce41ca80db07a20f2400e8ba900862ee4570804c805700ac1ca806d14ba11f400e875d0062132c2298d9b0de61b441d883af06720dcc1a8839b0916013435786531dfe2dca018c06d0062114c6c5857305c602b2018c395019a036c00e880f00623a1403e83f5097e069405a8f05174a0f441a383490712203205ac39501b6007419c80ef07a210a4406407d803a2edc200880c806301b43ae87fd1ace1bcc36883af06e60aa41ac880c805701b423e81bf08923dfc37886f30dee1b9c3688d210e3200c4265874f09ca034466d852701860ec4245802b0bc2141c2828193013e0284829403180da3dfc37986d117fa11f42248f87028e05bc0b9807d09ca1d4c3a88815015e0dcc01883aa815f13941ca80cd01b6029e1548359104900c626d84df028e3dfc37886e70dea1ccc224839900620d0469284370d5e165c6af8661085e))) (q (q (ReplayFast.packedGroup 6 0x87c10e80411a563ee4029404b97f62d6409e8b6b09c600740259005004a15641d2829d196d012e09e8b6b1bca138c00e80a3037e362c71380bd0e9a19fc0de81e51d420d14076858919dd00fe010850b17f6072c00e897d0566028c0df8ba71c26379448e8a37132a396468f8383148100ee5fd803b12fa00045fd8a0d1bca24744a982b280772fec01d895700762fec6f2827311e500ee0008d79007e115416a8145027a03d432c402b8146142c6b38f2507c61bc424384b118361a640bc8c548017049c0058136803300746ea84010032017c73984271fca353a00cc1af1ba9000611980010032210400c800117f6269200cc01900c2009200cc019005600ec3fe402b811a012a00cc0590056072c7bd847500ca0b040358019125e17b407a8ea5125900667bd82c1003a15cc2268019132e0a740768517027901ae2d0860703960074147855d00d601e4078813c80f3072c5fc80cd00362d6404e402b82be09743038059003a07cc02e802b102a0b8c24085731062113441e85a101a60a3c66c83571b1e01e480b882f01da08e42868c5d164e3a846064079a24e0e040f74061803a41e2000c00100b308cc1b18bfb00d9000611980011bca000401dc01110290006000803b0ffa012e5fd88cc8077231c46287fd0b5e401401d804b1b2a06f2025c5af118a059c3fe90050076007405583d9119500060008025200a362c40a4001800201646c581bf08aa0b9c09a89270b22170c26e89290ee21dbc02583db07b224aa02ccd8b008900066c5804500b2399400080a100f2115421881bf1a7a1bcc36884e100c20ec476f8a38815b06fc03640ab9cde370c354806f0db632fc72c40a9890e1c0a053c0090465027e0888024813714040124059837e016204cc0bf0c3a035448a409384d60092040c01d012e06e40408b98810704e41b64069801a2e345b38233043209ec01481a880b700940568f3f025a09845ec8bc317aa3cb458a402f806a086400e805b1e7e00bc18386ef012e01a45cc8b69015e2e4a034c06900b60c1c3778097005e3cfc01282190102138c150808281030074585406980b60c1c3778097005e009401a80690542074c04080770399020610c801d17322da4273846480d30a84060405ba00a020405a8081012e401402d806900ce0c42047c02704f502060eb827500263c6409e8069a076127c6c58ac680cf090c0cc81fb0345016e0dc803504320074158827b184207fc5b440358a2e01bc004813d044e00d4001806d00ba019c1b8834f07b213bc6fc887b083e155479b856701fe227a01ac517006a04f41e0805c806b00d402d8d2f09363cdc03481db01220934085406980120dc41a782270a2e04f40378235093e01a4253902d226a37e45684069893e08d400f805d0d5a023a033c00904aa0dbc1e082a901b5016e28b841e803f08d400384e3158d004e121818103f6449a004c2270012004c16f801505ae009416080a680270024160805b0026086400f82c92106305c127806702ea3c4c2d682230726017c0d9833b0e29019e00482190026016c00f80151422164c0df80171e02394c2c28a08803f007400f80b300d1007e066839504620f2400b84d120ae23e415280671422051c4ca844d0de21bcc7608ed50dce19e42f08505013e10ec05583768013016c0a78081001208c489a81e5003e23e42b9844d1422017c6ea8a0e803f03341188de30166007a004c0130102016c0df8015001208c40668cdd1422054c6d88401141d02060a7805b1bf61a8c33c8013046244d40f2821080b7071402d82dd05be0b1416c80150166101202dc017002607140a78b610d4e1c6474983bb226a07943518679042a01bc0e2814f0382004c00b86630b0a03fc03680151bbe0262009c14f026608c4066913503ca004c6f180b3010207141de84050382016c1904081826602cc00f8081058a21a441d8a0081030074034c06913e9007e0df801f1bca21da00fc3210d421a646f288891b7621a2009c01f026608c489a81e5019a005c27284e3029e116404c801311f20c8413288430e561a840508001100e1a640298905025218bc05b809b08e21bb422b8dbb11da07dc0fc8e450151004e0498133019a026c0a7809908b2007c11891350ae628942d0835700be06cc2228d9d033642cc23b8a0f14020dac19082651086004c3548195110e416c07a8080812704cc066809b029e026422c801f04620f2400b84e50432024c1d983b700be0f4472b8573089a28444f7832104ca210c3528b6d032a0e5c34a829106aa2e72049c1331baa04cc04d814f013215cc22680931421026e00e82c120ea0682049c14f08b2007c118913503ca0c8416e80930d4502660e282d90e5611341d1809b0779007e09980cd0462053c10680bb09a20c7435486f9013201dc00f83a30137168402f8daa8133053c0998231019a02ec268833f041a0c74350869900de02e489a801d120a04a4238809b013202a41e38103021e0f441bf8482813707940fc85a9013636ec48340bb80de44d400e823b078e150479f40b58a922a6442d40af85123bfa056c26d0bed01f6082807c815302648a340a7803a41d2052c1170049022e090823080d70d5c68f40098012005a033c05f1b3900161188005046644d40f2801500ce0b0416490d521060b7c6268519141d019e00b80150266) (ReplayFast.packedGroup 6 0x25c2c58012801b00740078007014e04f46f284cb0a2e00340a783fd004d0036003813d001e3d1c23984850a2e0aec7a08de5014e047c868896b020639f455e894700e2003401c8029050a05ec011400f80e6001e08f800f01ce3d040278003003e00d4003800d00422dac01b802500da00a4021804a804b126c5b58f4100b1008688e8108800f0144035800709c60b94040401f801e039c02a801f03be3dc45b5807e803f003c02a8f41001a039c00f8f710041007e007805501ce007a010c81d00420b6c4154007804a001c0218064804b01bc441400f809e047c00e800f0006009401a802b16d6009c01f8189082900ae00e804f0006024c00e800f009e000c012811f009a007401a802b014a0dc41a7802d114a0f9c1ac8019122e240445680f6805b007418d402b80d2446c0134025803a013c001800f008a10940128b6b006e017440e910f07b2208c0638032804b0074027800303be003c027801d0006007e18d882a801f0074027811f000600f4016838b006a007c023802500ae00ac00781db00b60242012c11f006a014c017401f823e0e2c01a801d009e000c00f8057045e003c01281871d220254084401f823e0e2c00e802f00ce007c74840678716047c0178035003a013c00180250311013e053881e804f00340098b83009e3242004c219004d00060048000805f00bc0004035806a0002012c00100ce0092008c2190021006e10c801a801709740054073a00a0092038c25d031501be12e832e80d70974133406584ba0322031c25d0835018612e81ec80bf0864032405b8216000202cc25d2019015612e8fd480a73bac012405184ba1292024cb750049011e13e8024807b075c012403983ee0002016c1d5004900ae2af80248043025c64890c9190e03ac05440139706025c648817f190d000e02480030042004c7ea8007094a00640644013804a04f46f28f1908e6004c0168b19128e0c5c00c82a111c900860018f3f06e2012411982c1001a00f40108221005600e45b580e304060214089817d02ee0a5409c906d0e6100ae10c803700da01741ec802b006a011c014804ba24a1932010c003007a08cc1608020807b003479f83710466086409e8de51e32145c17f848508e6004c0fb80291c8a00f41ad82690e0500a65c28c99011e304a009cd69027a08cc0c5822502363eca001c04904660b0417e81d705020a0c13a8013027a000c30c800f893e006481d4003827a003c119800d006e00a4036805d0006008425383d90056006408488050e9e202c4008073017e3c9c456864301c1008689a80208093014412e8f3f06e20c1c6f2815f060208cc1c98053019e088c11081f70c8e12f4024825d1e7e01547ea84a500b601ec0254055801a00dc32681e280a70974180830702a208cc160913500a6015478c817d08de020c73e8dc71f2e17cc0794053a26a3cfc02c802180a601bc01a802080b3216489b8f1f083d014e076802a80a300941418281083e0094140813d009b0d1402e402b9046000c036805d01562072013c2330036048a010c06d227e207200cc01900ee06dc013804d006a00041198df70056008431c86d500c60d3c6e58d8b141501360138047803201dc00e815f008e08cc10c802f171e2d9c0068b8d015e094c5c24027804e01dc02683d900a22dac0844051827a0172026c02702be444200cc0470466006403b804b806a0422023c041004d010e07d8019804e0064020c227002100660138b6b027a01741a2802716d604f403b800300ba06dc1b883d9069e37e443d86251132006444d403f8ace009201dc227000100ae03b81b7014637dc0588638804f00ac03b81b7001200040138df70c7619e405186390162029c01d82c105f20bbc847820f004a3edc076829d02762d644f4403b8056009c053801d007641e479b403b814e009c0158607003a176424d80a70c0e00742ce852f0f7e022a015c077004e029c3038009003a057c579802b117217546a089fd033a0a6401d805121a6153c2c38b790ef900ee28b84e91aaa01f2015c15f00ee009c053801d15e6002400080a3036e37dc31c8607061e0c8c08484cf051e18ac08e90510c39009e03b81b7001200046fb8d210dee314400a401b84660046008802716ea3cfc00881cb027a145c0138f7b08ea0194087827916ea006c5fd8e0108de1cd2008c027003a0004015800300da01743038001015a384c6b3848120f20d1400880870076254c526886f051e10042d484271fc900ee240806d101a200c73e8dd32132041a015c06d000616bc062805d003a00ac26583d9068a208c0aa8d87069e0dcc03183c68057017417d8e11008e2092013c01d000200ec02e806d0086000c020882b0ea21d4c05680270996071c015844b104e0d14727840702a6034c6ec88c90f0e009412c881b032220640728089045900ae2858ec100563e1a013c455007e0b540134041800601b400080ad1c26359c02088a50022204c74680771f860132020c06d000600040568e131ace362c0088169101a3f0c746403f81460c3c22a8c51004e0f8c76a86f1028a01d403880990cb100ee01d8de517f603f401d8045027a2dac28b8041007e065a020c04517f6362c0ee403f80ee042201dc03b00420a945fd8001007e012c6f284cb08aa0cf4013c50b01463b041f18f871ace136401386f11836)) (q (ReplayFast.packedGroup 3 0x1840094005800a0022009c0090ebe001a008c003001a001c14e806d039611d400583ca801b0034007c0410005003600b80030022002400c8001000e003c0e58123002a194423a805f001623b447381bf001a374a007c0030022003c328888c802300242d78004801f002400c8806801b0a74083400980060104001800d0076002440f400d80060c8c6dc4007800600ec003806d00220e8c0e5809f1d49001e001803b0036000c0038019000a00c40248806800f000c01d80110006207c0e5809a800700740078007001a000c6378de5027a3d045b58517003e22e46d98dc71a86018c009401f8a2e003c7a08f5d0027) (ReplayFast.packedGroup 0 0x3c0018009000200340038005002201b40e5812308ea017c00583cb080a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24404 : (runProg 6 (evenMask 217) (s24404,get4 s24404 0) p24404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h48 h60 h82 h84 h86 h88 h104 h106 h110
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u48 (R u44 Z2248 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2259 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2261 44) 48) 60)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4908 u12 12),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5666 u36 36) u43 43),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u106 Z2110 106),(R (R Z7167 u110 110) u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3261 127)⟩,⟨⟨Z269,(R Z5009 u12 12),Z269,Z269⟩,⟨(R u82 Z1331 82),Z6126,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u113 Z2537 113),(R Z7630 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3538⟩,⟨⟨Z488,Z5147,Z488,Z488⟩,⟨(R Z1548 u86 86),Z6710,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2805 u86 86),(R (R Z7850 u110 110) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3767⟩,⟨⟨Z718,(R Z5411 u86 86),Z718,Z718⟩,⟨Z1905,Z6970,Z1905,Z1905⟩,(R u60 (R u44 Z3074 44) 60),(R Z4579 u36 36)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4943 u12 12) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),(R Z5760 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2229,(R Z7351 u83 83),Z2229,Z2229⟩,Z3333⟩,⟨⟨(R u15 Z305 15),(R (R Z5042 u12 12) u43 43),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u60 Z1407 60),(R Z6302 u92 92),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨(R u49 Z2597 49),(R Z7658 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3614⟩,⟨⟨(R u15 Z529 15),Z5191,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R (R Z6776 u68 68) u83 83) u116 116),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,Z2859,Z3830⟩,⟨⟨(R u79 Z745 79),(R Z5472 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1934,(R Z6997 u110 110),Z1934,Z1934⟩,(R u127 Z3153 127),(R Z4748 u12 12)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4965 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1256,(R Z5856 u43 43),Z1256,Z1256⟩,⟨(R Z2343 u110 110),(R (R Z7430 u92 92) u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3399⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5087 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1500,(R Z6456 u92 92),Z1500,Z1500⟩,⟨(R u49 Z2719 49),Z7696,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3649⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z5335 u86 86),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6835 u68 68) u110 110),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2940 113),Z3877⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5539,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u104 Z1963 104),Z7036,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z3201 u64 64),Z4814⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4986 u12 12),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R Z6054 u92 92),Z1292,Z1292⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R Z7575 u92 92) u116 116),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,Z3467⟩,⟨⟨(R u65 Z434 65),Z5112,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R Z6558 u116 116),Z1516,Z1516⟩,⟨Z2767,Z7746,Z2767,Z2767⟩,Z3699⟩,⟨⟨Z680,(R Z5365 u86 86),Z680,Z680⟩,⟨Z1808,Z6893,Z1808,Z1808⟩,(R u106 Z3001 106),(R Z4092 u12 12)⟩,⟨⟨(R Z940 u20 20),(R Z5574 u43 43),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2063 104),(R Z7109 u92 92),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u63 Z3238 63),(R Z4859 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4912 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1085,Z5679,Z1085,Z1085⟩,⟨(R u106 Z2116 106),(R Z7296 u83 83),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3299 127)⟩,⟨⟨Z282,(R (R Z5016 u12 12) u36 36),Z282,Z282⟩,⟨Z1341,Z6166,Z1341,Z1341⟩,⟨(R u49 Z2543 49),(R Z7635 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3555⟩,⟨⟨(R u106 Z495 106),(R Z5154 u36 36),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6720 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2814 63),Z3774⟩,⟨⟨(R Z722 u110 110),Z5422,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1917,(R Z6976 u92 92),Z1917,Z1917⟩,(R u60 (R u44 Z3087 44) 60),(R Z4733 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4949 u12 12) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5778 u36 36) u43 43),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2237 u108 108),(R Z7360 u83 83),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351⟩,⟨⟨(R u15 Z318 15),(R Z5050 u12 12),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1465,(R Z6402 u92 92),Z1465,Z1465⟩,⟨(R u49 Z2610 49),(R Z7665 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618⟩,⟨⟨(R u79 Z545 79),(R Z5318 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6814 u68 68) u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R (R Z2884 u24 24) u40 40) u64 64),Z3842⟩,⟨⟨(R u79 Z749 79),Z5521,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1944,(R Z7005 u110 110),Z1944,Z1944⟩,(R u127 Z3164 127),Z4757⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4969 u12 12) u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1262,(R (R Z5981 u68 68) u92 92),Z1262,Z1262⟩,⟨(R u48 Z2350 48),Z7434,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3417⟩,⟨⟨(R u88 Z382 88),Z5093,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1504,(R Z6486 u92 92),Z1504,Z1504⟩,⟨(R u113 Z2733 113),(R Z7709 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3665⟩,⟨⟨(R u15 Z630 15),(R Z5343 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z1753 106),(R (R Z6844 u68 68) u110 110),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2952 113),Z3883⟩,⟨⟨(R u79 Z789 79),(R Z5546 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,(R (R Z7065 u83 83) u116 116),Z1977,Z1977⟩,Z3212,Z4818⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4992 u12 12) u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1300,Z6064,Z1300,Z1300⟩,⟨(R u49 Z2518 49),(R Z7585 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3503⟩,⟨⟨(R u65 Z446 65),Z5118,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1520,(R Z6588 u110 110),Z1520,Z1520⟩,⟨Z2773,(R Z7765 u110 110),Z2773,Z2773⟩,Z3735⟩,⟨⟨Z690,(R (R Z5374 u36 36) u86 86),Z690,Z690⟩,⟨Z1814,(R Z6921 u83 83),Z1814,Z1814⟩,(R Z3013 u124 124),(R Z4109 u12 12)⟩,⟨⟨Z1026,(R Z5588 u36 36),Z1026,Z1026⟩,⟨(R u104 Z2075 104),(R (R Z7115 u92 92) u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u127 Z3249 127),(R Z4865 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4918 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5712 u36 36),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u106 Z2172 106),(R (R Z7332 u83 83) u92 92),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3319⟩,⟨⟨(R Z294 u86 86),(R (R Z5023 u12 12) u43 43),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1366,(R (R Z6248 u83 83) u92 92),Z1366,Z1366⟩,⟨(R u49 Z2549 49),(R Z7641 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3566⟩,⟨⟨(R u106 Z501 106),Z5160,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6728 u68 68) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2834 127),Z3810⟩,⟨⟨(R u15 Z731 15),Z5430,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1922,(R Z6981 u92 92),Z1922,Z1922⟩,(R u63 Z3125 63),(R Z4738 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4954 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5791,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2295,(R (R Z7394 u83 83) u110 110),Z2295,Z2295⟩,Z3357⟩,⟨⟨(R u79 Z340 79),(R Z5076 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1479,(R Z6436 u110 110),Z1479,Z1479⟩,⟨(R u60 Z2652 60),(R (R Z7683 u92 92) u110 110),(R u60 Z2652 60),(R u60 Z2652 60)⟩,Z3633⟩,⟨⟨(R u79 Z556 79),(R Z5324 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6819 u68 68) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u104 (R u88 Z2895 88) 104),Z3854⟩,⟨⟨(R u79 Z753 79),Z5527,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1950 u40 40),Z7014,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3182,(R Z4785 u86 86)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4974 u12 12),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1273,(R Z5990 u68 68),Z1273,Z1273⟩,⟨(R u48 Z2362 48),(R Z7450 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3452⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5101,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1508,(R Z6518 u110 110),Z1508,Z1508⟩,⟨(R u113 Z2744 113),(R (R Z7727 u110 110) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3672⟩,⟨⟨(R u79 Z647 79),(R (R Z5353 u36 36) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1786 u36 36) u43 43),(R (R Z6879 u68 68) u110 110),(R (R Z1786 u36 36) u43 43),(R (R Z1786 u36 36) u43 43)⟩,(R u113 Z2958 113),(R (R Z4057 u12 12) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5554,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),(R Z7095 u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3221,Z4825⟩⟩,⟨⟨⟨Z249,(R Z4997 u12 12),Z249,Z249⟩,⟨(R Z1310 u18 18),(R Z6090 u116 116),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u113 Z2526 113),Z7596,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3521⟩,⟨⟨(R u65 Z452 65),Z5130,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1532,(R Z6660 u110 110),Z1532,Z1532⟩,⟨Z2781,(R (R Z7791 u110 110) u116 116),Z2781,Z2781⟩,Z3758⟩,⟨⟨Z694,(R (R Z5384 u43 43) u86 86),Z694,Z694⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R Z6929 u83 83) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,(R u63 Z3031 63),(R Z4255 u86 86)⟩,⟨⟨Z1046,(R Z5614 u36 36),Z1046,Z1046⟩,⟨(R (R u104 Z2081 104) u112 112),Z7126,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R u127 Z3253 127),(R Z4891 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4939 u12 12) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z5724,Z1129,Z1129⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R Z7342 u83 83) u92 92),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,Z3325⟩,⟨⟨(R Z298 u86 86),(R (R Z5030 u12 12) u43 43),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z6280 u83 83) u110 110),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u113 Z2575 113),(R (R Z7649 u92 92) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R u106 Z505 106),(R Z5178 u43 43),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1606,(R Z6737 u68 68),Z1606,Z1606⟩,(R u127 Z2849 127),Z3823⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5442,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1930,Z6990,Z1930,Z1930⟩,(R u63 Z3137 63),(R Z4742 u12 12)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4958 u12 12),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1236,Z5810,Z1236,Z1236⟩,⟨(R Z2318 u47 47),Z7422,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3392⟩,⟨⟨(R u79 Z346 79),(R Z5080 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1495,Z6446,Z1495,Z1495⟩,⟨(R u49 Z2706 49),Z7689,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z5329 u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1712,(R (R (R Z6825 u68 68) u92 92) u110 110),Z1712,Z1712⟩,(R u49 Z2920 49),Z3868⟩,⟨⟨(R u15 Z761 15),Z5533,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1956,(R (R Z7031 u110 110) u116 116),Z1956,Z1956⟩,Z3197,Z4799⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4980 u12 12),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u81 81),(R Z6022 u68 68),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7488,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3458⟩,⟨⟨(R u1 Z414 1),Z5106,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1512,Z6540,Z1512,Z1512⟩,⟨Z2755,Z7732,Z2755,Z2755⟩,Z3684⟩,⟨⟨(R u79 Z658 79),(R Z5360 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,(R Z6885 u83 83),Z1796,Z1796⟩,(R u60 Z2978 60),(R Z4064 u12 12)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5561,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u104 Z2057 104),(R Z7104 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R Z3227 u110 110),(R Z4839 u36 36)⟩⟩,⟨⟨⟨Z262,(R Z5003 u12 12),Z262,Z262⟩,⟨Z1321,(R Z6106 u83 83),Z1321,Z1321⟩,⟨(R u113 Z2531 113),(R Z7619 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3528⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z5138 u36 36),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1539,(R (R Z6692 u110 110) u116 116),Z1539,Z1539⟩,⟨Z2796,(R Z7816 u116 116),Z2796,Z2796⟩,Z3762⟩,⟨⟨Z705,(R Z5394 u86 86),Z705,Z705⟩,⟨Z1896,(R Z6943 u116 116),Z1896,Z1896⟩,(R u127 Z3061 127),(R (R Z4292 u43 43) u86 86)⟩,⟨⟨Z1064,Z5655,Z1064,Z1064⟩,⟨(R (R Z2104 u42 42) u43 43),Z7135,(R (R Z2104 u42 42) u43 43),(R (R Z2104 u42 42) u43 43)⟩,(R u127 Z3257 127),Z4902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4909 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5667 u36 36),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u106 Z2112 106),(R Z7170 u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z270,(R Z5011 u12 12),Z270,Z270⟩,⟨(R u82 Z1332 82),Z6130,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7631 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3542⟩,⟨⟨(R u106 Z489 106),(R Z5148 u36 36),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1550 u86 86),Z6712,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2806,(R Z7851 u110 110),Z2806,Z2806⟩,Z3769⟩,⟨⟨(R Z719 u110 110),(R Z5416 u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1906,(R Z6971 u92 92),Z1906,Z1906⟩,(R u60 (R u44 Z3079 44) 60),(R Z4585 u36 36)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4944 u12 12) u86 86),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 Z1159 88),(R Z5765 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2230,(R Z7354 u83 83),Z2230,Z2230⟩,Z3335⟩,⟨⟨(R u15 Z308 15),(R (R Z5044 u12 12) u43 43),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1415 u12 12) u20 20),Z6310,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u49 Z2598 49),(R Z7659 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3615⟩,⟨⟨(R u79 Z539 79),(R Z5313 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u88 Z1646 88),(R (R Z6781 u68 68) u92 92),(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2860,Z3831⟩,⟨⟨(R u79 Z746 79),Z5473,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1941,(R Z6998 u116 116),Z1941,Z1941⟩,(R u127 Z3154 127),(R Z4750 u12 12)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4966 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1257,(R Z5954 u68 68),Z1257,Z1257⟩,⟨(R Z2344 u110 110),(R (R Z7431 u92 92) u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3410⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5088,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1501,(R Z6470 u92 92),Z1501,Z1501⟩,⟨(R u113 Z2727 113),(R Z7701 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3651⟩,⟨⟨Z618,(R Z5337 u86 86),Z618,Z618⟩,⟨(R Z1737 u42 42),(R (R Z6836 u68 68) u116 116),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2943 113),Z3878⟩,⟨⟨(R u79 Z785 79),Z5541,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1966 104),(R Z7055 u83 83),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z3203 u64 64),Z4815⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4988 u12 12),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1294,(R Z6056 u92 92),Z1294,Z1294⟩,⟨(R u49 Z2510 49),(R Z7576 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3498⟩,⟨⟨(R u65 Z437 65),Z5114,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1517,Z6564,Z1517,Z1517⟩,⟨Z2768,Z7747,Z2768,Z2768⟩,Z3703⟩,⟨⟨Z682,(R Z5370 u86 86),Z682,Z682⟩,⟨Z1809,(R Z6898 u116 116),Z1809,Z1809⟩,(R u106 Z3008 106),(R (R Z4097 u12 12) u43 43)⟩,⟨⟨(R Z941 u20 20),Z5578,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2066 104),(R Z7110 u92 92),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u63 Z3241 63),(R Z4860 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4913 u12 12),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1086,Z5686,Z1086,Z1086⟩,⟨Z2135,(R Z7297 u83 83),Z2135,Z2135⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z284,(R (R Z5018 u12 12) u36 36),Z284,Z284⟩,⟨Z1343,(R Z6234 u83 83),Z1343,Z1343⟩,⟨(R u49 Z2544 49),(R Z7637 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3557⟩,⟨⟨Z497,(R Z5156 u36 36),Z497,Z497⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6721 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2815 63),Z3793⟩,⟨⟨(R Z723 u110 110),Z5423,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1918,(R (R Z6978 u92 92) u110 110),Z1918,Z1918⟩,(R u60 (R u44 Z3091 44) 60),(R (R Z4735 u12 12) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4951 u12 12) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5780 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2238 u108 108),(R Z7361 u83 83),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352⟩,⟨⟨(R u15 Z320 15),(R Z5055 u12 12),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,(R Z6404 u92 92),Z1470,Z1470⟩,⟨(R u113 Z2632 113),(R Z7666 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩,⟨⟨(R u79 Z550 79),(R Z5319 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6815 u68 68) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z2885 u24 24) u40 40) u64 64),Z3847⟩,⟨⟨(R u79 Z750 79),(R Z5522 u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1946 u40 40),(R Z7006 u116 116),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u127 Z3165 127),(R Z4758 u36 36)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4970 u12 12),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1264,(R (R Z5982 u68 68) u92 92),Z1264,Z1264⟩,⟨(R u48 Z2351 48),(R Z7441 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3418⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5094,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1505,(R Z6490 u92 92),Z1505,Z1505⟩,⟨(R u113 Z2738 113),Z7710,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3666⟩,⟨⟨(R u15 Z634 15),(R Z5349 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1755 106),(R Z6846 u68 68),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2953 113),Z3885⟩,⟨⟨(R u79 Z790 79),(R Z5548 u36 36),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z7066 u83 83),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,Z3214,(R Z4820 u43 43)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4993 u12 12),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1301,Z6072,Z1301,Z1301⟩,⟨(R u49 Z2522 49),Z7587,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3505⟩,⟨⟨(R u65 Z447 65),Z5127,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1527,(R Z6616 u110 110),Z1527,Z1527⟩,⟨Z2774,(R Z7766 u116 116),Z2774,Z2774⟩,Z3739⟩,⟨⟨Z691,(R (R (R Z5376 u36 36) u43 43) u86 86),Z691,Z691⟩,⟨Z1815,(R Z6922 u83 83),Z1815,Z1815⟩,Z3018,(R Z4111 u12 12)⟩,⟨⟨Z1032,(R Z5598 u36 36),Z1032,Z1032⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z7116 u92 92),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,(R u127 Z3250 127),(R Z4867 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4920 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5714 u36 36),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u106 Z2182 106),(R (R Z7333 u83 83) u92 92),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3320⟩,⟨⟨Z295,(R Z5024 u12 12),Z295,Z295⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z6250 u83 83),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u113 Z2572 113),(R Z7642 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3572⟩,⟨⟨Z502,Z5162,Z502,Z502⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6729 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2837 127),Z3813⟩,⟨⟨(R u15 Z732 15),Z5431,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z6982,Z1923,Z1923⟩,(R u63 Z3127 63),(R Z4739 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4955 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5795,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2300,(R (R Z7395 u83 83) u116 116),Z2300,Z2300⟩,Z3359⟩,⟨⟨(R u79 Z341 79),(R Z5077 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1481,(R Z6438 u116 116),Z1481,Z1481⟩,⟨(R u60 Z2658 60),(R (R Z7684 u92 92) u110 110),(R u60 Z2658 60),(R u60 Z2658 60)⟩,Z3635⟩,⟨⟨(R u79 Z557 79),(R Z5326 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6820 u68 68) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u88 Z2900 88),Z3860⟩,⟨⟨(R u79 Z757 79),Z5529,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1951 104),Z7015,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3194,(R (R Z4789 u36 36) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4976 u12 12),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1282 u81 81),(R Z6000 u68 68),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u48 Z2363 48),Z7451,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3454⟩,⟨⟨Z406,Z5103,Z406,Z406⟩,⟨Z1509,(R Z6522 u116 116),Z1509,Z1509⟩,⟨(R u113 Z2745 113),(R Z7728 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3677⟩,⟨⟨(R u79 Z648 79),(R Z5354 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z6880 u68 68) u110 110),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2961,(R (R Z4059 u12 12) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5556,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2009 104),Z7096,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3224 u110 110),Z4827⟩⟩,⟨⟨⟨Z250,(R Z4999 u12 12),Z250,Z250⟩,⟨(R Z1314 u18 18),(R Z6092 u116 116),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u113 Z2527 113),(R Z7601 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3524⟩,⟨⟨Z455,(R Z5132 u43 43),Z455,Z455⟩,⟨Z1533,(R Z6662 u116 116),Z1533,Z1533⟩,⟨Z2787,(R (R Z7812 u110 110) u116 116),Z2787,Z2787⟩,Z3759⟩,⟨⟨Z695,(R Z5385 u86 86),Z695,Z695⟩,⟨Z1871,(R Z6930 u83 83),Z1871,Z1871⟩,(R u63 Z3036 63),(R Z4257 u86 86)⟩,⟨⟨Z1048,(R Z5616 u36 36),Z1048,Z1048⟩,⟨(R (R u104 Z2082 104) u112 112),Z7127,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,(R u127 Z3254 127),(R Z4893 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4940 u12 12) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z5740 u43 43),Z1141,Z1141⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z7343 u83 83),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3326⟩,⟨⟨(R Z299 u86 86),(R Z5031 u12 12),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1395,(R (R Z6282 u83 83) u116 116),Z1395,Z1395⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7650 u92 92),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3591⟩,⟨⟨Z506,(R Z5180 u43 43),Z506,Z506⟩,⟨(R Z1627 u24 24),(R (R Z6744 u68 68) u110 110),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z2850 127),Z3826⟩,⟨⟨(R u79 Z742 79),Z5463,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1931,Z6991,Z1931,Z1931⟩,(R u63 Z3140 63),(R Z4743 u12 12)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4960 u12 12) u43 43),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1238,Z5815,Z1238,Z1238⟩,⟨(R Z2319 u47 47),(R Z7423 u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3393⟩,⟨⟨Z349,(R (R Z5082 u43 43) u86 86),Z349,Z349⟩,⟨Z1496,(R Z6450 u92 92),Z1496,Z1496⟩,⟨(R u49 Z2707 49),(R Z7693 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5330 u36 36) u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R Z6826 u68 68) u92 92) u116 116),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,(R u49 Z2921 49),Z3873⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5534,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1957,(R Z7032 u110 110),Z1957,Z1957⟩,(R Z3198 u64 64),(R Z4803 u36 36)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4981 u12 12) u36 36),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1287 u81 81),(R Z6026 u68 68),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7567 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3460⟩,⟨⟨(R u1 Z415 1),Z5107,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1513,Z6546,Z1513,Z1513⟩,⟨Z2756,(R Z7738 u116 116),Z2756,Z2756⟩,Z3686⟩,⟨⟨(R u79 Z659 79),(R Z5362 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,(R Z6889 u92 92),Z1798,Z1798⟩,(R Z2990 u42 42),(R Z4068 u12 12)⟩,⟨⟨Z935,Z5563,Z935,Z935⟩,⟨(R u104 Z2059 104),Z7106,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R Z3228 u110 110),(R Z4849 u36 36)⟩⟩,⟨⟨⟨Z263,(R Z5004 u12 12),Z263,Z263⟩,⟨(R u82 Z1322 82),Z6110,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u113 Z2532 113),Z7622,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3531⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z5139,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1542,(R Z6696 u110 110),Z1542,Z1542⟩,⟨(R Z2801 u86 86),(R (R Z7837 u110 110) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3763⟩,⟨⟨Z708,(R (R Z5405 u43 43) u86 86),Z708,Z708⟩,⟨Z1897,Z6945,Z1897,Z1897⟩,(R u127 Z3062 127),(R Z4400 u43 43)⟩,⟨⟨Z1065,Z5660,Z1065,Z1065⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z7142 u116 116),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,(R u127 Z3258 127),(R (R Z4905 u12 12) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4910 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u81 81),(R Z5669 u36 36),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2113 106),(R Z7171 u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3292 127)⟩,⟨⟨Z272,(R (R Z5012 u12 12) u36 36),Z272,Z272⟩,⟨(R u82 Z1334 82),Z6146,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2541,Z7632,Z2541,Z2541⟩,Z3543⟩,⟨⟨Z491,(R (R Z5151 u36 36) u43 43),Z491,Z491⟩,⟨(R Z1551 u86 86),(R Z6713 u68 68),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u63 Z2808 63),(R Z7852 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3771⟩,⟨⟨(R Z720 u110 110),Z5420,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1911,(R Z6972 u92 92),Z1911,Z1911⟩,(R u60 (R u44 Z3085 44) 60),(R Z4587 u36 36)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4946 u12 12) u43 43) u86 86),Z35,Z35⟩,⟨(R Z1181 u83 83),(R (R Z5774 u36 36) u43 43),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2235,(R (R Z7358 u83 83) u110 110),Z2235,Z2235⟩,Z3337⟩,⟨⟨(R u15 Z309 15),(R (R Z5046 u12 12) u43 43),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,(R Z6338 u116 116),Z1447,Z1447⟩,⟨(R u49 Z2607 49),(R (R Z7663 u92 92) u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3616⟩,⟨⟨(R u79 Z543 79),(R Z5314 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u88 Z1647 88),(R Z6782 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R (R Z2880 u40 40) u64 64),Z3832⟩,⟨⟨(R u79 Z747 79),(R Z5498 u43 43),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1942,Z6999,Z1942,Z1942⟩,(R u127 Z3162 127),(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4967 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1259,(R Z5970 u68 68),Z1259,Z1259⟩,⟨(R Z2345 u110 110),(R Z7432 u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3412⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5091,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1502,(R (R Z6482 u92 92) u116 116),Z1502,Z1502⟩,⟨(R u113 Z2731 113),Z7703,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3661⟩,⟨⟨(R u15 Z621 15),(R Z5339 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1749 106),(R Z6837 u68 68),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2946 113),Z3880⟩,⟨⟨(R u79 Z786 79),(R Z5542 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1969,(R (R Z7056 u83 83) u92 92),Z1969,Z1969⟩,Z3208,(R Z4816 u36 36)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4990 u12 12),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,Z6058,Z1295,Z1295⟩,⟨(R u49 Z2514 49),(R Z7577 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3500⟩,⟨⟨(R u65 Z440 65),Z5116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,Z6566,Z1518,Z1518⟩,⟨Z2769,(R (R Z7763 u110 110) u116 116),Z2769,Z2769⟩,Z3706⟩,⟨⟨Z688,(R Z5372 u86 86),Z688,Z688⟩,⟨Z1812,Z6899,Z1812,Z1812⟩,Z3009,(R (R Z4100 u12 12) u43 43)⟩,⟨⟨Z1023,Z5580,Z1023,Z1023⟩,⟨(R u104 Z2068 104),(R Z7112 u92 92),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R Z4862 u36 36) u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4915 u12 12) u43 43),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1096,(R Z5697 u43 43),Z1096,Z1096⟩,⟨(R u106 Z2170 106),(R (R Z7320 u83 83) u92 92),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3317⟩,⟨⟨Z288,(R (R Z5020 u12 12) u36 36),Z288,Z288⟩,⟨Z1356,(R Z6242 u83 83),Z1356,Z1356⟩,⟨(R u49 Z2546 49),(R (R Z7639 u92 92) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3559⟩,⟨⟨(R u106 Z498 106),Z5157,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6723 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2824 63),Z3794⟩,⟨⟨(R u15 Z726 15),Z5426,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1919,(R (R Z6979 u92 92) u116 116),Z1919,Z1919⟩,(R (R u60 Z3093 60) u64 64),(R Z4736 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4952 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1218 88),(R Z5782 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2240 u108 108),(R (R (R Z7392 u83 83) u110 110) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3353⟩,⟨⟨(R u79 Z328 79),(R Z5074 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1471,Z6410,Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R (R Z7674 u92 92) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u79 Z551 79),(R (R Z5321 u43 43) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6817 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u104 Z2888 104),Z3848⟩,⟨⟨(R u79 Z751 79),Z5524,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1947 u40 40),(R Z7012 u110 110),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u127 Z3166 127),Z4759⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4971 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1265,(R (R Z5984 u68 68) u92 92),Z1265,Z1265⟩,⟨(R u48 Z2352 48),Z7443,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3420⟩,⟨⟨(R u88 Z393 88),(R Z5096 u43 43),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1506,(R Z6492 u92 92),Z1506,Z1506⟩,⟨(R u113 Z2739 113),(R Z7719 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3668⟩,⟨⟨(R u79 Z645 79),(R Z5351 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1761,(R Z6861 u68 68),Z1761,Z1761⟩,(R u113 Z2955 113),Z3886⟩,⟨⟨(R Z810 u112 112),(R Z5550 u36 36),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z7070 u92 92),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z3216,Z4821⟩⟩,⟨⟨⟨Z244,(R Z4994 u12 12),Z244,Z244⟩,⟨Z1304,(R Z6086 u110 110),Z1304,Z1304⟩,⟨(R u49 Z2524 49),(R Z7593 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨(R u65 Z449 65),(R Z5128 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1529,Z6622,Z1529,Z1529⟩,⟨Z2776,(R Z7767 u116 116),Z2776,Z2776⟩,Z3746⟩,⟨⟨Z692,(R (R Z5379 u36 36) u86 86),Z692,Z692⟩,⟨Z1817,(R Z6923 u83 83),Z1817,Z1817⟩,(R u63 (R u60 Z3019 60) 63),(R Z4168 u43 43)⟩,⟨⟨Z1038,(R Z5608 u36 36),Z1038,Z1038⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z7117 u92 92),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R u127 Z3251 127),Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4937 u12 12) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u24 24),(R Z5716 u36 36),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R Z7339 u83 83) u92 92) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,Z3323⟩,⟨⟨(R Z296 u86 86),(R Z5026 u12 12),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z6254 u83 83),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u113 Z2573 113),(R Z7644 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575⟩,⟨⟨(R u106 Z503 106),Z5164,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6735 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2846 127),Z3816⟩,⟨⟨(R u15 Z735 15),Z5432,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1924,(R Z6988 u110 110),Z1924,Z1924⟩,(R u63 Z3128 63),(R Z4740 u12 12)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4956 u12 12) u36 36),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5802 u43 43),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2303,(R (R Z7396 u83 83) u116 116),Z2303,Z2303⟩,Z3375⟩,⟨⟨(R u79 Z343 79),(R (R Z5078 u36 36) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1482,Z6442,Z1482,Z1482⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7685 u92 92) u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3639⟩,⟨⟨Z562,(R Z5327 u86 86),Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6821 u68 68) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u104 (R u88 Z2901 88) 104),Z3861⟩,⟨⟨Z758,Z5531,Z758,Z758⟩,⟨(R u104 Z1953 104),(R Z7024 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3195,(R (R Z4793 u43 43) u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4978 u12 12),Z194,Z194⟩,⟨(R Z1283 u81 81),(R (R Z6016 u68 68) u110 110),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u48 Z2364 48),Z7452,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3455⟩,⟨⟨(R u1 Z408 1),Z5104,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1510,Z6526,Z1510,Z1510⟩,⟨Z2750,(R Z7730 u116 116),Z2750,Z2750⟩,Z3680⟩,⟨⟨(R u79 Z656 79),(R Z5355 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),(R (R Z6881 u68 68) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2965,(R Z4061 u12 12)⟩,⟨⟨(R u84 (R u82 Z904 82) 84),Z5558,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u104 Z2010 104),Z7097,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3225,(R Z4828 u36 36)⟩⟩,⟨⟨⟨Z258,(R Z5001 u12 12),Z258,Z258⟩,⟨(R u82 Z1319 82),Z6096,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u113 Z2528 113),(R Z7608 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3525⟩,⟨⟨Z459,Z5135,Z459,Z459⟩,⟨Z1536,Z6670,Z1536,Z1536⟩,⟨Z2790,(R Z7813 u110 110),Z2790,Z2790⟩,Z3760⟩,⟨⟨Z702,(R Z5387 u86 86),Z702,Z702⟩,⟨Z1873,(R Z6931 u83 83),Z1873,Z1873⟩,(R u127 Z3056 127),(R Z4259 u86 86)⟩,⟨⟨Z1049,(R Z5653 u36 36),Z1049,Z1049⟩,⟨Z2083,Z7129,Z2083,Z2083⟩,(R u127 Z3255 127),Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4941 u12 12) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),Z5751,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z7349 u83 83) u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3327⟩,⟨⟨Z300,(R Z5033 u12 12),Z300,Z300⟩,⟨(R u60 Z1398 60),(R Z6286 u83 83),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7651 u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3595⟩,⟨⟨Z512,(R Z5182 u43 43),Z512,Z512⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6745 u68 68) u116 116),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u127 Z2852 127),Z3827⟩,⟨⟨(R u79 Z743 79),(R Z5468 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1932,Z6992,Z1932,Z1932⟩,(R u127 Z3151 127),(R (R Z4745 u12 12) u43 43)⟩⟩,⟨⟨⟨Z88,(R Z4961 u12 12),Z88,Z88⟩,⟨Z1242,Z5829,Z1242,Z1242⟩,⟨Z2341,(R Z7424 u92 92),Z2341,Z2341⟩,Z3395⟩,⟨⟨Z353,(R Z5083 u86 86),Z353,Z353⟩,⟨Z1497,(R Z6452 u92 92),Z1497,Z1497⟩,⟨(R u49 Z2713 49),(R Z7694 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3645⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R Z5331 u86 86),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z6827 u68 68) u92 92),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u49 Z2932 49),Z3874⟩,⟨⟨(R u15 Z766 15),(R Z5536 u43 43),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1960,(R Z7034 u116 116),Z1960,Z1960⟩,(R Z3199 u64 64),(R Z4807 u43 43)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4982 u12 12),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1288,Z6030,Z1288,Z1288⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7568 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3463⟩,⟨⟨(R u1 Z426 1),(R Z5109 u43 43),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1514,Z6548,Z1514,Z1514⟩,⟨Z2764,(R Z7744 u110 110),Z2764,Z2764⟩,Z3688⟩,⟨⟨(R u79 Z660 79),(R (R Z5363 u36 36) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,Z6891,Z1799,Z1799⟩,(R u106 Z2997 106),(R Z4072 u12 12)⟩,⟨⟨Z937,Z5565,Z937,Z937⟩,⟨(R u104 Z2060 104),(R Z7107 u92 92),(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R Z3229 u110 110),Z4856⟩⟩,⟨⟨⟨Z267,(R (R Z5006 u12 12) u43 43),Z267,Z267⟩,⟨(R u82 Z1323 82),(R Z6122 u92 92),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u113 Z2534 113),(R (R Z7627 u110 110) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3533⟩,⟨⟨(R Z484 u42 42),Z5140,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1545,(R Z6702 u116 116),Z1545,Z1545⟩,⟨(R Z2802 u86 86),(R Z7840 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3764⟩,⟨⟨Z709,(R (R Z5407 u43 43) u86 86),Z709,Z709⟩,⟨Z1899,(R Z6959 u92 92),Z1899,Z1899⟩,(R u127 Z3063 127),Z4423⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5662,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2107 u42 42) u43 43),Z7143,(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,(R u127 Z3259 127),(R Z4906 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4911 u12 12) u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1084,(R Z5671 u36 36),Z1084,Z1084⟩,⟨(R u106 Z2115 106),(R (R Z7295 u83 83) u92 92),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3294 127)⟩,⟨⟨Z275,(R (R (R Z5015 u12 12) u36 36) u43 43),Z275,Z275⟩,⟨(R Z1337 u92 92),(R Z6158 u116 116),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u49 Z2542 49),(R Z7633 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3553⟩,⟨⟨(R u106 Z492 106),(R Z5152 u36 36),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1552 u86 86),(R (R Z6719 u68 68) u92 92),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u63 Z2811 63),Z3773⟩,⟨⟨(R Z721 u110 110),(R Z5421 u36 36),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1912,(R Z6974 u92 92),Z1912,Z1912⟩,(R u60 Z3086 60),(R Z4676 u43 43)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4947 u12 12) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5776 u36 36) u43 43),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2236 u108 108),(R (R Z7359 u83 83) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3341⟩,⟨⟨(R u15 Z315 15),(R Z5048 u12 12),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1452,Z6342,Z1452,Z1452⟩,⟨(R u49 Z2609 49),(R (R Z7664 u92 92) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3617⟩,⟨⟨(R u79 Z544 79),(R (R Z5317 u36 36) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1655 u92 92),(R (R Z6806 u68 68) u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R (R (R Z2883 u24 24) u40 40) u64 64),Z3837⟩,⟨⟨(R u79 Z748 79),(R Z5511 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1943,Z7000,Z1943,Z1943⟩,(R u127 Z3163 127),Z4754⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4968 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,(R Z5980 u68 68),Z1260,Z1260⟩,⟨Z2347,(R Z7433 u92 92),Z2347,Z2347⟩,Z3413⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5092 u36 36),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1503,(R (R Z6484 u92 92) u116 116),Z1503,Z1503⟩,⟨(R u113 Z2732 113),(R Z7708 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3663⟩,⟨⟨(R u15 Z622 15),(R Z5341 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1752 106),(R Z6840 u68 68),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2947 113),Z3881⟩,⟨⟨(R u79 Z787 79),(R (R Z5545 u36 36) u43 43),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1975 u110 110),(R Z7058 u83 83),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3210,Z4817⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4991 u12 12),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,Z6062,Z1298,Z1298⟩,⟨(R u49 Z2515 49),(R Z7584 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3501⟩,⟨⟨(R u65 Z441 65),(R Z5117 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1519,Z6572,Z1519,Z1519⟩,⟨Z2771,(R Z7764 u110 110),Z2771,Z2771⟩,Z3733⟩,⟨⟨Z689,(R (R Z5373 u36 36) u86 86),Z689,Z689⟩,⟨Z1813,(R (R Z6920 u83 83) u92 92),Z1813,Z1813⟩,(R u106 Z3010 106),(R Z4104 u12 12)⟩,⟨⟨Z1025,Z5585,Z1025,Z1025⟩,⟨(R u104 Z2069 104),(R (R Z7114 u92 92) u110 110),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u127 Z3248 127),(R Z4863 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4916 u12 12),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5711 u36 36) u43 43),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u106 Z2171 106),(R Z7331 u83 83),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3318⟩,⟨⟨Z291,(R Z5021 u12 12),Z291,Z291⟩,⟨Z1364,(R (R Z6246 u83 83) u92 92),Z1364,Z1364⟩,⟨(R u49 Z2547 49),(R (R Z7640 u92 92) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3563⟩,⟨⟨(R u106 Z500 106),(R Z5159 u43 43),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6727 u68 68) u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2826 63),Z3799⟩,⟨⟨(R u15 Z728 15),Z5428,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1920,(R Z6980 u92 92),Z1920,Z1920⟩,Z3124,(R Z4737 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4953 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5787 u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2241,(R (R Z7393 u83 83) u110 110),Z2241,Z2241⟩,Z3355⟩,⟨⟨(R u79 Z331 79),(R Z5075 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1478,Z6412,Z1478,Z1478⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R (R Z7682 u92 92) u110 110) u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3632⟩,⟨⟨(R u79 Z555 79),(R Z5322 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6818 u68 68) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u88 Z2889 88),Z3849⟩,⟨⟨(R u79 Z752 79),(R Z5526 u43 43),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1948 u40 40),(R Z7013 u116 116),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3177,Z4767⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4973 u12 12) u43 43),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1268,(R Z5986 u68 68),Z1268,Z1268⟩,⟨Z2356,Z7445,Z2356,Z2356⟩,Z3451⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z5099,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1507,Z6494,Z1507,Z1507⟩,⟨(R u113 Z2743 113),(R Z7720 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3670⟩,⟨⟨(R u79 Z646 79),(R Z5352 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R (R Z6878 u68 68) u110 110) u116 116),Z1765,Z1765⟩,(R u113 Z2956 113),(R Z4049 u12 12)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5553 u43 43),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2002 u40 40) u47 47),Z7072,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z3218,Z4823⟩⟩,⟨⟨⟨Z247,(R (R Z4996 u12 12) u43 43),Z247,Z247⟩,⟨Z1307,(R Z6088 u110 110),Z1307,Z1307⟩,⟨(R u113 Z2525 113),(R Z7594 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3519⟩,⟨⟨(R u65 Z450 65),Z5129,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1530,Z6624,Z1530,Z1530⟩,⟨Z2778,Z7768,Z2778,Z2778⟩,Z3756⟩,⟨⟨Z693,(R (R Z5381 u36 36) u86 86),Z693,Z693⟩,⟨(R u104 Z1845 104),(R (R Z6928 u83 83) u110 110),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u63 (R u60 Z3025 60) 63),(R Z4253 u86 86)⟩,⟨⟨Z1044,(R Z5612 u36 36),Z1044,Z1044⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z7125 u116 116),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,(R u127 Z3252 127),Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4938 u12 12) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5722,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R Z7341 u83 83) u92 92),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,Z3324⟩,⟨⟨(R Z297 u86 86),(R Z5028 u12 12),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1390 u92 92),(R Z6256 u83 83),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7648 u92 92) u110 110),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3581⟩,⟨⟨(R u106 Z504 106),Z5171,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6736 u68 68) u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2847 127),Z3817⟩,⟨⟨(R u15 Z738 15),Z5438,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1929,(R Z6989 u116 116),Z1929,Z1929⟩,(R u63 Z3136 63),(R (R Z4741 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4957 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z5806 u43 43),Z1235,Z1235⟩,⟨(R Z2317 u47 47),(R Z7411 u92 92),(R Z2317 u47 47),(R Z2317 u47 47)⟩,Z3380⟩,⟨⟨(R u79 Z344 79),(R Z5079 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1494,Z6445,Z1494,Z1494⟩,⟨Z2700,(R Z7687 u92 92),Z2700,Z2700⟩,Z3641⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z5328 u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6823 u68 68) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u104 (R u88 Z2905 88) 104),Z3866⟩,⟨⟨(R u15 Z760 15),(R Z5532 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1954 104),Z7025,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3196,(R Z4796 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4979 u12 12),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u81 81),(R (R Z6018 u68 68) u116 116),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2373 u42 42),(R Z7484 u110 110),(R Z2373 u42 42),(R Z2373 u42 42)⟩,Z3456⟩,⟨⟨(R u1 Z411 1),(R Z5105 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1511,Z6538,Z1511,Z1511⟩,⟨Z2753,(R Z7731 u116 116),Z2753,Z2753⟩,Z3682⟩,⟨⟨(R u79 Z657 79),(R (R Z5357 u43 43) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z6882 u68 68) u116 116),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u60 Z2966 60),(R Z4063 u12 12)⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R Z5560 u43 43),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z2029,(R Z7103 u110 110),Z2029,Z2029⟩,(R Z3226 u110 110),(R Z4832 u43 43)⟩⟩,⟨⟨⟨Z261,(R (R Z5002 u12 12) u36 36),Z261,Z261⟩,⟨Z1320,Z6098,Z1320,Z1320⟩,⟨(R u113 Z2530 113),Z7611,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3527⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5137,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1538,(R (R Z6690 u110 110) u116 116),Z1538,Z1538⟩,⟨Z2793,(R Z7815 u116 116),Z2793,Z2793⟩,Z3761⟩,⟨⟨Z703,(R Z5389 u86 86),Z703,Z703⟩,⟨Z1894,(R Z6934 u92 92),Z1894,Z1894⟩,(R u127 Z3057 127),(R Z4263 u86 86)⟩,⟨⟨Z1063,Z5654,Z1063,Z1063⟩,⟨Z2102,(R Z7134 u116 116),Z2102,Z2102⟩,(R u127 Z3256 127),Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4942 u12 12) u36 36) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1154 u24 24),(R Z5758 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R Z7350 u83 83) u116 116),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,Z3331⟩,⟨⟨(R u15 Z302 15),(R Z5035 u12 12),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u60 Z1401 60),(R Z6290 u83 83),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2594,(R (R Z7656 u92 92) u110 110),Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u15 Z524 15),Z5186,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R (R Z6767 u68 68) u83 83) u92 92),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,Z2855,Z3829⟩,⟨⟨(R u79 Z744 79),(R Z5470 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1933,Z6993,Z1933,Z1933⟩,(R u127 Z3152 127),(R Z4746 u12 12)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4963 u12 12),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z5831,Z1254,Z1254⟩,⟨(R Z2342 u110 110),(R Z7426 u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3397⟩,⟨⟨Z354,(R Z5085 u86 86),Z354,Z354⟩,⟨Z1499,(R Z6454 u92 92),Z1499,Z1499⟩,⟨(R u49 Z2718 49),Z7695,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3647⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R (R Z5334 u43 43) u86 86),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R Z1735 u36 36),(R (R Z6828 u68 68) u92 92),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2935,Z3875⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5537,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 Z1962 104),(R Z7035 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z3200 u64 64),Z4813⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4983 u12 12),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,(R Z6038 u83 83),Z1291,Z1291⟩,⟨(R u48 (R u44 Z2467 44) 48),(R (R Z7574 u92 92) u110 110),(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,Z3465⟩,⟨⟨Z429,Z5110,Z429,Z429⟩,⟨Z1515,(R Z6556 u110 110),Z1515,Z1515⟩,⟨Z2765,(R Z7745 u116 116),Z2765,Z2765⟩,Z3697⟩,⟨⟨Z671,(R Z5364 u86 86),Z671,Z671⟩,⟨Z1800,Z6892,Z1800,Z1800⟩,Z2998,(R Z4076 u12 12)⟩,⟨⟨(R Z938 u20 20),(R Z5572 u43 43),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2062 104),(R Z7108 u92 92),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u63 Z3237 63),Z4858⟩⟩,⟨⟨⟨Z268,(R Z5007 u12 12),Z268,Z268⟩,⟨Z1324,(R Z6124 u92 92),Z1324,Z1324⟩,⟨(R u113 Z2535 113),(R Z7629 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3536⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z5145,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1547 u86 86),(R Z6706 u116 116),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2803 u86 86),(R (R Z7849 u110 110) u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3765⟩,⟨⟨Z714,(R Z5409 u86 86),Z714,Z714⟩,⟨Z1901,(R Z6968 u116 116),Z1901,Z1901⟩,(R Z3068 u124 124),(R Z4577 u36 36)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z5663 u36 36),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2108 u42 42),(R Z7149 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3260 127),(R Z4907 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24404 ok24404)
