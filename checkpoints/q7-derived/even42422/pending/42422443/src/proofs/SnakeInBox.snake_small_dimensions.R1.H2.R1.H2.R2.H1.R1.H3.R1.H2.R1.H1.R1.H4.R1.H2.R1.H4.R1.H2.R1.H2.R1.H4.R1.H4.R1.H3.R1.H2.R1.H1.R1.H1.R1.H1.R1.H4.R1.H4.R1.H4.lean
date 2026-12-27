import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s29329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482479132) (lf 57349) (lf 57349)) (node (lf 58827831894059) (lf 1117015860944044056) (lf 58827831894059) (lf 58827831894059)) (node (lf 104576584825608357357961242) (lf 8322121786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 990893079265738764) (lf 16846250203) (lf 16846250203))) (node (node (lf 1138699) (lf 1117024662070427760) (lf 1138699) (lf 1138699)) (node (lf 16711622825) (lf 963883575726948380) (lf 16711622825) (lf 16711622825)) (node (lf 1892547) (lf 117656066375756) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 1044916484659019796) (lf 3490065) (lf 3490065))) (node (node (lf 5704458261) (lf 79169937948688) (lf 5704458261) (lf 5704458261)) (node (lf 15638012101) (lf 92367298854952) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 1044942872669577284) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260743) (lf 1098979471933243440) (lf 3260743) (lf 3260743))) (node (node (lf 1319055) (lf 92367298560024) (lf 1319055) (lf 1319055)) (node (lf 50033483997203) (lf 8265123225404600696878) (lf 50033483997203) (lf 50033483997203)) (node (lf 2007157) (lf 8117396129536604045320) (lf 2007157) (lf 2007157)) (node (lf 3473785) (lf 8560199085085080240196) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 878301994572759086) (lf 1409359877) (lf 1409359877)) (node (lf 62125695639569) (lf 1116985074618007580) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057755) (lf 1117015860944044090) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 14093533196) (lf 974959) (lf 974959))) (node (node (lf 5301739535) (lf 1116971880478343184) (lf 5301739535) (lf 5301739535)) (node (lf 680003) (lf 119855089664028) (lf 680003) (lf 680003)) (node (lf 2007269) (lf 1008919574550937678) (lf 2007269) (lf 2007269)) (node (lf 3522845) (lf 101166210285606) (lf 3522845) (lf 3522845))) (node (node (lf 12282159251) (lf 963849490866470928) (lf 12282159251) (lf 12282159251)) (node (lf 1053962173398212802) (lf 1080956277868068904) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623630630988) (lf 909801896485683208) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277139) (lf 14093533232) (lf 3277139) (lf 3277139))) (node (node (lf 319523) (lf 963870381587218456) (lf 319523) (lf 319523)) (node (lf 133605092909203) (lf 100063880101942) (lf 133605092909203) (lf 133605092909203)) (node (lf 134706416615636) (lf 115457848393736) (lf 134706416615636) (lf 134706416615636)) (node (lf 3473791) (lf 13288439878) (lf 3473791) (lf 3473791)))) (node (node (node (lf 10134560903) (lf 113262784528442) (lf 10134560903) (lf 10134560903)) (node (lf 7852204053) (lf 927841584031383580) (lf 7852204053) (lf 7852204053)) (node (lf 123709890978005) (lf 9150512912042392404040) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034785) (lf 7231871355800711905300) (lf 8658034785) (lf 8658034785))) (node (node (lf 26939175837705) (lf 6715371526736136437776) (lf 26939175837705) (lf 26939175837705)) (node (lf 1026930679425286276) (lf 819747496258879528) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1080981566635507798) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 101158828245034) (lf 3457327) (lf 3457327))) (node (node (lf 1946378259) (lf 8265123208911926280208) (lf 1946378259) (lf 1946378259)) (node (lf 12249124504285601103884) (lf 1008901980485533742) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911023) (lf 666607518889443336) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 111062620389426) (lf 3490145) (lf 3490145))) (node (node (lf 127005338443943) (lf 927851479636181016) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327135043605) (lf 8265069186607118663734) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 9932275724) (lf 16577781975) (lf 16577781975)) (node (lf 1116999919636250640) (lf 134155183489116) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 79791760605864921497911300) (lf 117660831105100) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107986675685277862) (lf 927851479636181020) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12987084341976450695200) (lf 1080973870054113352) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 9002812830075578630164) (lf 3318163) (lf 3318163))) (node (node (lf 5570453523) (lf 7822203192758487072784) (lf 5570453523) (lf 5570453523)) (node (lf 118210990497927) (lf 900812289551695912) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803303) (lf 778252) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522871) (lf 15570108458) (lf 3522871) (lf 3522871))) (node (node (lf 10478164980977407000588) (lf 116553869918232) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181585) (lf 1080959575597350958) (lf 13893181585) (lf 13893181585)) (node (lf 7852679251) (lf 882780298319101960) (lf 7852679251) (lf 7852679251)) (node (lf 3244397) (lf 909828287046959160) (lf 3244397) (lf 3244397))) (node (node (lf 57727112241161) (lf 963883575726948376) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002017000365523092) (lf 1008906380411404342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956283625) (lf 127550328487948) (lf 141303956283625) (lf 141303956283625)) (lf 8321785880)))) (node (node (node (node (lf 1138821) (lf 107213658472488) (lf 1138821) (lf 1138821)) (node (lf 26941189349415) (lf 136347764326424) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439131) (lf 113258019799098) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619436) (lf 909834881834975244) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5033517067) (lf 756683904919994384) (lf 5033517067) (lf 5033517067)) (node (lf 11585104751532957909018) (lf 963886874261880860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1089999768121016514) (lf 119855089664076) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3375385) (lf 909818389160394790) (lf 3375385) (lf 3375385))) (node (node (lf 10000416900) (lf 1080943082922786832) (lf 10000416900) (lf 10000416900)) (node (lf 1663051) (lf 8855392010868080934952) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 990902975072010314) (lf 7315742795) (lf 7315742795)) (node (lf 3490121) (lf 13153894448) (lf 3490121) (lf 3490121))) (node (node (lf 1237135) (lf 95662612267032) (lf 1237135) (lf 1237135)) (node (lf 102158438020456222141603906) (lf 8855446057362144362542) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 7453367386077380771848) (lf 68727597867109) (lf 68727597867109)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 1116999921649516590) (lf 4630683653) (lf 4630683653)) (node (lf 1369155862660448272) (lf 900815587817930780) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 68725718605853) (lf 136347764326458) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 15570108428) (lf 2105595) (lf 2105595))) (node (node (lf 11745239183) (lf 819734300642738192) (lf 11745239183) (lf 11745239183)) (node (lf 1728707) (lf 1117024657037197340) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 8265105231896812109908) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 107763280150566) (lf 3490079) (lf 3490079))) (node (node (lf 14429905047) (lf 1116971880478769168) (lf 14429905047) (lf 14429905047)) (node (lf 8634058124478159274122) (lf 819750794793762862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 74774038544392) (lf 7584211051) (lf 7584211051)) (node (lf 3473751) (lf 15570108464) (lf 3473751) (lf 3473751))) (node (node (lf 1876137) (lf 100063880069144) (lf 1876137) (lf 1876137)) (node (lf 8929188018558074372242) (lf 7896107283534492270646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 9127690248) (lf 8121147495) (lf 8121147495)) (node (lf 107212047613968) (lf 127556905664586) (lf 107212047613968) (lf 107212047613968)))) (node (node (node (lf 13355835527) (lf 123158389325882) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 1008906378532012060) (lf 1499191) (lf 1499191)) (node (lf 15034196180) (lf 9150539933640156676168) (lf 15034196180) (lf 15034196180)) (node (lf 2105593) (lf 9932455956) (lf 2105593) (lf 2105593))) (node (node (lf 10035244966473436872716) (lf 7600815242275805528080) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 47834058006599) (lf 9150404808059149271080) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500754985) (lf 9150666044325327929434) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244337) (lf 120952453464106) (lf 3244337) (lf 3244337))) (node (node (lf 6107389979) (lf 9150593946049359642640) (lf 6107389979) (lf 6107389979)) (node (lf 12322920488879339945998) (lf 900815588086579246) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 7231871349203642138632) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195235) (lf 11946262578) (lf 3195235) (lf 3195235))) (node (node (lf 127005875298439) (lf 1080973869248479256) (lf 127005875298439) (lf 127005875298439)) (node (lf 121510330785941) (lf 7896161326730020814902) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 1098959680723648524) (lf 2039929) (lf 2039929)) (node (lf 107214061027352) (lf 1044956067077619804) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 92918464454791) (lf 13087244364) (lf 92918464454791) (lf 92918464454791)) (node (lf 1515577) (lf 1008916274136809500) (lf 1515577) (lf 1515577)) (node (lf 15101304993) (lf 981897974504865868) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 8855220860888101011472) (lf 14161191059) (lf 14161191059)) (node (lf 8486430125394151096454) (lf 8043681228427855724584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 97860763140144) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473723) (lf 1099005860212703274) (lf 3473723) (lf 3473723))) (node (node (lf 270351) (lf 131948911755288) (lf 270351) (lf 270351)) (node (lf 16175079625) (lf 8265069182209072152622) (lf 16175079625) (lf 16175079625)) (node (lf 8255332435) (lf 1044909887320358920) (lf 8255332435) (lf 8255332435)) (node (lf 3441009) (lf 127555697705016) (lf 3441009) (lf 3441009))) (node (node (lf 57728185999369) (lf 963886874261880856) (lf 57728185999369) (lf 57728185999369)) (node (lf 47834326425623) (lf 109956263641146) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284712) (lf 108856349163532) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 107214061027356)))) (node (node (node (node (lf 1204359) (lf 927848736896958504) (lf 1204359) (lf 1204359)) (node (lf 91277957943849737030778894) (lf 900812289282998300) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003407855771) (lf 116556554731578) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025498824900700) (lf 1044942872669356044) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 15944059559947) (lf 900799095143333904) (lf 15944059559947) (lf 15944059559947)) (node (lf 516143) (lf 116556554731548) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1117024657037197388) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 1044926379994775590) (lf 3490073) (lf 3490073))) (node (node (lf 116558232961156) (lf 7600959357463881646096) (lf 116558232961156) (lf 116558232961156)) (node (lf 50033081278475) (lf 8855401018067335692328) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 15570108511) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 1098986069003108400) (lf 3391821) (lf 3391821))) (node (node (lf 2214830097) (lf 1080959575597105176) (lf 2214830097) (lf 2214830097)) (node (lf 120410953392339) (lf 1080959576402952238) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131093) (lf 882780301003620360) (lf 8121131093) (lf 8121131093)) (node (lf 3441021) (lf 8560280149878373056580) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1220741) (lf 927848737836482614) (lf 1220741) (lf 1220741)) (node (lf 12215279762) (lf 963865983540641820) (lf 12215279762) (lf 12215279762)) (node (lf 68725987057741) (lf 1008916274136842312) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056431) (lf 120953527566348) (lf 2056431) (lf 2056431))) (node (node (lf 11745222791) (lf 927820693310242832) (lf 11745222791) (lf 11745222791)) (node (lf 97926090784102505085681668) (lf 783718698031890472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 9150593983432754987092) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 9002920926362240368678) (lf 3309863) (lf 3309863))) (node (node (lf 31337759285257) (lf 8265096187314162008080) (lf 31337759285257) (lf 31337759285257)) (node (lf 59929625469003) (lf 8264961095818015064110) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449731119) (lf 666607514862911496) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 120953527566384) (lf 3391835) (lf 3391835))) (node (node (lf 1368103) (lf 116553870163992) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 9150485880549023481910) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 1044909887589253128) (lf 7986798647) (lf 7986798647)) (node (lf 900827137522073616) (lf 1044946171472969802) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 1122313) (lf 109964249628744) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 109955995090972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 963880279742267464) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 891794094777827348) (lf 3162371) (lf 3162371))) (node (node (lf 10805715081) (lf 8855193839290336739344) (lf 10805715081) (lf 10805715081)) (node (lf 47834057990151) (lf 927833887450021928) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642313) (lf 1117015861212676192) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 12348489770) (lf 3391797) (lf 3391797))) (node (node (lf 119857170497674) (lf 1116971880747565072) (lf 119857170497674) (lf 119857170497674)) (node (lf 13893197967) (lf 8043681231726390607918) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992432) (lf 74770012258312) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3178857) (lf 107764488110136) (lf 3178857) (lf 3178857))) (node (node (lf 1035927981128999046) (lf 116553870311448) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 134705007206597) (lf 8265105215404137693238) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943288) (lf 882796790993436684) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 5100560408))) (node (node (node (lf 110510650499205) (lf 113262784905294) (lf 110510650499205) (lf 110510650499205)) (node (lf 66524279136281) (lf 113254932774940) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 963886874261880908) (lf 942115) (lf 942115)) (node (lf 3326217) (lf 909808495837659156) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 819734302119346192) (lf 14161240211) (lf 14161240211)) (node (lf 57729259987013) (lf 900812292772921384) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 516144) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178821) (lf 11945787440) (lf 3178821) (lf 3178821))) (node (node (lf 778267) (lf 819747494782369816) (lf 778267) (lf 778267)) (node (lf 131956429406408) (lf 8265096203806836424750) (lf 131956429406408) (lf 131956429406408)) (node (lf 16443662547) (lf 7305712368694143107080) (lf 16443662547) (lf 16443662547)) (node (lf 3539313) (lf 990893080339775544) (lf 3539313) (lf 3539313))) (node (node (lf 15637749927) (lf 116556554731544) (lf 15637749927) (lf 15637749927)) (node (lf 118211661586583) (lf 1080973869248479290) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 127550328537100) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 13086703644)))) (node (node (node (node (lf 1597587) (lf 1080956277062393896) (lf 1597587) (lf 1597587)) (node (lf 130853629116558) (lf 963862685005709340) (lf 130853629116558) (lf 130853629116558)) (node (lf 9224371956933029609626) (lf 1080983764853276730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 13556596748) (lf 1056863) (lf 1056863))) (node (node (lf 9887797112474035109892) (lf 963849490866044944) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1597507) (lf 1117010363385823260) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 8265105228598277226574) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 97867675353126) (lf 3391773) (lf 3391773))) (node (node (lf 5838675991) (lf 8855337954478412857360) (lf 5838675991) (lf 5838675991)) (node (lf 129207314800843) (lf 8855446054063609479208) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 666607512983797768) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440975) (lf 1044943972181000240) (lf 3440975) (lf 3440975))) (node (node (lf 6509830161) (lf 900819985864507416) (lf 6509830161) (lf 6509830161)) (node (lf 120410819158163) (lf 954863182198292534) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641205973) (lf 9002902895471056437256) (lf 136905641205973) (lf 136905641205973)) (node (lf 3359103) (lf 1098986069003436100) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2617319431) (lf 1116999922186387510) (lf 2617319431) (lf 2617319431)) (node (lf 133053122240658) (lf 1116988373152940060) (lf 133053122240658) (lf 133053122240658)) (node (lf 51132995575837) (lf 7822347338732888768584) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067577) (lf 134148204101644) (lf 8658067577) (lf 8658067577))) (node (node (lf 9346855575561) (lf 1008885487810871312) (lf 9346855575561) (lf 9346855575561)) (node (lf 125908377215173) (lf 8264925063722461151272) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781959) (lf 1117009264142909524) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 134151559610406) (lf 3195179) (lf 3195179))) (node (node (lf 10330428896601853558792) (lf 8265105194513416765456) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 51132458639373) (lf 95662612365358) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 7453151213295266594824) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 101167015591986) (lf 3375457) (lf 3375457))) (node (node (lf 88858040197222780681601030) (lf 131948912001048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 64327135158293) (lf 1008906378532192310) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 81367081844748) (lf 16712130775) (lf 16712130775)) (node (lf 963877532305375248) (lf 134154512400466) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 22541666230281) (lf 1117002666804314147) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107957911) (lf 131948912001052) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 8855446071655795523656) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 81371108605972) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 783705503892357136) (lf 1812111379) (lf 1812111379)) (node (lf 98531217821732469624815622) (lf 1008898681950650408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 891787499385962504) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 1044942872669356074) (lf 3359031) (lf 3359031))) (node (node (lf 10477894764999764770828) (lf 3892543512) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 131405532717255) (lf 927837185985052718) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194345) (lf 9127149576) (lf 16175194345) (lf 16175194345)) (node (lf 3309929) (lf 108863999754296) (lf 3309929) (lf 3309929))) (node (node (lf 26940786663433) (lf 131948912148504) (lf 26940786663433) (lf 26940786663433)) (node (lf 1098999269653364932) (lf 8855419040162426601526) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710125199416) (lf 1044926379994693644) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 116553870237720))) (node (node (node (lf 900799099506311300) (lf 117660831416406) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 66524279021593) (lf 123151745384476) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 1117009263874179148) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 127553281785876) (lf 3375377) (lf 3375377))) (node (node (lf 1946329107) (lf 8264961079325340647440) (lf 1946329107) (lf 1946329107)) (node (lf 1477237857281687560) (lf 981877083783921704) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 9150666052579048063176) (lf 828760194346844210) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293509) (lf 909828284765110320) (lf 3293509) (lf 3293509))) (node (node (lf 778255) (lf 954855485616750616) (lf 778255) (lf 778255)) (node (lf 1080987069697294480) (lf 8265105211006091182126) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16846315731) (lf 801715507710803976) (lf 16846315731) (lf 16846315731)) (node (lf 3375481) (lf 108864805060676) (lf 3375481) (lf 3375481))) (node (node (lf 15637881001) (lf 1008926169741606936) (lf 15637881001) (lf 15637881001)) (node (lf 1108007568553853078) (lf 119852807847994) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 1044932977064558604) (lf 8389615707) (lf 8389615707)) (lf 117660831105052))))) (node (node (node (node (node (lf 90119) (lf 136352529055772) (lf 90119) (lf 90119)) (node (lf 10994736874783047434250) (lf 123153624596504) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357895706) (lf 1008919572671742010) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 138004951548122) (lf 1044936275599491084) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 2885787659) (lf 131954482577520) (lf 2885787659) (lf 2885787659)) (node (lf 136351858475176) (lf 1008919572671741980) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990891) (lf 1008926169741606988) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 801731996492890150) (lf 3522833) (lf 3522833))) (node (node (lf 1946329093) (lf 954842291477364752) (lf 1946329093) (lf 1946329093)) (node (lf 13490495625) (lf 927833890537193512) (lf 13490495625) (lf 13490495625)) (node (lf 9150666052578913616040) (lf 107759388057668) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293511) (lf 891820483057057840) (lf 3293511) (lf 3293511))) (node (node (lf 1269911) (lf 819750793317302296) (lf 1269911) (lf 1269911)) (node (lf 63228026216531) (lf 8855419035764380090414) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 8560117987306438590472) (lf 68727597867123) (lf 68727597867123)) (node (lf 3506553) (lf 909834884116725828) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 963865983540813870) (lf 4630585349) (lf 4630585349)) (node (lf 1369121227842846736) (lf 92367298560028) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332555816989) (lf 123153624596538) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 1044950569250865164) (lf 974943) (lf 974943))) (node (node (lf 5301985295) (lf 79173158895632) (lf 5301985295) (lf 5301985295)) (node (lf 1614019) (lf 1080987063388209180) (lf 1614019) (lf 1614019)) (node (lf 1876165) (lf 9150666037728258162766) (lf 1876165) (lf 1876165)) (node (lf 3359007) (lf 828753598149492774) (lf 3359007) (lf 3359007))) (node (node (lf 14429642899) (lf 981863889644388368) (lf 14429642899) (lf 14429642899)) (node (lf 981897982089117834) (lf 1116985074887098408) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429734148749317144652) (lf 9126903816) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3391829) (lf 990907372917112880) (lf 3391829) (lf 3391829))) (node (node (lf 352291) (lf 1008906378532012056) (lf 352291) (lf 352291)) (node (lf 133605361344659) (lf 900819986133090358) (lf 133605361344659) (lf 133605361344659)) (node (lf 136355885383892) (lf 9002956938666584981512) (lf 136355885383892) (lf 136355885383892)) (node (lf 3506559) (lf 134153707094086) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11208302727) (lf 116561319460922) (lf 11208302727) (lf 11208302727)) (node (lf 169332575764530) (lf 954863182198259740) (lf 169332575764530) (lf 169332575764530)) (node (lf 123160135155924) (lf 927851482723237960) (lf 123160135155924) (lf 123160135155924)) (node (lf 8657969249) (lf 7453232284685629177876) (lf 8657969249) (lf 8657969249))) (node (node (lf 26940249612297) (lf 756683906128085008) (lf 26940249612297) (lf 26940249612297)) (node (lf 8412670170696942895236) (lf 7822239234749645635624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 8855446081551400173658) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 107756703318058) (lf 3506479) (lf 3506479))) (node (node (lf 1946378251) (lf 8855419019271705673744) (lf 1946378251) (lf 1946378251)) (node (lf 1695823) (lf 1080959575597203502) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 9002677715489687502856) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 115460666966066) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 954873077803057176) (lf 100616656707719) (lf 100616656707719)) (node (lf 12544308438262509764628) (lf 8855364996966898057270) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 990873288056143884) (lf 16577781943) (lf 16577781943)) (node (lf 107212048400400) (lf 15570141288) (lf 107212048400400) (lf 107212048400400)))) (node (node (node (lf 79791760605869319544422404) (lf 123158389325900) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1107986675685277846) (lf 954873077803057180) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12987084341976450695200) (lf 1117002667073142856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326211) (lf 101165002326036) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 7895990169053459496976) (lf 10134659219) (lf 10134659219)) (node (lf 127008023109831) (lf 7600959370658021179432) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404873) (lf 1826828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 884778) (lf 3359035) (lf 3359035))) (node (node (lf 10478164982626875768844) (lf 117653515763736) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16175079631) (lf 1116988373153185838) (lf 16175079631) (lf 16175079631)) (node (lf 7852679219) (lf 909801896485978120) (lf 7852679219) (lf 7852679219)) (node (lf 3342701) (lf 115461069619256) (lf 3342701) (lf 3342701))) (node (node (lf 31339370061833) (lf 1008919572671741976) (lf 31339370061833) (lf 31339370061833)) (node (lf 1098999269653250196) (lf 9150666024534118629430) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283577) (lf 97859890708492) (lf 141303956283577) (lf 141303956283577)) (lf 8322048024)))) (node (node (node (node (lf 1204357) (lf 900812289282998307) (lf 1204357) (lf 1204357)) (node (lf 61026184060971) (lf 783718697226534940) (lf 61026184060971) (lf 61026184060971)) (node (lf 138003542139083) (lf 1008922871206674490) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 945863679390810124) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13624270987) (lf 783705503086870544) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957843482) (lf 1008922871206674460) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 1080987063388209228) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 945847186716229670) (lf 3408153) (lf 3408153))) (node (node (lf 116558232961156) (lf 1116971880478621712) (lf 116558232961156) (lf 116558232961156)) (node (lf 50033081294923) (lf 9150539916047970631720) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 14093639762) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 990899676335603760) (lf 3162443) (lf 3162443))) (node (node (lf 999887088542466190) (lf 927837185984806936) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 102157552558725185994768402) (lf 9150593962542034059310) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 7748515291257270468616) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375485) (lf 127556503011396) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 107214061666350) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 95662612267036) (lf 1466419) (lf 1466419)) (node (lf 53332555767885) (lf 954873077803089992) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105591) (lf 884748) (lf 2105591) (lf 2105591))) (node (node (lf 13892722831) (lf 79168729743376) (lf 13892722831) (lf 13892722831)) (node (lf 1613893) (lf 131949717749788) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 8855401042256591503444) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 8560172046994641551398) (lf 3162407) (lf 3162407))) (node (node (lf 963870385950048390) (lf 79173159321616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 51132458688581) (lf 7822239238048180518958) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211047) (lf 1098953083653816328) (lf 7584211047) (lf 7584211047)) (node (lf 3490135) (lf 884784) (lf 3490135) (lf 3490135))) (node (node (lf 15369314437) (lf 109955995090968) (lf 15369314437) (lf 15369314437)) (node (lf 8929206032956583854226) (lf 8043681236124437119030) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 134149546344456) (lf 8121147479) (lf 8121147479)) (node (lf 878294295977984016) (lf 13556875338) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 11208417415) (lf 131954482479162) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 1080963973643681820) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 954873080487510088) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 801722100888240148) (lf 17248952545) (lf 17248952545))) (node (node (lf 10035244966473436872712) (lf 7822176171160722800656) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 56630151028807) (lf 819747499480105000) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642341) (lf 1117012562677792858) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 127550328537130) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957988797898440714) (lf 1008885489690476560) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12322920488879339913230) (lf 7600959373956556062766) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856913457) (lf 91268592222216) (lf 62129856913457) (lf 62129856913457)) (node (lf 3228003) (lf 134152364916786) (lf 3228003) (lf 3228003))) (node (node (lf 819750800968704134) (lf 1117002666804314136) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 134704470319301) (lf 8265096208204882935862) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 91262283989004) (lf 66528440393833) (lf 66528440393833)) (node (lf 107214597963800) (lf 1099005860212736104) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 110510650499207) (lf 1008919579315667022) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825655849) (lf 1080973869248479260) (lf 3825655849) (lf 3825655849)) (node (lf 1153045214564941984) (lf 1008919572671742028) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227913) (lf 882786898073387028) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 9150368766067990708240) (lf 12013723795) (lf 12013723795)) (node (lf 8486466154191170060422) (lf 8265042157312772997160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 107758515421232) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 828760191729549360) (lf 3506491) (lf 3506491))) (node (node (lf 778273) (lf 136347495137304) (lf 778273) (lf 778273)) (node (lf 15101141137) (lf 9150512897748741242926) (lf 15101141137) (lf 15101141137)) (node (lf 7718199347) (lf 74774038839304) (lf 7718199347) (lf 7718199347)) (node (lf 3457393) (lf 12348915768) (lf 3457393) (lf 3457393))) (node (node (lf 10920940896786848227366) (lf 1008922871206674456) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12618104422856248672278) (lf 954873077803057210) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360888) (lf 111055640854540) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 107214597963804)))) (node (node (node (node (lf 1597575) (lf 963877533915988008) (lf 1597575) (lf 1597575)) (node (lf 11745411214) (lf 92364077334556) (lf 11745411214) (lf 11745411214)) (node (lf 9224371956933029675210) (lf 1008923970718318650) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 107759387836428) (lf 1056891) (lf 1056891))) (node (node (lf 15944059559941) (lf 79169937670160) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515681) (lf 981902372551442460) (lf 1515681) (lf 1515681)) (node (lf 7852630117) (lf 131949717749836) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 1098969576328527910) (lf 3522841) (lf 3522841))) (node (node (lf 14228299908) (lf 7822320286348798918672) (lf 14228299908) (lf 14228299908)) (node (lf 99739700883462732043010058) (lf 963862687556223016) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 884831) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 909835981346619440) (lf 3457357) (lf 3457357))) (node (node (lf 6509830173) (lf 1116988373152940056) (lf 6509830173) (lf 6509830173)) (node (lf 133605092925651) (lf 1116988373421981742) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389566549) (lf 9002893888271801679880) (lf 8389566549) (lf 8389566549)) (node (lf 3473789) (lf 990899677409542212) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 954870335600754742) (lf 13221666949) (lf 13221666949)) (node (lf 16241836211) (lf 981880382318559260) (lf 16241836211) (lf 16241836211)) (node (lf 53332555702301) (lf 1080973869248512072) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023663) (lf 1098999263142838284) (lf 2023663) (lf 2023663))) (node (node (lf 13892968591) (lf 954842291477118992) (lf 13892968591) (lf 13892968591)) (node (lf 97926681079912863791333380) (lf 7379481348182792060968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1008922873085821012) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 120957419880486) (lf 3326247) (lf 3326247))) (node (node (lf 84626873552489231146975240) (lf 8855391997673941401616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 51132458688525) (lf 9150404811357684154414) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194347) (lf 6789068426640514777096) (lf 16175194347) (lf 16175194347)) (node (lf 3490139) (lf 1098999263142838320) (lf 3490139) (lf 3490139))) (node (node (lf 30239724216359) (lf 117653516009496) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045651) (lf 900819989354315830) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 9003056017858387312648) (lf 7986667575) (lf 7986667575)) (node (lf 107212048007184) (lf 1098989367538319434) (lf 107212048007184) (lf 107212048007184)))) (node (node (node (lf 13745036271623) (lf 1008916280780783688) (lf 13745036271623) (lf 13745036271623)) (node (lf 93696104730989123407855638) (lf 5100748828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 8265123239698251857992) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 9932505108) (lf 3187075) (lf 3187075))) (node (node (lf 87970662170760) (lf 9150341744470226436112) (lf 87970662170760) (lf 87970662170760)) (node (lf 98531217821735768226848834) (lf 954855485616898088) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642281) (lf 1117024657305698416) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 1044936275599491114) (lf 3424565) (lf 3424565))) (node (node (lf 15944730714125) (lf 92361661317144) (lf 15944730714125) (lf 15944730714125)) (node (lf 16040714439) (lf 8265042160611307880494) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242032) (lf 801715503818424328) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3211625) (lf 8117450199120411656248) (lf 3211625) (lf 3211625))) (node (node (lf 1035927981531652230) (lf 117653516156952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330671253) (lf 8855401025763917086774) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515448) (lf 909818389160312844) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13086851096))) (node (node (node (lf 110512261111941) (lf 1117009268907638868) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825541145) (lf 116553870311452) (lf 3825541145) (lf 3825541145)) (node (lf 106994141370981130044981282) (lf 981901273039798348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 9002920916466635718676) (lf 3178765) (lf 3178765))) (node (node (lf 14161436819) (lf 7822239221555506102288) (lf 14161436819) (lf 14161436819)) (node (lf 40136939708425) (lf 927833887450169384) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803241) (lf 778288) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195205) (lf 1044932977064558640) (lf 3195205) (lf 3195205))) (node (node (lf 188431) (lf 92362869375000) (lf 188431) (lf 188431)) (node (lf 123159128375440) (lf 8855392014166615818286) (lf 123159128375440) (lf 123159128375440)) (node (lf 16443662515) (lf 7453286321284087955464) (lf 16443662515) (lf 16443662515)) (node (lf 3277173) (lf 1044936275868319800) (lf 3277173) (lf 3277173))) (node (node (lf 101716168335497) (lf 1080981565829988376) (lf 101716168335497) (lf 101716168335497)) (node (lf 1108007568553951430) (lf 1117002666804314170) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410180968632) (lf 7248150540) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 109964249595932)))) (node (node (node (node (lf 873778601320824964) (lf 1080971124227833896) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 26941189333009) (lf 981877083783626780) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956382669815962) (lf 1117012562409111610) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 990902974870536204) (lf 1007735) (lf 1007735))) (node (node (lf 1171471) (lf 981863889643962384) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 1008926169741606940) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 8265123242996786741326) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 8117369124431514189862) (lf 3440925) (lf 3440925))) (node (node (lf 3691175955) (lf 9150485859658302554128) (lf 3691175955) (lf 3691175955)) (node (lf 120410416439435) (lf 9150593959243499175976) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930661) (lf 74770012012552) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457359) (lf 1098987168514752560) (lf 3457359) (lf 3457359))) (node (node (lf 1319057) (lf 100060658843672) (lf 1319057) (lf 1319057)) (node (lf 133604958691475) (lf 1008906378532044854) (lf 133604958691475) (lf 133604958691475)) (node (lf 136355885498596) (lf 111059801817096) (lf 136355885498596) (lf 136355885498596)) (node (lf 3383707) (lf 111063962566726) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 107214598537270) (lf 4764803079) (lf 4764803079)) (node (lf 3825623061) (lf 95665833492508) (lf 3825623061) (lf 3825623061)) (node (lf 68725718556701) (lf 7896134315027861192776) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 747678904822841364) (lf 8658067569) (lf 8658067569))) (node (node (lf 26939175854093) (lf 1080943082922541072) (lf 26939175854093) (lf 26939175854093)) (node (lf 117111478853765) (lf 9150368779262130241576) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 9150593984532266614870) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 1044926380263669798) (lf 3326251) (lf 3326251))) (node (node (lf 10330428900450345598984) (lf 8855401004873196158992) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 59928551661581) (lf 954858784151781422) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 7748299118475156291592) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 107764085456946) (lf 3408225) (lf 3408225))) (node (node (lf 88859811084653856798556166) (lf 136347495383064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045637) (lf 1080963973643862070) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 882786895388639244) (lf 16712130743) (lf 16712130743)) (node (lf 981891930814890000) (lf 1044950569519480914) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 40133852274697) (lf 109959484866595) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107859607) (lf 136347495383068) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 9150593976835685220424) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 1098959680723877908) (lf 3252619) (lf 3252619))) (node (node (lf 3422724115) (lf 7379481334988652527632) (lf 3422724115) (lf 3422724115)) (node (lf 118211393167559) (lf 1080956277062320168) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751456828358694338600) (lf 945830694914506760) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 13288128554) (lf 3408183) (lf 3408183))) (node (node (lf 85837127537679366701088780) (lf 109955994845208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8781650092016033906830) (lf 954858784151928878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 74774038790152) (lf 17248952553) (lf 17248952553)) (node (lf 3342697) (lf 9002902921859335503928) (lf 3342697) (lf 3342697))) (node (node (lf 57727649128487) (lf 136347495530520) (lf 57727649128487) (lf 57727649128487)) (node (lf 990909030104334484) (lf 981884782647132214) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775554793) (lf 1098969576328445964) (lf 136905775554793) (lf 136905775554793)) (lf 117660831105048))) (node (node (node (lf 900812293645844612) (lf 1080987068958376032) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12416639145) (lf 131948912148508) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 116556554731596) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 9932996628) (lf 3408145) (lf 3408145))) (node (node (lf 1946361877) (lf 9150404794865009737744) (lf 1946361877) (lf 1946361877)) (node (lf 13490512069) (lf 1008898681950797864) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063144) (lf 891820484734795844) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 12348489776) (lf 3342661) (lf 3342661))) (node (node (lf 86441664369572614215221262) (lf 1008898681950502936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131956429357200) (lf 8855401021365870575662) (lf 131956429357200) (lf 131956429357200)) (node (lf 16846315699) (lf 7231952413996934955016) (lf 16846315699) (lf 16846315699)) (node (lf 3408249) (lf 9002902928456405270596) (lf 3408249) (lf 3408249))) (node (node (lf 15637749897) (lf 1117012562409111576) (lf 15637749897) (lf 15637749897)) (node (lf 9076798001593970114710) (lf 123151745384506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 882806686598234124) (lf 8389615675) (lf 8389615675)) (lf 123151745048604))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087244316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 1117024657037197336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733439179) (lf 1080977167783411770) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 101162317971468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5033271307) (lf 136352529088632) (lf 5033271307) (lf 5033271307)) (node (lf 67623924883483) (lf 1117005965339246620) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925315) (lf 1080983764853276748) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 882796790993518630) (lf 3195157) (lf 3195157))) (node (node (lf 5704491029) (lf 963849490866323472) (lf 5704491029) (lf 5704491029)) (node (lf 15638012041) (lf 7896161319033439420456) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 13288333382) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 909834881834975280) (lf 3342663) (lf 3342663))) (node (node (lf 1269903) (lf 95661404307480) (lf 1269903) (lf 1269903)) (node (lf 50033618214931) (lf 9150566940944269787182) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131123) (lf 828737105475076104) (lf 8121131123) (lf 8121131123)) (node (lf 3539321) (lf 9002920942854914785348) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409392645) (lf 1008913530592428078) (lf 1409392645) (lf 1409392645)) (node (lf 1369155862660497448) (lf 819750793317302300) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 68725718605901) (lf 1117024657037197370) (lf 68725718605901) (lf 68725718605901)) (node (lf 909407) (lf 1098993765584617484) (lf 909407) (lf 909407))) (node (node (lf 9731956875) (lf 756683904920027152) (lf 9731956875) (lf 9731956875)) (node (lf 1630403) (lf 1117015860944044060) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1080977168588996686) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 9002839861568947552294) (lf 3408159) (lf 3408159))) (node (node (lf 12282159239) (lf 1008885487811264528) (lf 12282159239) (lf 12282159239)) (node (lf 1053955576127045770) (lf 819750793585803310) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788191944845590604) (lf 990866690986311688) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359063) (lf 1098993765584617520) (lf 3359063) (lf 3359063))) (node (node (lf 417827) (lf 1080963973643681816) (lf 417827) (lf 417827)) (node (lf 8929206034056162730178) (lf 7600959378354602573878) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 120955406614536) (lf 2023543) (lf 2023543)) (node (lf 3539327) (lf 9003056051943247773766) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13355786375) (lf 117660831105082) (lf 13355786375) (lf 13355786375)) (node (lf 1387172460663029780) (lf 963870381587218460) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 15034196186) (lf 8265096218100487585864) (lf 15034196186) (lf 15034196186)) (node (lf 17249018097) (lf 91269397528596) (lf 17249018097) (lf 17249018097))) (node (node (lf 10035172900632860393480) (lf 7379454313390888255504) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1026937276495052932) (lf 8264961092519480180776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243881) (lf 9150593986731289870426) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178801) (lf 108856349163562) (lf 3178801) (lf 3178801))) (node (node (lf 3959660571) (lf 981863891926204432) (lf 3959660571) (lf 3959660571)) (node (lf 61028197556295) (lf 1116988373153038382) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 747672308155727880) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539297) (lf 120958225186866) (lf 3539297) (lf 3539297))) (node (node (lf 127005875314855) (lf 963880277192015896) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510330785989) (lf 9150512902146787754038) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577650871) (lf 1044916484389896204) (lf 16577650871) (lf 16577650871)) (node (lf 13086457880) (lf 134155988795496) (lf 13086457880) (lf 13086457880)))) (node (node (node (lf 79791760605869320014209030) (lf 131954482479180) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1107986675685179542) (lf 963880277192015900) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1585337444088922144) (lf 954876376337989708) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3350935) (lf 8117396136133673811988) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 8043564121643404345360) (lf 10403094675) (lf 10403094675)) (node (lf 8486466157489772093634) (lf 7822320299542938452008) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 828743701672427540) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 16375513130) (lf 3391803) (lf 3391803))) (node (node (lf 270363) (lf 119852807454744) (lf 270363) (lf 270363)) (node (lf 15101190289) (lf 95665833738286) (lf 15101190289) (lf 15101190289)) (node (lf 7986896979) (lf 9127198728) (lf 7986896979) (lf 7986896979)) (node (lf 3285391) (lf 8560235107285029503032) (lf 3285391) (lf 3285391))) (node (node (lf 57728186064937) (lf 1117005965339246616) (lf 57728186064937) (lf 57728186064937)) (node (lf 1761367) (lf 1080963974449463350) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 101158828245004) (lf 136905641238713) (lf 136905641238713)) (lf 13087244312)))) (node (node (node (node (lf 1597573) (lf 900812289283219496) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 819747494782369820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510733373595) (lf 1080980466318344250) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227553884) (lf 13153894412) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13624369291) (lf 819734300642705424) (lf 13624369291) (lf 13624369291)) (node (lf 516155) (lf 1080980466318344220) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1117015860944044108) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 11140464678) (lf 3424537) (lf 3424537))) (node (node (lf 14228299922) (lf 79173159174160) (lf 14228299922) (lf 14228299922)) (node (lf 43435877294091) (lf 954855488301465640) (lf 43435877294091) (lf 43435877294091)) (node (lf 7449960491) (lf 14764728412) (lf 7449960491) (lf 7449960491)) (node (lf 3195211) (lf 1044942872669356080) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 954858784151683096) (lf 1318945) (lf 1318945)) (node (lf 102158438002440724053245970) (lf 1008901982364893230) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389599349) (lf 107761266884616) (lf 8389599349) (lf 8389599349)) (node (lf 3391869) (lf 13154222148) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122437) (lf 107214597996598) (lf 1122437) (lf 1122437)) (node (lf 3959873587) (lf 927837185984806940) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057749) (lf 963880277192048712) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 16375513100) (lf 2105583) (lf 2105583))) (node (node (lf 11745222795) (lf 900799095143366672) (lf 11745222795) (lf 11745222795)) (node (lf 46734412161093) (lf 136347764326428) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 9150548947436481200212) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 108862791794726) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 9150512881256066826256) (lf 13745439023113) (lf 13745439023113)) (node (lf 59928551710789) (lf 7896026214343152943150) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 6124985639985762959368) (lf 7584211023) (lf 7584211023)) (node (lf 3539287) (lf 16375513136) (lf 3539287) (lf 3539287))) (node (node (lf 1876101) (lf 5100748824) (lf 1876101) (lf 1876101)) (node (lf 8929206034056095482002) (lf 8265042165009354391606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 990866692060708872) (lf 8121147447) (lf 8121147447)) (node (lf 878301992559493136) (lf 134153975529546) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 13355901063) (lf 136352529055802) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 1116992771199516700) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 8855401035659521736776) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 828743699055116308) (lf 2105585) (lf 2105585))) (node (node (lf 10035244966473436856328) (lf 8043537100045640073232) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 43435608825863) (lf 900812289283145768) (lf 43435608825863) (lf 43435608825863)) (node (lf 66527500738633) (lf 9150666047623862812768) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326257) (lf 134148203610154) (lf 3326257) (lf 3326257))) (node (node (lf 14698111123) (lf 9150666003643397701648) (lf 14698111123) (lf 14698111123)) (node (lf 13893198023) (lf 7822320302841473335342) (lf 13893198023) (lf 13893198023)) (node (lf 62129722695729) (lf 747672312182259720) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309923) (lf 1044932977333436466) (lf 3309923) (lf 3309923))) (node (node (lf 1035927981531660455) (lf 109959484866584) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117112149942421) (lf 8855392018564662329398) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 801731996492808204) (lf 66528306077753) (lf 66528306077753)) (lf 13086703640))) (node (node (node (lf 110512261111943) (lf 1080977173353726030) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825655833) (lf 1117002666804314140) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 1117005965339246668) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 108861583835156) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 783705508321542160) (lf 14161207443) (lf 14161207443)) (node (lf 8486466157489704943750) (lf 8855337967672552390696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 111057050353712) (lf 136904835899593) (lf 136904835899593)) (node (lf 3350935) (lf 882803388063301680) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 8321728536) (lf 221207) (lf 221207)) (node (lf 16174882961) (lf 927837189072076846) (lf 16174882961) (lf 16174882961)) (node (lf 16577896691) (lf 1098953083654111240) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 134152767569976) (lf 3482023) (lf 3482023))) (node (node (lf 12416524455) (lf 1080980466318344216) (lf 12416524455) (lf 12416524455)) (node (lf 12618104422856248573974) (lf 981894675969933370) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315284664) (lf 393228) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 3892600860)))) (node (node (node (node (lf 1204363) (lf 1008913530189774888) (lf 1204363) (lf 1204363)) (node (lf 15973343398) (lf 927833887449874460) (lf 15973343398) (lf 15973343398)) (node (lf 8191345281055680184474) (lf 1080981565829988410) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 1098986069003108364) (lf 1056887) (lf 1056887))) (node (node (lf 42333143965709) (lf 927820693310210064) (lf 42333143965709) (lf 42333143965709)) (node (lf 2105529) (lf 1008923970718318620) (lf 2105529) (lf 2105529)) (node (lf 7315693637) (lf 136347764326476) (lf 7315693637) (lf 7315693637)) (node (lf 3244315) (lf 6789203551122010554406) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 8043681215233716191248) (lf 1237015) (lf 1237015)) (node (lf 99740291179273090748661770) (lf 8855419032465845207080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 1826924) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 945864778902454320) (lf 3359055) (lf 3359055))) (node (node (lf 2214797329) (lf 95665833492504) (lf 2214797329) (lf 2214797329)) (node (lf 118211795902611) (lf 900819985864540214) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582389332) (lf 108860778528776) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3506557) (lf 1044942872938086468) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1613957) (lf 963877534855512118) (lf 1613957) (lf 1613957)) (node (lf 133053122240658) (lf 1008901980485435420) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725987057693) (lf 1117002666804346952) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 127550597431308) (lf 1958111) (lf 1958111))) (node (node (lf 7600842263877932630150) (lf 963849490866077712) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97926681115941660810297348) (lf 783718699239850024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 9150666041026793046100) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 127554489745446) (lf 3424553) (lf 3424553))) (node (node (lf 10330320810210796666888) (lf 9150539902853831098384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 59928551710733) (lf 819750798014988334) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 7231790284410349322248) (lf 16175194343) (lf 16175194343)) (node (lf 3277149) (lf 127550597431344) (lf 3277149) (lf 3277149))) (node (node (lf 30239321546759) (lf 119852807700504) (lf 30239321546759) (lf 30239321546759)) (node (lf 64327135158341) (lf 954863182198439990) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 1098953083654602760) (lf 16712130803) (lf 16712130803)) (node (lf 927848735286345744) (lf 127557442535506) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 13745036271621) (lf 1080973869248479267) (lf 13745036271621) (lf 13745036271621)) (node (lf 93696104730989123407757334) (lf 113254932627484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 8855419050058031251528) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 990873288056373268) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 756683910557270032) (lf 1204243) (lf 1204243)) (node (lf 98530627489893313900199942) (lf 963862685005856808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129453998121) (lf 666607518017028104) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506485) (lf 1098979471933243434) (lf 3506485) (lf 3506485))) (node (node (lf 18143888187405) (lf 95660598853656) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893165199) (lf 9150485876150976970798) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323209264) (lf 828737101985300488) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3228009) (lf 8560172056890246201400) (lf 3228009) (lf 3228009))) (node (node (lf 1384489) (lf 119852807847960) (lf 1384489) (lf 1384489)) (node (lf 134705007206549) (lf 963870384137617462) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872496543863466164280) (lf 11140382732) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 113262784528408))) (node (node (node (lf 110512261177481) (lf 116561319788628) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639529) (lf 117653516156956) (lf 8120639529) (lf 8120639529)) (node (lf 1892581) (lf 1008922871206674508) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 115458653700116) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 7896026197850478526480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729259986953) (lf 954855485617045544) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 127550328660016) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227973) (lf 97863783039024) (lf 3227973) (lf 3227973))) (node (node (lf 778263) (lf 900812289282998296) (lf 778263) (lf 778263)) (node (lf 131955221397648) (lf 9150539919346505515054) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880275) (lf 7748434226463977652232) (lf 16577880275) (lf 16577880275)) (node (lf 3309941) (lf 9003056044246666379320) (lf 3309941) (lf 3309941))) (node (node (lf 128105521160359) (lf 1117010363385823256) (lf 128105521160359) (lf 128105521160359)) (node (lf 999917328870719638) (lf 109959484866618) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 134148203610124) (lf 2056315) (lf 2056315)) (lf 13086851100)))) (node (node (node (node (lf 1089541) (lf 1116999921246863400) (lf 1089541) (lf 1089541)) (node (lf 62125695688745) (lf 1008898681950502940) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810525) (lf 119855089664058) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 111057922768908) (lf 1007727) (lf 1007727))) (node (node (lf 1140973575) (lf 1008885487810838544) (lf 1140973575) (lf 1140973575)) (node (lf 581699) (lf 1080983764853276700) (lf 581699) (lf 581699)) (node (lf 1908965) (lf 981897976786665550) (lf 1908965) (lf 1908965)) (node (lf 3473693) (lf 801732000385220646) (lf 3473693) (lf 3473693))) (node (node (lf 3691175943) (lf 900799098633388048) (lf 3691175943) (lf 3691175943)) (node (lf 129206509461643) (lf 1008898683830009896) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722662989) (lf 801715503818178568) (lf 62129722662989) (lf 62129722662989)) (node (lf 3490127) (lf 13556596784) (lf 3490127) (lf 3490127))) (node (node (lf 15100813457) (lf 927841584031383576) (lf 15100813457) (lf 15100813457)) (node (lf 133605361377491) (lf 1080963973643714614) (lf 133605361377491) (lf 133605361377491)) (node (lf 136355885498580) (lf 909801898767892488) (lf 136355885498580) (lf 136355885498580)) (node (lf 3408255) (lf 120959567364166) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4765048839) (lf 109964249595962) (lf 4765048839) (lf 4765048839)) (node (lf 7852204083) (lf 900819985864507420) (lf 7852204083) (lf 7852204083)) (node (lf 68725718491165) (lf 8043708267617806041160) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067553) (lf 747678905225494548) (lf 8658067553) (lf 8658067553))) (node (node (lf 26939175854089) (lf 1116971880478375952) (lf 26939175854089) (lf 26939175854089)) (node (lf 1026937276696404162) (lf 783718702461075496) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 1008923972597448790) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 9003056034351061729318) (lf 3359023) (lf 3359023))) (node (node (lf 10330428900450345582600) (lf 9150548910053085855760) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 59929625468941) (lf 963865983540740142) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 81372987424776) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 882803390747803698) (lf 3440993) (lf 3440993))) (node (node (lf 88859811120682653817520134) (lf 8321974296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995510293) (lf 1116992771199696950) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 909808493555515404) (lf 16577880279) (lf 16577880279)) (node (lf 1008913528579162128) (lf 127558113624156) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 40134926016521) (lf 109959484866627) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802102669479) (lf 8321974300) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922204) (lf 1008916276016054344) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3285391) (lf 7305712375291212873748) (lf 3285391) (lf 3285391))) (node (node (lf 5570207763) (lf 783705505100316688) (lf 5570207763) (lf 5570207763)) (node (lf 113812943986823) (lf 1116985074618155048) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205487591464) (lf 9127583752) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 13556596778) (lf 3424567) (lf 3424567))) (node (node (lf 10478164982626875818004) (lf 5100503064) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15101190345) (lf 981880382318805038) (lf 15101190345) (lf 15101190345)) (node (lf 140753663541480) (lf 801715503818473480) (lf 140753663541480) (lf 140753663541480)) (node (lf 3178861) (lf 111063023042616) (lf 3178861) (lf 3178861))) (node (node (lf 31338833174537) (lf 8322121752) (lf 31338833174537) (lf 31338833174537)) (node (lf 1098999269653364884) (lf 8855446061760190873654) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554745) (lf 344076) (lf 136905775554745) (lf 136905775554745)) (lf 131954482479128))) (node (node (node (lf 900812294115631238) (lf 1117015865977405536) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16711622839) (lf 136347495530524) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 1008923970718318668) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 134150351650836) (lf 3440913) (lf 3440913))) (node (node (lf 46731190542357) (lf 819734305340571664) (lf 46731190542357) (lf 46731190542357)) (node (lf 15638012103) (lf 1080956277062467624) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 13154115652) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162439) (lf 990893079265738800) (lf 3162439) (lf 3162439))) (node (node (lf 1319067) (lf 1080956277062172696) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 9150548926545760272430) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 7453313342881852227592) (lf 16309182643) (lf 16309182643)) (node (lf 3424633) (lf 111063828348996) (lf 3424633) (lf 3424633))) (node (node (lf 1044936279962468488) (lf 119855089664024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794139) (lf 131948912148538) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 909828284765110284) (lf 8255135803) (lf 8255135803)) (lf 123151745310748))))) (node (node (node (node (node (lf 1106053) (lf 878297596123529256) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 131949717749784) (lf 1433647) (lf 1433647)) (node (lf 138003542139091) (lf 1117005965339246650) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 1098979471933243404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5033385995) (lf 79166716444688) (lf 5033385995) (lf 5033385995)) (node (lf 11585104751532957909034) (lf 113258019799068) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990851) (lf 1117012562409111628) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 891803990382477350) (lf 3277077) (lf 3277077))) (node (node (lf 83418980732527781374738436) (lf 1008885487811117072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1044945627757707400) (lf 8265096200508301541416) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255283307) (lf 13556768842) (lf 8255283307) (lf 8255283307)) (node (lf 3424585) (lf 945863679390810160) (lf 3424585) (lf 3424585))) (node (node (lf 1826971) (lf 900815587817930776) (lf 1826971) (lf 1826971)) (node (lf 63227757748243) (lf 981880384600621102) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389566579) (lf 7305793433487435923464) (lf 8389566579) (lf 8389566579)) (node (lf 3187075) (lf 115461874925636) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 1080959575597105187) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795094032) (lf 95661404307484) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398229021) (lf 131949717749818) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 14764703756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731956871) (lf 783705503086903312) (lf 9731956871) (lf 9731956871)) (node (lf 1663171) (lf 123153624596508) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1117005965608026190) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 7453367402570055188518) (lf 3440927) (lf 3440927))) (node (node (lf 14429642887) (lf 1080943082922934288) (lf 14429642887) (lf 14429642887)) (node (lf 1053962173196812426) (lf 7379517380278345973806) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 1044909887320064008) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 14764703792) (lf 3424599) (lf 3424599))) (node (node (lf 1384581) (lf 1116992771199516696) (lf 1384581) (lf 1384581)) (node (lf 8043744303020015894674) (lf 7822320307239519846454) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147507) (lf 127552476479496) (lf 8121147507) (lf 8121147507)) (node (lf 107212047581200) (lf 115462277578826) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 11208351879) (lf 119859854393402) (lf 11208351879) (lf 11208351879)) (node (lf 169332575764500) (lf 981884780365135900) (lf 169332575764500) (lf 169332575764500)) (node (lf 14832845012) (lf 8855392028460266979400) (lf 14832845012) (lf 14832845012)) (node (lf 17249018081) (lf 81367082024980) (lf 17249018081) (lf 17249018081))) (node (node (lf 10035244958226898321416) (lf 756683907336044560) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1630279) (lf 8855256902879259574312) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 1008926171620704346) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211569) (lf 393258) (lf 3211569) (lf 3211569))) (node (node (lf 6107144219) (lf 8855446040869469945872) (lf 6107144219) (lf 6107144219)) (node (lf 43435743043599) (lf 95665833590830) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 6567788562548890320904) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 127555295051826) (lf 3162467) (lf 3162467))) (node (node (lf 100617059360903) (lf 1008916274136809496) (lf 100617059360903) (lf 100617059360903)) (node (lf 134705007206611) (lf 927841587118587958) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 81371108376588) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 107213658325016) (lf 16375513196) (lf 107213658325016) (lf 107213658325016)))) (node (node (node (lf 79791760605869320014209028) (lf 136352529055820) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1107986125593821334) (lf 981894675969933340) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821469) (lf 963883575726948428) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 7453367392674450538516) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 8264925050528321617936) (lf 12013707411) (lf 12013707411)) (node (lf 7896134315035445444742) (lf 7896107275837910876200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915945) (lf 9932890132) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 127550597431338) (lf 3440955) (lf 3440955))) (node (node (lf 270359) (lf 123151744991256) (lf 270359) (lf 270359)) (node (lf 16174932113) (lf 7822347324439237607470) (lf 16174932113) (lf 16174932113)) (node (lf 7986896947) (lf 990866690986606600) (lf 7986896947) (lf 7986896947)) (node (lf 3408241) (lf 120958627840056) (lf 3408241) (lf 3408241))) (node (node (lf 57727649128457) (lf 113258019799064) (lf 57727649128457) (lf 57727649128457)) (node (lf 65426781003847) (lf 1116992771468492854) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 107756703318028) (lf 141303956185273) (lf 141303956185273)) (lf 107213658325020)))) (node (node (node (node (lf 1138823) (lf 107213658619944) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122137102) (lf 92362869375004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003407855819) (lf 1117009263874179130) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020088513050675347548) (lf 990899676335603724) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 111061010333835) (lf 79168729710608) (lf 111061010333835) (lf 111061010333835)) (node (lf 516151) (lf 1117009263874179100) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 123153624596556) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 990883183661023270) (lf 3473689) (lf 3473689))) (node (node (lf 116558232961156) (lf 900799095412162576) (lf 116558232961156) (lf 116558232961156)) (node (lf 58829979639883) (lf 8265105207707556298792) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255266891) (lf 14967079004) (lf 8255266891) (lf 8255266891)) (node (lf 3293515) (lf 107759387836464) (lf 3293515) (lf 3293515))) (node (node (lf 2214830105) (lf 1008901980485435416) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020455122562727954) (lf 9150666020136072118318) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131109) (lf 8560172030501967134728) (lf 8121131109) (lf 8121131109)) (node (lf 3416479) (lf 134153572876356) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 900827140072210486) (lf 13221568645) (lf 13221568645)) (node (lf 133602945163411) (lf 954858784151683100) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555767837) (lf 981894675969966152) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 1044956066809085964) (lf 2056439) (lf 2056439))) (node (node (lf 13892706443) (lf 79169937702928) (lf 13892706443) (lf 13892706443)) (node (lf 97926681115943860034904130) (lf 6715398561528040243240) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 8855446078252865290324) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 111061815083046) (lf 3227943) (lf 3227943))) (node (node (lf 31337759301641) (lf 927820696397660176) (lf 31337759301641) (lf 31337759301641)) (node (lf 42336231399437) (lf 8043600166933097791534) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 666607514460258312) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 1044956066809086000) (lf 3359067) (lf 3359067))) (node (node (lf 15302197380) (lf 113254932627480) (lf 15302197380) (lf 15302197380)) (node (lf 1744981) (lf 8855337975369133785142) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 9003001974662858768392) (lf 7986896951) (lf 7986896951)) (node (lf 107212047859728) (lf 990902975944425546) (lf 107212047859728) (lf 107212047859728)))) (node (node (node (lf 13356032135) (lf 13087244346) (lf 13356032135) (lf 13356032135)) (node (lf 93694038668630720082395158) (lf 100063880069148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 9150548940839411433544) (lf 778327) (lf 778327)) (node (lf 2105569) (lf 882786895388868628) (lf 2105569) (lf 2105569))) (node (node (lf 9731956873) (lf 8264898028930557345808) (lf 9731956873) (lf 9731956873)) (node (lf 56630687948871) (lf 92364077482024) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 1080987064193646688) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375413) (lf 11945787434) (lf 3375413) (lf 3375413))) (node (node (lf 14698111115) (lf 1080943083728535568) (lf 14698111115) (lf 14698111115)) (node (lf 16040714443) (lf 7896107279136445759534) (lf 16040714443) (lf 16040714443)) (node (lf 13577380161132323242088) (lf 9002758780282980319240) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342691) (lf 7453367412465659838520) (lf 3342691) (lf 3342691))) (node (node (lf 1035923583082487942) (lf 113254932774936) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134704470319253) (lf 954863184882860086) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515496) (lf 828753594659684364) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 109964249595928))) (node (node (node (lf 92918464454789) (lf 1117005970372755534) (lf 92918464454789) (lf 92918464454789)) (node (lf 8120639543) (lf 109959484866588) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 113258019799116) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 111060607123476) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 7379517363785671557136) (lf 12013756563) (lf 12013756563)) (node (lf 1646665) (lf 9150485872852442087464) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 115455096930352) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 945853783786012720) (lf 3547567) (lf 3547567))) (node (node (lf 221199) (lf 783718697226534936) (lf 221199) (lf 221199)) (node (lf 16175079569) (lf 7896161322331974303790) (lf 16175079569) (lf 16175079569)) (node (lf 16846332147) (lf 7231925392399170682888) (lf 16846332147) (lf 16846332147)) (node (lf 3506545) (lf 8560280143281303289912) (lf 3506545) (lf 3506545))) (node (node (lf 11342766217) (lf 1117009263874179096) (lf 11342766217) (lf 11342766217)) (node (lf 135804116164807) (lf 1008916274136809530) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521933496) (lf 120952453464076) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 4496769052)))) (node (node (node (node (lf 1597579) (lf 1080956277062172707) (lf 1597579) (lf 1597579)) (node (lf 15973343374) (lf 954855485616750620) (lf 15973343374) (lf 15973343374)) (node (lf 9224371956933029675162) (lf 1008926169741606970) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 13288128524) (lf 1056879) (lf 1056879))) (node (node (lf 9887797105876965343236) (lf 954842291477086224) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 17181376672) (lf 1080981565829988380) (lf 17181376672) (lf 17181376672)) (node (lf 7852564549) (lf 8855392031758801862734) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 7453286337776762372134) (lf 3375389) (lf 3375389))) (node (node (lf 3691192343) (lf 8265042144118633463824) (lf 3691192343) (lf 3691192343)) (node (lf 99740291233316286277107722) (lf 981877086065737768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 137454927306954) (lf 16375513183) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408207) (lf 13288128560) (lf 3408207) (lf 3408207))) (node (node (lf 6509830169) (lf 100059450884120) (lf 6509830169) (lf 6509830169)) (node (lf 133605361361107) (lf 100060658876470) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 891787500258377736) (lf 136905641320661) (lf 136905641320661)) (node (lf 3539325) (lf 9003056050843736145988) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1543577607) (lf 1080971125167358006) (lf 1543577607) (lf 1543577607)) (node (lf 16241811602) (lf 1080959575597105180) (lf 16241811602) (lf 16241811602)) (node (lf 68725718556749) (lf 109959484899400) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153058960071049438) (lf 1099005860212703244) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1187857) (lf 981863889643995152) (lf 1187857) (lf 1187857)) (node (lf 97926681115943859833552900) (lf 7822203205952626606120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1080980467123880020) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 11140956198) (lf 3162411) (lf 3162411))) (node (node (lf 10330428900450345598996) (lf 954842294161932304) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 59929625468997) (lf 900815587818029102) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 7305577260705321746440) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 1099005860212703280) (lf 3318163) (lf 3318163))) (node (node (lf 56628540153895) (lf 123151745237016) (lf 56628540153895) (lf 56628540153895)) (node (lf 46734814781461) (lf 981884780365316150) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 747678904554258444) (lf 16712130791) (lf 16712130791)) (node (lf 954870333050617872) (lf 14093746258) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 22541129293829) (lf 1080973874818842696) (lf 22541129293829) (lf 22541129293829)) (node (lf 101717107957927) (lf 116553870163996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 9150566955237920948296) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 1044916484390125588) (lf 3219847) (lf 3219847))) (node (node (lf 1543675923) (lf 6715398548333900709904) (lf 1543675923) (lf 1543675923)) (node (lf 98531217785703672605851654) (lf 981877083783774248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 882780300131205128) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522869) (lf 13153894442) (lf 3522869) (lf 3522869))) (node (node (lf 51129237020685) (lf 100059182235672) (lf 51129237020685) (lf 51129237020685)) (node (lf 16040714383) (lf 900815591307804718) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132188991536) (lf 882780298319052808) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3260777) (lf 882806689282687032) (lf 3260777) (lf 3260777))) (node (node (lf 31339370061863) (lf 123151745384472) (lf 31339370061863) (lf 31339370061863)) (node (lf 134704470204565) (lf 8265123229802647207990) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259417144) (lf 990883183660941324) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 116553869975576))) (node (node (node (lf 756683911430455428) (lf 1080981571400237142) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8120639513) (lf 119852807847964) (lf 8120639513) (lf 8120639513)) (node (lf 1925349) (lf 1080980466318344268) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 120956211920916) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 8043600150440423374864) (lf 1220629) (lf 1220629)) (node (lf 57729259970569) (lf 963862685006004264) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 134148203995184) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260741) (lf 882806686598234160) (lf 3260741) (lf 3260741))) (node (node (lf 516111) (lf 92364077334552) (lf 516111) (lf 516111)) (node (lf 131956429406352) (lf 954858786836348974) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880243) (lf 97865662087176) (lf 16577880243) (lf 16577880243)) (node (lf 3252619) (lf 7453376426261984362564) (lf 3252619) (lf 3252619))) (node (node (lf 12416524425) (lf 117656066375704) (lf 12416524425) (lf 12416524425)) (node (lf 1108007568553951382) (lf 116553870311482) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615731) (lf 882803388063301644) (lf 8389615731) (lf 8389615731)) (lf 116561319460892)))) (node (node (node (node (lf 872488965) (lf 107213659013160) (lf 872488965) (lf 872488965)) (node (lf 62125695688721) (lf 1080956277062172700) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555817037) (lf 1080987063388209210) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007711) (lf 1098989367538040844) (lf 1007711) (lf 1007711))) (node (node (lf 3154255887) (lf 1080943082922508304) (lf 3154255887) (lf 3154255887)) (node (lf 614467) (lf 1117012562409111580) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 9150593980134220103758) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 7453313359374526644262) (lf 3490077) (lf 3490077))) (node (node (lf 5838921751) (lf 954842291477512208) (lf 5838921751) (lf 5838921751)) (node (lf 129207314768011) (lf 9150666016837537234984) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930637) (lf 882780298318807048) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162451) (lf 990902974870536240) (lf 3162451) (lf 3162451))) (node (node (lf 1843361) (lf 954863182198259736) (lf 1843361) (lf 1843361)) (node (lf 120410953375891) (lf 1116992771199549494) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004498644) (lf 9002920909869565952008) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3441023) (lf 127556637229126) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9597689991) (lf 13086851130) (lf 9597689991) (lf 9597689991)) (node (lf 7852154901) (lf 100060658843676) (lf 7852154901) (lf 7852154901)) (node (lf 105181121531399715726983244) (lf 8855365006862502707272) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658034801) (lf 6789149498030877360148) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143082815497) (lf 79173158928400) (lf 18143082815497) (lf 18143082815497)) (node (lf 954873085387358340) (lf 7379517376979811090472) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 9150666042126304673878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440943) (lf 97859890708522) (lf 3440943) (lf 3440943))) (node (node (lf 1269787) (lf 963849493416689680) (lf 1269787) (lf 1269787)) (node (lf 12249124504285601153036) (lf 981880382318657582) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911055) (lf 8117233999950018412552) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 108863597101106) (lf 3473761) (lf 3473761))) (node (node (lf 100617059377319) (lf 109956263641112) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045589) (lf 100063880249398) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 945837291111350284) (lf 16577880247) (lf 16577880247)) (node (lf 1080971122617221136) (lf 14764834908) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 40134926082057) (lf 109964250021960) (lf 40134926082057) (lf 40134926082057)) (node (lf 828762948696850582) (lf 109956263641116) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585320401457348640) (lf 9150666034429723279432) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293443) (lf 97866467393556) (lf 3293443) (lf 3293443))) (node (node (lf 5570256915) (lf 7600842263873569800208) (lf 5570256915) (lf 5570256915)) (node (lf 127008023060679) (lf 92367298707496) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 1044909887320743944) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506487) (lf 14764703786) (lf 3506487) (lf 3506487))) (node (node (lf 10478164982626875817996) (lf 113254932381720) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16174932169) (lf 1008901980485681198) (lf 16174932169) (lf 16174932169)) (node (lf 1990771) (lf 828737101985349640) (lf 1990771) (lf 1990771)) (node (lf 3195245) (lf 8117477220718175928376) (lf 3195245) (lf 3195245))) (node (node (lf 57728185999399) (lf 954876376337989656) (lf 57728185999399) (lf 57728185999399)) (node (lf 1098995421161226388) (lf 9150593966940080570422) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775456441) (lf 120952453414924) (lf 136905775456441) (lf 136905775456441)) (lf 136352529055768))) (node (node (node (lf 900812294115631236) (lf 123158389555296) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 136901614297257) (lf 8322121756) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 1080981565829988428) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 9003001981259928535060) (lf 3457297) (lf 3457297))) (node (node (lf 1677893637) (lf 900799095143612432) (lf 1677893637) (lf 1677893637)) (node (lf 13490512009) (lf 1116985074618302504) (lf 13490512009) (lf 13490512009)) (node (lf 9150634525732254580904) (lf 990899676537126980) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211591) (lf 1044936275599491120) (lf 3211591) (lf 3211591))) (node (node (lf 1319063) (lf 1116985074618007576) (lf 1319063) (lf 1319063)) (node (lf 63228026200147) (lf 963865986091106350) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 101164197019656) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3449251) (lf 8117477227315245695044) (lf 3449251) (lf 3449251))) (node (node (lf 32438747488267) (lf 1080987063388209176) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133398278219) (lf 136347495530554) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 12348489740) (lf 16846315739) (lf 16846315739)) (lf 123158389325852))))))
set_option maxRecDepth 524288 in
private def p29329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423615482a307bd422e22b85c105be0fe21d4c0f3075142264e580591235421e8438aa5085629f2843c42f08723232842c307069a0bb2841c9db012a2282840c02d008601da83fc50b010611cc101874f0d771bb435d507d806a0b1283dc0e9075541de83a9076a0f3004403b50778086074283ac4bb096e18da839c3b71b1941c615480e9075141be15483a8a0db129401d84db00c61d663ac866f8e6e19ba2b3c4b3039912a604f820e849b12a42b3824d08e606f4332874ea0d718e42c6860aa0d3124426d5067842a41962a0853d09110ac614d82b0a0c7068c0418204a0c30c1c1a982ec9c37386c7c582f51ef1386e17b82f31f3d384e6ff81311b81383e32782969c1338247098e0f065a38c2709ce091c360cac709505f85ee124415a4e1d83da098c0e94e1b8662382670e8e1b066e382282ec70d0ce5416e0188108a0b318bc31485f0a0af18ec305505586660cbc7c95053804e413a828c59d0ae20f6a827c495056d413619d84950a160a6c0d18083004e081480c82b68df31cdc37c504b894600d40d750498942166a823c337067234a2822c47d08fe180a7e9c4bd1fa5410e082815ca08314bc148821f013e083281fc44b0c86118a2f3c5df0bce18da81ec089040540ee01881aea06b03cc1d64253851e094a817c5f30de540a601182b2a04f0a9402480b305d908be00d8fd7045e098a35ec79b0d79409639d90218f1e1a6280ec5130a894056324827d052d404e28a83210bfe1222807c16f019140360a384029edb14bc10e85548e831d0c3a04f398bfa05241444761835e00d401883e28ea713942f446b7833e0a5a11ac57d01e608d2334c0a90cb7066c069465788e640d42924653895600f416c45f38f1219a22f7c5091eb9122e80686b71afe403c24545218be618ac2f7448b9ed612847b686b71afe128c7a882f71e72194c7ae832d0a120a7c24582b30de6195c3a986f50cb61d84809848b09be16342904f39804640ba329cf3908f611dc329829d1eb20d3419246538ca640ba807c1e71df51bf6392879b0d11194e2508f6d1e721adc6bf82f7201e1bc432986fd08f611dc814500f891611ec23b82b507760ed481283269e731adc6bf84a11eda122c00a8dff003e128c7a8829b05ee3ce480782b5203a40547b34f399ed61bd432d86750de2194c3a386fd0d6e35fc2518f5105ee0a6c6ff801f1da2020400a84a11eda40ac28590171e72409c81050398c0a0cf4292470b9fd61bc235bc4a11eda1c2c2b18f390d6e005480b470b8e163daa80ec3391bfd405623d8479075e0ed480e470b8d6e02042508f6d0916128c7a8829b20561c2c80786f10dea194c32d87470cea3b446ff81a30a16009c04b8473016e129480a82ff1eb1403e14d82af075e403a81bc473206b1d743c387469ec7142429146b78d6e12847b6847b005a3dac00d901309463d447b5848b1bfe0cec0138f630dea196c3b085230a163b427b1c29b20120adc73183b501d23d8a80fc50b0a451ade35b84a3203e3d4235bced100863a842518f511ed601147ac82f103420a74245850b0d6d40ce159852520631bd4816c7770ec11ade6ff833b01060acc37886530d6e40b4101502f89463d42816c2091df5406680c86b68e170bbc385502b867637fa814c325204f0d0c1a68f59094a00ec16b50259ece10147b1502184560694245847b08ea158c23984a5094e3d64750804f05da40840e890238b8a04a4131502183de35fc77d80c1012d405e23c82368e171c2c80b8f5c8e171c2c806c49d1ed11c2e80f900d0de2194c385829b08ea020400b800f05e23d641748343062a1444768501f804e37fa806d00d09423db2806c29b09160adc1d7900ca03b3d8c20283aaa0371c2c80cc7870de1405624e8f6909463d4423a8017001e40541788f5905d20d3400484a31ea20a6c2508f6d002a3d7480c82b720120ebc0888e62a02b3dac28584a31ea20a6c24e8f6905661bd432d87612029406637886530e160204288831506861bd432d87611ed6148c2a38374a02f11d400b800f093a3da41788f59069a0ba280ac5232027153477d5011801e002403c500f853640368048e6320170054004810aa013125c01483c1056d401e2bd8236a00b171409483f6a007064c0bd84610d461e6c39c46878eca1a1a800c70b0f0e19ca7ffc5db0bc218da7fec1190b5604ec7fdc5d71ff31a443a187829fef14e410c4113851e045c2d682550bae043636c879b0ef101fe089800b021901f603f800700f93fd625981f504b63fce02581d09fe31c840844fef891215142b786368e430394071818a8d571c8435546b388b2150c1ad46658cca1aca381c7370e053fb63c3870a9fd7194c37e47218f0e1d42389c76d0e251c3e151870e8e1b1e1c35b46ff8dfe1c3232ec65d0e413fa632b87528dff195c37f4fe78a4a1c2c3c3875c9fcb18ec2aa46ad8f121ab2387c49f07ae0b12330c6610e1d3f8e35687890d713f8631f85d29fbf1e1c3554f81893a128c7c04fdd819a3f6e39f867f8eda19fa7ecc123024e006a7ebc1250242006a7eac4550156029c00d8399082e105428a83249fa7013c0e84e018dc61e6c3c545a380d201bc00d459d8b4611e42ce4d819c0203046c04fd19fa23d8419d8f4e9fa30cd41978f569f9f0bc417b8d949f9b3f3471583391f7d3f3619d83371c4d) (ReplayFast.packedGroup 6 0x13fa8abc117027545563988716a2a7135402e90dea2a3119485d813ca29f19dc3b14deb9bde379c1958deaa29b16f431b514b8616452629883488aef15dc31b420d8a620832330c6610d31451e0138098a28b451419c83331e094516785832f1e3d450e04f852f20a5450631e90caa27f05142fd828a8e4f1c9c1f6513d80b6032a89dc09b042d44e60cc805b226f119485d813aa1af190c86b90c68ebf3fa43af51358d1a19f2899c14502be408439d845ea2633f6c232512f8d7a19e2896c5fd0616100a895cfd704c944a6051834aa24f413c064512582820572891c41b08320e4422451018a5a440230bc51f0c7610f40a385f90616183430b8402a243408435247978c1a1a863508796a23f057c86e80c8a23b0524201511b8086073a807d00f02bd446625981cea22f40840b15115823204ea889c52d0691444625e82eaa21f051c214910d8bf2100a30bc7090f29155e07e815c8aa3155c30b8550a217064c86551098c3a154a883c0a9042d441601681aea20702a485a510181420d2287fc14502bd43f60af9025219543ee29682c9069543e60ce846aa1ef00b484250f5a0421a2a879c09502c543c68748464a1df0b2417c50ed8a5a1552875d0cb21d31d043b750e7a09e032a872c543042d438e298820ea1c3126c15e50df8196413c2aa50dd8cfe1a7286dc65d0ded436686590d78c1a43563b9873aa1a7431c868cfdb0195433e20e846a8df31be434c46bb8d761a8a84bc031210b12740d7507f8cc61ce2836c03f0082062a82fc65f0d313f767ee90c6a0ab05ec3a550538192154c827c6830ee140f60078076a07317e439b50338142032a814c63d086a432a809c6eb0c7a10d43a090caa01b02b410950038a7208527eac6e305113876079857d046d1e9630584930c191e8e0528fd48f430a9c842479f834641fa3cece1d039d1e6e22590028f330a6c819424d834209323c7c2f520d9118632084608f1b124c81c411384e2044a3c4c455212d1e1e19a90548eff0cec82947778046417a254c29109511db614d904e8ea70a6c81447438a2240f239bc44d20191ade32586b68e670a9c80946ef8b6e1d4a106c291041908160d182048407068c10142d3853a0b4a16cc29d05b109561478254837b06840de41bb834206ea0dcc1a10371083e148820e862b0a7c18a4251851e0942127c28f049d0a1e146828684230a4410842b385360aca157c29b055d0ade14d82b6871b0a841c642d5853a0b5216bc29d05ad0e26150838887170a841c54403889a100a1a4c45106911b8637786e08daf1bbc36b46938dde1a4a341c6ef0d0505ee3a1817a8d3f1d0c34f471d8e861c72384c7430e651a063a186808ddb1d0c38446918e861a42002c6ed00091b3637686cc8cef1bb433b46718dda19c232fc7370cbd1dae3b6876a8e371db438d46c18eda1b02369c77f0da51c9e3bf87268e0f1dfc38347738f1e1e32398c78f0e611c8e3c787228e231e3c38846e58f1e1b92368c78f0da11d1e3cd87468cc71e6c331472f8f361cba392c79b0e491c563cd87148dc71e6c37146d98f361b623b2c7650ee51cd63b2873482971ddc0a546c98eee1b2233ac7770ce91b1e3c486c68d4f1e1c35346518f0e194238fc7870e3d189e3d086268e9f1e94313474d8f3a189a3a5c7a30c4d1d263cf86268e8f1e6431344738e9611ca354c74908e51a9e3a384728d471d3c23946998e9a11ca0bdc6a902f51a56353817a8cc71a8c0bd414b8d2a052a002c6630009197e32f80048cb3196400246558caa0012328c6510009118e0c9844b08c61cec3c78699028a05743c685fb0c161ce43cd86e3047e0a22866c03307a60b12144c28d05110a2e146828a8803113420043eb889e0faa1f6c44f07d90d2e228834a86270a7c1894317853e0c5a1c7c2a1071d432e225846088bb112c22e445f8896117a840c1ef210143260cf8e0ea0fb0a8c83e507b855241ea863c199207d40d62be9034a0130a6c8044f39851a3ce2329c29d0ca50d6e22c835a85870a8c16142c185460b02209c45508250afe15182be858b0a8c16242bd85460af2194c2a706510c8e153832286430a9c19043a585520e921d6c2a907590e9e15483a685d70a9417543fb88ae0fea1fcc45707f10fde22b83f685db0a9417642e9854a0ba2172c2a505c90b9e15282e6864b0a9c1924327854e0c9a1d5c2a907550fce22b83f287eb115c1fa446b88a611aa20dc4550835105e22a8416882b115420a441988aa106284fc2a5213d4316250903aa00b115c802470f80661c3a861c02b20f20422860c4990b3542fe0cd8296a17b04dc85dc73d0d1b1dfc34650b98396074425b8216a16f3f4c0e884b3060d04460748110a16b14e410b50b3842602c405480768d4b1a940bd50b188ea127485081cea15f00a415a50ad893213ec855c47f0b351ad63bf86b4a1531b7c395c7430e551b763bf86dca14f14e42ae50a580b2357a851c1cb039a001c23a81ae8eeb1be43ba50a18086013c183509f809e12f4176509d816202b400d42b585360ad27c3c4810026073a73ace7507720ed47344e759cea0f047c343a985520ea284dcea90782391284cc14502b9425e0a780a503151a8637786a088cb112c2325095896613fa849c5350a661222848c73d0efb1dfc3be508f896613ea70fc32d0676387a1d4c57d0751)) (q (ReplayFast.packedGroup 6 0x1952938c335062949be12b8238a4db147c623526b86760aca8f4c5c523d149a623b8475069a0ba4933c00f06493f9e0428509066a3f9c18a507b8376089c364c6c90d5d06de202907a836b06840da81b720bd499610f81ba8ccb0ad40de86650df5498e15b90310a4508961048224a0a7147c8295261890608ca3c6c50b0f19497e030875909b1497625284d88dff1bfc18a525b843e148a92cc023056a40bc03052578e061a6292ac1e900461bec37986711fd2018c1389068a033406415946958dba1a52929c71b0e51494608c8faf249f3fe409b524d8906166a925c233046211fc00881d2a493020c04b52478a9a1362395c72b0e9545d68ba84daa48b142c35352438a220c52920c1ed207548fe23e8324a47b1974380523b897a013c0e9523989e217a2169c4a505a548de02282eaa46b1b7c3488136805f00bc1605233891a153429152318ae608ca917c083013148b61ea807ea45712642cf52298ae2168216cc2f5094a00ec16c456b89620baa1c6c56b01c20e32913c02d244b12840d752238086072a86bc52f21ad488614685fb0e8d487e23f82e9243b0e841fd521b8c8a13cc2ae45778af615da90cc5fb0c19485e84e821682bf02540c8815ea42b16ac2e7514981464522909c33b1cd1484631586330ab9483e2d5811907d9483621085f9205318f40c991992051469e0cc80a1234e1192905c1190c8248260cb9207826e1a3439e8464a33718f48cd5205832e016c8a85203814a029c00d5201828a17ec14451ff8b86099a8fec19908c947ee2d9811f04a947e60cd874585021d121f5c1190b560faa8fbc6dd0dcd1e5e21e8796a3eb1b943a651f3887a2bea86ad0d50c211d1632482968dc311948f686e10e8947c67ec83f8a3df1dac34e4f7f84e23dfa8f6c271022e16b412a51eb89a22c8a876c4d321d947a609483faa3cf10844b651e58bf243628f1c19702753ebe2d585d29eff045c8e740f19c121e1c7bf833b1f5d03b607880ed0315478656d8b21227e287a8efcfab1c560cbc7c651dd886210cc20f8aa0a3b70c0c017807aa3b30e441f951d7a3ae10c421a895ca3af2774219896c9f9b3f347c451d5860645828e9c3050a014746218843308562a428e7c641226f065c89b51cd8bf617e460c518b84f61ada8abc05b22ad1dd63ba8594a2d3047c8c55143a2d20aca88ec5fd2239140e0c8863b012a450a280c50108ea140a807c1910d021a7c80751cb812a064481491c99fb603228e3c11f0b6605ec36f8252a263066489880caa0ff0e441fb40bd8896046483f8464817705141468191017a056405d80c1238b1a543468132817b1a6c34b868d0cc602f409951c3807206f28c7c543231d470602d813aa35f193c2354c0fa35e303c45e8929121610f428f863b0bf6051430687950d3e22848dfc0fb031e05728dec193205146d62fc860ca1af087c2a950cf843e28e2607d1af21ae193c8da90cf181d46ee09d91878d221b7a607d0d70c9e303c2354e5b8c42094a607d0d7219209a431d8c0f14fa296c526851f0bf608b430687910f161b4c3718f39153e11042ce8a8f0b26396a607c63b032246ec28f80950f2e26ec07d81630d3e1e543068611230e164c2208c0ea377276c5de8bff237303ec8dbc22d230717ec0a28289230605728dad1af21ae193c86790d7219209ec8da91b704422ffc52d89bb012a064407d8059019a43740b151b7844218ec2fd91b714fa25ac28f819500b218343ca87930d021dac0658553013e149c89d8a38a36f088486482690c7606440a291b72106276c28f8796a36f064407d805902ba1a6c34e868d0cfe463409951b58c762bfc51091b715b9435e86b91b1a3622a9421e8c8ca36310d42188a7ca1af18ec8dc8199218e46c48da873d0e762e7c5ff8a5b0dba40843b9851f012a435c308816302be186c120823f02da094a8dcc63b154a308464691b78322147c04a8796a3630664863873b0e7e408433f91b1236a2ffc52d8095201d46d631d85fb08c6436428f8a7ca36318ec110821f236245cc51091b3a3562b728d8ca3908c62d128d7c94d15523244612843d012a06440a285fb02be1a6c34b869d0d1a1b8c33f8289045a2f8c8d58ccd219209a413d8a05163e03ec02c91ad826605cc06251ab8c7a118a8d4c12104bd469e1a491a58e361cfa8d1c22d1e71468621681972335465e08f9196a33f039c118519d82520fe28cdd0cb233343543055197889e0a342d9822d04a64656370874ea327028404f8b6aa1b318f486c5191a13a08628c7c0b3043146360b980caa31716cc1294e5b951e25ac03f81011cb60914110821f144228e48b98a4d045a296a73fc01102111c9e2c981051cfd1c663938718a31305340c551878bf617e460d517384f60a5c315862d22e54616350815ea3071a7c37551818a5e06c42544797828a17ec3cb815ea2ff43d40b1517d8d1a1a528bdc6a10c15118e21a8462a2f30a343718663051204548bbc22b04c545d67f486a8a2e306fc10a82130c6645c2330c34b06921294330831685f30b1c17c5173837e08648b8c18904c945be1c89004a1cb02cc872516d812e449633b86fa81f303e4892516b84da44e28b4c4db22cf3fa4379516580a206c426081fca2c741b403b5161805e0afa8afd02102bd457605080c8a287147c8a1515b8e4a1ce42325159893a) (ReplayFast.packedGroup 6 0x1dcc3bd46e1832e1b829c7c64308c94e3608b8136a717190c22e53698c764d3287ec43321f94c5e31f93169c3704549b4414b9c36052a089c4d102254ca601d932924b94e262d682710bad4c4e321931308c94e1e3bc8faea70b369c2a68da8a2fb45f409b538381de062a7e8cff90275381608b8dfd8c8644da6fdcfd11c0a37ec1968dfca70318b485f537fa6fe36741978d28a6ff0cb46cd537d84124a0c7f18742a377045c8dd537b825209929bcc0fb26cd044e31f8112a6ef004403c53758b5a045c0434fdb833211947ed80c4a50712ac9414fb19f6238d41978f94a6e703bc11b53719f8638a419d8f8aa6df36a47c682f31f4145fe07d81658c7204f20b1d17f027105860b0816502c54d962c6863b0d361a7c3be879520d6184430d9364a6db10748d7413d8bb21e0c3488139827a059c09c536b82da05729b4c2c707f14d9e21a91bd204a058a9b2c54d0ba1459e84f9027042502c617480b1042541a68349167055d4d8e9b1827704de22329b1c8fb04da22829b0c277163d4d7e9af827704de26929afcbe304da28129aec441235d4d6e70e8266a6b325d407d8a10a6af013c0e74ffb8b5a3fec8ab535580724c6a962c6d10db51aae25392b70d561362945c5911f9f040473e4db38232045c5e94c0f8b1a4a2c232474f8b1a3eba32cc58d2589052e6d38fcf1b1903fe6cc8db305e2364a06ccc0f19a5021e2c68639014211440ca85d30f061de4348871d02f648843a3813702760d2406c80870bf203ec07f80530296196236bc6d70e9d4d3e0cb934ea6a7045c8b5534f8b5a045c320934ea6a30414730534f88ca1cf49a5c68d0dba1df49a5534d8bf6465a9a5d2fd026e08fc2e953498c5a18cc2f853478c7216342e953458012003c03d53438086010413353418c824cfe0cb8464a67b42840e84121824208da99dc71d0f054ce61968752a66f045c89b53359fc606ea381c6b10e06194a999c1bb0d931b2411146ad84121e7a354d05d2491141e35685070d514a9632092a4a6633f1473c823f1e8d4cbe07d9206a65b0b241f64df99c6e371411f8df8a6230d3c9884d4f9a9e08fc6a35321a6424cae0c480d2a6531d6403053278a860dda992c5cd1f8d4c8e31686330bd14a969528464a64311dc23a8fb301a64b940548544a63f16b42eb531b80464c6a98ec30500f94c6e030902fa05e1d4a98cd09108c94c5e2a785d70efa1da298ac0a904254c4e39f876b0a9d3ece0be818501a538e67cc8fb3065e38e2988c545201a0c92987c02305ee00e495b866700c14c362379232a61701141745287a50e0aca984c7790ba5499601c86f10df61bcc7ef86711fd249923d1c1850f454c068328216a38f113c8e35151832e454205ec197017908be243822e8f3312543cc52d38b7a4c022cac4930b2911ce24a8472a51b18e49465263865a498a942c48d2509479621091e4a34318f48d05157832a455a393c43b0e4d42c625190b0a39306648e4529d804e4a728a5c49125a544b6051914a82930524896446188961182983c64d052d4bb609292eca43b16f490e477f85361dfa3bbc29b0eed1d0e0d18742a573124495c53058106142c1015303880a0c9a085c03102154c062438fd900360b841fc519d8b8a467297fc4ad095e18da97ec5ad04a54bee24e81fca5f3190c28f90d5a1aa46f297bc6330c6215fc84952f5890211ec27c52f3809a0b9a90fc0110246487a978c4b505d14bbe024818aa5db070c13252eb83ee01f2974c4a7037543de0fd90f6a5cf15dc11b52e588b202ac0c547db8fb61222971c96b02022a3a970c42f1ced4b7e1168244a5bb14ec24451c9843e027c8e490c6a5b70284296834aa35f067c8d752d9811a1034193518988aa462296bc19302b94b563208faea2b719040cb915b07d54b4e17890aea5a3088406552cf8ae6166a953d2a71f5d4b360fb807aa59707bc91352c983da412a342c5f30d09199e7ef866687ff0ec419583fea58f095c1194fdd83323f72922c1a3091a491232bc41f19951656302859488e70cec013829b0a16068c23986a70cae19d4378922f08761dfa3c6c29b07761e34818877ea58b164465b507b841241ea961c01502114b0637d867724914afe12286d30dcd4af60738108a0fb128c83e52bb88a611542225125856e449404c52b985ee1d4a95bc4a7007207840dd525585ee495295ad12505654ace344813aa563028489852af808601ea956c0e7046d4aae0fb9104a55348bc892876ca54f1df43a452a5a122175a951c119032e18f4950d0bd21954a7e13c8ffca53b0cbc15b51e7860600ba82ac48307590fa6007879c87cf15cc11b434587d20f9c1a3834520a927e68f3929d13f210d44fe529d884610a4501420d8146083294dd0e921954a6606e856120bd4a5e32190c721d343a42aa51f58bfa47d48d15295841206ea949c7650ead4a46073905aa06b0aa481a526589b2499403052638a12451624a92629bd745146f5528f8862174c84890caa223013c888528d889610b42c58461251742442e951e792ca479c4b352898c8a17c2943d16709b14a160f39246a50700f40dd528189fa13fc29b85e6a4ff12cc93b527d8dca0a22639c4b105d10ffe1ff8c72a4f7021419a8096a4e302142849270a4f3129417a803b05ad418e2859062a4ef095c0e85275894a0bd426d52738d5a))) (q (q (ReplayFast.packedGroup 6 0x30fa04dd28f0c5a149c3198a97265606741b280d3264217f404d80a7014a166c9788cbf07f242fca0582690466052ca2986d7088201fca2e8c610e3218e439546d7a8a61b5c5e9945d01ee1dec7a3854d1e91517699894010a9a03ec8ef8a5e8daf1b5c38c5453938a272a995ca971f664a3c0cd91cda5ca0dc261fd28f06e12f56321936a974b12d41724a9782fe4caa4f9c47528a51b5e36b8c3f01f618e48e68a971496465c52c477b93e61b5c31f8ba50b1a091c36986d10f221dec2ea854d27412e9631f8bd517ea08b45d24bd58c7e13449b88bd5045a30024f9c9c528b618e42c682470da21dec2ea8faf09a227caa2dc9a9045a26f2a2cd399020a27baa1dc5910b1a27c2976d2ed045d47c69fa91f0938b27344e289ab28762662a2bc0fb23054a3e1b685350a6e151c05b81d50c5a0dbc2ac819b01a6029c0529447197e42fca05822904d2510c366875b034e06a4160814b28ae26fc9478c30a8af4dc48ef848d09b24974a2ac4a71d594fce2b993f2a0c3418425a8306a8a711dc2a25451828e051460d544f887a10a4641544d892a4c6aa21c6310c6a18b4a214cbf8a260c9238ccc5f194632fc38c8be2a89715cc8245449800e002405a544780920ba2a22c22d22d1510e83a81d2a6cf064c9b354418a6e0dca1edc3db07c615c42cd53f3a7e60f7aa1fcaad149a2a9408b83c2a87b0bdc6915439832e09dc627542f81f633029efc0fd08764da631e936aa69b10c45ad50a981f6063c31c858d285136ce59a8b2f198317e42148147285d313e2c6864127bd305621181470f3521de9fa8876980b09dc9fc4bd398c62fcc5d89369189d2f0e020812a8e572fc45d7934d18991b5e61f858d0c7236cc36b872b0b5a50e42e9816902d61de49108c050e323052395c63917862e745e98451051a1caa61fcdb317ca31846528c27198208b49c990a925f91b5e61f8bf118c22ebc228828d0bf64b7c31c86d6a87717ec31c9196a87304dca14868b0c721b4496f8c26a7df18e49f752a788a202ea5d2cba5172a2ecc5d48451051a17ec2c692a6a7df063c07e858b28512f565ea93ef178d50de3c5936d24314cbe321932e8dc309c4370534b822e16b49a55435836647eaa19c62d0c6648e28d2c2c9234a1192a02c4ad09f94f2e21780fd032a016c22f94050e7605b49e551a5a34a44a2086c10d263d50c61ce857ea827045c96f822d050e1b3a395d3930b5617ec39545fd88fe120c2a2414988a205242fe9412a85f0574350c6a120d550b6228942b822e02eaa14c1170b5a493aa13c26304c204940e752a18c7a4a82a0ec63d01f65072953c5ab254d1b860cb93b521221904370542587260fda9d6c0c127594f1621d93c4a84718e40c99416a543065c080842d2541508607d822d026e461c97e539ba73604daa0fc4d1263d507621a936aa83742442ea54199c3a40129b5c18f21961cf439d868d20424dac09b5417886a16349efd3df2195505691085fb0f16182aa09c7310e99504625684faa81f10ec8c1540d895a13e2a05c27b217d4b76138934e8a7f14fc96e50fb832a43eaa04c6390b16174aa03c2692191501621780fd08be500e85d81349cdb39a473682f31a79500673d854d1cf14ffe0cf8744a7fb15347c653fb820a02546e453efa7de4e4a815cf6b20563d429fcc1010b22493a997c117032e09b499753f78726049e1fb83f3024e0ba29fac2a9054a0fca9f9c2a90afa12229f8c27b22e1459627b85f08dc31b847bf9165263d4fbe2d587250ef2175a909c2ed060d176673d92131b8117562ec86150ba94fb61c983f2a7d712241c99004a7cf18f49f353e98b16182a9f0c58d0c824f8236bc5ad0dad4f9e218845ca7cb16442c68b0c9d3708b474d53e38f1641aa9f0c45d27bf1cf439d877d0ee6174c9eec61b20d54f6e19e8e0c8e530fe439483f2a7b3318c2c88c4aa7af164464a53d5a30e094a896c14922aa44b29e9caad269e293a9e8c41b03060fea9e7c101142d4f360cb811721794f2e81092d6a793028c38cc11f0e314f1e2fc8147278b182c9e1c6a102b94e862c693a0a51f30d49a78ba28e330b242d98718a51b1b74129472382320f0e31e9136866718e421881972336186c94742ad80b609dc05081950202164415681390d121a2c34787150e4619fc8a483c3066603128d0c197251a162c30d91a0a78303f40b050fb80b643ea87ad0f50265493e92785d2a77f17ec8bc519588a2045c2d69194a77b03ec45653bb889a47d29dcc0c5226a455a9dbcb31045a2d029dac64108c90a1e36c8286a767005400880b4850f1b8c1278209050d42f685e845ea763065407d809526cd4ebe094826682cb16340b253ad81f646f421a873d0e761a34810813502da4b5a86ac6410b1a10d486a53ab81f604045465195845a17ec31c919525f94ea60cb84650e76408407d920722a205b40608158a3eb0a3c8fa53a784fa17aa9d2ca8b269e290a9d1c58d0c721a2c34887730f064e86304861b0ba54e7e2c68610a73b18b431982810bd54e6e3488783263d4e6607d92e2a62705f420b47198e320d2a87dc11927261bf637e813a8e5b065c989472982460eaa1f6c117059216cc1f687290e5a1c6c34990fb02d204ea9cbce691cda0bc473c5395858e46729c9c1192725195608b92fc8be701842f98654a7270b242d583eca723) (ReplayFast.packedGroup 6 0x2a62519c1971465307e5568c29032e325404a913297c70e4454e4bd981b214dc2a3809b03aa08a43628feb17b22f8c39588a71162028c2c682770c82065c2938633276a4d3c39e873911521df438a827b1f5e17541a582d922a12f8e29b88ed117e24bc07d80a304ee19040cb85270c664ed49a792070e7223f408a81190e2a09ec131893f06960b1c70e91e897b3065c316809b0c6622f44a8942f01f64da41349363052e05fc8bb8bd8953b149c1a58349058e0c249e841bd807a06f2519d3ad26f1251602d8138916f04647e88fae81b3026c318862d0c66036413d8297219206340be817f04c608ac70e88b7128a51aca348641290225a44dc8463140d25164a28be31466087c5558a59154616342fd919b083a108420b8a9c946728d451d8277189e1074210841714652f8e8678aa8928b25145f180fb199a307c66791831982107420b940c999b09dc32093a897c7087c13b80fb17c62e345a0858d257e48025f1c2770c7e4ea24a2cccd01f62514612928d19a5251610f8643168a118c5c948b7916e51ac443888f114651a42c685fb086a466a45bc8b717b225144a7872b128d22de45e88bf117209dc627841d0842105c45b494597b218fc13b80fb17c6107420b8945129633044a04945a83a108c4a24c27921a1cac4834be3a6d6252c8c1890697b3242c4a8942f28ad155e21d855681b3026c293928f01b22f64a36828f0b5a09bc5f189691372281c11685fb0c72505a5f1c63f043e52044aa8985132a51a411685fb240246bc371841d27c52f660ca8be3184e292c5f280fb0b1a1cac6608bdd17b24d7403f859d179a4fec5dd4c27832a087c5128b25166a03ec13b81451b661cac598935d165610ec9b2904297c7149c14782710b5a2f8c6138aab14b218e436dc22d0bf6195436d86dd0dca1d240b88288984f09c40ca80fb0c46309c9f7934f1982303460f935d1831188e07d811704e2188a5f1c1170b5a09c40ca85270c7e087c5f18a2727f24d3c5178a3526ba4eec5194be3843e09c40ca8be327de4d3c07d858d198249f48d7841d26ca05740a28b3b08822cfa93ec27116824edc96f92c50ca92f8e08b8271168e03ec311c22d028a02ec32a861f24fa1b6a06cd46b01b251fc5f140d9832a188c10f8aa901b2309466980fb033e08b4946d4432305188e08b826d168a28e45c9822d01f6480405d86e70c464a32947c52726c65234947889f111a221c44788a30c7e0a3c2d6822d0bf6505e90086e70dca1b743a6817525f94a3ea469363251e22a447e818f282e03ec47c8cc111ee4d7403f859d251623caa47c51f24314b8e4a5890711724b8c473528f822e52342d69363291e229c45f88ab268e08b4947548fa15250860c7811728422432a46d46b11f622f44858951031e03ec1169183083a46bca17548b82fe11aa90ac23100224852724ce4504123922a44c0a1013e2da29eed3dd268d521e10f8b709fab25544ca89851faa260aa42c59d1cf9520e0c791b8a77f10f44925133886644ca8a8c64108964ed48a891cf0e7203ec0b9816d11564efc45f5417832e1904a0b934f11f94cae995896aa1bb016c0ac90dd0189520610f8955130a118c4ca547f843e2cca90ac0b5242951f616d919ca8f703cc1d554798bf217ec4da54778d9625ac4f78a091376503e0c8822d281d4ee602d93b8a8eb16342c889369fab16b49a381450bf608b47ea87789eab18e42278f54a8e708b49004ccd9716087c666547185e63e8a971c58d25c551be77282091d7151b64d2821f130551ae5028993043e2282a34c98f13fe087c44e54679122272410f8986a8cb0e44222546381d20f62a30c50b20bd517ea2e80c11ab208246a5545d9baa08246ee54599c2e0bd47145453852e05fc1325443999a334c21a8aa8a85f25244a884351179504e2b89048a81b2504661821f17014f46318863327a14e0e500933392d62824995d1ab13752f5e5248be11ee62f5a990c63304ce485411b52e381f617eca09528f8bf60a1c3bc52158c6a03ac9c1409b813618b40fb90be9ee7063ca174f558b56163491087792429380e7b98e0306763d5232bc6572362334232bd1b1192a46c432b51e5896a0bb2735c32f1cd530fe28f91e48cdf19bc20d4bd38a3e4362365d45925c519be20c83990891026e5e9809b0c5a013ca059442813730fc0d38bd3054a026c316928f016e07541b082fb0bfa4c84a058a9706d60bbc05b86330336034c8248233014e480c83083f7072a03a4224932b04521b2c33793331a4636346ac8dab0f1a3692999cee100c2019c01c93ab1c894cae2a69330a64336a47c68fc31d6e1c649874c3f97a60bf404d4bd38c5a2f4c0f690be97a7069c947809b17a60d842fe8307054618b417781d5281602dc0cd80d3209208cc0529203197e035461f82290d8a1b2c3668fdf0cde1d6c9908d4b1ab236541049282a6431dec030801f1c56385c71490f9894a4a12770c01f0042370261fd385187e3f0c7e28f9f1f523b847a38eb51c52124c14e803b0a1202240d185630956007c82f4c3f8a9a3e8475b8719094a00ec9994bd38c5a07e485f477b807600e4756472b84ee508a20fc433083e2a7204dc09b251e4cac0ce9321034e0b0238cceb704123b8a04dd28f013606a4a0646d79dbe0824759409b952e3ecc04d819b25c9026e316809b21f2)) (q (ReplayFast.packedGroup 6 0x11448c5888d0786223a043c24301b2462c35b82690ba6058c143825306d214dc29a85330a4e18cc2c680871482289451e90fb148a19849ae8a3f235e049c1908a47078e0c2c7d6466194860ab451f40878c720a3c2d686db022e16b414787ed0fde021c52a4253850e058c06c82432316174c35b826914ba293c2d68117045a094c36f869122ae0da4537428782c6174c06c82430d6e09a48c58a39155a293452d8117045a17ec143868906d203648c58a4d0d6e09a48ab8a6c82c7036429b82430ba6058c330836901b214d429b86b704d242a431c80fb032a16349288cc10136462c0cf87ad0a6606a43688945175220bc3728baa8da31a2c36882468dcb12249ae839d0b3a4bda330d18b0cc20da405086b704d2462c37247ad8462005490a46e581f606543728ba1177e2ecc0a2809521b91b960ca862318022fd404a93b88cc32f1c3118c0882c7036429b824323161adc13485d30cc203ec1b486e508a203ec0ca87ad022e2ec45de805b012a10f40b147ad832a02ec09b8bff0d16025421e91168dcb06545b58c41178a301c36ac05b0d33045c2fd822d02660a1c344466181f6329c5f3942d1851174e06c82430d6e09a48c585370136149c2e988bd114e22fc45888a911560a448ca45d38136036429b82432316174c0c786b704d214d4299863306d2198431c81a90b1a03ec8548cc124a21eb447b88f509120e749ae921f0b3a08c497b4661a84223f22e9c18f11d6254449688fb12160a440518451022e05142c7c22d02f61bac90044638b360f7a122c36927ed090e06c85370136090c1228a01113a259c4f1898f2912064422882911406259c318862d0a4e18cc4db81450bf60f0c4d1827b052e45e40be817f0f16098c8358e1d083a105c4fc43c38bf618e42d6822d0e9a1b9490042cda67644a2122c0d904860f0c29b948908c6163c31685270c6609145418a350ffa1fec14882cd149209ec14b817f04c638742e990051529174e13b85ab0232021a166c2770a6e2a0c3fd87fd0a4e4dd2122c0d904860f0c29b948908c6163c13b80d904860f0c23185372912163c31c81950c5a149c31982cd01f6163492885d304f60a5c0bf82630456387412286d50d9e1c74371834b24020b1c8f48c128ba7036412183c308c614dca44858f0c72065416680fb0b1a494422886330ba62f5c5e88b9b017604541fb839100fe16749458bca8ba7065407d8cc10c72163492886310c664fbc31185d31816304c60b81830722105c54e841d0e2e2fec81090f28ba7065407d8cc10c72163492893ef0c46302c609907f182d0b3631c81950c5a18c407d858d24a2330464c8c9b0ba62f0413d8297204605f41158e1d059a300a2e9c6231805163e0ca8aa50b1e03ec318862d0c6609a4136829717be05f40bf8c2104c608ac70e9183083a10a420b8cc48b1f14dc64f84510c5a03ec0ca86330b1e09ec14b817f1842098c0a285fb017608ac70e82890232460c3758cbb08521c7454e8cc48b1f14dc64f845101f62f7c08b80bb1841118e29b8cd1154e328413b845108c603ec13b8be1022e02ec611446399421144553862d01f618cc13d829702fe308c13180bb1c3a04648028cbc8787090c04d8949129622e431c827701f616340c78cc124a2250449c83c325c623e21e1c18f01f618b4318827b052e408c0be822b1c3a309c166d183083a105a121c0d904860f0c166932b0c7a18b429b86310a4e18cc231895f0b1a47f48d3858f0e760c24134826f0ee60a5c4ab817d02fe256413185fb1c3a182c20d89f88b1f1634050863d0a4e47f439e87390efa1c5496a93470696258c2d682c712ae09ec287d1e91c3a408a231c63d0c5a18c42938633237a1ce438a858d08c648344d780a106920c24a11826904de0a5c0be817f136a265c1318e1d08350b361e1862d01b214dc2a386310a4e18cc4b68a09132a279c3208291013e47f48d382cd0e720c24134826f0dc60a5c28789a8859b19043f087e30c5a075431885270c6647f48d3873906121b8c16689a904f60a5c287c17d02fe26f4131822b1c3a3ce420d89fc859b19048fe87390e2a0d2c39e877d234e112c2d6931f0e8e174c252850f0b0a163c35386990ea2497416682f51fb6024c04a80910cbe198408d8c148787026c44388a111461904231888e84872f641e18a870c82065c31680d90a6e18c42938633276a1cf439c86d30efa1c5439582770b1a4d3c7d782430142469c1a58309058e2a0413d829702fa05fc6278263083a108470e841923d22a4a540c197276a1ce438a86410e7a1df413b858d1f5e291462791a10842290c5f18a46848716347d78a41150209ec811822b04852a1e1e1864117b2065c31680d90a6e18c42938633276a2a3c39c8a870dc6469c13b830927a609ec14b817d02fe2974131822b1c3a3ce420d8aa0951f0f0c3208bd904ee4ea21e1cbd9032e18b406c85370c62149c3199193183e18f45198a39150a11948d383c30e720c24134826d0dc60a5c526817d02fe296c131822b1c3a3ce420d8a9e87870a4429b862d14662a1431e81970c62149c23291a70e720c2438a9129058e333427a8a7d06162a7c1e181170232293454c827b224605f414b43c3832e18f4232873908964a8433183c3151e04fc028841908360f141834ccd8a6e2a140cb852714da016c8d2943f233a) (ReplayFast.packedGroup 6 0x1362987c02d03f601ea97ec53127914b8e2858524a5c329cc63d843518e9471e01a91c6a5bf068c0418650935f06844d752d78182304a96ad16d0ea54b36446822d111d0e3e2b0838ea58f0dcc8308374a58b4cd410152c392fa03ec50f40f184de08b42d685fb01e21de49a352c18c9a1572078c6d90dc603c2166c22d2402041416686e6a05310d481452bf82fe0a5a954c5b907e54a362cc85970911053e0a7928ca53f16e432485f0a537120c2d05185a30a182a947c277215145ee53480fb138d1d763ae901e8aaf10ec8bd8556a4db127c15e4c4b989649b4615528d829a006a942d2431a194a0600492c29ff709c47fd527d830a106a92ec5ff0c021222161c03305850e2624b8388a4ab4a146755243877e339a90fc0270626406c159521d840e48ea90ac02d2599481e3228e0aa3eb191c705431388a2113418950db877634320dbc3c9036d10fe226844b087d0e261da82b521b61134227856107111db6226844f076a15848fa876c887f181421f51f5a1b60e228e6d23d0715471e25182c08003078c00042d388a2113c1694313810a0c4a1c5c44d089e03741c551c380760b5218bc509062d470600f8060a35b129c01c86f124aa3f7c8e1511ba20a11d488d4511834614428d3c5bb0c6d09562d2863304aa06c410c51a5832a016494f5179809e45e28d0c4e909c212228cdc19501f602540b0869b0d3a1a3433f91aca333383470b82f11c5141863269061214d46562bb92c6a2f312f417451778b1a2bc28a8c47d08ee13fa830c53921920da483051338aee08ca894d3d90b2616346245123942201644ad487390e621d42c8888490e7164c2c68872815b003c05681d11fed43ce87983249e3f3cc478f83351bdd445e2bc85750c6d43f663d858d18f143ce0568216a0c3127483050eb89660742871c18f0322224a830c215042e011c0fa84b320c209f40e850dda72241aa867c07f1cf942f62fd913f1c0241aa843c90f15c201644df456f8ade15b431b506183ea4252821c4a10b41117631e842d0b2617ec8cc845ca003028c8714fdb8a6206cc2544fd58c42175a7e8c5b70b6a12227c1c52d0aa53ce62e28c1e9c1f06747074e0b8b7217a2704c4f1251137f693d900124e136ce32490be9b4706548e04d8b80be37f21fcc64323f90c6e18d835a80cf16e41fc40658746106a000c067000201926a1c33b255134ee6b28f2905ee3c2264ccc9915c92e961728ba5199f12e431b4ca1a7ca3282666cf8f28e236aa65ec64708d532ee00d909d00860862650cb0b0b262c8a3c3c63f0f0d327e4b18f08993711fca234c99961613445844c4f80660afa613c5150641308e31886290ab93086a0c90228f5b18fc3d64c1f825246748028bd726b5305e314862f0bd108361069149182b1c743614c138076153424681e7094a0bd492f4c0f8c86064c94d4403861614b431d851f084a17e42a7876f0e121c742018c0982de0d22603c4d50aa1140e10f8502980716f4a12465584e219525f1c5bd27d92f86298912897b317149bd4bd7897a4d5a5e8c12324390d16228834488b311649404bc58db641823f1c7e3271d2f061a992f0855f40c41574ba983ae079475a4ba1a5820aca5cdc19728052a86005801100f52a7620481508a8b12b42a24a9989ae32d254ac183082d0ee61dc8e0a95272a5c1324a8f8c7e4942543c0a901a52a0e7b481db1d412a0625b81cc8d773bec7b481e71afd144628886bb0e85297632190eb0aa529561e2907c949f3ecc54b91cc949312b424e84fc948f1274a084a4586761e62520c4b506a615124fbc1972179278e77f8ef705ee357a4f0c2f705e63e924e2c4d709aa32d24d9c089248526be01e905e932f08244cb499d896e073a4cbc1e1261d259e4b38d351a760ed46a1496792ce0f041db8da292cf364c1dc8d8a92c73cb41e08e5282230f240884941876a498a49ccf171e120bcc6b248f59e2e359417a8f28905f359479481e11d191ff626b84d519211fee7c68fc7076a3eda3f7c57d28f51fb678b8f0905e23ca23f1c64321d11f8613894288f5b4e3c26890e88f0f13442aa471b828e108c96b43ff9e4e3c2478e83ff1e411b9677d8f290b9a3cb236fc0fd25c11b6e15282a3060d1b4e07983de8da317ec0a293c30c1919be074857e8cc341fc22245d3a362421c65c43c3829a19ba1cec39708910b3636992de850f190460742538862432a122c58d0487190498c92d482c70bcc70641278a260d3c19040f1a5fa05b4144409b8332026a06cce0901e21e1c19e83391f05026e04a90fc810f03641218369024e0364121808723161adc134809b033e06a4129809f052214dc3d685350a66149c3198287059a18e4122895f0f8a256c4ab895908a2163424485ad0bf6058c8fa862712c6259438d839d1539091631985330a6a14dc148809f059a0a1c29385d3048a1f543e683c30f95091629b85350a66149c3198489048a01fc2ce92f7073a111c39389df133e26c41e1c4510785174e2c68639052227142e9845102c626cc1e189a08ba726744d789e1089e0f0a166c28712da1f944d489bd0322516c2448145238e27dc122807f0b3a27c4a1d9350850f1f7c4b589a7137612240c89477045a051412291c713e9094e7ea899282c70b241668fae824f021c12180d90a6e026c29388871116228445188950522)))) (q (q (q (ReplayFast.packedGroup 6 0x2c64584897d0dbe287a907d18f197e08528fbc4772499465e2e48282a32b1ad4079c0f3200946261ca917382461f5a8b6c3af089145a69928fc2a29b19249ad510384da2cca841cabb043e234a829ce7b07823f1a4f2c02705661bcc7f484d9094e279475b50518a9a27927a3c4b90b720bb2101c2090a164ba400182029bc307dc9134dd99bb208246f04f458efe009c8b64f4381d2416a354c6a902d13d0675481db1f153bbe75c81db1f893b3e20284449cbf11242228e1b880a0f7a1e1c3c3088935d6241906699ef0a9416f93ea983f02ac0528324981f3a841048ed087430a9416f812307ee0e8424449f1804e27ae24884a7250d27a629c808693cb1bcc37a8fe9205a4c3426c49df840e2f5a4ddcbd71fa64394811909e8dfb046437e920e936314dc8f2499f8c8e25e62dc85f092c302a410c47ef805a01e23ecc035057d1f5e2dc83f68d6b17149d746a3880a1fba1c3c22d234647dc8b442d980760a847f58651070e0b6222bc3c708ad089e35c86c7044d08960ed854d02d21ae436382248d2b007c96b46358a2a102c193460d869a45e22d8c4e91fa116be0458351064515de23f847909f1146e2058c2687fb07442b38047042d020619d8f3b0102397c19e8f45094643321c7c3d3189d0b06934834d0582001c004923f05d1020604085b1066a0e3c004808105823d049348f3e81030e3c83e80250aee0f142d791c70a36020418183fd1ae902062528493053a020406e8561060635dc767803b034651822d7d07d0aee0f447a5438fa0fa0cf42d7838f1e850ff696b8eee871f0ff41c7850520fa009419e82a101ba183401d91c70a363d1424684a507a23d2c76785610346020c82f461585f6471a1fec38f08ee0ff21c7c38f20fa15dc1e28f42871f0cf47a284a3071e0ff68f38d76871f471c177907d07a203741d783350c1a00ec7a58f410a360c9c19284a507fa0d0c16b923d071d18368e385b185f63cfa2d7c3c51e89162624f85a08aef0cf47a2451b86023d1a22bc57104a310141d5424f837e0862108c1170d2a19520ffc477253507ae7de854d1f7d071e828859a836b0f442ce416984124c1208ec47f08f213fa08dc457229903e607c811b220e228208dca090236280431e8199137617ec08e87390e761b8c810877312d610d40a2920102ba08fc305411d823628044b591bd1411046e08e8a0920c2046a0b3c5770471047608e88a11412059c8308a0482cf18ec110897f27e226ec4b589a7045a48043719436823b441c07cc7df0a4e18b431a85430a72279450293331402067c08e80a9217e26ec504896b13b617ec31d80f90a3e185c30689fb0f161e4c371876b2402153c1169315134e45cc12d81c712fe46243c4818b09aa006c7d98071139504762a189e51142028429c8a050a4e25ac0c8811d13b6420c504863b20a504760c8854313ca02849998a01033e114429c8a050c5a149c3198221052e25fc13489bb14124fc414685fb028a18ec4d3822d232e48044fa86eb0e3a05ec70d92da8237281428f89da82070f8c98183de81f3282421e896a819b0f4424f82c4818f0cbc1584093818e05a406640918b12146c3034005800a046c4f54005820627bc0cf80050e8a25e2002c005012227b408189ef033e0da40ea807d112e41844c6821b138601742298649219240544cf89b1036608b46a28d5d15024652048c10313de19244b08005112e06443ec811b13d6067c4d8874512f20884864901504d2267c4f8822d0c7617ec90086e70dd61b8c35a86dd0d3e1e2c8b489e90b7211ac20e900f01f248643d2860b0122024c28c85810b0e17a40da84c103d5046e4b089f1235626c2081c96113e226c42c681450bf618e44b08005112e06449bd9185012a2742002c961033600144f789f126f6040c707930713d627b42c692f913a1040e08189f1000a27bc13d899f01e226c2081c103000a27bc4f8863926f625e408e89ed0c9a42fc134858d050626c42fd906b0f221df408d84d706da270a08dc11b0ba104764bc8103131a00144f784d3043a059c4f5811d2191059e081898d0a5e27c49bd8c0f12c104764bc8103131a087400289ef0a5e27c431c937b287616741418cf71362505408dc5a50b56307c4f44103800a27bc4f8863926f602a48729315042e16344ef8527136211440789415133e16ac4f4919d22f20bfc334400593e247e44bc86490422066c4b087d90fae4dec80a82971362267c13481450bf608b414486e70dc61b743c589d1272227b4881898d03fe06cc1008251049e18542d785b102ce047408d87a50d46460c0818004a72318eca4750bd8c9a42fa108c9f126f608440cd8961202a26c485e89ee842327c410889ed27224dec31d89b12432147c4e8539192c21e2c371913f13614dee4b0841d086a46bc4f546c18072124417b92588423193485f8269133e25844d8913f01e208b437386e913de1b7436091f912f208444c69061235627aa108c1b3049e09440b9862104214dd623a847f0b414dae11081b326d3027c29784a9225e032a9adc27d0b7617c2874c64321d20fe29abc47d090608dca1353518b2628229a7c27304ee2bfa87ed0fd0b264f5a3e9c7d300354cee27384ef09113f2e24a8491092e3f2a99ac47d08ee13ea995d19d17ae2f6298fc5bb04c549ce849855c837749cc0dd5319894e) (ReplayFast.packedGroup 6 0xa94151830708c604bc00b83470856047c242821f104a0d7486491af04f61f243f4882b027e2082242c11f054a0a8c183846309ea04bc00b834709ee1304242851d06ba0dac86487c10e221ed4134852d262d1476151887d0f7a20941b0852f10d6153c051876f0ece1c743b9887f06923e3419592191091121617782a505460c1c231812f002e0d1c27b82a70a3a12142cfc3e11ef91216243847b054a0a9c154832d1b363e9c7cd803b24b20ebc1da859f1f5910ae3d48f2a868f218c0fc90c8802f04bc1a382a505460c1c23184f710ce190c26080190026005c006842b26821f4a215c86908561cf43be858d0b9d10ae2d285ab27ea21821a3c12f0c860a94151830708c613dc260834708564e2c39f876b090a153c28f8884890b14bc296886f016620a2215c43111090d1e09783470f061d049c7934103261f121a3c3470b4a4fd42d58621025e0a9415183070982121c23d848509021f6c396851f10f10d1e0978643054a0a8c18384c10552173c2c0834727ce4e2c20e842b07b221d21a3c2a505460c1c260812f0c86173c2c083470f560a8c154879b0ff51eae15182a705523df41da8fa68f530a8c1538f09065a3c721a3c73f0ed604bc32182a505460c1c26085cf068e1e6c09782a505460c1c26082ef0a9e14b42958da91f423e3401d8023092e0b5c38582b48f370a8c19683e1866a38321a3c2a505460bbc1538d9b1efa3e6c78e803b092e49640608e18825f0a94151830708c613d44258801054a0a8c183846309ea130427b83e10f7e0dac43d887d06c221b444087ab10ca0bbc15382a90326119439e873b0efa1dcc2eb85cf025e366c7be8fa71f3600ec24b83b524b104be0a28433051a0a8c15287a91ef236341a3879b025e1f723d4c32d2432220a1f0c86505460a9c1f0887b0f521ee67848f1d065e37b23d5c5a50b5621da3d4c881219209a413d87dd100220dc31190a887c3116c1f047a7892a148c81887528e2f40bc03147118b4a16ac9fa87b88beb18bc31485ec88c70a9415183070982118c15282a3060e0da42788815103a1f9c40f872b0f8d118e40d811f0f8e201c29785f506d62054231872c8beb1f9c40787ab043e02546f64463901e147c40f43e1a76a20020dec4ab03790cfe73a8f8f1cfa0edc7dc425586161c5c388833e823f047c006819b08f609543a281ae84ab003400c8109090e08dc059847b05460a94154859b04aa21bc4018885109a1f7c1468145031e03ec3d48839045a46e413681171cba10741f08451090e11ec2cd82a710e639cc1a3917c84ab121c23d859b001a0064084825508c61fdc94587c488c721cc243847b0b360a941548463109e210c3e68639020a09dc0c79251215247a44224463890e006411b87a908c64edc3f24463828a063c07d8e61045a20cc41d85fb0c724eb212ac48708f6166c00680190212423208fc7f5023e17d423d800d035e1e9c3e18801090e006423d82a3001a0aa412a82690502200c3e281090b5a18fc0ca811727f2118c3fb42558f4e1f0c400841d21921ffc32190c70e7a1b7486487ff04aa1d1440192dd0f89095686487ff03021f1408b826d25ba45ac12a88030fe619248b247c38a7241843dd87ff0fce1f1496e921b10051eee0ea858e8f6f065402c92d08db718fc36d45f5823e17d43fa47af8cfe1cfc86546db814214b411084d321bd17d63e287f1090e006411b87eb26f6200c3f582a5055247a44028277083a17ec31c858d20d61e443be8faf0ff1047e3fa87a7083a02cc15282a90322047c2fa86db0f5220c44168451014203ec14681450bf6057434b869f0cc61e5408a811920d620d441c85b907f51b6e23d800d10764fc40d745f5823e1e9c0598019090e092411c813f10e2213c2288e32827f045c0c8841d054e0aa43d7884108a2028407d826d0f6604fc0a38847083617d436d8161012a20fa36dc69b0d3e1a343ca813320d6014402d8059109a20f440484f70db51ece08b828f224246fa3d7c191083a46e208fc7a70166047c05087d4823f1e9c08f87cb0f534fc42c7c47b001a06ba08fc0b30b1e047c0a287cc8b1f11443ea411f851e06443f287cd0b1e121c23d848509020a941548115023e0fd43ed47a7a7a61ef483087bf01661ed43d487af0f8605149e1863b0f661edc9d6818f0f4d1ece22087b30c2e1eea9e9c7a90f8646ac3d753c9828a46fa9e1c5fb0f854eee98393b9830242d243ed3b910fa190c44053b98c7e190443d53b781e21f2a854c82d0f9a2134854884ea76b220c42591ab10f5455631f84d3234943662fd90d88feb0a8c15380d90fea20fc43491ab235e218a719c22d100a006400687e50212045c07d826d0176392a6d7ce331b5e03047995113a226455439b53af812a43fa9d6c1050b264f127eec0951fb902ce2a182a5054e02cc1ad53a983f64312359c0b30d654dee13e85bb04c64d6e0bf9014a4e711d423f84e124e54cce2bc83a494bb147c52e5325887629e2978d18f25e20862330c66108914c360cd9014a5f3445c1d54ab995722c6296dc2650c5642fa96bca1123562b32506ca0f144603c4506529b85fe0114016807aa4d317a46f085f0a1b310d40c990d8a46f12e42dc92368e4f2bd458087271425493620783e09573233c10f8ab8a47f045c13891e292df25bc10f8888a47b4eac08289688dbf)) (q (ReplayFast.packedGroup 6 0x210e58e858d1635210668a833d19c520fe319921a857f0afc15e800708ea0ba241ec40b24991fe63e987f89077002481e483997ae467240ac49d1029204e409812307e920de24c85e5259d20d619e8f0e906718ec28f90d69063190c2aa482d832210f49d7409988660262415c74107f120a608b811909bd209624c85a0809b0134977482189da1394244481f8c86442a40ec095201d09362fd824c90370664869481583f240ea409c3f3233a16f411c4227844e4c1216bd25705ad20460728108901f201c2ae48098c76147c8da48078c6618b42f54805879241c2401c44108d605fc83f4801886229723ffc19500b6439c3c34703806603a41e6810e89bf1c0c0de44dd8ae612841f38233001606fc0d7446d89be11b426e44b5896a333a006c00d24e51fe600691908b6300342d847f7801a35d23fac00d26751fce006928c8fe3003492e414f801a053a3f5c00d19751fa60068fd08fcf003489547e5801a468229fc00d0a7d1f7e00692f68fbb003490b47db801a480a3eac00d26011f4e00690648f9f003484947cd801a419a3e5c00d1fdd1f260068fd68f4700343d147c7801a3f622d1c00d0b45006e006801a8913003424442a9884a14b428f863b0bf20aa43ca86068f8b15e420383ac8f870cd419d8ea68563009c15847a988f21ea204bc425012d031e01380c68f830cbc90f47bf83ba46b23dec21b1fb5093e29c824e8f7703bc11c414d83de446a032c14d00c90b0617d82c08f6b003484e47b184ee4e923d5c63927411ea623f93f28f3710a49e3476384de4d2a3aec5bf25d91cb60c79378845f16fc117471b84e2455a388d0e522cd0a2e79e80811bed08061448201051509360a293ac8403080412646af842618b40c082968d530c2c889467581f619ae02c81388ca7098412f862b257d04ce0ca8059026518460c790f52131183e30886130c1d167e0c7901324010b2616487150e4a0d2c310932c8b2f0a0403e458f98ba29a42148c528a3b04c46b24487801a165c2cc9300890b125c15a44818c8a429a23dc6452471118e27b81fc88c3008c38b43e19c72387c7c283351c290526146863f02910e1631f84d11ff505262968148859f0b3c1c2905e870303ec38d437f8a6e15721a2c9e90ab90c5e85d8460862b066486842cb8442454a154c71d0e120c2c604910c854f06c480042a584d650d2151c37106f60a66055835a844b13cc290418785922f8204cc0952391025e1859038803316ec2f64017830e18da009c5bb04c1003600682a3002e163c0f78ea903f63e2c78480191f1a089476b400d88f600340d782a5054e004c7cd801703f63ea417884911e3a07bc0ea8019054602cc7d5854d13c9004e00b8013092a12441f04013802e004c151800d054a118c04c82ef0b1e07ec0f787ed012e02dc03c40978a120064042832f004e0a6415282a9012e37f433986771fda1bec3b18317253a48cc7da8f9f1d6a0dfc1c082cb135d02662848019010a0cbc013847b001a0acc3cc86f10df61bd47f58fdf1fda19dc8168315062e025c04c8f630bf2051c0c8863b035e005c15282a903aa07ec0f784811e2e3c846788e8d068a194a240c54d043e3e7c9418eb488c70064042832f004e005c1528fa108c60acc37886fb1fbe19dc04b858f03aa07ec0f78f2b1f863adc4f2821f2505118e1528fa1002e0bc41f0d0f71f850d1e80d9270827f125c2498f8c803311ec0068019035d047e3a1832d0e1a1d7200cc2a31c1a047c6f6801703f6075400c82a3054a0a9c154905b1c52385c7108dc1016638ac24883b720a2452a08fc01703f60a8c15291988167477c2cf832d068d02260988e68802f04fc1518017054a02240a588508113163c15180891b1a0a9c7be811f03e23aa47068f8d1dae007c06080b324f504fe04482a3054e3df4152813f07c24dba09fc01708c61ec409f80890546005c42b885f0a3e3e32231c2a30112363408f842b8182383209fc85f06de1fcc42991ab1079022623d800d035e075409f8089023e0a9c2158481018238646ee8e2b0a120cb424a8463267112066cd8d231ab236a4284832d004e125415984638de21bd4386902d24b61d0a215c089054e10ac6cd8d231ab236a419680272492125495a442b85460a9c011803b00c219ac33a842b23be38ac9248ee28857008c03086710df61254a269339068f0cec70c413f854a022400b8fa1054a0a9c7cd832d10a1022615282a302964dbc04482f3023e11ec00682a5035e04fc0f88eac827f0a941538f9b0046385c76d80c1065e1aa2059d05d02d1022604480271a4502261538d9b0552368415282a30296005c23d84810112075427e854726de118c93190c520e634f2044c2a51b2a0a8c0a582a9011207c409f8f8723d202cc40982c9102102261538d9b054a36541a382a31a9606f4357902d0112151c9b780e1892a10aa044c2a51b2a352c0de86b1007a06841538d9b05523684151814b002e11ec14c848109fa4bd40fc84851aee038432f80891ab112162438019047216ec9ad826488c70a9c1548da11b3625046d5442b8a120cb42914347890e092400c8239054a0a8c0a5847b001a06bc09f81f9054a0d1c1798f3f1eb2092c75643479aee35fc1258d4a827f004c240812f83e2074208fc11f0032416a08fc01705460a9449c8e530f9e03ec3f940178f76) (ReplayFast.packedGroup 6 0x31d291ed0f71d330a0c322800d06ce4844853855d06da17a40e68533033637847d9865b10a23a62890c7c707ed29463e791208e4f1c9c0fc9211184648f41b683671f662944393845b0c9a066c334865b258225040528533010e0c948e388f5016642721fdc06f0b461f1c07683faa47b07dc3934a5185021c9a51eca5114de03c451e5239986e2fa48d58a5ea3db29f464a91ab17fd474619d832f1b3910b622d91d1085946d60a591291f8a3cb46d58fc71c5a1a547d15199a3320f8a393c72705053a6e224840707bd1c9e8da8669236a48e42748645001a15642f387f1084247b41b3873310ea17941b68567212e471c0d7876101b2002c74d872710e6442c02f8da4a47319140cd800d236a0db42ae8c232422429c2998a811f66196c4a08e99983e3a6274dc1b317463a6c5f44e99a38e17a40a580b30fe6410c0d98ba317d215cc1168e98885f03b4439442da5c210b42178a7ea36b43dc3229211005a46d40d7523581a2033c0c5411b823618da919c645001948a61cf80f4a43f14e45405219811a0c8a164c11902760b2434442af892a0abc291521790ca0732903c6b517ae47a241cc8390d69480e0c1808f0f9147fe00a808d1c65472621891c887530ea419f51ed86de11128efca1112ea2bc4a0e8aeaa3bb0f8c1ef8409088938ce4338e32a39310f450e41b395c206cc5a44bd182462f427bfcaff12ee2b047bf8afa9bef007c6fb51b988f24c826fbc1e11bed06ce0d98ba2a36b12842f4486d8c8a17a4903862f10d946b635a91792339469e4c082771645468661a858d186d46663e283de9d4f3a9c6f651918b7204aa8c2c4f324224a222c7c4210b1d268e07889a2a2fb27744d680f1133545ae248848d1e1d3bd66f180811de9459e0ca88b8a2cb16fc1315163822e48d48f6515383123fd410c514b81b243f2899c8a500b62842895c8d300b62bba7edcfdb122d440e2df826697bf09b45ef50e7a1ce09dc88150e7a1ce264a890c51709112f461ca83f487434b4c1d08bd0873b0e74222511ba12a47fa84ed09d1861175e31f85d6a22f066c5275073a22e41cc0025117820204144aa510d893215bc2cd510b87be0cfc00251078ade21bc1ef41639a46058c70b50f58c6618b42f640f381e6408a86fc62f21bd439e1378982a1bf145c2df50d781d6059a869c4a10a414346174814aa17714cc3f9943283a742840e950afa0464442854c86f20dd3fc65f78ff1175942765d189bf25ba30d2407c645101d424e25a8850a11b1cac4ec50779842427a83ac56f209141b64298109109241b243ec64910f926965038a05137203c44d2507381f628ba838c1e303ae352a836c0150169419e02581caa0cb16fc31b505d842a085c023900ea0a3011c0e847eb801e1faa81ec97701f6284a3cdc79b15f140e602682e6a05f3f4c18350298786006a809c4352545403e43281d0902708d440947eb800e1faa08dc11b0b8212227ffc9cd04da2eca7fdc3c11c593fe6a2c8d229fe303c462d4fef939a26ac07889989fb722b448e88910e56246a7ecc937126a23cc07889029faf0c1c1af909e9fa315fc076839302553ee69c091069f6b12d48134e739ce636a2709ce131a453eb63f894309ce30404712c5931cf937261db83c11c4936fe076906e9b7736ec6e483b51b7d39ae7358e709b7b36ec6e3832d1b793eae1e083bf1f113e9e25a82e88b7f170c2df8488934316b44d04f9b8a2a18da7c3c0cd0a412e6e5cd933e8bc717742f186369f0b040409c4f7d81ea1ed279ed3ab247a001270cc1e71c313c5632690a69d4f009c70c4e7f8076513273ace29287a3832739c1311cf51fae00887ea9cc318bc31485ea9cbb00846094e3985ea4ca2719c12b031538861ad83769c3f15bc2444e1989224a1a6fec00b02cd37de01c84a724bd3776073801a9b43051c2fc91849b37127c1e592289aeb35d40808105110d35d644b80fb116510463f884109a2b053c20b4d0f8fe2104a678c1510315338e14e82a11e29215e3f98856999f3c9c3028f2c8ce7492496f86728823145419440178822005a65dc7f10831314e326886898130f2c9364ba58a5e087c3c34a938c8a13cc8534a5da81609ec3158a9293cb0c64300927d06b526be220907f0c5611aa4a0c637009a2f0242fc43b10bd22161a6909e8097012c023818a80c700ec0f482f5026200840314883892e42ba440c02b10a521fe32093891ff248fa43ec5bb274d21ee26982790ba921e62fd902888a70c941918515082d0136229804c90ef114c8b144b588a612d243ac453226521ce22992f882cf114c0b3487188a64b9a437c453222d15be229856e90db114c5d2486b88a6469a434c45325fd03b622980ec90cf114c836486588a641d2431c45320ed179e22985e690c3114c7ff47cb88a61f2a390c4530e4118de22986368317114c0c5485f8c724fa23f0c1450bf6461207ec0fd0fc1215e3f485ec90a7114c7f8485188a601341744421a3ba1082427c47f08f213f2426c4ab0d4d13ee23c84fa8eef076c3bb484b83ea49fa3bbc2f724ca1dda229c4532576343a424c0071cfd04be259812e908f00ac0844845896613f2342c685020d210626884d514411efe3df92b888ab04649044243832e09dc12144539082114c22a8421191e320c2148a788843108c53f842114ed108e21184351911))) (q (q (ReplayFast.packedGroup 6 0x415407782b11efe09a43248005085e0d941f687b9064a11dc88243ed993e01445da8c7718ca30ac1f68c710b7243dc2f4442f84d249c457a8bb518ee31d45d48c2a87ff415407782b101a2033c038806b060a0dac1b08c17220a006c23b80ed08920c9420983fe802f005c21751d581de4c341584ef39cae3cdc11f8ef2a0ab43dc91391d5154203bc15880d107c60f7c2909105242a11e4022804110ce019c977410387be0f8c081840520a94756158807100d6033c068922724ad03be07791d501de16740778f7f23a6327c96940efa44e49a2075c0ef01d6062a934d04b1efe474c97692f505060f7c3728235068e00b456492af24d225fa97ac2b101a2033c038806b24af0f7c076801a8ffb495c3fe8afd09a22bfa976c2b101a2033c1f183df01da4bb4016910500f611e40228867233a4bbe20483aca5db01c4035801a856341e4423922705614b9e7cd83269c9b09ac4d34ac984e609b45644e2185061b945858dd1068f3934780823f1dd50ac603e830324e201f41818c9f056200141a38f7f00a22bd448f8c77176a06549b58b5b21024afa158c34700fa0bfc18182ef263a41e47bf802d220a01dc23b8479007e040c15886492646382c91c8e2085630f7c1f182832192519415852d5a09e3e0a678c29319e10d1e913807d0606327c98e914d1efe0d1c969cf2924e242e21a3c07d05fe467418182ef20f23dfc158923908f24412158cc9f06ee0d0c96987b91bda3c247958f1d068e0ac241ad2d51bce20d478552d5a5aa0cdc19c8df2a5ab3cc419d8deea5a7040c1ef848306320eb2968c5130a2a179c99a52bf805a42ca4b7d2c312de03ec452821f14154aee6ba82211e794ae62ce8f2ca54743d4a08528d84ee09d4945c96f12f916862b985a09387270c07d8a62a1a700b484290d32209386e70d83e2a50f168493fc5fd0add3e6e2898f9aa4bb496c493821d11b91cce65f8732827303ec09c43a7880a0e9a014d25d0052009c6dc50bb93b240a66458c93283a29ea369c0e70da53a7632485bb21750e761ce83de9ba309cc0024dcd9e563c7419a8dec8f8737340408e9c88331f0c6e8408f829e106404790288e671ccc31b527da0de0cfa939ccbf0c6a18da938cf091bda0cec7955269a4d249b679b82411cad49a60ef8e3d04823a4a932c47d08ee13f292fd345255e1f9a27dc47f09f5362e1cb8d0e9753045c6c5484190822aa426b8a1e95072ea45415083a4be420a557c21f155d253e4a7821d044223b24a7c94f04362e4292fd25f043a0884475525f971e086c4a65083a1062c7a391cb1116422c64391897ca4bb379c0128e4ea4b7086c1108b60a4af2b8461a84d31865488e53d84d314f942e663c8af509a631da021c043244602a485c5079801641e291cc3e307be11041d651b989a624a28a7cbd7097a1c42757cf2d1de208fc72942af9d5e3d0480b8509055d0ea61d783a8a02f3f0c0ed8eb69eff003498e8f7f0c8a48449344f7f801a01f41af8303263a0da441d8051229e400c016901723724b048828cbf0942122c059936321ce4d3c7bf821b0dca276a8dcd2110fcd405e80b82829d5f3abc0ed8fa8a02f00340168077008200448a7931d2422099c80b9104a29f00348404ef99df237941978ef6a17709f4a2940fd831e03f2238c33b08e10b362c982cc9f0b14d485d4d4384ee3e12211c4330845202621288088fef11dc3fb49e5804e350a3d4c4830f5115ee2bd82328bff14ec4f240658bfe01921d5c405078a11dc193801508f20eaa039c07300da006a876c4bb0c6d1ece0c787b2837706840dd4557831e155a3d3c02325a911c628587a684230a3c10842d988e20b6285ec63f21d9047e24a811e9f1309cc9b040918c7e0242734c639273d144614f85108d5707843554941885a2504545479f9e123b5c7c78ea91ef23e347068f3b027e082414e84ab0ac61e7a1dfcf891f1e0efc7344f81986e30d452f89bf1ee630ba006cf8100190db63e4826286cf48e4618400d86da2a5c7d990bd06ce00349088c2304ce19340cd866910ca012c3ce436da17a00b41b68367229e003403d9211268542f685e800d229e0d9c54b836d093a446e88d84fea17b453c1b6915106ce003424e930f0b7e4d0a7c0d30d00190d9e006930d06cd214619d87c3066a076c7c0436786ce214485e51b5801e073a428d14f0c9a21442ac887100164212428c00d04ae453c326819b06da387412c855d0a6a412ca25929123723ecc42883df236946e606791b92209453e006827b217932ee87e89979dca36ac7e28f8f1d72265c79648058836201465d400d801a42f22f7d14f0bde3daa8bec6951df526de8be89da934728044db89a3140549364a08aa7086e2a2a91fc23b1e953d7e1968f5ea47b122c84a514f9ea237fc7b58f5d092a009c291914f24f541ee32285ec9fe315cc8214dfd9bfa06ba5f4c039094e41ea541ca831df52e8e90885f0947b30d45f48c3701e22e8a4a0c439087a32ca393cac5163a2c6c0788ad886df28f453642278412089a006c36f03f200321b7c00d06de1c9c1b6923d1f663fc49088c230c9a066c33492c112823a6404388f4a47b07dc0064ff18502003274ccff118b900361418e9909d217942788645001a0d9c1b78727247a3ecc54b85590bce1fc439984450336214484b8761238e019c99980d9067e) (ReplayFast.packedGroup 6 0x20962ac825f0bb619142749233104a215c7cd811f1592303e0598b0b959e284c58091ab15f5214642881d703c63522428cd6103ba3a1208fc25f023e12be2ac84af0c8a17d443583fc895f156400684f10c8a176c2b783fd0fca21448728372823f097c6bf904b1d423bec0ec8f6b246613c43228f510ab2047c2f685b923be0bcc7ac82eb05ca21241a68e631bf640f208fc6450a8e15bc3f285db1f363b44607811f1eb9097e12f8df90c9a126c24e9094893704748608deb159212bc27f849b10ee2f6432992ad1c3a0ea488583df04ee2c2a6fcc25f247a097c24e904b09fe12c477d8d7f1ed63a847a88dff20563d643bd81d905e60304a264dbfa38e3d4212fcdbf0c9a4c1c0bf81810ab24214003800b216a44644388ac904be21da6f5d453159221da6dfc2ef0a8e0c046df4ac9a0e22b226dfcf511afe3dac6ff84711da1054600881509b7b02546944cb387220fbc2174cad88824112409c49f102646ba638caf10c2e2ba254ed17915392f0e0068372975318bc2da8a50961307946d34ac99df62a866b281dd1d19147677d851d1ca52a765ec82e525e612e413241df83be2a746a541df83be07746d34a9d83d2077475a4a999afe3da47a882f7205635fc7508f691bfe3d440f089f0811302246c64a8387be0f8c1f7866087fb12cc1fe44b58c6e12d42e34151801e054402549ef8b7e09824ccd4270acd25be02c81950db521de43b897f04de25c243bc2771591218e025911890a344640089356904b17842b788249077127c409c3d105791f0e3e1826b04e626623e2c7c504e609d44e544bba00a3f4c1f983f509763fca3e2c7c515dd1f0e4ba826d157d1eee11c823522e51c8e13982751c991b7e08b8bc8881317a4437882087ff0414080895c829b190c31d8cb28243150c8f240ef8fe2105a047c0eb235101c631990de80d711d485540439456087453d403f807e01061ff90c3007f412c87b9227007e010c1b58aa1268a0d9404780d101de4a6c7bf90c9235e00b48829215255e11dc23c804110ce4c540a88325046e102419f83f500d64c3403880b318e22d6c63292fd176901c632387c315c901ae05987fd21fa3f12021d22721ee01ac021808f007e034406780ef1efe305c99186490bd2218c2da85b91b7e0cfc8858071266204845618b0716124cbc50b4121a02e076c2a68f3d1c8901c686b87bb246901ae021930d007d010e047859d00d60a0c01f8f7f01de023c8e9910508f2010c224823315064cc465086df0a9a3f1a035c08f0b3a00fc0358071217e18ac016925e80e33dfc04791d301de4a6c8ce806b04d22a8401f80d100a200b48829215255e01c423c8867194244a48379373202e0cfc998854d153101ae01f806b0e4642fc3159105029a11e413281210ca51c8e134806b01de3dfc8e9808f25364674028814d00e243f465093711e82405c0ed833b1ba901c67e28fc71dde1534391406b807e3ee401f80ef1efe474c047806b21fa39f47e28fc72172153408089d880d70d840358071102648d412d90b2902711240a7921901b11fae3f5897a8f870f842ec823f0f86076c6fc88511e991fae3908952811f023c5509345007e0344016922700f60f7c1f18a9d10cd1f1613b8974811f00fc06880cf06d6023c91383df07c6519407691dd1c65023e01f836b00d601c406880cf25364674882922708f20f7c1f180ed0f8a0eb4202808e8f932bfc10e8c908c8f30cc570821d169100fe01f90d30c8d1c864b991ab1301191e01f80ef1efe441484092bf21064a3424545d99b7a39ac19a833b1ccd110e5608b0114260b34567403f8bb200fc98e907901de3dfc323914d005a44148408de100ee11e4991906f04721fac19f881308864cc2323c03f10764a6c2dc802d23e11766913931d007e41e499183e307be176432384411c16441c1d645d987be00fc1f1931d264641e441d929b1efe19247059107075a040c1bb840906b606040168876807f489c01f4443a80239140ed8b08807f110c03e80ef25360a0c8ce907910763dfc0169105210201dc3e4847708f200fc837833f0bb20d740cf832526421fac390881307c236f47358851194117660778f7f06ee463c39085d910274aec4b74721a4ba2bd2221c3df06fa03bc94d8283233a41e441d8f7f0206441423c923906ee1acc84180b324ba25dc57b8259a2b62bea077c0ef002a211c12c80ef10764d141b582ff060a003c8ed8f7f00a2110c4f787211b661672390cc9f0a423884409872093df110c12c80ef10764d141b582ff060a003c8ed8f7f00a246749138721993e1b942908cb1195a32d44f78b0b0c8604646e8913688870964077883b268a0dac182800f23b6110c91380ef268a20ec1b5800f23b60f7ca3283e28887489c00a86e50a420f7c1f1910508f20eb420287b907db47b4646425981de096400a884684b3489c13480ef10764d141b5830501a2003c8ed80a5002a3dfc0288c9f04b20a0c32485e90b6a16e45e18e330f1202341d683df07da110c6f5425981de003c8ed9345193e20ec17f830501a23dfc986910508f24b4c8ce801507be0eb412c8788885f3e6c190425984b23aba158c6770df60ada087c721021d03be15880ef07ff0344067888081df412c91380ee87db2ed463b89d11c0a31d2128d30309060942077c0ef056236cc64f91d507fe)) (q (ReplayFast.packedGroup 6 0x2054326830725820df412d812486fb0df485388388f9f359c7988f0b1bde11c476444e39e720a0a1bed2111fae099a145c23f0515096612c82af89e2294212cc2590c9a138c853425987c60f7c1b484450722397c1be83af0166138c1b48e5f0a8e0bbc3e781a904b200fc85882af105d119631e8464934316ac4d04e83a1c60fc453c4a51a42211ea271c36907c6397c27144eba20e3cca271c4e309d6294270dcda903b23ada528c39d088a3a6c5284df59c360c8a3e7d2c1073a1f3a12cc97715ee096457f4d919b22362419a8d1e871b3a0c1c68e8a872b00541ca91209bc736e46fa823f1bc52a6e30d8a9a93633a4c71e823f1d0521be229841487630eec1d88f248d6b42d48288214824b18cc35a8267024a26c225ac86f09693cce17583e31e660f7a5cfc29b053a3dda2bccb9f23562f9a08dc8770af2046a368c43d0da133468d88cd11929409e21a843312553c8e2f290ac954f22e44578431117d03160ca80c4897f18ac25f4a9b8c72181a295c4910a5510968e48f231445108e211842114f22a9c2128a9a873b0e74224442b88563c22540c1cd150241148764e279c4e3c9a668d1b1155a10cc6684e279b4a03047134f33888a101c25a4f2388662c721dacf23076a3cca80bc63f0c762ab27ffc7e90be2139442b4cc7883e2a8a5f4c4f70a4117060ec8be88a57008c295420383b6080a211c423198d0b7e2e082de9fa30f542ce42cf83123f42150c2a1059d080630d8200900b1fc440243a188f20e826d0c191223d0b5e14e82d697d315345f4477788523682295c4a70eed126e011849a8a5314a429586a69c0338049004ffb87e21192335c2790cd53fde873935f043e4d8a7f9c5b104c50fc60cb83f0887710ec1d24fdd85fa0d6a3e3c4331fb91c8e89087c70e453dfe315948a9efb0c1c1ae82ec9ef718fc2a740eb81d608c27b8c0c11ca5331ea278cc685bf0b7c1f94f6180163d7e937847f24ed3d5e00593769ea72be457b8ac1070e2b3a7a7c4a71e9b124483445798af20fca3d8c0fb0f624e6238bc29310a5053e0a787168e4718ac3914f41988e134c624407580ea00fa0f9c1f3007d3cee97290389e0f35dc79d82f31e7d3bbe058923a929f253c55e8b21043e235264dc3d91d420eb2058d0e5193645e423a80b09a6b076469a4cc7991e109c6634e33936635423dac7b51c662522768c39b1bd53a86a3183e29d33446400390849437288c50a8a13143616341544a0d941a2882742d48317fd395622880a10f65391657892d715d538ce45e89512356242a3dace331c8a4b74454872b11f90e6e3e6839b0f6a084a70cc2211c31259e4b38e549cd737245074e6799362f5a726cbd7060d2abe5578ac69c8b252c47c80f1120d38ce44688a1111e03c44514e21977232345fd80f1191d386651b821b143d385600481ae9b87088410d8b889a7f409c10c49679a7e03046e1437f92ce03041bf4e0b87c63d0c1ec43b39e0e3c441d98f0a9c0b4444802923a9bf3453c6fc4c9ba1ca45e43e68c9b042537e63e6847f0e2137ae109818503123df2337c355060d039e10a87cd042618cc31887b501ce19ba6e4ca1b141644b450a4dbb810a1e9a3a5c52f0e952ea621a8950897f18b425f47238e460fda032c06504611dd624284970ee917f604187a68a2312ac2884357846221d411980eb06ae17f24f0c01124ed25068f58b208877250421d8439160125065118437142521de3158722874b25049704093812a024a08fc3a50bfa047a412c2330bfa21d2391c62f0c66046a291c949012a2a92159c2b30a4503fe07f89e11ef60bd47cb47178fe2106a1dcc02300721c5a1bfcdbb1b920ee470a437386fe0dca35dc42d264a323a193c009034e4544193456b802215aa2f7c0e710e10b9617282e708fa499a2dfcd7f10ee3d42044d0c90111126e17b8e188113022439141038c8a21c2044c08909e6040a044c5ef011207f4983817f0662484413240898bde2094177864d0936069c97d93070302151c5d48bd928a6194c2df92bd259e387428283a9221639cc70986bb01112ea67fb864d21ce00349b18559221a21d4a2f8f2d047a3bc2412d30703023fdc32685ef001a151c41284f51fb637aca2986530c664a444388e1d28962ea4369833f169937ae00684f51fb63a641b78fff237a1cec8108a3d012a20b49b380fb13552ea6a2f8f091aca3cac6f684711d8d209641287c48d770cec35d4ac99a9a08246ad4a999532030469e83c11b552a667fd8dc0885710ac6c645ef8e46209400685471afe3d4477d8dff205603041b9890f0bde0d3443bc2f31eb1209627a81028f3f510496042278182089a391c1fd02051aee01391448bdb142c8a242b3a0620aca2d8c18924050cae32092b082c70cac0b183371ebd0cae7ab8f7106563d82257c19111390fc60cc8193110d0cc6391887683bf46ac4d54103a192040c90892890662077c78a8bd702961f1435d91de8663077c08183071e2a2f5a0efc10324224a241f881df06610fc6081854715310cc643b826502fe4c1a175c3df07e22a0a12fce1b2069058e7a983311e9d040e8648102823f21bc1d2410384be12bc825811f04be13a491984f10c8a151c41285f521ea17b443585b50b7216c43e18505046640ec84280070012002c00e8ba905d6040c9b7879f02c642a419d833f2289) (ReplayFast.packedGroup 6 0x9dc5ef4fcda90e32ba557caaf118111be011846e9f9741f4044475d8eba08da161c3d705853e6601391249bf3412c2508df9060d3bb67768e4f047e3c422c4c3d10b113d9e7b38e77026236927cbc50b206e407a7c9c0fb279d10de21b939098930cfc1ef8c489f23081c0e746c98c5e18ac43286c88033192413e80189f1714046d343b589ea471c1da4f8190ee0fca2d8c5b100e20992441c3c111053dde19d944c908b07c44224f4180760bcc8e04f3b83e23a62799c1f92109126e18091c688df0bdc2a6848d093611bc1594edf83ee00fa3afc48d09b21d7c80f4edb83ee1b02759c04b21d53abe973801510e538c61a68306982b30545f0407380e600fa3d1d41b26810ed60fc87a28767016c46343b187660ec41da4e2f8062214a4f0c47908ea27849374125801a04925e1c86b23210dc65e183709bdf0f548d74ddf861644026ebc17322613636279928897ab01646094245832e0912142c28520812b1608c8da2950700fc6b247ff813e14bc10f87fe93ef494c0c3484384fa4caa229c07d1ac9108632190f1217904460188109007e066c06980ab01d23ecc05281111086114c437904b01b210845414843822246bc07b897b10862c6c50e8b1d031e09f456291f3236e2b62421c03104d21724141800d163218fc2e4897b01ee066c0848853257a287407480a9240e063c587884324a10c5e0cb8317026d04466c6807f0062066c42980ab1bbe044420e80f704d200346eb827d200a27dc4bf897b27c226024fbc9f716222c7c9058b1893ef10744fb8a1d161e2c6c0c781190c7e16ac421924e93ef27dc5ea81191431377e0068dde9baf00c40cd8853015601fc6c6800d1bae377e1b58441095d375e018810900fe0a0c8c4803f10920f4c91682951b1a391437788150b8d36366c680310336214c0558849007e0bbc84b81af08ea43426c6c03f00fe0bbc0cd83d3235e27c2663c2fd18e503d68fc859d01e932ee01392b5228d304e13991e2978b47e401f4447895600f42234337866e3f32543c4ab19752a0e580897728722bfc541941d14252a0e1348db2866f0cdc9ed8f8c866f0ce419b8e2a932f4e146b2482581da115a401c4410722200c235862f26251e8e0f881fb01111d6e5e294551f3d1d664ad843d13991b2612e81cc82b7064404a815a8d8347e407a452b80c21d6493a44b5822e063c31f939a81eb03d440a80f500fe03d482d80e9006207b436483af03aa09a400691170cb60bbc25a83d30a5517f607889568a5702dc4cb813f0bfa49c49b88d8d0d820cec691852b1ba917f605b875b0f463c246b28ec70bfa37b23d1d3851bde4c6c00180390f4e375225ac7a309691d6e00690ba896b108c05b84b48d933ecc54b819d0316029c1b591c706ca1b2414a84410b5e2a1ca238cad1f4d1b268e38e0a888f4a5410486c881eb07e407a439f873e111a36bc62125491b363ad86cd0451186e30d9408883f0f14162437d998e107c1be45c18dae3c9a275cf27023f37b419e8f2a81eb047c54b8fb303da00342758035262a066c13d82950cb64b9407a87db104a0f141cc846b1d5e02dc2e084231505170605b91c705f6108c2e08fbf1cee3ef46d280251825349611f8ebe8b8336547d08ead1f3e170476d45f3853a00ec2f94cbb841200f49624bc5894a12ac75a41bb853a082401e81ba95072a0c6924ab18926123479b4a839bae38bc6ef85c11c6113ae08f8a971f66066c3a2827b052a034c97280a707c613ac5418ab11f4e32b41744ab18336034c05283e308820c8c3a28a87829602cc7c04a8383361d144f884eb8336034c0538a9706d60c1c2758a83178903d60cd92e5001a069c3ed882501e9171e1b09212823f47e408f819d150e034c1b2907d152e3ecc0f6800d034e1f6c2e39195235e0a5422388252451171e0ce836b152e02dc558814b2252265a2bacf9b183d12d67598da51f7a3efc79385c11dbd047e83e8a971f6607b400680b7034e4c5408f8997033609ec32d829525ca0d5c89480a70fb6052c7d382e901ea2ac41cf9044823f07b498a81a7035241f454b8fb3001a02dc1b083070892066c13d865b052a01341ab80a50fb603d42ba811f21161ccc06c8cba823f0c1c1b09315001a02dc5e2811f096a265c207914a8aeb0fbc25c85750b8d383627d922a85170f842ec83c1051537de30d85d08ff731cc49c46c19b523adc3fd86c09b1b38346c68ea91bde37da6c8d37f1b213cc684885d69d933c2c7c8854d1f2521064208a1114da134c53545258a16149264cc4d10ba9271664c89c51e810b0e24f82c293e727cca024e9b811a0c92745cfcb1d163e5c2498f949d1712342478f989bdf4ff47c5452589261494818900899872f040a54c9b8ac6491437847df95d61f7c62d4c71977603c45fe440d881a48625d4c44519352ac67d98f3a94a3293c7088e35066e38ba527ca4f1f2a0ce47e44a4f867a0cec7c849f1801a293a41ccfb30cd2419a3efc4d709a63162369caed0a3e2bc216cc2d9248912be5718aed142231c4570437d884e330a157c8c711a2147c46a425b9752252212cc18f095d06ae56d8ab1043e230a092c259024a1b4c82d41258526193415782590a8e0bbc1af812503aa13d413d92c1214e14d44f481d3035620d47848e8d1bda27c479441ab87921f7c0d5906c824b0abc12c8283007e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43402188dd04422ad45158b3923562d7c9ff90c916c609ec0788b28821b010c10f821d118e22bc480892b021a0a0413d892901e223c2086d0c923562492021c10d14fe010c8fc810d14f628ac4ae8a7d0a5e163413b824300a201d452f84d10baa1e0c3768a5301e23d5451f8a7504f60be42874243a3f229f42c6895d03363ecc54b92e514a603c451f827b14ba432483b8a790a1e090c53a413da5ba28fa021c043021b043481e813d0886191c3d38afb0e5610d457f930d1582520c56747a784e60874814464796be1cac21a8b63261a2ca4a418b388887414c5b2413d821a383c134844306d6191c1b2864f207a1f245b28b61156a135409e8b63261a067454087a703b51f26086903d01f6383c134844306d6191c1b2864f031e414c3e4930d033a2a048d7841d0f4e076c56791b715811e9e2ef89f30f4d1f263fe813d0f91414e649821d160104f607d86391ee6163409e805f1c374d7457c410da3f2043470d8e0f208f09ec4db4e1b93ba47e44ed858d13ae277443c89ac821b47e4221818f021a325464880fb0c7604546688c8d21961cec810909917fd04568fc8c951c1e09ec5ff8bbd290610a49ae8c86821b110c0868c930e563dcc645935d19090436221863f022a0dac707906904d209ec2688c8118022efc116810c99034d747b9928f176d045631f818f022a323c131c0fb0b1a3dcc13b9251190631f48b7928f1771045631f91f90e56386c07d92dd177e09eca05862b2412045408c8263283232027e7d1f92031110e221804323f225745398a7d14fe162c03f859d1f9d010e0218a12a07b27644c4821d12ed406603f83f72031110e03f83f708862d6c63b821d15ea47e480cd0fd2909110e03f819b203239f487e87451b664c3413485930886324c10e8b64a033066c2ce93750e8a36cc9868f2304d207340ed844287ef03ec1ff89d0873f0c6c1cf83f6a00f13d49084f99883a32f2172c34d05c93e36177860d02953ad624985630d59076e0ea803f03b520be0788aa883b720bc0ed81e703b23ad20edcda7105e076c6a549e183da27840d74f5fa476401484f432d892a0cb480c874284071c347ef82029e930eec73e4f4183e2423a019c0332579386e13b8c948e9f09dc3a74af7926e24cc28f891e8d53109c354474b85221d2a579cb0b06c62bcc57b836915c12bde2288acf14260514585800d118e2ad404f8291032243241348977207a016c16491c515ee045c79c8ac09bd714e499346278c4e0dea6dacf93000a04144a94dad8922450a6bcc50b02f92666259899898a721a42f84bc18b9a07a493a4ac983aa401a1f3cac90ae215cc82592c9006a0a041f382951bd641d40438f2a93d327a49604ac9a096128c425c2810b350f9e1eb859c827f055c6d64103a44a002c1f3403983f2412c7c6883721ee07e401c8d291ab6020c6b58f41027e3ccc0058009000e36d424b83c11f32411c8e88dad0c6a08fc6bc8f5f1592483c081835128920c9400692d0820743dc51781030cb6229a081c1f914163ccc005904b1c3204942ac810318a6425201ccf491e66002c01c83e71f8d00e6799800b1c56212c0fc90f71e82001c825849d092e0f0479580c11d6e386c01c925905de4dbc85684b11782040c27f484b9e66001c4258f499e823d2411f88371f8d3d0640a8e7a827f205409f8e7a8ccf03040ec90910cce3d02803d08700ba017c44948378bca07e479184598ab61564886413f902a07e487b8f330016001c825849d1b523e347158f2b018242c47a490071ebe3adc70d8039106e3f1c829813f24b20bbc9b78cc709621162858c1f91c5643dc6d48f2b0182055c134823f1f8e1794791800d01f6228c00684c10c1e1e443be85d5114142b617784fd09624dba855c00d12f942a6461800d15b542560fc91589ec70cd47b15091807612ac0ec92949f570dc409283769f5307b47e94f9f85ee07844f5494192822bc2757c05b11491b7e08c86de9c730efc7d583bd1f8137de49391b9118d01de03a80769b17448c456452b85ea00ec2954b9f880a049c757484d853a21324fbc0211c711e9e31b884f24ca180a3ccc9f72725184e297820e878b184c6fb41dd89661f320aac1dd1c79054e01f8d3081af07bc01f40378106125414d850b02aa054c00f879902fa1d4c3d3863b0de202e438693050a5e15543b7817b01ae00dc96f43ab8f620b047cf425187560f141628009001609423d8cfa9066a38a21d0c467089100060988000872b120c1d0431b80160e52168c47f1b1502be057831a84b3064c12c429f853e2e7a150c2d10541144e08087b08567144c988417d892a0aca00bc17d002d38660ea8e188ceb09cc33a4d8b88f2362a845c27122c53eb623f8fac833b0674840c44119791cde0b7809a8c4f14dc1b84349851e18e42d68626861702840a3830b02b61a5c38a872f0692187439b5079923a086c5ab4d219a3e34a49318d20a0df10f48db506d8c7e18ec631410d821a1952834c27b050228f2833d06106cd0ba61fb83f509720ba282ac0cb225e1ef2822c0cb209e20c22ccc59909da148281cc3af24f940de82c93490a2d211624e884480070bdc248931b00061e9a702c2071c0908ce25191e680cb01941194e6f866a39ba1a2c64b06893eb62de8faca06b06241319050a0634464044501fa13e0982804c9a317bf) (ReplayFast.packedGroup 6 0x2ddc76d86d881ff00ac00281f316ea09dc55b803f2096076c5eb859d16ee163407f8b4d0f460dac5b841f38056066c80a8b2b005628bc015800501f6063c5bb8b3b20de2d6a015c19b015200ac0f991f9007e034a087c63b0f2d012e025900e8057043c01580d283e702a40cd80d3007e4fc400281f31dbe432428941f383e601d433441f383e63ee2370c659196907ce2ce800d03e643dc360850083e7167473e912901521b8401f806922c207cc97893968dc3167400686c1138a39e236cc58d1ee904e602f8273027104fe6a0813f1a510a260a28288865722bc53e8a71065629e236bd07f07222a5236ad0852096001c8184461807611821dec3bd1e91191e3e28a1115de23145768ae712ea4d640c88a8e8a1f065489e44f59b0a0764751415589ea055469844f583c6075c69644e7831e4e320a6c197031e29e208ac7ad09a21b5a086c1051cf9010e086804327e2053400691f9136e04546498c01192a2efc31f92dd045a323c32a836b21921b64834877909a24e2208ad1f9090e40644db8115172e2ffc39584f517f504568fc84e7177a520c08a91b089cf1cac0788f730daa2ee2243ca3f14fa294c0788a7e829b139c021810d27e205341408487021a010c9f884e7029a0a04287892b180232545df862314fd143e086804327e2191c2878bbc8dab4d745db464789ea2ffc53e936d290513d60788a5320323dcc9ae8bf8829b139c021810d27e205348648a93090f121c32344e7808604349f889b70502110c0a64487821a010c9f88487177a2efc3958a3e890f4b745ff8c9514fa3344a41414da192043402193f1029a19244db864709ea043402193f12192053432489b7090e191a0a6c043219204349f8814d136e139c323cbb9124a29e4646862317f5139e086804327e2139c27acb97177e46ac51f44e7829a043402193f1136e121e08686e123d90536864814d07db27744d6824392ba46ac4eb414d8086090c14b8181219204349f8814d147e29ec53f8a7904da045c32192a1227229cc1b384f707d9053602190c9021a4fc40a68b97177246ac5df414d8086090c864810d27e2045c0a68bfb01f609b411680bb19f2467c672414d822e010c12182970302432408684f509ce13dc27783670faa4f2c02d84830b6a121c07d8c77029a2e6a27ac2970302432402183ed00fe03ec224842d04da3992243c5f109de215a1f6c4870a4106b60d481f1219a0c1a086c3ed021a06b402190e51f720dda279c8af22aa25721f6d0c9021b00fc0218669021a17241f68269035a13d46fb889309e616343d187a7124913d60d683ed021a172414182690442276402c8195192606b44ec810d0b9218e42c688b718fe04a485d819f14f63dcc80c89af190913ce495822119250fb64bb810d0b922c2c5808647142506b63268043035a09169dc8296835b193402190a704d219341f680430a72003408685c922a63ccc82581ad0506002c438911b221a0bf41af8fab233a406453c8a7f12ba091453a43eda0c2010a086c6d5021a0bbc02190e5258d04361f6810d00861bb427984f120cd13ce1f686d509ea090c1108a7b17fa438c27946ed8daa0fb4086892b160230dc11084f119251b56086804321ee19a234cc5b920fd0fb657f810d0d320034280836b07d91a6602189290442324483083ec821b010c0868aff0d3224a41108f15192104360868699807e19a4021410d821a2c0427ac97714262b3c8d58afb219209f48d78ac1083a520a086c10d0486088464989d914f62ff40ca84f389e6107421a91af191513ce4ec80fb236e460c1318bba848724ac44988af1202438c07d8243236e460c478826384564dea121c41d086a46bc492410d8902010e121810d008600344958b6504362c02121c0430c9a13cc131804304860434006892b14fe3254647918b177e188c60042638086090c08689e909ea3254006827726821cf4346892b14fe30dc02d813884872774086c263021a25748d589ac821b0434021864d048613ce14084f3107e17c2121c0430486098c0868a7d0b1a09dc3d184c113d1090e0218263021a28cc00688af0e56110c494410d84c6010c0068243021a231c4578273283904360218af30daa098c21a82432872043407d863d008609cc10d920527be2d245ad82f989e23e14960426384c61a6436a82f90487090c4bb46d59456086c50942f98d321bb413182f9219209f4134819f00860da407d86d516522ce47cc94828dab065410d8ac1159e1b5457046998dda098c17c90c904fa09a40218369001a231c46e8893115e23c44808ac921c603ec34c46ed84c60be4021800d021a1bb444987a7915e40647b9935d12451bb6131810d05f21bb4121821b145640647b9935d16b91bb650989770c8f40647b98e1a85f3010c00682f884c7010c131844385024612131c043088629e480c8c8d0c720034741826313ad110e021800d27fe462c1b1844311e224a40788900888726dc864826908862ef453e8bff18da045c07d92a6888726dc221850f947e320480c444381e24a3c52942f9924a2bec10d8b5e8487010c00689890436224a086c043001a24a457f821b16c5010e021810d124e496c57e8c9305f2322c1218a7a85f34ffc8648c9104f631c2121c191086a42346488745050227640bf80fb17fa460ca41822b263e2eea086c10d16ca)) (q (ReplayFast.packedGroup 6 0x339c1db838b0cba1bdc3bf8d1280e70adc057817100e611a468584050b5e20920b8d1af00e502be6838ce113e60182039c17102ea018415582b7030605e414482d3089e112c63e845118d60b6c15b85810c3247a45dc89d725520fcc646863301fa02bc63a844f089631f42288c6b05b617fc15b8bd1135e1264039830685131144225817918d6113c63e818302ea107415b85810c3e186414c835305aa40145fd8bb9191e182c3c586e3045a0a2216ac3c7080e0fbc1d08636853305d415b829905a70f1c224429985aa1144225817918d6113c63e93d10bfe0a64169837a85ab112c0bc8c3108a231ac2278c7d008605d43128619080a0c641a7834d23d22ee49548c8d05a6322c26887870ed2275c3be938885a7112c2278c7d056e3e0424c92c08307112c53c817999c20bc40304175889605d41698a7882eb05ac1718ce082e30184670844d08960bc4641416b82ea0bcc0bc816b08920b520b5c0f705e6112c0bc8c7508960adc2c0861f02e205ac30c8c8f278a29e20bcc17905e605d415b844f08960f541e782d508261054317818320fe31f20bcc44d08960bcc0ba817919050bce15b8def00fd0b560308ce1065e0ce4684417980c22714670417580fe0bcc16980f7056e113422583cf02ea05e416a834d07e60fd43178183082e320a16ac2f305a60adc1e780f702ea0b540bcc451089a05e41a68c690597200c31582ca82f30fcc7bf83f482eb114422783bb18ce0d741b28c2d1242113c021816b02ea05e448089d285e30cec68942d588a2112c63542d380c22634670406180c20bbc8e38cfc859718a436b42bd869a0114495406199fa018415b849f19c2479c15e82fb060241f41d783cb0596335466c8cdb239a0b52165cce71a0a0b2c38089291a150af615b849f10760af460482d305c7339c0ab8d0c85a70adc41d849f08a21134227844b14c229a45328a67090a0b8c1608d0e80c3338403082f3056e0b4c67f8ce105e2340a179d22d056d0bc619e8a2e85a70bec1614061856e01843878cfa80c30b4c15b82f100c24ea466b406185e20adc00f803b05961c143388ceb018201840ea90c485a70bc468084a505a63fac3a88d0305e6495466b42f39a020b4c7f58751094a340415b92cb124a33aa178c70f056d0b5616982cb19bd0ade15b8ce08597114422791c2821703a408542b79a2e344c1e0802706761db421f8d171a260bcc1e0802709260cec15b86f70e6a0e246868d171a260b5417983c10e16009c249833b056e1bdc39a838906260b2c0218cec85971894226816b02f2186422584050722320c617834d08d20d8c1b28c8512460b2c57c87c105e234123e0c0430c4a187c22686190aaa1d9c3a2877320d6321a385c02709260cec15b86f70e6a0e24226870b1a1a1014644470b89260c4c68343c1878233f2242d1d90c56200a1e0c2d5238d0bce16a8d17075e0bcc1e090db250a313c67f43c19a260b5468b8485075e0f043ec8cfc87830ebc1e08ce701d2124c228916d08ce164c7f38d07080a049c4394485890a33f40138d0b06761db2242c3af0fb110fe0218cee8777113c2258c7c85e7345c16a83bb075e490c6278cfc85ab344c16a82fb06020c0c1794389867a10fa179cd050e16344216accfd07120bf468282ef004e0bcc3788feb07120c1416a8cdc871334441778cfd004e0e24242470b99ba1a5467944859a0a1c2c179439188a211342278c6718d20e44632438987120bbc68b84970f82121468b8451089a436c6898d07080a0cec1a68c68890b345c24b87c1004e114422684850dee344c6838735067610fc1a68d0d080a31a21c4c2ef1a2e009c1c48d0a945f010c67549f3865e010c6794313865e0c4c80d929c938b0cbc68349af90ee47624c6c3391a190bc617884850e171c2c169492b86e2146c2338fa6925319741c54927804e0bca492c48d03b6491a179c49524d50b56228844f00760bcc16a490180b6143c89a813491e3020c0428edc91c336cc19848c78f623ec2437c6692145215e01d8f76907f10541a8886e8fab179c8a847c98c9615723d3c0431a751dde0c887768f2f03ec569942b1585181e3d3860700561e5c517807f131a03ec59d88e1156e00fc02c8dd119aa34cc05d827d022e2caa303c6070f4e374455b47a7945e2ddc3cb87a727fe2dc23d3c98d086a46f439d902127922cea09dc05b032a1cf439f868d0cfe04ec0b9850e8c0f2d6c517802b11c2181c5b8898d27622dda303cb770c0e1e9c4c6802b11c22d3402d91af083a2d6c4c6802b11c2466c51747a780562384050819f131a1e5c1b48b5b16e618ec28f8f830ede1d1434087b7156d181e5b38b5b005623843cb835d169a26340cf836316e62ddc28f860716de2b14347876b180e1d1455b4607a35e107401588e1131a016c3cb863b0a3e28bc04986810ede442431d876f0f2a154430384c10b0247d23cbc98d16ea01fc2ce8a2f16ee163407d8e7c8ef313040ed46d98a4e2582289c0d900850fde1fb8a7283e740ac02140ff8676010a015c1f30056066c006851301fe43dc36c904b266a034c5ad86ed983e02ca36cc1f3001a144c07f849d1e8243dc0158b75000a07e452e90c916564b745b84513805600140f98b75001a2dcc26984d1156e2d3403a80f521922dc45bb934d287103fe07f802b000a07cc5ba82770b3a) (ReplayFast.packedGroup 6 0xe4003800900160074a248c730ab2179c6fe87f108220a7c678812b02361ca43f283af0a0a02cc8a282b704d63c1c1958d211a92361c6c98d5709563ad2195c05f00ba4b3215bcd351c8109ae135821b277a2242143c4e903aa40ea135c98701f628a20f0c101020a256a033c1d503c2019c0ed803f06ea093e13e886e80cf07840ea904b0c9200fc42785df0bca3ccc40a8a490c6e001c0058c7306ea2a5c0339199207200ac10e8c471e7a39b20f0c649030f42fc8648378827b471c7c6413ba0460bb425c901e822b123c3c74113a2be0ada054c043030e17240548a1302260034457895d00b204ec08a832a8277010c089800d115e25740548a1300b2114a08ac3690227061c0548a1314f6044c53a84f314f604540c3811314ea16ac2e480a91426488c2eb87830e8225740f081870b9202a4509922312ba010c1278a5e8153061c2e480a90276193ca058486827729fc0898a75030e257408a85ab14f2053414340a9822a010c0548a3f04f63bea054c8af027629ec0c3895d01520da496e8a788277061c4ae8195022629d408a85ab07ea29e41438a7e822b061c13b895c8227044c51f813d14be061c2e48043027622bc0068a7b07e6257426881150c9e502c509824f8a02017c1df413b827a061c09d826907e6093c35b8a78849f04f40c3813b07e609a40898a3f14be010c320819923fa4c1c4ae873f0302016c13c867f0196284c04f824f145504ee09e8a5f030e010c1358a790c8247f409d895c84d702dc0898a3f027a297c0c3895d00b609ac53d87ff07de28ac3c193f10d221a045098da302e61eda135c13d022628fc021918b08a5044e09e895d0153061c2d68a5f008609c41358a7b09a2044c1c285d7036222bc3c0876b080e28ac05482190a4e1e1a203ca5f030e09c41358a7b008616b426885d70f021dac297878684d7061c00688af0e361a3c33f8271022e09ac53c804320c228ac04f850e84d7061c22d864122720454457800d14f504f60c3840714f2190413588af082a10fc4ae835f14e247f439c86bd027a010c13d93f117b20a9c515443f882a101c13588af030e17240218a1312ba0164195c35f065510564ae8a7b080e29e413588af030e10541798a12882b061c2038a7904d622bc9a087390d7a04f4021827b27e22f648c08a2a880f25741b48a7b04d622bc1fac1870b92101a135c95d030e010c1b58a7904d6003453d85c906c229fc53890bd14264b7413b858d147e09ec811944b1e0109ae4ae81870ede1d040f0d34106d629e20c3c95d04d629ec0c383f514fa09f451f811704d20a04509845b029a1054457864300864e3c99b92090e7a040436e8a73087e29d48fd82a50362078451586d90fc510fe1fa8a7d04fa28fc021918914a608c41168ef0882b10541faca7d0c920fd451f895d030e09ac53d8643008636cc4578a7f14a611749a9826d045a29cc52f8eeb0b3249847ff43f594fa0fd40c3826b14f6116c4ae814d271e1cfc33f873d0d1a10fc50980590f6e05cc609443f830e09ac53d8a7d008647e49f888af14560fe429787390d7a105e25481b11d3909ae4ae826b14e20d7c20b843f1426112c006807d008609cc6af443f84d629c40c3800d115e06640218a7f06be257431e846514be1cfc02d867f0196027c51593f126a628fa135c41714fa010c21f80510896284c1da826b03fa1ce40d886bd20022a4c515444b801a22bc02c895c887f003445781870332010c819867f0e7e09ae0c3800d04d622ba20bc00d115e105653e82811426257402c827d147e045c134818723c61a3439e826b8332119453f418794fa29e4135836314e20034457836914be257402d8195008640cc33e8707030e13048778a75076a284c33c86bd20c228ac42187bd147d061e00688af06d2297c1b18a7112ba016c0ca8043206619e438a86bd20c245345158a3f030e1ef453a8a130502267a135ca7d14f229ec1358a7e880f101c50990c904f6121a203c0b714fa151c0ea922312de0164538835d0a0201f46d3426ba7fe284c31d804314a646bc2fd841d080e415c2c08593003229cc51f844104d608b453b8387234629d437386e923ea1b743b5895d0982045c72d8554880f4ffc509863b00861e543c986810ed6101c52f84d51eda155451585270a5a29c489d836512ba143c45744078f2a1a049ff8a1306ba0dac53888af01421edc4ae43f59b6622ba1f7c3ef193104560218a79029a04521f9ca7b14be09a4864804314f225740a6827904e21eb45098a3f0a5e4fc451543ef8b1a29fa1e0c2fd0a010efe01f8d6886b724e40e4c0b30085011e02381c907160d6a1dec5eb1cc216ec90b43bb83da2f5a030c061142d0e8627483b51cce02221c8cd811b5e09044b3438b8c6e1fc497343899e4e0cf46f6434985360a747bc411b8906046a09fc41d027e181469581571cf90ce6553832fa04e4efc4a543138182215a179c2210c82016413c8dd7239d0bc624c886909f90ba60268f4680c301843cb42e780c21d2a171c061069100de030803685b701843d9421180c2084216ac061244102ee03080ba85a701843a442b780c21a920bdc06102f50aae0308662853301843a6428980c21d1a0c1cddd06d905e61df8e39077a39da0bac4a51d0d05c617482e682d7126470f40af83fa01ce8578eee80c33384030816b00e6))) (q (q (ReplayFast.packedGroup 6 0x76c1e384af02e2052a0e7c19b07de27c41b291c70cb6029c0e783f50ff634ea1fac1cf03360fbc4f88365001a471c334865b07e6193c02183f5014e02cc60f85151f4e052a0e7c19b07de27c41b2800d238e19a432d83f30c9e073c02184070822076c36485751b22079c463441195da25d45788a11159a4d640c783b2880f010c0cd83ef13e20d9400691c70cd2196c1f983f5a4ca1bb20e7c19b07de27c41b2800d238e19a41f981cf1492425c2809265109e127401c85e7193e12248d78cad1895073e795819b07de27c41b2800d238e19a432d83f30c9e029c1fa81db1072073c364824f04ae11d42ba903b0f721ff477943f58da62b821f9c00d05023b6c824829524fd0fbe01f806924290efe268884115ba063c07d83b38c76147c36843a181f6045c2d6822d27aa139a1cec5fb0d4242620b2c4d702c90e464bb898112e2254c4b9843d045a38049c84333a356256a196c577218100be24f802e80e301c47f9402f80ea00ba122c571208501ee24e84b1048901de03b807a86571544827809283c307844e142e184ee07ca165c59d1c4907ce1658d7f0916479c0f942cb85963da424d81f383e63bea165cefb05963dac17082fb1ea240ac23742cb859636fc7b5846f1df50b2e8158f6b1bfe0cd41658f5c85c33dac7ac86951bfd0b7e2d385f70b0618e4144930885970b048be8f58857b0b2c17d836906ba193c8d790c9078e0bfc80282bd1f520b7c8248c0324fe062410942df8c9e0adc2dc842f01650b2e16592a917c64122165c3c7235d0af68d782bd078e0f445f192a921820c1a15ed1af078e0b7c80280a9083a067c1ae82e1198e0af43a284bb03b625dc5678b0129062b0215ed0c923ee0da4327835d050612848248fa9034e21dc3e5900d07290ade22082ca853f421c56483b312ed0a1e5028c5f00b62532135c29510e105c61aa8170848b13fc1da84f883b306443f041d789020ed427081d903ae16ec83d90b52006137481a41d9890213841da853904fa1ad20a8c15103a1075e24084e1076a14e435a416b9342269c2d989f482c7066482241558a9a1ec209fc2ff0579048637f92788207403490740e18b3a328486740ab828a02aa06cc4491ced02b619980428157026c0214067812a010a00ec2ab2565004600e81d5002221f4023c10326f5004600e81db0022075487290a2803b011c27884e509da00441ae806703aa00fc324830101560a5c0c080ad1fba036400e80e1212e397c0bc83e3074a0e4457b40d98bb63e6c0b540ad8156075401f804700ce192418084f109da00441ae80430c6614ec29f834f0a864a8c7ff857308924aec03f899902aa058a055c047060213b4008835d00861794055853f069e20541ce80d88157011c2f2830109e21394276801106ba019c0ea85e70fe24394222881500721d840bc8af70436181a023c0ab0526019c055819f06f6138427486270022075401f8649024202b4023812b89360222023c567039e16ec00780468243075401f849b074102ae32482970bbe00440558363246614dc27485e70fe2111424d8f330a2600241c540ab8c920a5c03381d506f611ac0558a490bcd02ae0ea884f24ca010c30184410816438495d807f0bb1019e00881d5007e02ac32d401d80324a8c1fe40118022075401f864900ce421400581211d323a74118801d0072038627a81d703c6353200ec1d51d32421400484e509da412c070801d10a235ec2ef80430e66364200ec1d5212e007407f8d18803b075474c9085003a0bbc0958d4b03ae04fc07f8d2a827f13c4177927f0bb617944108d551f3608241968d7c8257220c11f86f11a3a351c38681691aa503860ea8e99210a002484b84f109ca13b40ec81e301c2407420885e710c238fc74a823f1d4903860f181d903aa3a64842801d212e412c177812b092a09142f280e10bb236dc09f8e42848b373c74f8dfb027d038624a81d901c20f847588ddb027f03046dd40e191061bc437d86f50e1a19dc816828701c2088410e927b04d6372a095c1d90832010a090c1d500ce421400e800b0012001c3249097002213c4276904b05de00fc2e482070cd204ac74e82150fee08c431986310fa6157c0e685e5007215fc09f83af07260e5c0908329048a0adc14f81d91d510a7e14f8d491b0e364c6c48d6f1a3e0684255803d0926142406d808520bd091624a82b50de209141958d4f03420fbc11f8d9f077e36621f7c1a11ae635c41dfc50910990cae24a82b50df619dc0ec828724c6088493d8dd4850f3a5c11f8eb084d71d0c9828dd2848b125415a86f10e1a09140ec8e3b0e86390a122cd371a7234b42888d2e827f075401f92bb1cfa0adc09f82452136076469e4245800a1dd447988b312061814a41413fa57639f40ea803f04422a640028bcd0eea30345468059027e520a0e6c2970302084a095c1d500ce4214003812f26f6137400c406783aa412c008803f03b6019c095887d205d04ae825803f094206bc00384dd26f642da033d04b007e3932008c64903aa019c919801103b6157485381cd0a6621f49bd811b89421fcc2d0401180ce075401f80110daa004403380ad8c920912008c06709d248cc0ea827d0236487c2b390eb1fea41442f380ad00221fc4678411b80ce003496386490bca177c13e806709d20034919854703aa00fc143904b1e66) (ReplayFast.packedGroup 6 0xadc588416982d206ec50f8b2121562b6ca41872b158e4c3415041bb943e2c8421a816986222c620b3c5b50afd036e118834501d501162588938804b144401f81f721ee035c0ed802d008a201c6d986491d3a17ac03c8f5702ce48dc4248f4b1cfa036c11d8ea51e02381c76a8f5b010600940dd40459f8e43dc28880d7007e07dc0b481db005a080c0228ee4840707dc06b802d1e02080c0cd9315019e220473e82230ca62f6470e82330a09088e075923e84073c0403c90111eae21241118e7d046248fa022c50b0a9a080c03c90111eae0114111935f1d4a381c7ad8083150d088e3ae86528407153405b82290d8a080c75c416983b63cdc75e8e371dd208240b480830a161ae454386c71f4a088c02280b70fdd144601f851121ee3f1c0fb8be903e63cb47e2854d26bd14569af81f28a2300fc0fb81ef0ca64a445ec93f11c3a0c0c282c3a907be181ca378f2c89ff38b419d8f8e87271094021431b90ee1c8c18d83930ff113e64f080071ec113d60cb90cb204a4f22279c43d1039139e3d78092899b46348e7442da0424f021d2c42d249a0e92263c7e90be112e68fe87390d7a14c495884a900a206c47e54391833e432479e84b90e8a00fc13e8311072200446ba8f3d1aca3cac02c851f000a04144b643919f260e4225ccf3d219212e400280fb2732405c5488a570b1a147c2fd80f10c12290c3c8827b0efa21ec7c944b99e7a43241348105020225644b6896b287603c421b89570f2209ec3be895309a61752087c191012a043a257cdeb010d122e13b82a0884b4db421244878c7a1cdc8e544858efa0b4a240c0f9132511e6872837088df14bc94b446ba2d207ca17ac2f521f111960118f9e889f123c5e043c98b6e314a00bc185002d0e562de839482170f24085444d893a3d02213c4791f5910660ce8596868b00341a24245879e0912208caa9117a2a9486387390e5e296c88e8a9e880349fc24443bf9bc237e2167c17f059d0ece0d18f96870f01d42e34383978618da0ddc4ab03750c2e213830a8117022c8ff43658b323ffa171c18f087a03ec1ce42bd911202544a942a1857a2c6c1508abb05c6234c188c36b08b90a864bf8a21031e0a8459182bd1636418458f8add07662bfa171ca2116460af458d82e306d22bfc2818b1e85c702dc510897f16460af458d819f22560b8c58f930715fe09a4187c43d23350b8e15e8b1b0a8e061a15eca2123662c8a129c43117a5090e31e8252830f4324061c293052a067403e818705c64d6415080c31f161074121846b0fd50a864bf80fb1441030e0c3830f26b20b8c961819d00fa09a47c58243111226044a989730182030c9b290fe848703ec7574187833a0a8412182bd030d0c3e0ce830e85c70b8c961430f8a0201f46b28f29030e0b8e18780fb1081090e0ce82a105c61fac121912a85c70a4c280819d235e3ca473c807d00620dd41c788530832104402142a1833a01f42808da705420af6187819d12822104070818f057a0b8c469430f92fe13444ba42e3908206440ce82bd15de0efc3fe42bd908213442c6872b19821f7c32382b715d10a860ce807d0a0209a458f8817103225f44688aed128a1a2434586911b4e1b8c8108783098e13344a08adb23c221049d19347105a169c7cb4243833a09a412188cf0f46163446a424380b62bac8bb87a2830f25f4468805b15d902464d689dd0486501c02b8187137e0dac227835d13ba276405489cf0a5a46bc0cf90e30c76010c4d6824d13a211044ea901513360e1c8d189d30dd20af43b591f509823f9202bc0a900ae0ebc80c405793b627440548187137e277422789d90fa2010c1b5835d1126438c4e7852d014246bc20e844113aa17e40a3911306220c3c1b289770db642f402b876f0ece1dac384871d0ee60b8c200834b0122266c163919d13a60e0c1504365833e0d9486442bf85de34ec15f88f4830f43240cf818705de010c22683658e8a411a0c3c2ef089e0d94327819d030d11763278459833a42fa227c00d1126010c22789d720c2067c4c4809f08b21174232874512ee0a7c1b180190152273c4cd90e320a9119622e8459089e275c4ee800d13b61634232918b136d1196021807d053e35b222ec44f06d2275a22cc44f13ae0da422789d7033e010c4df8813260e00341b1845d0bca116222ecd3b0fda165c035930a889f0034449819913ba02a48eb91bd0e721cec3719021135a21e4900823f2131113603e844c87db126c031d1c700860c0c17d907d006a0ebc1f6870f019a0f2c28e81f31e423c9c7948d651ca63b8478b8ded01ba018c0ab868487db0c0c1f680430dca113c02186e5060641f41d782fb079a0f4c0f98f211e4e3ca46b28f2d1e563c5c2468bc10ac24a4c2ca43ed89360fb401a8f87235d0fb624d91c70a420c0c38780430a3a0fb2228c7d313390e9635d83a4889f14744ed444d853e3592225c34d06e2103428d846908ce424a087c51f021d10fe0ce81f2885f1c64795441986aa052a20ac8b9154620cc51a440798c2247410f8b5686630cc40f943f5a41e07221f9c6490bde4dea1c5c34f07150fbe29c85350a6e46d465f43458a7214dc9d942df85be1a9a056c58d0159093e36081f2839f0ed41a2419d87de00348e3819b0cb62a5c33489f106ca029c32783f3039e3c8c250927f250e41240ce824f235e)) (q (ReplayFast.packedGroup 6 0x15b413090c9088a053c09f81f30a2a439c217820524e21fb484e4205808615349b841cd88920cda0dcc23522e608c20b7c61b10bd056609981f282870cfc1ef8018817b01fc16640b98d5e085201ec305007a02e441b81f309ee13c42f08143017a3a746d990c9039a1fac28e826d155d050e27b8499035e001c2f0812f26f606bc00580070ae61144438403d906e07cc86284f7007902e641b81f3007b00f441b844d27763cea01ec499106e00f49678652807b0c1405e88370602022417e834905de12649af859b259e16742af83af026600f47bc8ea90856111c76b403d807a3ab46a58eb70626375201ec03d1f42365424a877b017100f6255803d1b52356469184950d5900f601e80b9092a38ac3338ee28173008c15a92590de2087c7ef80b8826702f478b8f2b1d1a35947788f09007a12ac24a80230496199205ed071154102e60dc928304963cfa04ec431087a1052030c567025500661528061000a0af401582d7062e0064544811907f21cf43468bd5142e0fe439c86bd0e7a1b74321800505020274521826d266e4d4c8fd80510172298a00cc061000a0af415282d7062e01fc07d8018817306c4231409da7e23a7430381b10a5e087c25440198056190c002801904d20a0422a809d1609006600c800507f21cf439d873f0d1a408433f80b90f6e2c1408c81351ee21cb458640b982de05cc09a80b902b1006600280190c0e4fc436f83f90e7a1cec3469021026a394c0608159028a04ca00cc1d51cc6190c00285c9052214bc10f809f10561b0c3b784a9208200642a988310dbe142c24684a7069602f44808143028a081426d8fe90d710d2e1368bc88033006410f852f095206c400985a109de453218bc07f000a00ac54580fb062e398c6e8826d160e2f2c9f886071f9a14bc20b807f1516001407d83171cc63744583826d17964fc4303809f052232a408c86c302f6051460542d780fe0a940308005057a00ac16b8a8b01f60c5c7318dd104da2c1c5e583f117b24fc462281b10c0e3f3402d9368862f03ec140809d160d0b5e1528061000a0af4015807f05ae295c54885fb04a608a216bc00505ae30440158643028a0fda16bd1bd0e7a1a3416b91ab02672e6407d826d022e04cc731828115a50a96030802b126222cc152893685af09f461042a5886a190c00284f512050a3696a903280c301841c88228826f03ec5484061a1920a0403f802b00c224dc4658011026d018613e828104d201fc002802b013a2c3403081379cb2147c114409d80220272015c0a3026e05a40158933002227b479e807f013b01640a9401d828a0a3413c80590c7206442d58119222a469437e88b7003a1a2426b84c9099e160c04e80a10dc60b5416b850d227d04de0518a8d27fe32dc65791ab1819028e370859d00fe3cf473e402b897210fc1b58a8d045232bc21989ed031e10fc01581f3026e32ac1b08c970a62028c22f87390e2a0d2c163919d179a3cf49e6413793da2a340c7802b02320c5c65a91f904fa05a479e8bcd026e461c152431793da04645468229195e10cc79e8316887f10fc25cc9ed1ba209dc0b491f9196910ee03f8f3d1cc50fde04d822887e313dc140929e86b318c41ac92671f4d0d6e7f58fed06b649e47198d6286b73c4c4d98ec4868b129c6d642cd994236d473e42bf914a233c21a88d4857b09641f8916684c701fc6ba8e6284530af4114828104c50af611490c918f60e9422480a918ea0af463b8fcf123e431c15f87390c0e1b8c9f88bb528e62fda15fc52f00863bf48639297013e1ce426083ed10361af476487bf0c250af611490c918ea31ec31e82bd1856010c00683b506be3c5448f8c650972181a15ec2bf05de0af422e891e857b02441668607057a31dc15f819f04521ffc3a28c78859b0afc0cf82bd18ee08a49f88745176a31e41c28090857f0af4177837b18ea02440cb82bd18ee08a4021802b23f214bc3d68c78857b003448f8091032a016c1148043057a31d435b918b06c609a45da8c6522ae44d481942bd8c9a08a400683b505de116c1b94229857a00fc11442bd857a098c57a809100b2247c1b5930d176a31ec1d280a929062fda15ecaf518560af402f8090857b010c5414263a03202a2114c04307ee01fc69842238f8a07ca101c1db0541058e32484c68283087c8394113814214b40b140d99b6a032421d80d8819305a48d7841d06c6080c006836900fa418413e82690192088c0898b0101222b3c56094830151044e8d7841d02d20d8c83081130281088e1b183691cea3fe4409886c828305a400682bd02820254735414182d2003446a88a51182520c854411382d200348308363235e032403e84411b6a01fc15f8dc1057a34f40b4800d018244cc46a88cb11820b3485440c9883a23144ba8a1126b2202c4068abf15c62acc570818f012a0a3c08b80a1061614c48cd816102262ba402980550d2e1a7434f81430282110438a867f0f2a194403f8ae515e20d2c06487511b8a164c17a860e840700341b4807d09d213841b1849b0ab2179c3f88c271e66001c639835b01662b820ddc0fb1445036e06d887482d32c840b488d103762c6457e8a1f276225f20ddca1f12fa06ec07d8adb1642067c0b488d1032232f420e94832306098c56341bb81f62c840b488d103220a847c480e10c7216347b99251162a) (ReplayFast.packedGroup 6 0x2040cd8001005e067400186c101ea01ac824806f02ae0e1a037ca971805000e18880010102000c0ce80cf001a05a40538283084a01bc052806b070e001c91240a58b8a04a433081eb106901be06783110fd6029c05e800100060444150819d06c2066c01780d3014a37d41f085d90b1a06ea001c043022a066c0178a971f664b94067808100020c44037800322f22a740fe88e113c63912001c06f016e00bc0008081019e047c0cd80d30622052c72281a70fb603540018d6480df02dc01780010102033c08f811503362a5c7d992e50cd2034c053831105de02a4585901903fa0ebc0d387db01aa04cc0018d611a3601bc6a84003829e056478180031e31056600f829d007619cc7bb8ec2829f379c73f8de8826741dc91d411f9e1e35ac79a80031be5045614a819b005e2a5c7d992e50cd2033c0538311001a2c2c360927f2091033e04081db03aa066c0008311005e27c43348e4c814f36cc0ce819b0c9247e480a808100020c4401783071fa6076c05385dd01a615d460740a79b6602040cd802f0002067418383610c9217a47d982e8810302046d985df106e19240cd8001005e02dc0698575014e3cac6f68f09102a23c44b181c6814f02046d986490bbe066c01780d30aea00040e440818102033c0cd802f1f6602043348863001a14041b093350a8a2a5c05383c10002467496d88371e66205424e800b23320a5483240cf85060cc2053c00d0102383499a819b000200bc0698c1f0166010c1149097193d020601780a7093a0202053c8370d8102060a78001062204540c58081088a00f41ec40818316045485f8629029e0d84000808107b2047c2094081a17e062c314819b005e2a5c7d987890836062c0a78001022a0d8419291f707be00bc334819b01a6029c17e90bf0c560ebc1778031019e06b41b6815903e60734873813328ba13fc11e808082b3010c0ac41cd83e610bc873418b822a062c1cc802f0336034c0d387da831700bc0cd800103160f6c07480d300621f6a0c5c3110889055e05380d2822b053c08a802f02ae07c452e415783e242fc316831112c2439c22483a50b81053e0cd8311005e27c2099c93902650456017803d049d01d628f80a8804350047294001a38e000403a81f3094600d483e82fb093600bc05b83ed02ae0084235811507a60f340c5846b005e07cc0f18521062200342a685cd02d23f040e681fc822b078c0f2854d091a17346d58e7d13ee3e8a010c02f0936471c000807503e602dc17d907d02ae078c0a781150041078e0f18b08822b07cc08a81e59cf209047e2411585de02dc2a686cd08d9008673d8fc31b523f1c7d08e730042079408a414fa38e000417d849b005e02dc82581d5029e3f0c6d48fc71f42123c295801f1c55053e83e83cd07a602dc017849b238e0bec000807502ae0fb429084a3006a053c0c5cfbd067a38a20a7c02f03fa0d84188800d0a9a14549f881c5171e20440778cd1029d055e0f983af1e563cb47948d651e2e1b9424981e9089e14ac3ab80210eca394c1e983cd1e4e3c842b0859480eb01d48254001a38e0bec24d802f016e1c3c00083e702ae1724825907d03aa062c7948d651ca63c5c24680210a55062e1e8818a82af16748e3849f06c20f441e5811f02ad062e05b802f0936471c17d870f031600041f38043067a38a405b802f0936471c17d800107ce1c3c0c58043067a348c017870f016e126c8e382fb00020f9c021818b067a385c0f3854d016e1b3417a4157816e00bc24d91c705f61c3c1e8818b093e0c44098c59b05a2108a08fd1f700d60c8474d80ee820f024407d80a880030fb4387849f238e0bec24d8311005e02dc83e8035075e0f441e5904b03fa07cc0c58db3039a265c08f82ef280204c401080010cda1a1c1028fb701ba041c0ab8e2a840b0cf42a68e28839b003428a837d03860714075418b9b4a39dc7de8fbf1f3a3974793414d89a21354150413f97c2137c80041278a36103419181270b5e062c0078015070503b628f8f2a80eb01d436040eb8fe23452068cfe523de4262067c0311bb9023e7f19304811b512c8a692308117027c10f881a80d30d1c120823d1c9500be01f802f1db601a401790f70a4101be04181c680d3035c03a819d011e033c1098205005e01d487b800d016e471c034806f26be439c864852f0f720d9c0488e21029a1eb48f6406f9dfe37947808ec11dee3be424790fd004e0ebc158924880d301d4034834d06220dc2034d0f700ea0344067803f00de01a40178205001a023c8e381a90116432422c80250c5a03ac04681cd21f9022e429808b05ca006c07686e5027d023e102803f00ea07dc8e381a900ea2f6401f806f0b620b9406880cf011e168c01790f7049627bc241831f075a08c2125c0d1019e023c03a8bd905ca00bc87b8e1d04631b943f6884718910816017803f00de033c068807503ee035c8e381a9040a16c402183372192214c72f4205819e035c1098075238e00fc0fb90f7001a07cc9af90e7040a10ba046c6290c5601d41b8802f007e01a406780d121ee003415184bf07f6023418e9235059e12220a7cc25199244b4651413f8fda3122017c0cf007e01bc5e2813f094200bc068814e838f0cec7a2414f90a6071a09fcbc50b3a0f1c035802f007e01a403780cf00ea43dc00681f701ae1284824944b0426)))) (q (q (q (ReplayFast.packedGroup 6 0x394c1208f2c82cb1b942908202827f1dfc378833b004e124414d81a30bda1494261819a81bf003405b40d98afa06da067c2ef02f9031614d86f9124d024e2a3807f01b1015e02b90c904fa09a48308363231601542a38001008603141508425019e42a4452809311a9033e21290fb2336283c50c8a0b1b920ab415b8a16818b09a406780a1032a086c16480c5061e034e79c8a30818b28ec04a80fb128a44d406240cf84d2000406788ed12a21e6479c893e819f000406588a7117a1e6479c88b4819703ec21e809302ca242a049c18f01f60e743089183023208ac8d6893c80af432413e82690002462c1b1805500ae24b46368ca7061e2a1202bd0c904d200041b180571192135c49788b10b1a45fa02bd0c904d241841b180570086024c10d8a15084a466a049cb6d061e28b202bc00108a501560008081001a024c1b19061219209a413e805512222b8c62089c101a6065402c80cb0cfa1a3488a8d43187630e48b78a6118863dcc61e40558126432413e826920c20004006808100aa015c14f890f16920654819867d0cf21a3438a911517c24e5461640558126432413e8001001a015444889cb019e27346c587591356163431c809503b1033e83089870002003403e808103260004448800d12ea02044e681db12b613cc0d886c320010156049800d000201f4325808100aa033c0c9891d039a22b447f86c3087a1a7c9e440cfa19209f448d800d123a362c17188fe80ab024c864827d04d241841b1800d010209240698195038e203440582a1156604fc0298055019e19e438a8be122920c3406f40cf801a033a06fc2910d7a1c9480084df037a20a41f586b10556037c32f413f832a032c33e86790d1a1af438a9115027d071e0ca809306c6418406990c904d20034000807d01020164065867d0cf21a3435e819303b606c48bc9001222a46745a74193893635ac6b0833b1a35024e049800d1c8a064c0e382731399071e1398333138d064e13989aa8127024c13e800d0102000403e819326f6357c9488d8b1cc603ec0ef89cc8327003403e808115d6245c85289c681270034000809315d6245c62d89c700b2071c33e868d22f619aa049c00d012629b400088ad033202046c581e112b5024e0ee80930102024424389cc81270774006819305420164049867d0d1a19d2049c081012630d20c9c1dd0326003404081e100b2477a0f0d3410e7e19fc26641dd80023f6a067c0810002033c6c5903314c1033e04080cf0125073600688c50102429c0ed82a711b5071e0408a69012630c2067c081023e270402c8ae2801b06748d7841d219209a41da918b258214dc78a811d001a02040678a3d06de025440e87830f2a034c6d0814517ea4f745f9419d801a0ed43cf411d8c8a0ed40068745033e0dca05bc0b72192047401581c714d6067413e891903c231845f8940f175d071e08e859d18c200ac4e4807f1ce10476000811d06f506ee000837a823b06ec62a8a6b1866047463041bba6ba02de0dd80b706f506ee0008918833715240cd41ad8aca15a4144419b8a320b7a01bc0830676125401b8cba8317003403e83b521921e7a0c3c5372581056624f92ce82af43dc1da86d4829f20dc9dd83b5244e1b5203bc009001e01da099c1ed09f1047e04a915c823b432413489c9087a117448c819f1ee6466c62f80590e8a05a208ac3070101034e04f80a1169502ae1da81fc814708e43dd856a810300040518547010204740558e4501920452055c0ab023e034c09940ab802202ac48d821b16a904ce0559078823f02ac514821b1159034e31c811f0266224447f818f1ee6093406941338c72047c055821b0322261c59b8f73049a2d449ae8606823f00440558fdb04362d544c38b5314521cac5ab411d8102432472280110445045604088c515e22b3415093591422064407ac393073902ae051808127763c54053c1d7023a425424e81dc8147028c04080a7118a03d408a82a1030e18fc5758acd0156284208ac27d2192391207ac081014e23145668abf142225d43e181170221029e040801101ea0a0c07a80a30442029a07ac0a3044222b448e90c9122e46ac47f40a381022bb40088bf118c2317c31c8aed1232215453580f103222ebc12680a3139200747b98c4d22de315206ac82d0085029e13e88ff1232246c31f8891014e3f6c48e88ad0b1a17ec7b9855701a724549ae8912814f051445640818102110c04080a5876a27a2040c0f5014e0294040836f031e03545f98bf1172a23fc31f85ad01a6045c6028f7317d64d745f640d586de063c8648269019e044408b8bb1175e2ecc31f824d1ee62e9c9ae8baa810303d405380a50102035207ac0a7014a02049ff80f5122d029e04093f104f6432405340a58102519c4e393f127fe0292088c0fb01750206040845b06f103d68bd8bad17de29a408b826d0175035648b8bad17de316c3118a6881a72ecc3118bf4814b3fbc07c4081a1ca101ca3380d3014e4ffc86480a504d209ec07d8081019e02ec08b8b27043e2eba069c0a523560202067c8ef123623fc078891c814f316448b821f16a502964568a6b043e28a2040cbf111fe087c59b406f804e2e82017c321064611dc70a400385de112c0a54001800642fc31580a70102066c0008311005e2a5c7d9866913e24b94183813303fa09941984003814e) (ReplayFast.packedGroup 6 0x3d3c7464017824a02f2000c0170002086c0088019147628e42c6863904ea25545138059032a03c445b80d31449006600b80010436004400c8993168a09cc088811702322ccc79c8b7c8033000400b821b04ea00644ca8b470c46044459a81191e722dfa00cc019003a005a02bc3c520d5007631c858d04ea086c2a380112846007437587830f2a4d1c7d785d527ba05bc3d585a50b52169c2678779087a10a4303805717ae02b48ec8b8080af2cf441183b3227d007610d869f0d2219d406a89848003005c008806100020a9c13a801d063d00060088001082a000418680610002015c008801904960d1c1b481d9065e190427a40578022006400b80010496018404081390d1a1cf402b83632682076202bc081002e017c00c805706e1000600b806100320044033826504e603ec07a82e520260c141b190c905060da4021808100be000207ac265031e03ec1a580ad04b646dc79c81f081c3099403f859d1ce20b8a033c01700c209d42c6863900ce038407d818f24a20cfc1ce843d008503862c6801704ea18e419982a30b564e1c2fd82910dc60a24105913e80cf019c19980f11e720a72033c0610022019c056c4e32191019e0c780fb0e560d24197839c80c3006400882050462078c0308203067250e2030c32303c60044102823901e2088c2fd823105220d8c0f2853100c23ce40f440618c7216ac242874e8033005c1cc801900c20c8c10e824880c300441be86390b1a09d400e821d06c217ec0a2836f0e563dcc07d818f0aae0b5c0e6925100560adc16f401d86d617ec0a282ab0c7216343958f7301f6063c2ab83170662494430382b705590066008837d0c72088410d8e190322209c5a1824d005626443958f73003a370c5c182b716f5005e00b8019002e0044506895300c228741b483f700ad018600882a104ee02b4511401780220a8403090c9002e019c2c680e10c7225ec393827701f649449958b0e81c30044150872b0e41019e00882a1130209848d38adf0c460444565811926562c4a030c011050609a4030898104c22b7c07d80bb02323ce45894061802e09a400882a10b1a18e403089730e563dcc07d925115b22b5c07082b715a9018600882a10c72163400b806101f60b3c1c980670fc1018600882a101ea005e0c78191059d00460308017002204bc0a790c907320e448d581aa829f018400b8011075a09f41f0811704d204bc1cc81ab0222520c20e91af057d04be0308017002200660b48a0b043e0d9a00bd04b025e018413e81d7106e005c318853d0a8600640a1919f02ce208417840198032005c2a1853d025e075c14984ad04fa054480683292096072200cc0170a7a075c2a182f11042412c097827d046a20dc0308397084e0e8c00c807f02f20e9c1458042802f04bc0eb82930bbe20dc13e8649209601842f3915304320dfc8c786b30966053c7598151028620f400b437f825e09f40eb85e705260bc427284ed0fe2054410a42f180c2077a10ccfd309621fdc8c782191a7e511c20487d683af04bc01f904b04fa04547e9900d07e904be0eb812f229a19249a4905c822b052c08a41d7a0b204be030812f0c920a5c0c082190c6243d401e82f0825f4214003812f212e412c87b8061002243249bd822b08363fc470e87eb00320dfc130833706ce167c168414f87e62124875406183ae004421580610ab213a491985e70fe2053c2a38093019211143b040618ab2053c87b86450bea0182215c6450aba4c8c91986450aba14cc3f9801101262e8a030c86b00c1106e70e904b09ba0f7a20bc9cd15e2016417a44158496093c20a830d03c60e841a3441584de092a026cf7d009a0c1a208c54700aa037c141440788ea11fc42540cb94962aac4178a588003000406541438002050a04ec00101390af600082bc857f000415f42638002098a00cc00100310ffe00084ae87f7000420843f7800244ca1f5c00127650a1e0008286865f000419743e780023eaa1f0c001155d096e000825a84b3000412c41ab800206aa157c001055d0ce6000833887b700047fd43cd80023fda1e0c0010f690eb6000928a873300044a7439180022ae21c3c0010a450a7e000829e87070004844437d8002420a1bdc0011fb10de60008d7486ef0004a3a437580024d8a05ac00101690dce000889686df000444f436b8002236203cc00100f10d9e00088a486c30004484434b8002242a1a4c001120d0d1e000890c867f000448243378002230a199c001111d0cc600088e48647000445343218002235a18fc00111d90c7600088dc862f0004473431380022322188c00111bd0c3e0008894861b000445143058002252217ac00112390ba6000889085cb000449e42e3800224d216fc00112750b5e000894685a3000446742cf80022222166c00111f10b2600088f68563000448d42ad8002238a155c00111150a9e00088ea854b000444e42a38002226214ec0011119099600088a084c3000446a424f800223f2125c00112a1092600088ba8473000445542318002221a111c0011151081600088bc8407000445c41f1800223ea0f5c00111d107a600088b483cb000445841e3800222fa0efc00106e90766000894a839b00044a141c7800223320dec001113506de000837683370ffc114407d80024ffc03e419380024bac864800125d6062c1bd417d83e6)) (q (ReplayFast.packedGroup 6 0x1ea400240778fea028c28b834d15390116001849d05de07e402284fc80ab0bbc0c98d3a809f000c0dd402f966a087c127402380060244501851f13fd005e00181b6801f14743728521141100361a883ea8007013c00780170166126c001904b002e003c001800d0f71005e0018043001e151c06e8f091aca3c74795829f00461424067400f805e005c007835f009e000c9dd800100ee159c5eb849b1272015203bc02f002e013c095402f830e003a00bc00f030e003c1af8003106e156c24d8017212a3ccc40a80a710d20024193883d000218d42078188802f156c27085df09d2048c0048f32801f000c00783ef2582000c00783ef01123cec1fe90f304ba19347cd400f8006022403b802f2096040c000800f001200c465f83250c024b040c587d505de0da40928e5f0155003e0448003035e11dc192800f210a489403b904b03b603241b883e70126005a064c0030a8e1f241b4812f0192104203bd2ab08ee01dc192408981ba013c001808907de4b049dd815681bb000c82540ab8a8e0472052c43309cd013e001803e802b02c4000400d9e2a0002001c003076a3c52001c0a51e56013c00a80a5001a000c30a81ed0199003605582ef001902ae00180ab009e005405280f30a8e037c17d80dd1bda075424684d90eaa40b43a88feb091a07b47b18d631e263a2493c820d0d5503760528ded03aa000c2a380ab014a1d7c19a8f1c8157013c00a80a501e6000c1da81d50a8e0b0447a81ed019a02ac52a8ded1e563b1c793833d0ebd033625381748157029402782c119c600540f6854701e60ed447a800303aa37b46b28f171e563b1c3ad8f21003e123404184d905b21d4203ec50b2531013e1da80f3002a151c052804f015601f41b882ef000645ac0ea81ed019a003c940814f00520ebc17c812500d6512ca0987a107ca037415a8f0881bb1bc4379871f1fd24c641c640cd809e03cc05583b5197e4b02055c3b506be0d3407a404f802a029407983b52422151c3dc8d3b01be013c2c0847b024a43f2027c04f00fa03cc00a8547076a07640528d3b01be02ac1af87b90006075495c8125078e0f547af80dc8157486c7c28448809f151c07983b5014a34ec06f81d90f72005403e8003050209ec91d804f074a04942508130809f3c2c6b384651d1d0056006835f002a03cc052807d076a48442a39289009e076425183ed01561b946688f1f219a14741328a0112d628248c991ca815703cc2a383b5009e076483e83ed006a0054052807d18461c3c1e580cd0a3a3c7c20989f8809f0ed49089289001a0d7c00a80f3015606c405282c705f648ec027813b0f7204f4a2586e4827b31b45b18c152001003607980a5076a00348e38d3a802b03cc05583b5002a04f4006401586be03cc05580a500fa0ed49088c230c9a0a5c96088651f3605fc65f800f002a1e7482d811b101e14743729382829f0bbc05280f300fa151c83e8449023b0e943e7411b8236512a052c0f3076a4844052921b246614dc2998281023a1d149ce80ab029e3e140bf83251fe20fa20a7c0a5044a48cc90d85330fe6053c03e84490a2506766e08e6f1cf5053e1da91c703ae27a2079c14f060603ca0a7c00303aa151c07982ef05fe053c78b84a51e1249c4753414f88860292079c07d033903767468f09005227aa03ec369238e0ed41b4800d0f9214cc06e8043039e01f40a5814f016503761da8369001a1f2429a836301e5000e1da81d50a8e0374001835f200e06ac3228a9305f2075c0f181f703ca3ca452888c724e62e7c805820b03e23e547738ebb1d023eec1048202841738446e28dd91c46080e1db860683e30cec7558d8f044e3b620f1c27f03ae48cc54983b503a5075e17c907c83570ed44f481e28317178c8fb4003a38e0ed40c5854701be1e9c1da818b03e2151c06f87b1000629420c5c3b503560ed4794807d039d03762a380dd031602ac0f283b503e21ec40eb860d03b107c61da8fc283af03748e340f58a8e075a06ec18b03ca0ed40ea82ef0352069c0f88203067a03d477f820b01b903d61da81e503e2080c19e8fbd01ea08641da81a9036a43344f4926c81eb08640f281f104060cec1da87b10316069c803836906be02ac2a38f0d149e07647eb83ff1d9e3d7c07a87dc8433401c6c640dd867a360c7698e031ede3d9400f80c10346020c86683ab0be60374731420b9c06107c7b74203876a38a20f8c3b51c6a0ed479a818b1b620da406083b51e6a0ce47e4844905f227a20c5c18b076a48440f283031c1227a479a81e99e1a0cec6f841e58086078e1da8f2883b30c1c0ebc14b01bd073609d8fd281e71fb49858d3a81b30d34442900505fa428409d80f30d46036422b8cb308ce0baa0e2d0c9033a06ea0d5c18706e1063e021807f02a5015e31c84d300ae188430e90dd0ba1015e31c85550ed21d9c3be877300ad06261d88835045105e6874938f0c423cc20b9c4d10c7e05cc3b887851faa1e1a0b9c6830d26143c0b98da282e30044729416f85fa076a08fc191023d059e1d782ca829f18b41ac404983120122043c087000104e641b83be825f0bbc661412387161cca088c271096903d6091839e81b7036c1ab40d584de0e82024c04902e1034e0c2883e815b170c0058015035e07143f3406787b200cc1ee4061862a0fe200ec19303f900660ed8f091e52) (ReplayFast.packedGroup 6 0x4fc42fe404b84d201041d786cb02ce092c6148a09155a088405d80bd022e09ec5f34041875e061a00cc19f0c9e006414b4039860217c429085b50b11006600c807f0032012c0cd828102e100660cf9081197a193c140806d009609f4134801909360f448fa86ef02a2076c7a94019833e32f4327828100da012c1d7801900820f5442486ef102a47d47be4019850200fc140801104fa172400c8837028608d401c401985de0c1c7e9801880970a04008801f050201b48d7835d0022067c327804b011a049c6e6408d888201fa025c28100da46bc1ae827d033e193c0468127080a102c20684410286178c0259375039d023614080111b9901b60368011003e01b4008927080db00fc0368011033e193c14f808d197a029c84090e5150235140d9810702a638bc1c78355127102360cd818e80db067c80a40138026064a030c1f902e900b626b814c80370b7400d402183ae03e405f826d0af22932009c0211bc207cc01680130b9200846f092cb0ca60dd486480b903ae439c04f85c906ea062402880610b9209dc4d1402d80261724a25802080270084009922703f60232009c021005a489400981fb03de01b40ea802109423784119802d00a20bbc86486530172032c0b181ff206e0ebc06e807d05fe00bc2228f2f1d9203342758f4c81bb00846f084a103f60144016806d002643240f786530172032c0b19037005e108a065c4a1282601ac0c4837521ce027c05f881b083a03ac32b40bf97be2802009c1ef0042378400986530172075a009c1ef0042378400980211bc207ec9a481ef0942160410a90c902c61d143249037031a17c42d2807d005e0094147826d13f202fc4ca821f061902fe31d947920ae1e543c58741051240fc297898e805f0c6400b4025805e009410f80ca80fb03cc06e80bf00fa46ac09240f384da035e0798093023a46ac0a740cb859a0b249068222811746ac4aa4025805e2cc4597920d1449008687b817d02ca08cc028802501ae00fc76f80b917d24324045865317b20ea40f9802b04820082045c0cb0416327c372837b0c0e174c0458cb082fb01fc0b2cedf02ca08cc016817d07be08d401f80d703522f6412f85b082fb059401692bc82cb3b7c0be90f70a42059410c80d7041905960be8edf21ee1484119802d00a2035c0b281a901ce086c705841d03e60dd4873818901164324804421ba352416a0becedf043605f2034c0691e59086e76f802d007e07bc0d48be91da2083210cc02d007e07bc0d480e6841b194c105c1d703e504fe09f8ec683e3081c0eb41b984ee3f82088c23b1de103564e681f118ba501c5fa820b022200fc20c827b18c629bc06a8bb28223082c08882f5032a08345d991bb0371083605b827b04fa2bc40ba8c6309a6369a0dcc111176608b4a22865518a2318c0dc8d7682232fd420b811105ea027c05b852f05220654105827b05022ecc631906d0b5a08b43b182110d7e0a14169420b83e2432462e411196ae0bd4029841700b206540f88c5d10ba216c05b8081033e4fc43a28bb318c641b414785ad022e29bc79580fb02221d8c927908b0986132c2a482d30b0a141c97441f188b6013a0c3c1f11cfa059c0c3803a828305041bc414d829a05a2065c1890415000e00180ca816f000c05b41438006050a04ec003013900ae001802a8417000c21d4169800605a2104c00307f5080e0018400804b000c01240c38006030a0fbc003065907c60018f3c83d7000c4d241e580060a1a0f1c0030899077e001884483bb000c2bb41d980060aba0ebc0030799073e00182b28377000c3fe41b7800613ea0d5c003266906960018a408317000c523418980064d7a0c3c0030cb105d6001850082af000c1b7414f800626e209ec003184904c60018c18825f000c4c8412b8006328a092c00317b9047600189fe81eb000c5bd40f3800625a2071c003171d037e00181ea81bb000c5ce40d180062d0a067c003171103260018a36817f000c52540b380063322055c0031551029e00181de8147000c5b040938006281a041c003194901f60018be480f3000c5c8403b8006334a01ac035218a09142508edf006220dc03f83d707aa04541838939050246bc03581dd109203ac2c78e26806b4314203824500fe00c408480e300762124149803510a500ee6019173209100d61aa82ec803f3cac24d80a3001e0e24049848d1bda0cd478e8f2d04a20b046718f211e2e129401a801f0076128c96490cd1d1a394c0d08ec7010601f201ac0031aca00d418191e7037611dc23492d910ce01e2051c38907a241f2049c49b1e51003e83e8f2b0dca37b403180930006018c2908f2b04660f4c28e8a050a3e003a049c33d1e4d022607d830a80ef3494723406fa1ee00e4115806f1e5600a40228f2d03e6090402a406f8072327c03783df1e66002c0fc800900ee1ee4114407780064b44192834f04d501be70e803880ab393c6988db91c8e249c37a902d0df619dc378870d0676124c3c6806f20c648bc97180bf230500e687b84c1008a3cb477680690536125c01c80291bc6249c19d86f10df61bd43868677205a01546988e4b1c8e11c40d285630f1a01bc831922f25c614a405f80d080ab08fc6ae8ce9006e3afa022cf2d00aa43dc03b804500d101de001805505de43dc022849d193e147449c84b100f613f42fa90f500ee))) (q (q (ReplayFast.packedGroup 6 0x26148df80fb02da024c1368b2526f64a4409a8a3300a21472049c36b005a02b422a9205167a0fc459b405980b22e4a02ec059132a017402c8641033200b405693410e7a0b8413d87631669017618f805980b20c7402c82a701be147c86a832280b3016451c805d0192024c39e873b0efa1dcc051854d013a2554052c58d153606e204ec0930e7e1dac22d809c81471634051409d813a02a2051c95504ee1e8a049d34112a9017603680c880b301648d58b450e56024202cc19904861cec3b9805900ba4ec44c9405d8a3e10d4734405981c61cac097402d83aa0004049802d0032016403c80f9171a028c3e38a3a80b307540518059025e147c0ea80011e5501660ea8001005a024c02c80ed00320004067863d014a0322016c093005a075400080e3132601640ca80ef17162e4c31d80cb0a3e0a345b5835d16aa135402e40ef83aa028c0ea802d0126038c4c9805900021f1c51c4093805a07541538019062e03cc051802d054e075418f8019062e037c00088010c3a094a016c1d5014600b408081d500023cac28f80f8805b17240ea800101ea134c049810501ea00b40ea80ef131e0c5c13c915516f251f48cb81f281df03d408680f309a6075400080ee821b03cc08280f50c7e134c025827910fe3ff4190947d0559041607a84d3005a0754000810501e604341798421062104360258113131504164c7831712de2da207ac02d03aa000406f812f019e066413c81e081970754051402d8b920754000810504ea04342c6811701be04bc0ca88b701ea00b40f9828301964672016c5c9007e05d405b802d1ad1045e0ea80a3021a0004076410d932a01e4269831f0b920754000896f16da0d74049c03f0125041631f863900f1040606f8059025d03e618f8059132903ce0cc81970095028e0518b5f01522d948d58b3881df09d40bc40a3815a000400c8b630122028c18e896f04f22d641ae8173169102b655e8169000203b455a409382ea35a2004d0f70011015e24d806e801313dc276903b09ca13dc27680570022126c0d7806f0012178428e80910246373202bc4f70022126c2ed806e8077147c06a402f805e104a010c02104ea09bc13b804b234e26a40499171043e2652010c03b0496282410f826d00ae2e4c8b88be6801b212401881f3001a02b407c805722e20082056c01304ea09dc2c6804b1b5e27e43f581a9038203aa006d05b01ca0c2400980f7000200340d48e2f031a075c05680ef01e609dc2c689f91b5e012a079c657041251440ae869720421cbc39d910f22823312042cf051ac2379c7818509010a048205dc9270ea6346a02ec2a714722e4c02e80ba80bf017402f804a81972f5c0b740a58332029205dc51f065502ce0828166805b172401640a788ea11f4259816300d5020e81b87f280af09cc245404b861a055c0488057054a08c412c804b187e06f202bc30d0032099404881570a3e18ec02581bd0462185c404830f0f260d743b582e909a2153c29790e50555012e02582a5061a015c0cf80190c9e099414b827b066603c414e4057861a012c1528083059e00040ab801904ca09d49b680568097012c1864083861a020c87280a68107055c048851f00960a9431d823101060adc1ae8373061e14b4199843700321e2c3c982650dc60b543b585ad1ef648042d2829d09a608ac0948267037e0b3a041c09100960a94041844106660dcc15181570a3e18ec21b87910f161df400c82650b56162c16a85cf0a963caa041c04b235e0a92025c23123560cca002c0190106167403f804b01660014a1d810c8167012c041807f0032167402c80fb01e639f413d85910b1a2f3c87e80951b72188c608404b810601fc00c859d0d9639f4059805b22520d7400c859d00fe1b2c73e80b3032243f404a80bb1972329c21c804b22ba10b433d40bb82ce00ac28f8dc681674d440024083a35e0064059808301e6017402c80d501260244504835d044202ec4f340b38882107400c80cb01660a8402e8059070602444fd835d022e0472065c19104d218e42c68101012a1ddc3f081310c7216340c880950fc21ddc065936502c203ec4da41018322041c1ce8cc117f102ce0418441083a09ec00c80b301223a145de40b38032025408e869d0d3e02cc389879506ba079428f850310120d045c28c5705ee040208ec09502be05840a380fb13f502ce00c81170166043c60d41178d3e1e5434b872f1012025c0954083888200640418a09192a332c02d80fb01aa0c2c1ae8ca68107110420e827b010627f45ed805b01aa0d7464e80a105b6051460e4083883a09ec0a3808301222efc02d80d506ba39546374083883a09ec0c88095010603ec04989a90b5a045c1ae89e7029226f208bc093014e03542688101132a087c04f9127174904068c781f51c51020e0a3841d04f60644134815b06161a6c3be808301aa016c04989a90c7e507a041c35d178e020c4f3863f0ec503ce00c82a1017a46bc22080dd13022c0458b80fb0616016c581835d01a903760b4863f0322163406e8095021e1ddc56b40dd820e1e6a05ec0190b3a02f2065c81d0a3e1e5473440bf82d203b456740bb823e413c85e40578b1a015a046c21f0a5e1b0c3b784a90aaa06c42608075802607f2036c0751e55012e00c80412192012c1d785911cfa0de40828141020208844a9895912da) (ReplayFast.packedGroup 6 0x147c05591ab0279000e00181f11cc500b6002802ba19200b200fc2ef003d001e015800500b2011c825922500d6001c7c880a513760c1a015c00500b207cc00290c905de09cc032801f80aa3caa00bc04b06723d9a002c005002e00ac00f404180020a0401480e7043e0102015c001050209ec015859d043e00a200fc01f050209ec7958017000a0bbc14982950b3a2ac479681ed00a636e472b8e3d1c8e0684253850b016a392c2b180c520fa3bb200fcf2b002e0014177904b006e01640ed8097026609f42ce8f2d0052378c7768053098a249c14d8e4b1936391a00bc013003e0014149805103da06a40d380cf0122022c049818500f20b1400b839500990146008859d00b200a41108379008339f41bb80e1049500ae028837b01661052014c0410055007e00f8005050207b40098f2b0b3a3cb40298db91a62395c71e92b7011e391a00fc0132096007c03b8306803f00148258f2b0b3a2ac47968ca103b604cc64f801e800b0014009830700ee019c01491f7013a010e14a90748053004c002830700ee019c06881db00b209ec1ef823505220ebc13482ef0086076c79580291e12378c4d88ef31e5a0cec1a2813f1ca501de140827d00b23ea40ed406780260014183806703da06a40d380cf0146036c03b806b013501de06183de80cf004c00283070506019c8fb84a119ee032a033c013000a01640ed828304ae0ebc745801f2662079c6d58d3d047e35da032c04b0442035a00fc2ef1e5600a47768de31e5a0ad4378870d260a01da002c00520964b2400f804383aa008c140827b1c92000e00180fb043e0142002d2c9019e028c15c82bb01b6037c04f904b050209ec0098295017e0244061815900ca15ec0548067083a111400f8043033a0a0413d81d50006055400280fb00a203c40608e2a81e335346ad8d9d26fa365a002c28104f6012c240816b000a257c4b2814912b100160028dbc8007000c0f5401f803e041c729400381f6000a00bc09f002d0156134800f1e5a00a4120823d00a903be6988e4f08c2394204cd03b209611d499e405b80ea016a01bc01319ea00da029c6cb0b1a50ec2c88136804f3c346f881e91ad23a44765829b004e4d541dc850b1af227943c6904d032a29142fd814500a500de7868df11cae35a401b8eca805b026400b4023840e008a00dc01b00590096103802481db081c10540e7840e050205cc0b90059038e23c802c8003081c00040df820600b206ec2070405036e18d802c81a3081c1dd40cfa01a00b2065c1390059032610381d281870e6c01640bf9da200b2058c0b1005902f6073802c816b081c06d40ada2a600b2054cfb50059029626e802c81471fdc01640a1840e492a04fd18f0059027610381a4810f081c043409b8e2200b204cd0e50059025e10390a281271f340164091842600b2045c2150059022610380b480f31504016406f840e072a036c2ef009d017e02f80588077020405b803b1e55017641b849b102a01ba02dc1db00b3017402d805900f20224036808b054205a431d83db0e7a1cec3be8773015205a4212851f0149022e324827d0b7600242f8406d811600440b4808900f201b2045c0791419017603c805d14390226511807980f22b7c0a2805d04c205a458e864301362c02029c09f0a5e0a4431d805301121b0c375879505ce083c3d2820081131a7c0bd812d213101e602e807900862bec8d580be80f305a402e805b00f2043c9d88ad880f305a428f82d121b20cda02ec05900b6006415091af017a11041ae805d00f2076406e8b01162e0224581407980320a848d780bd00b211041ae805d083a05a403c826116022c5c581809504aa377a03cc019054246bc05e805908820d7402e807900863caa03cc1690116024403c82a8812305a40e3810f15ad022e0b48313021e2b4203cc5f90c7e14b404b84030d521cc42e581770531017650d816880b3013c00c805880b72604025816912a625cc087809080b3030c864404783aa192414b81db02fe06040238217096e14f440384a1244a001c08d916503a1011e32490a3008e0ef200dc6b30786006a028c415040a088c078823880470244016805101ae012c10f8f2b0046147c04c896c80a300b400c864f033e02440258051219209ec0f5821f1e56036c28f945b1de90146048804b005a05a44c0850312a500b6028805b005a02b44ca807900b2264c4c790c904f6017203cc0190116263a02ec0f11305016e028809300b601745c98b8d063e065403c802d015a28ec864814504f62cd41c2822d01aa0844050835d16d9017600c8b8c80b7024c03c80590126027402c8643005a02b418f8b5723fa016c3a2873b147605fc810838101f64f2c5c38b9b0c0e1a6408c8b7e80b3017402c409d805a02b427b8281012645340f9826d1669024e0288093013a17ec15e80a3146a094c05440a380a2024c04e91ab062e043c5af409d819e46ac064409380a2027400c80e30c72024a04ec051003202741538a39021e2d8a04ec63b00a2024e01680ad219209a413d858d01e20c84512819501f63dcc1269251165e181c15b8b2c80a3289c1b5819100a22d1402e8b41168e034431f802d015a2614864827704f603ec2c68f73164a494459f80fd167a0adc3034051968e00645138b41005a02b4140836b01a2066431d8435103e1cf439d868d2042)) (q (ReplayFast.packedGroup 5 0x46bc03640058002001c03d80050039002e0018007000200d40fb859d003a0f3c70280b08013000c0008009222206a4920800a8013001c000801300f6007400491c700023cac69d8ccf01a900260008005800600c408580490e2d000e00091c7000600040d48013000e07dc9678005022a02c40438043000202ba002c00503da000c0d381a91bda001c00081f71e56004c69d803700764b3c2ce83af017e01ac8fb829520ea03741a7835306863c741ad80850de2031a002c001000e000c0fb8f2b002634ec01b916b007606a496781d503fa01cc28e80ef022207ca001c001238e000c0fc80010012004c08a80b1000a0102006c001002607f408a91110017308477740098002471c7968001000e011401d91a0800f000400c804e800b0f8c22581c880070714000c003007a000400380052192000c0ea8009093613040f1929120b602e4329807f1d42008c20e80ed03e606241ba846f17bd001e0009097000500060018005001200040ea8057000e078c05c802303e209dc00280030012078c05c80570ca6126c70e83df0d963922000c0050006002402b800103c602e2003c1f3000b000c00284f700220172002c00303f21274842818b03c601740d581b70002002c056823722060a0a001c01300060014324800712f2148482c9349079215bc82188490e1e1e840414007a29a192401a8281182e0164424900f03b500160018005000e01d4864803103524a4482d884900fe4a040728017001a0c1c25e921d0276408c1178e31209220145d4400d835201d4001807f07a60f5c007905b01d24a4401890c901da01c40f9800d0041005e002802a800f001402d80050006212403f9281000e432401892912096026482d90c503060c1c75090230c5e0734442801a800f4a0403f884913be01bc7c883070b860aec019836c800b00140f681a9000600c4084928100fe212413d8035052638bc05e80890cde0f4c8d7807f07a603a494080d30782108c7134005800600c402c810903b603a425d92c9229e0c1a001c013000a016c00f8007000a06a40ea802d0046000c00b81ff02c5005e324858121920d94053851d03e6453482c826d0192366c01c807d005e0092001c0052192001c0ea802d0046007c0d381a900d6512ca0981f304ee147400181c3204601c418487a100d606d403180eb1c26005c66880950411007e0028521000e07540168023000a011c014804b1e5a007c0298e628097087c131827701c20082023c007000a00b40ea80230096069c0d4804707be382c1838e1d01b201c2025c0a1000601a2023c00703aa00b401180052192003c0318e1303e639cc13b8021070e) (ReplayFast.packedGroup 4 0xd000600140008081000e05d401f805f1b62412c69380ff1b1d00160028003218a001c00081750012004c6b4904b1e56017c01b4009800600040038009000e000c8258013000205d469d4005800200140408007001500360018001000a00ec00381ba801300ec0dd4005800e000400181750026412c0a580151a75000e00080050012004c0ef800f001200040ef8003000a001c795800d1fa20b0c824855f1e123ca46f68ec71e2e3c9c2528472801b000400280030012077c00988f501aa02dc003906d1e5606a492086e51e5a181400690c901c500360038001056202dc0468741218e432462d4009800a000c00380010026003400480810022126c0ee80610b7e333411e92ad1e0d0046000800d0012004c002800fa38e0452006c003000e000401a81f7003900260098005000e0004004849b1272002e01d91a11e5900260098005000e000447a80b720da03548e38f2b0002000c00988f5007600c40d480bd1e86000400188f5016e1464297801d04d22ac414880f703aa001c67180090b2616342c3802710b203348ba400999c63c6c7888ecd1d26091c79284ab0176068c36781ad0df1001600180070002002c00480050352490403d800d01621c0c7024005801600240008081000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29329 : (runProg 6 (evenMask 217) (s29329,get4 s29329 0) p29329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h82 h86 h88 h90 h94 h96 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4180 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,(R Z5052 u76 76),Z1038,Z1038⟩,⟨Z2318,(R (R (R Z5679 u93 93) u102 102) u126 126),Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6978 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z194,Z4724,Z194,Z194⟩,⟨(R u96 Z1438 96),(R Z5166 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2532 113),(R (R Z5806 u102 102) u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7170 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4840 u93 93) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u104 Z1856 104),(R (R Z5284 u102 102) u126 126),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2698,Z6559,Z2698,Z2698⟩,⟨Z3647,(R Z7511 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4936 u76 76) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2090,Z5499,Z2090,Z2090⟩,⟨Z2965,Z6825,Z2965,Z2965⟩,⟨Z3862,Z7745,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4320,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1201,(R Z5071 u78 78),Z1201,Z1201⟩,⟨Z2351,(R Z5703 u93 93),Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R (R (R Z7022 u44 44) u70 70) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4749 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5186 u78 78) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5834 u126 126),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3458,(R (R Z7338 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z550 79),(R Z4870 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1918 u102 102),(R Z5311 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2774,(R Z6723 u70 70),Z2774,Z2774⟩,⟨Z3703,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4985 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2125,(R (R Z5597 u93 93) u126 126),Z2125,Z2125⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z6869 u44 44) u108 108),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩,⟨Z3884,(R (R (R Z7789 u44 44) u108 108) u118 118),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4484 u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1304 26),(R Z5119 u78 78),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2375,Z5766,Z2375,Z2375⟩,⟨(R u63 Z3270 63),Z7058,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z365,Z4771,Z365,Z365⟩,⟨(R Z1761 u102 102),(R Z5238 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2647,(R Z5861 u126 126),Z2647,Z2647⟩,⟨Z3540,(R (R Z7399 u85 85) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z619 15),Z4894,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1950 u40 40),(R Z5450 u93 93),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2850 127),(R Z6746 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3762,(R (R Z7607 u44 44) u108 108),Z3762,Z3762⟩⟩,⟨⟨Z950,(R Z5013 u76 76),Z950,Z950⟩,⟨Z2156,Z5628,Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R (R (R Z6896 u44 44) u70 70) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4044,(R (R Z7845 u44 44) u108 108),Z4044,Z4044⟩⟩⟩,⟨⟨⟨Z164,(R Z4600 u102 102),Z164,Z164⟩,⟨(R Z1389 u95 95),(R Z5149 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2477 u44 44),(R Z5787 u126 126),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,Z7106,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z426 1),Z4806,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1800,(R Z5268 u102 102),Z1800,Z1800⟩,⟨Z2678,(R (R (R Z6083 u44 44) u70 70) u108 108),Z2678,Z2678⟩,⟨Z3579,(R (R (R Z7480 u44 44) u85 85) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4914 u76 76) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z2063 104),(R Z5478 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2920 49),(R Z6796 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3813,(R Z7665 u118 118),Z3813,Z3813⟩⟩,⟨⟨Z980,(R Z5030 u76 76),Z980,Z980⟩,⟨Z2187,(R Z5649 u126 126),Z2187,Z2187⟩,⟨Z3108,(R (R Z6943 u70 70) u85 85),Z3108,Z3108⟩,(R (R Z4117 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4208 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1130,(R (R Z5056 u76 76) u126 126),Z1130,Z1130⟩,⟨Z2328,(R (R Z5686 u93 93) u126 126),Z2328,Z2328⟩,⟨(R Z3199 u30 30),(R Z6993 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4734 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1470 u30 30),(R Z5172 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5810 u102 102) u126 126),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3432,(R Z7312 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4846 u93 93),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1871,Z5295,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6615,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3658,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4957 u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2104,Z5503,Z2104,Z2104⟩,⟨Z2976,Z6840,Z2976,Z2976⟩,⟨Z3868,(R (R Z7759 u44 44) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4364,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5092 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2358,(R (R Z5707 u93 93) u126 126),Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R (R (R Z7028 u44 44) u70 70) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4755 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5190 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),Z5839,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R (R Z7357 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z557 79),(R Z4874 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1923,(R Z5434 u102 102),Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R (R Z6729 u70 70) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3721,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3721,Z3721⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z4990 u76 76) u126 126),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2133,Z5611,Z2133,Z2133⟩,⟨(R u63 Z3023 63),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z3980 u78 78),(R (R Z7809 u44 44) u108 108),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4500 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R Z5123 u78 78),Z1341,Z1341⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z5772,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R (R Z7077 u44 44) u85 85) u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4776,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1770,Z5245,Z1770,Z1770⟩,⟨Z2656,Z5866,Z2656,Z2656⟩,⟨Z3547,(R (R Z7407 u85 85) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z634 15),Z4899,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2001 u40 40),(R Z5464 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,Z6769,Z2860,Z2860⟩,⟨Z3767,(R (R (R Z7625 u44 44) u108 108) u118 118),Z3767,Z3767⟩⟩,⟨⟨Z963,(R Z5018 u76 76),Z963,Z963⟩,⟨Z2169,Z5632,Z2169,Z2169⟩,⟨Z3071,(R Z6900 u70 70),Z3071,Z3071⟩,⟨(R Z4064 u76 76),(R Z7849 u118 118),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4620 u102 102) u126 126),Z173,Z173⟩,⟨Z1394,(R Z5153 u78 78),Z1394,Z1394⟩,⟨(R u104 Z2495 104),(R Z5791 u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3352,(R (R Z7132 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z441 65),Z4810,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1814,Z5272,Z1814,Z1814⟩,⟨Z2684,(R Z6349 u88 88),Z2684,Z2684⟩,⟨Z3594,(R Z7487 u85 85),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4918 u76 76) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2073 104),Z5484,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2929 49),(R Z6803 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3828,(R (R Z7679 u44 44) u108 108),Z3828,Z3828⟩⟩,⟨⟨Z990,(R Z5036 u76 76),Z990,Z990⟩,⟨Z2204,(R (R Z5663 u93 93) u102 102),Z2204,Z2204⟩,⟨(R Z3118 u108 108),(R (R Z6950 u70 70) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1155,(R Z5063 u78 78),Z1155,Z1155⟩,⟨Z2340,(R (R Z5692 u93 93) u126 126),Z2340,Z2340⟩,⟨(R Z3203 u30 30),(R Z6998 u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z249,(R Z4741 u76 76),Z249,Z249⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5177 u78 78) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z5814 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,(R Z7317 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4860,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1886,Z5300,Z1886,Z1886⟩,⟨(R u49 Z2719 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,(R Z7530 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z760 15),(R Z4963 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2110,(R Z5507 u126 126),Z2110,Z2110⟩,⟨(R u26 Z2981 26),(R Z6846 u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3876,Z7763,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4440,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R Z1282 u81 81) u90 90) u93 93),(R Z5096 u78 78),(R (R (R Z1282 u81 81) u90 90) u93 93),(R (R (R Z1282 u81 81) u90 90) u93 93)⟩,⟨Z2362,(R Z5757 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3254 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4760 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1734,(R Z5210 u93 93),Z1734,Z1734⟩,⟨(R u113 Z2623 113),Z5848,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z7376,Z3505,Z3505⟩⟩,⟨⟨Z579,Z4885,Z579,Z579⟩,⟨Z1932,Z5439,Z1932,Z1932⟩,⟨(R u63 Z2826 63),(R Z6734 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,(R (R Z7562 u88 88) u118 118),Z3735,Z3735⟩⟩,⟨⟨Z917,(R (R Z4995 u76 76) u93 93),Z917,Z917⟩,⟨Z2141,Z5615,Z2141,Z2141⟩,⟨(R u63 Z3036 63),(R Z6881 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z4012,(R Z7815 u118 118),Z4012,Z4012⟩⟩⟩,⟨⟨⟨Z141,(R Z4556 u102 102),Z141,Z141⟩,⟨Z1363,(R (R Z5128 u78 78) u93 93),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5778 u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7086 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u104 Z397 104),Z4781,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1783,(R Z5250 u93 93),Z1783,Z1783⟩,⟨Z2664,(R Z5871 u126 126),Z2664,Z2664⟩,⟨Z3564,(R (R (R Z7429 u44 44) u85 85) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z4903 u126 126),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u104 Z2007 104),Z5468,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2882 u40 40),(R (R Z6779 u85 85) u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3793,(R (R Z7647 u44 44) u108 108),Z3793,Z3793⟩⟩,⟨⟨(R Z967 u81 81),(R (R Z5022 u76 76) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2179,Z5639,Z2179,Z2179⟩,⟨Z3093,(R Z6922 u70 70),Z3093,Z3093⟩,(R (R Z4085 u76 76) u102 102)⟩⟩,⟨⟨⟨Z180,(R Z4648 u126 126),Z180,Z180⟩,⟨Z1404,(R (R Z5157 u78 78) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2522 49),(R Z5796 u102 102),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3359,(R Z7150 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z450 65),(R Z4829 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1821,(R Z5276 u126 126),Z1821,Z1821⟩,⟨Z2690,(R (R (R Z6381 u44 44) u88 88) u108 108),Z2690,Z2690⟩,⟨Z3632,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z734 15),(R Z4924 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5490,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2946 113),Z6809,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3832,(R Z7683 u118 118),Z3832,Z3832⟩⟩,⟨⟨(R u82 Z1000 82),(R (R Z5041 u76 76) u126 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2230,(R Z5669 u93 93),Z2230,Z2230⟩,⟨(R Z3122 u108 108),(R (R Z6956 u70 70) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R (R Z4144 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4243,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5067 u78 78),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2345,(R Z5699 u93 93),Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R (R (R Z7011 u44 44) u70 70) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4745 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1659,(R Z5181 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2569 113),Z5824,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R (R Z7327 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z519 15),Z4865,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1911,Z5307,Z1911,Z1911⟩,⟨Z2755,(R Z6713 u70 70),Z2755,Z2755⟩,⟨Z3683,(R Z7536 u88 88),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z767 15),(R Z4981 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2116,(R Z5591 u93 93),Z2116,Z2116⟩,⟨Z3005,Z6855,Z3005,Z3005⟩,⟨Z3880,(R Z7768 u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4464,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1287 u81 81) u93 93),(R Z5100 u78 78),(R (R Z1287 u81 81) u93 93),(R (R Z1287 u81 81) u93 93)⟩,⟨Z2366,Z5761,Z2366,Z2366⟩,⟨(R u63 Z3265 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z354,(R Z4764 u78 78),Z354,Z354⟩,⟨Z1752,Z5218,Z1752,Z1752⟩,⟨(R u113 Z2634 113),(R Z5852 u126 126),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,(R (R Z7391 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z589 u44 44),Z4890,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1942,(R (R Z5445 u93 93) u102 102),Z1942,Z1942⟩,⟨(R u127 Z2841 127),Z6740,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,(R (R Z7573 u44 44) u108 108),Z3758,Z3758⟩⟩,⟨⟨Z938,(R (R Z4999 u76 76) u93 93),Z938,Z938⟩,⟨Z2146,(R Z5621 u102 102),Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R (R Z6887 u70 70) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4028,(R (R Z7836 u44 44) u108 108),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z158,Z4581,Z158,Z158⟩,⟨Z1370,(R (R Z5135 u78 78) u93 93),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5783,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R (R Z7093 u88 88) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z411 1),(R Z4801 u93 93),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1789,(R Z5254 u93 93),Z1789,Z1789⟩,⟨Z2670,Z5995,Z2670,Z2670⟩,⟨Z3572,(R Z7450 u85 85),Z3572,Z3572⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4909 u76 76) u78 78) u93 93),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2015,(R Z5473 u102 102),Z2015,Z2015⟩,⟨(R u104 Z2891 104),(R (R (R Z6788 u44 44) u85 85) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3799,(R (R Z7655 u44 44) u108 108),Z3799,Z3799⟩⟩,⟨⟨Z976,(R (R Z5026 u76 76) u102 102),Z976,Z976⟩,⟨(R Z2183 u108 108),Z5644,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3097 u44 44),(R Z6929 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4095 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4692 u126 126),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1414,(R (R Z5161 u78 78) u102 102),Z1414,Z1414⟩,⟨(R u113 Z2527 113),(R Z5800 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R (R Z7164 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u26 Z465 26),Z4834,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5280 u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2694,Z6403,Z2694,Z2694⟩,⟨Z3639,(R Z7504 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z739 15),(R Z4930 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2081 104),Z5495,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2955 113),(R Z6816 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3858,(R (R Z7736 u44 44) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R u82 Z1011 82),(R Z5047 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2240 u108 108),(R (R Z5675 u93 93) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6968 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4184 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),(R (R Z5053 u76 76) u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2319,(R Z5683 u93 93),Z2319,Z2319⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z6979 u70 70),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4728 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5168 u78 78),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),(R Z5807 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R Z7307 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u26 Z476 26),(R Z4842 u93 93),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u104 Z1857 104),(R Z5291 u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2699,(R Z6563 u118 118),Z2699,Z2699⟩,⟨Z3649,(R Z7522 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z747 79),(R Z4953 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2095,Z5500,Z2095,Z2095⟩,⟨Z2966,Z6826,Z2966,Z2966⟩,⟨Z3863,(R Z7746 u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4347,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5072 u78 78) u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2352,(R (R Z5704 u93 93) u126 126),Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R Z7024 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4750 u76 76) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5187 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5835,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3460,(R Z7341 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z551 79),(R Z4871 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1919 u102 102),(R Z5312 u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2776 u22 22),(R (R (R Z6726 u44 44) u70 70) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3708,(R Z7553 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4987 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2128,(R Z5608 u102 102),Z2128,Z2128⟩,⟨(R (R Z3017 u90 90) u126 126),Z6873,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩,⟨Z3885,(R (R Z7790 u44 44) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4488 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u30 30),(R Z5120 u78 78),(R (R u26 (R Z1310 u18 18) 26) u30 30),(R (R u26 (R Z1310 u18 18) 26) u30 30)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5767 u126 126),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3272 63),Z7060,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z370,(R Z4772 u93 93),Z370,Z370⟩,⟨Z1762,Z5240,Z1762,Z1762⟩,⟨Z2652,Z5863,Z2652,Z2652⟩,⟨Z3542,(R (R Z7401 u85 85) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z620 15),Z4895,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1977,(R Z5451 u93 93),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6747,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3763,(R (R Z7618 u44 44) u108 108),Z3763,Z3763⟩⟩,⟨⟨Z951,(R Z5014 u76 76),Z951,Z951⟩,⟨(R Z2162 u44 44),Z5629,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6897 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4048 u126 126),(R (R (R Z7846 u44 44) u108 108) u118 118),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨Z165,(R Z4608 u102 102),Z165,Z165⟩,⟨(R Z1390 u95 95),(R Z5150 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2478 u40 40),(R Z5788 u126 126),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3327,(R (R Z7113 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z434 65),Z4807,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1808,Z5269,Z1808,Z1808⟩,⟨Z2679,(R (R (R Z6084 u44 44) u70 70) u108 108),Z2679,Z2679⟩,⟨Z3589,(R (R (R (R Z7481 u44 44) u85 85) u108 108) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4915 u76 76) u78 78),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z2064 104),(R Z5479 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2921 49),(R Z6798 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3817,(R (R Z7673 u44 44) u108 108),Z3817,Z3817⟩⟩,⟨⟨Z987,(R Z5032 u76 76),Z987,Z987⟩,⟨(R Z2188 u108 108),Z5650,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3110,(R (R Z6946 u70 70) u88 88),Z3110,Z3110⟩,(R (R Z4119 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4213,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R Z5058 u78 78),Z1133,Z1133⟩,⟨Z2329,(R Z5689 u93 93),Z2329,Z2329⟩,⟨(R Z3200 u30 30),(R Z6995 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4736 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1471 u30 30),(R Z5174 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2541,(R Z5811 u102 102),Z2541,Z2541⟩,⟨Z3433,(R Z7314 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4847 u93 93),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1873,Z5296,Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R Z7527 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4958 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2105,Z5504,Z2105,Z2105⟩,⟨Z2977,Z6842,Z2977,Z2977⟩,⟨Z3873,(R (R Z7760 u44 44) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4368 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,(R (R Z5093 u78 78) u102 102),Z1235,Z1235⟩,⟨Z2359,(R Z5754 u102 102),Z2359,Z2359⟩,⟨(R u127 Z3249 127),(R (R (R (R Z7029 u44 44) u70 70) u108 108) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4756 u78 78) u93 93),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1712,(R (R Z5191 u78 78) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z5840,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7359,Z3498,Z3498⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4875 u102 102) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1929,Z5436,Z1929,Z1929⟩,⟨(R u63 Z2811 63),(R Z6730 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3722,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),Z3722,Z3722⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z4992 u76 76) u93 93),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2134,Z5612,Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R (R Z6877 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3984,(R (R (R Z7810 u44 44) u108 108) u118 118),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4504 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z5124 u78 78),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5773 u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7082 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4777,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1771,(R Z5246 u126 126),Z1771,Z1771⟩,⟨Z2658,(R Z5868 u126 126),Z2658,Z2658⟩,⟨Z3550,(R (R Z7408 u85 85) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z643,(R Z4900 u126 126),Z643,Z643⟩,⟨(R Z2002 u40 40),Z5465,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2866,(R (R Z6774 u44 44) u108 108),Z2866,Z2866⟩,⟨Z3769,(R (R Z7626 u44 44) u108 108),Z3769,Z3769⟩⟩,⟨⟨(R Z964 u81 81),(R Z5019 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2170,Z5634,Z2170,Z2170⟩,⟨Z3073,(R (R Z6917 u70 70) u85 85),Z3073,Z3073⟩,⟨(R Z4072 u76 76),(R Z7852 u118 118),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨Z174,Z4636,Z174,Z174⟩,⟨(R u26 Z1396 26),(R Z5154 u78 78),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2503 u108 108),(R Z5792 u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3353,(R Z7135 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z446 65),Z4811,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1815,Z5273,Z1815,Z1815⟩,⟨Z2685,(R Z6363 u88 88),Z2685,Z2685⟩,⟨Z3595,(R Z7489 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4919 u76 76) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2074 104),Z5486,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2932 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3829,(R (R (R Z7680 u44 44) u108 108) u118 118),Z3829,Z3829⟩⟩,⟨⟨(R Z992 u18 18),(R Z5038 u76 76),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R Z2212 u44 44),(R Z5665 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3119,(R (R Z6951 u70 70) u88 88),Z3119,Z3119⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4232,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1176 u85 85) u88 88) u95 95),(R (R Z5064 u78 78) u102 102),(R (R (R Z1176 u85 85) u88 88) u95 95),(R (R (R Z1176 u85 85) u88 88) u95 95)⟩,⟨Z2342,(R Z5694 u93 93),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z258,(R (R Z4742 u76 76) u102 102),Z258,Z258⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5178 u78 78),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2546 49),(R (R Z5815 u102 102) u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R Z7319 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4861,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1893,(R Z5302 u126 126),Z1893,Z1893⟩,⟨(R u113 Z2738 113),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3675,(R Z7531 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z762 15),(R Z4964 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2112,(R Z5508 u126 126),Z2112,Z2112⟩,⟨(R u26 Z2984 26),Z6847,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3877,(R Z7764 u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4444,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u93 93),(R Z5097 u78 78),(R (R (R Z1283 u81 81) u90 90) u93 93),(R (R (R Z1283 u81 81) u90 90) u93 93)⟩,⟨Z2363,(R Z5758 u102 102),Z2363,Z2363⟩,⟨(R u127 Z3257 127),(R Z7033 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4761 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1735,Z5212,Z1735,Z1735⟩,⟨(R u113 Z2624 113),(R Z5849 u126 126),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,(R (R Z7388 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z586,Z4886,Z586,Z586⟩,⟨Z1933,Z5441,Z1933,Z1933⟩,⟨(R u127 Z2834 127),Z6736,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3739,(R Z7563 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z922,(R (R Z4996 u76 76) u93 93),Z922,Z922⟩,⟨Z2142,(R Z5616 u126 126),Z2142,Z2142⟩,⟨(R u63 Z3037 63),Z6882,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4016 u102 102),(R Z7817 u118 118),(R Z4016 u102 102),(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨Z146,Z4576,Z146,Z146⟩,⟨Z1364,(R (R (R Z5129 u78 78) u93 93) u102 102),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5779,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4782,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1786,(R Z5251 u93 93),Z1786,Z1786⟩,⟨Z2665,(R Z5872 u126 126),Z2665,Z2665⟩,⟨Z3566,(R Z7431 u85 85),Z3566,Z3566⟩⟩,⟨⟨Z676,(R (R Z4904 u76 76) u78 78),Z676,Z676⟩,⟨(R u104 Z2009 104),Z5469,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2883 u40 40),(R Z6780 u85 85),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3794,Z7648,Z3794,Z3794⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z5023 u76 76) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2180,Z5640,Z2180,Z2180⟩,⟨(R Z3094 u44 44),(R Z6924 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨Z183,Z4668,Z183,Z183⟩,⟨(R u26 Z1408 26),(R (R Z5158 u78 78) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2524 49),(R Z5797 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z7151,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z452 65),Z4831,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1822,(R Z5277 u102 102),Z1822,Z1822⟩,⟨Z2691,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2691,Z2691⟩,⟨Z3633,(R Z7498 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4925 u76 76) u93 93),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5491,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6810,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3847,(R Z7685 u118 118),Z3847,Z3847⟩⟩,⟨⟨Z1004,(R Z5044 u76 76),Z1004,Z1004⟩,⟨(R Z2236 u108 108),(R Z5670 u93 93),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3123 u108 108),(R (R (R Z6957 u70 70) u88 88) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4244,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1188,(R Z5068 u78 78),Z1188,Z1188⟩,⟨Z2347,(R Z5700 u93 93),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7012 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z300,(R Z4746 u76 76),Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5183 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z5828,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3454,Z7328,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z524 15),Z4866,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1912,Z5308,Z1912,Z1912⟩,⟨Z2764,(R (R Z6717 u70 70) u88 88),Z2764,Z2764⟩,⟨Z3684,(R Z7538 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4982 u76 76) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2119,(R Z5594 u93 93),Z2119,Z2119⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z6858 u44 44) u108 108),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,⟨Z3881,(R (R Z7771 u44 44) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4468 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1291 26),(R (R Z5101 u78 78) u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2367,Z5762,Z2367,Z2367⟩,⟨(R u63 Z3266 63),(R Z7053 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z356,(R Z4765 u78 78),Z356,Z356⟩,⟨Z1753,Z5220,Z1753,Z1753⟩,⟨(R u113 Z2635 113),Z5858,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7395 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R Z590 u44 44),Z4891,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1943,(R Z5447 u93 93),Z1943,Z1943⟩,⟨(R u127 Z2846 127),Z6742,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R (R Z7592 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨Z940,(R (R Z5000 u76 76) u93 93),Z940,Z940⟩,⟨Z2153,(R Z5622 u102 102),Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R Z6891 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4032,(R Z7840 u118 118),Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z159,(R Z4585 u126 126),Z159,Z159⟩,⟨Z1375,(R (R Z5136 u78 78) u93 93),Z1375,Z1375⟩,⟨Z2454,Z5784,Z2454,Z2454⟩,⟨Z3322,(R Z7094 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z414 1),Z4803,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1796,(R Z5255 u93 93),Z1796,Z1796⟩,⟨Z2671,Z6007,Z2671,Z2671⟩,⟨Z3574,(R (R (R Z7456 u44 44) u85 85) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z693,(R (R Z4911 u76 76) u78 78),Z693,Z693⟩,⟨Z2029,(R Z5474 u102 102),Z2029,Z2029⟩,⟨(R u104 Z2902 104),(R (R Z6791 u85 85) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3800,Z7659,Z3800,Z3800⟩⟩,⟨⟨Z977,(R (R Z5027 u76 76) u102 102),Z977,Z977⟩,⟨(R Z2184 u108 108),(R Z5646 u126 126),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3099,(R Z6931 u70 70),Z3099,Z3099⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4712,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u96 Z1425 96),(R (R Z5162 u78 78) u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2528 113),(R (R Z5801 u102 102) u126 126),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,(R (R (R Z7165 u44 44) u108 108) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u26 Z471 26),Z4836,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u104 Z1845 104),(R Z5281 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2695,Z6535,Z2695,Z2695⟩,⟨Z3641,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z741 15),(R Z4933 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5496,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2956 113),Z6819,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3859,Z7740,Z3859,Z3859⟩⟩,⟨⟨(R u82 Z1012 82),(R Z5049 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2241,(R (R Z5676 u93 93) u102 102),Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z6972 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4173 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4188 u78 78) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1048 u22 22),(R Z5054 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2326,(R Z5684 u93 93),Z2326,Z2326⟩,⟨Z3194,(R (R Z6980 u70 70) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z201 1),(R Z4732 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1467,(R Z5170 u78 78),Z1467,Z1467⟩,⟨(R u113 Z2535 113),(R Z5808 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,(R Z7310 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u26 Z478 26),(R Z4843 u93 93),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u104 Z1863 104),Z5292,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2700,(R (R Z6583 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3651,(R Z7523 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4954 u76 76) u93 93),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2096,Z5501,Z2096,Z2096⟩,⟨(R u26 Z2969 26),(R Z6827 u118 118),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3864,Z7747,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4356,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5089 u78 78),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2356,(R Z5705 u93 93),Z2356,Z2356⟩,⟨(R u63 Z3244 63),(R Z7026 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4751 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5188 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z5836 u126 126),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z7342,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z555 79),(R Z4872 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1920 u102 102),(R Z5431 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2778 u22 22),(R Z6727 u70 70),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3716,(R Z7556 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2130,Z5609,Z2130,Z2130⟩,⟨Z3018,(R (R Z6874 u44 44) u108 108),Z3018,Z3018⟩,⟨Z3886,Z7795,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4492 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5121 u78 78),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z5770,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3295 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4774,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1763 u102 102),Z5243,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2654,Z5864,Z2654,Z2654⟩,⟨Z3545,(R (R Z7402 u85 85) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z621 15),(R Z4897 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1989,(R Z5452 u93 93),Z1989,Z1989⟩,⟨Z2855,(R Z6765 u88 88),Z2855,Z2855⟩,⟨Z3764,(R (R Z7623 u44 44) u108 108),Z3764,Z3764⟩⟩,⟨⟨Z952,(R Z5015 u76 76),Z952,Z952⟩,⟨Z2167,Z5630,Z2167,Z2167⟩,⟨(R u127 Z3063 127),(R Z6898 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R Z4052 u76 76) u78 78),(R (R Z7847 u44 44) u108 108),(R (R Z4052 u76 76) u78 78),(R (R Z4052 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z166,(R Z4612 u102 102),Z166,Z166⟩,⟨(R Z1392 u95 95),(R Z5151 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5789 u102 102),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3328,Z7114,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z437 65),Z4808,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1812,Z5270,Z1812,Z1812⟩,⟨Z2681,Z6123,Z2681,Z2681⟩,⟨Z3591,(R (R (R Z7482 u44 44) u85 85) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4916 u76 76) u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2065 104),(R (R Z5480 u102 102) u126 126),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2926 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3823,Z7675,Z3823,Z3823⟩⟩,⟨⟨Z988,(R Z5034 u76 76),Z988,Z988⟩,⟨Z2189,(R Z5651 u126 126),Z2189,Z2189⟩,⟨Z3112,(R (R Z6947 u70 70) u88 88),Z3112,Z3112⟩,(R (R Z4120 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4215,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1153,(R Z5060 u78 78),Z1153,Z1153⟩,⟨Z2330,(R Z5690 u93 93),Z2330,Z2330⟩,⟨(R Z3201 u30 30),(R (R (R Z6996 u44 44) u70 70) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4738 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5175 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R Z5812 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4848 u93 93) u126 126),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1875,(R Z5297 u126 126),Z1875,Z1875⟩,⟨(R u49 Z2713 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3663,(R Z7528 u88 88),Z3663,Z3663⟩⟩,⟨⟨Z758,(R Z4959 u76 76),Z758,Z758⟩,⟨Z2107,(R Z5505 u126 126),Z2107,Z2107⟩,⟨(R u26 Z2978 26),(R (R Z6843 u44 44) u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3874,(R (R (R Z7761 u44 44) u108 108) u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4424 u93 93),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u26 Z1236 26),(R Z5094 u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2360,(R Z5755 u102 102),Z2360,Z2360⟩,⟨(R u127 Z3250 127),(R (R (R Z7030 u44 44) u70 70) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4758 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1723,(R (R Z5192 u78 78) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2621 113),Z5841,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R (R Z7365 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z567,Z4881,Z567,Z567⟩,⟨Z1930,Z5437,Z1930,Z1930⟩,⟨(R u63 Z2814 63),Z6732,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3724,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3724,Z3724⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R (R (R Z4993 u76 76) u93 93) u102 102),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2135,Z5613,Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6879 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4000,(R (R Z7811 u44 44) u108 108),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4508 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,(R Z5125 u78 78),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5776,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7083 u88 88),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4779,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1772,(R Z5248 u93 93),Z1772,Z1772⟩,⟨Z2661,Z5869,Z2661,Z2661⟩,⟨Z3551,(R (R Z7410 u85 85) u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z657 79),Z4901,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2004 104),Z5466,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2872,(R Z6777 u118 118),Z2872,Z2872⟩,⟨Z3773,(R Z7630 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R Z965 u81 81),(R (R Z5020 u76 76) u126 126),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2171,Z5635,Z2171,Z2171⟩,⟨Z3086,(R Z6919 u70 70),Z3086,Z3086⟩,(R (R Z4076 u76 76) u93 93)⟩⟩,⟨⟨⟨Z177,Z4640,Z177,Z177⟩,⟨(R u26 Z1397 26),(R Z5155 u78 78),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2509 49),(R Z5794 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,(R (R Z7140 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z447 65),(R Z4812 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1817,Z5274,Z1817,Z1817⟩,⟨Z2687,(R Z6371 u88 88),Z2687,Z2687⟩,⟨Z3613,(R Z7491 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2075 104),(R Z5487 u126 126),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2940 113),(R Z6805 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,(R (R Z7681 u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u82 Z998 82),(R Z5039 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2214 u44 44),(R Z5667 u93 93),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3120 u108 108),(R (R (R (R Z6954 u44 44) u70 70) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4141 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4240,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1177 u85 85) u88 88) u95 95),(R Z5065 u78 78),(R (R (R Z1177 u85 85) u88 88) u95 95),(R (R (R Z1177 u85 85) u88 88) u95 95)⟩,⟨Z2343,(R Z5695 u93 93),Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R Z7000 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z262,(R Z4743 u76 76),Z262,Z262⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5179 u78 78),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2547 49),(R (R Z5816 u102 102) u126 126),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3445,Z7320,Z3445,Z3445⟩⟩,⟨⟨Z512,Z4863,Z512,Z512⟩,⟨Z1894,Z5304,Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,(R Z7533 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4965 u76 76) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2113,(R Z5588 u93 93),Z2113,Z2113⟩,⟨Z2986,(R (R Z6851 u44 44) u108 108),Z2986,Z2986⟩,⟨Z3878,(R Z7766 u118 118),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4448,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5098 u78 78),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2364,(R Z5759 u102 102),Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z349,(R Z4762 u78 78),Z349,Z349⟩,⟨Z1736,(R Z5213 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2632 113),Z5850,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,(R (R Z7389 u44 44) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R Z587 u44 44),Z4887,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1934,(R Z5442 u126 126),Z1934,Z1934⟩,⟨(R u127 Z2837 127),Z6738,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3746,(R (R Z7564 u88 88) u118 118),Z3746,Z3746⟩⟩,⟨⟨Z925,(R (R Z4997 u76 76) u93 93),Z925,Z925⟩,⟨Z2144,(R Z5618 u102 102),Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R Z6883 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4020,(R (R Z7834 u44 44) u108 108),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z152,Z4577,Z152,Z152⟩,⟨Z1366,(R (R Z5130 u78 78) u93 93),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5780,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z7091 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z406,(R Z4783 u126 126),Z406,Z406⟩,⟨Z1787,(R Z5252 u93 93),Z1787,Z1787⟩,⟨Z2666,Z5959,Z2666,Z2666⟩,⟨Z3569,(R Z7433 u85 85),Z3569,Z3569⟩⟩,⟨⟨Z682,(R (R Z4906 u76 76) u78 78),Z682,Z682⟩,⟨(R u104 Z2010 104),Z5471,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2884 u40 40),(R Z6781 u85 85),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3795,Z7649,Z3795,Z3795⟩⟩,⟨⟨Z970,(R (R Z5024 u76 76) u102 102),Z970,Z970⟩,⟨Z2181,(R Z5642 u126 126),Z2181,Z2181⟩,⟨(R Z3095 u44 44),(R (R (R Z6927 u44 44) u70 70) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨Z186,(R Z4672 u126 126),Z186,Z186⟩,⟨(R u26 Z1409 26),(R (R Z5159 u78 78) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2525 113),(R Z5798 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R (R Z7158 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z455,Z4832,Z455,Z455⟩,⟨Z1828,(R Z5278 u102 102),Z1828,Z1828⟩,⟨Z2692,(R Z6389 u88 88),Z2692,Z2692⟩,⟨Z3635,(R (R Z7499 u88 88) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z737 15),(R Z4927 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5492,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2952 113),Z6812,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3848,Z7686,Z3848,Z3848⟩⟩,⟨⟨Z1005,(R Z5045 u76 76),Z1005,Z1005⟩,⟨(R Z2237 u108 108),(R (R Z5671 u93 93) u126 126),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R (R Z6958 u70 70) u88 88),Z3124,Z3124⟩,(R (R Z4156 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨Z1189,(R Z5069 u78 78),Z1189,Z1189⟩,⟨Z2348,(R (R Z5701 u93 93) u126 126),Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4747 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5184 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z5831 u126 126),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3455,(R Z7330 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z529 15),(R Z4867 u126 126),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1913,(R Z5309 u126 126),Z1913,Z1913⟩,⟨Z2765,(R Z6718 u70 70),Z2765,Z2765⟩,⟨Z3686,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z793 79),(R Z4983 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2121,(R Z5595 u93 93),Z2121,Z2121⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z6861 u118 118),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩,⟨Z3882,(R (R Z7787 u44 44) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4476 u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1292 26),(R Z5117 u78 78),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2368,Z5763,Z2368,Z2368⟩,⟨(R u63 Z3267 63),(R Z7054 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z359,(R Z4766 u78 78),Z359,Z359⟩,⟨(R Z1759 u102 102),(R Z5221 u126 126),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2636 113),(R Z5859 u126 126),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z7396,Z3536,Z3536⟩⟩,⟨⟨(R Z591 u44 44),Z4892,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1944,(R Z5448 u93 93),Z1944,Z1944⟩,⟨(R u127 Z2847 127),(R (R Z6743 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,(R Z7595 u118 118),Z3760,Z3760⟩⟩,⟨⟨Z941,(R (R (R Z5001 u76 76) u93 93) u126 126),Z941,Z941⟩,⟨Z2154,(R Z5623 u102 102),Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R Z6893 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4036,(R (R Z7843 u44 44) u108 108),Z4036,Z4036⟩⟩⟩,⟨⟨⟨Z160,(R Z4587 u126 126),Z160,Z160⟩,⟨Z1376,(R (R (R Z5137 u78 78) u93 93) u126 126),Z1376,Z1376⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5785 u126 126),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3324,Z7098,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z415 1),(R Z4804 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1798,(R Z5256 u93 93),Z1798,Z1798⟩,⟨Z2672,(R (R Z6011 u44 44) u108 108),Z2672,Z2672⟩,⟨Z3575,(R (R (R Z7463 u44 44) u85 85) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4912 u76 76) u78 78) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2061 104),(R Z5476 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6793 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3810,(R (R Z7662 u44 44) u108 108),Z3810,Z3810⟩⟩,⟨⟨Z978,(R (R (R Z5028 u76 76) u102 102) u126 126),Z978,Z978⟩,⟨(R Z2185 u108 108),Z5647,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3101,(R (R (R (R Z6941 u44 44) u70 70) u85 85) u108 108),Z3101,Z3101⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4716,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u96 Z1427 96),(R (R Z5163 u78 78) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2530 113),(R Z5803 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R (R Z7166 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z472,(R Z4837 u126 126),Z472,Z472⟩,⟨(R u104 Z1850 104),(R Z5282 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2696,(R (R Z6551 u44 44) u108 108),Z2696,Z2696⟩,⟨Z3642,(R Z7508 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z742 79),(R Z4934 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,Z5497,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6821,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3860,(R (R Z7743 u44 44) u108 108),Z3860,Z3860⟩⟩,⟨⟨(R Z1021 u88 88),(R (R Z5050 u76 76) u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2295,(R (R Z5677 u93 93) u102 102),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R Z6974 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4175 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4196,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R (R Z5055 u76 76) u126 126),Z1129,Z1129⟩,⟨Z2327,(R Z5685 u93 93),Z2327,Z2327⟩,⟨Z3198,(R Z6981 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4733 u76 76) u78 78),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1469 u30 30),(R (R Z5171 u78 78) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2537 113),(R Z5809 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z7311 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z481,(R Z4845 u93 93),Z481,Z481⟩,⟨(R Z1868 u108 108),Z5294,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2705 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3654,(R Z7525 u88 88),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z750 79),(R Z4956 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2099,(R Z5502 u126 126),Z2099,Z2099⟩,⟨(R u26 Z2972 26),Z6839,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3866,(R (R Z7754 u44 44) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4357,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u22 22),(R (R Z5090 u78 78) u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2357,(R (R Z5706 u93 93) u126 126),Z2357,Z2357⟩,⟨(R u63 Z3247 63),(R (R (R Z7027 u44 44) u70 70) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4753 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5189 u78 78) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5837 u126 126),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,Z7354,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z556 79),(R Z4873 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1922 u102 102),Z5433,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,(R Z6728 u70 70),Z2806,Z2806⟩,⟨Z3719,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z4989 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2131,Z5610,Z2131,Z2131⟩,⟨(R u63 Z3019 63),(R (R Z6875 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z3976 u76 76),(R (R Z7803 u44 44) u108 108),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4496 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u30 30),(R Z5122 u78 78),(R (R u26 (R Z1314 u18 18) 26) u30 30),(R (R u26 (R Z1314 u18 18) 26) u30 30)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z5771,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3296 127),(R (R Z7068 u85 85) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4775 u102 102),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1765,Z5244,Z1765,Z1765⟩,⟨Z2655,(R Z5865 u126 126),Z2655,Z2655⟩,⟨Z3546,(R (R (R (R Z7406 u44 44) u85 85) u88 88) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z622 15),Z4898,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1990,(R (R Z5453 u93 93) u126 126),Z1990,Z1990⟩,⟨Z2859,Z6766,Z2859,Z2859⟩,⟨Z3765,(R (R Z7624 u44 44) u108 108),Z3765,Z3765⟩⟩,⟨⟨Z960,(R Z5017 u76 76),Z960,Z960⟩,⟨Z2168,(R Z5631 u126 126),Z2168,Z2168⟩,⟨Z3068,(R (R Z6899 u70 70) u118 118),Z3068,Z3068⟩,⟨(R Z4056 u76 76),(R (R (R Z7848 u44 44) u108 108) u118 118),(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨Z167,(R Z4616 u102 102),Z167,Z167⟩,⟨(R Z1393 u95 95),(R Z5152 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u104 Z2494 104),(R Z5790 u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3351,Z7129,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z440 65),Z4809,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1813,Z5271,Z1813,Z1813⟩,⟨Z2682,(R (R Z6151 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3593,(R (R Z7486 u85 85) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4917 u76 76) u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2066 104),Z5481,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2927 49),(R Z6802 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3827,(R (R Z7678 u44 44) u108 108),Z3827,Z3827⟩⟩,⟨⟨Z989,(R (R Z5035 u76 76) u126 126),Z989,Z989⟩,⟨Z2203,(R Z5652 u126 126),Z2203,Z2203⟩,⟨Z3115,(R (R Z6949 u70 70) u88 88),Z3115,Z3115⟩,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4220 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,(R (R Z5061 u78 78) u93 93),Z1154,Z1154⟩,⟨Z2338,(R Z5691 u93 93),Z2338,Z2338⟩,⟨(R Z3202 u30 30),(R Z6997 u70 70),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4739 u76 76) u93 93),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5176 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z5813 u102 102) u126 126),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3436,(R Z7316 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4859 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1885,Z5299,Z1885,Z1885⟩,⟨(R u49 Z2717 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3668,(R (R Z7529 u88 88) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z759 15),(R Z4962 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2108,Z5506,Z2108,Z2108⟩,⟨(R u26 Z2980 26),Z6845,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3875,(R (R Z7762 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1277,(R Z5095 u78 78),Z1277,Z1277⟩,⟨Z2361,(R Z5756 u102 102),Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R Z7031 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4759 u78 78) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1733,Z5209,Z1733,Z1733⟩,⟨(R u113 Z2622 113),Z5847,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,(R (R Z7372 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z573,(R Z4882 u126 126),Z573,Z573⟩,⟨Z1931,Z5438,Z1931,Z1931⟩,⟨(R u63 Z2815 63),(R Z6733 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R Z7561 u88 88),Z3733,Z3733⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4994 u76 76) u93 93),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2136,Z5614,Z2136,Z2136⟩,⟨(R u63 Z3031 63),Z6880,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R Z4004 u93 93),(R Z7813 u118 118),(R Z4004 u93 93),(R Z4004 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4512 u93 93) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,(R (R Z5126 u78 78) u126 126),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5777,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7085 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4780,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1782,(R (R Z5249 u93 93) u102 102),Z1782,Z1782⟩,⟨Z2662,(R Z5870 u126 126),Z2662,Z2662⟩,⟨Z3563,(R (R (R Z7418 u44 44) u85 85) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z659 79),(R Z4902 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2006 104),Z5467,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2880 u40 40),Z6778,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3774,Z7644,Z3774,Z3774⟩⟩,⟨⟨(R Z966 u81 81),(R (R Z5021 u76 76) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2172,(R Z5637 u126 126),Z2172,Z2172⟩,⟨(R Z3092 u44 44),(R Z6920 u70 70),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨Z179,Z4644,Z179,Z179⟩,⟨(R u26 Z1398 26),(R (R Z5156 u78 78) u126 126),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2514 49),(R (R Z5795 u102 102) u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R (R Z7147 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z449 65),Z4828,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1818,Z5275,Z1818,Z1818⟩,⟨Z2688,(R Z6379 u88 88),Z2688,Z2688⟩,⟨Z3620,(R Z7495 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z732 15),(R Z4922 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2076 104),Z5488,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2943 113),Z6808,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3831,Z7682,Z3831,Z3831⟩⟩,⟨⟨(R u82 Z999 82),(R Z5040 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2229,(R Z5668 u93 93),Z2229,Z2229⟩,⟨(R Z3121 u108 108),(R (R Z6955 u70 70) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4143 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4241,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1179 u85 85) u88 88) u95 95),(R Z5066 u78 78),(R (R (R Z1179 u85 85) u88 88) u95 95),(R (R (R Z1179 u85 85) u88 88) u95 95)⟩,⟨Z2344,(R Z5698 u93 93),Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R (R (R Z7004 u44 44) u70 70) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4744 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5180 u78 78),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2549 49),Z5820,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,Z7324,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z518 15),Z4864,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1896,(R Z5306 u126 126),Z1896,Z1896⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6687 u44 44) u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3682,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4979 u76 76) u93 93),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2115,(R (R Z5589 u93 93) u102 102),Z2115,Z2115⟩,⟨Z2994,(R Z6854 u118 118),Z2994,Z2994⟩,⟨Z3879,Z7767,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4460,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u93 93),(R Z5099 u78 78),(R (R (R Z1286 u81 81) u90 90) u93 93),(R (R (R Z1286 u81 81) u90 90) u93 93)⟩,⟨Z2365,(R (R Z5760 u102 102) u126 126),Z2365,Z2365⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7035 u70 70),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z353,(R Z4763 u78 78),Z353,Z353⟩,⟨Z1737,Z5215,Z1737,Z1737⟩,⟨(R u113 Z2633 113),(R Z5851 u126 126),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R (R (R Z7390 u44 44) u108 108) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R Z588 u44 44),(R Z4888 u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1941,(R Z5444 u93 93),Z1941,Z1941⟩,⟨(R u127 Z2840 127),Z6739,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,(R Z7565 u88 88),Z3756,Z3756⟩⟩,⟨⟨Z926,(R (R Z4998 u76 76) u93 93),Z926,Z926⟩,⟨Z2145,(R Z5620 u102 102),Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R Z6885 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4024,(R (R (R Z7835 u44 44) u108 108) u118 118),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z153,Z4580,Z153,Z153⟩,⟨Z1369,(R (R Z5131 u78 78) u93 93),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5781,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z7092 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z408 1),Z4800,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1788,(R Z5253 u93 93),Z1788,Z1788⟩,⟨Z2667,Z5991,Z2667,Z2667⟩,⟨Z3570,(R (R (R Z7448 u44 44) u85 85) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z689,(R (R Z4908 u76 76) u78 78),Z689,Z689⟩,⟨(R u104 Z2013 104),(R Z5472 u126 126),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2885 u40 40),(R Z6783 u85 85),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3797,(R Z7650 u118 118),Z3797,Z3797⟩⟩,⟨⟨Z975,(R (R Z5025 u76 76) u102 102),Z975,Z975⟩,⟨Z2182,Z5643,Z2182,Z2182⟩,⟨(R Z3096 u44 44),(R Z6928 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4093 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4684,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1410 26),(R (R Z5160 u78 78) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2526 113),(R Z5799 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R (R Z7163 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z459,Z4833,Z459,Z459⟩,⟨Z1834,(R Z5279 u102 102),Z1834,Z1834⟩,⟨Z2693,(R Z6399 u88 88),Z2693,Z2693⟩,⟨Z3637,(R Z7502 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4928 u76 76) u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5493 u126 126),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3854,Z7733,Z3854,Z3854⟩⟩,⟨⟨(R u82 Z1010 82),(R (R Z5046 u76 76) u126 126),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2238 u108 108),(R (R Z5673 u93 93) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3125 63),(R Z6961 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4252 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1192,(R Z5070 u78 78),Z1192,Z1192⟩,⟨Z2350,(R Z5702 u93 93),Z2350,Z2350⟩,⟨(R u63 Z3239 63),(R Z7015 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4748 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5185 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z5833,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,Z7335,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z531 15),(R Z4869 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1917,Z5310,Z1917,Z1917⟩,⟨Z2767,(R Z6721 u70 70),Z2767,Z2767⟩,⟨Z3697,(R Z7542 u88 88),Z3697,Z3697⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4984 u76 76),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2122,(R Z5596 u93 93),Z2122,Z2122⟩,⟨(R Z3015 u90 90),Z6862,(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3883,(R (R Z7788 u44 44) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4480 u93 93) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1298 26),(R (R Z5118 u78 78) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2369,Z5765,Z2369,Z2369⟩,⟨(R u63 Z3269 63),Z7056,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z364,(R (R Z4767 u78 78) u126 126),Z364,Z364⟩,⟨(R Z1760 u102 102),Z5237,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2645,Z5860,Z2645,Z2645⟩,⟨Z3539,(R (R Z7398 u85 85) u88 88),Z3539,Z3539⟩⟩,⟨⟨Z618,(R Z4893 u126 126),Z618,Z618⟩,⟨(R Z1948 u40 40),(R Z5449 u93 93),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2849 127),Z6744,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,(R (R Z7600 u44 44) u108 108),Z3761,Z3761⟩⟩,⟨⟨Z948,(R (R Z5012 u76 76) u102 102),Z948,Z948⟩,⟨Z2155,(R (R Z5624 u102 102) u126 126),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R Z6895 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4040,(R (R (R Z7844 u44 44) u108 108) u118 118),Z4040,Z4040⟩⟩⟩,⟨⟨⟨Z161,(R Z4588 u126 126),Z161,Z161⟩,⟨(R Z1388 u95 95),(R (R Z5148 u78 78) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5786,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3325,(R (R Z7102 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z424 1),Z4805,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1799,(R (R Z5257 u93 93) u126 126),Z1799,Z1799⟩,⟨Z2673,Z6019,Z2673,Z2673⟩,⟨Z3578,(R (R (R Z7479 u44 44) u85 85) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4913 u76 76) u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z2062 104),(R Z5477 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2912,(R Z6794 u88 88),Z2912,Z2912⟩,⟨Z3811,Z7663,Z3811,Z3811⟩⟩,⟨⟨Z979,(R Z5029 u76 76),Z979,Z979⟩,⟨(R Z2186 u108 108),Z5648,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3106,(R (R Z6942 u70 70) u85 85),Z3106,Z3106⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z4720 u126 126),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1429,(R (R (R Z5164 u78 78) u102 102) u126 126),Z1429,Z1429⟩,⟨(R u113 Z2531 113),(R Z5804 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z7169,Z3395,Z3395⟩⟩,⟨⟨(R u26 Z473 26),(R Z4839 u93 93),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u104 Z1851 104),(R Z5283 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2697,Z6555,Z2697,Z2697⟩,⟨Z3644,(R Z7509 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z743 79),(R Z4935 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2089,(R Z5498 u126 126),Z2089,Z2089⟩,⟨Z2961,(R (R Z6824 u44 44) u108 108),Z2961,Z2961⟩,⟨Z3861,Z7744,Z3861,Z3861⟩⟩,⟨⟨Z1037,(R Z5051 u76 76),Z1037,Z1037⟩,⟨Z2300,(R (R Z5678 u93 93) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R (R Z6977 u44 44) u70 70) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4176 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29329 ok29329)
