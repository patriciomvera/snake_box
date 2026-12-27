import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s29113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 1826967) (lf 100063611715638) (lf 1826967) (lf 1826967)) (node (lf 7181295691) (lf 111057050353724) (lf 7181295691) (lf 7181295691)) (node (lf 13577380161132323209296) (lf 11408998442) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1122439) (lf 819734305072136208) (lf 1122439) (lf 1122439)) (node (lf 96218878664843) (lf 16107110512) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020456222074355730) (lf 1099000919389798492) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255266907) (lf 127557308317776) (lf 8255266907) (lf 8255266907))) (node (node (lf 44531361882121) (lf 1134992876326518812) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740181) (lf 9932890132) (lf 101716973740181) (lf 101716973740181)) (node (lf 942183) (lf 8707908112678497615880) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 1098992666072973372) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319049) (lf 837764096744439852) (lf 1319049) (lf 1319049)) (node (lf 35738221977645) (lf 1826876) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241449) (lf 7231889370199221420052) (lf 15638241449) (lf 15638241449)) (lf 3375425))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 12148088965) (lf 12482936890) (lf 12148088965) (lf 12148088965)) (node (lf 5033730061) (lf 936856481008582724) (lf 5033730061) (lf 5033730061)) (node (lf 7852679219) (lf 11945869362) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 1004393985495842824) (lf 11611234445) (lf 11611234445)) (node (lf 64327135043605) (lf 81372987424776) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 990889780730888242) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 95668786282536) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 945860935041040404) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852597349) (lf 97865930522636) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 8560226106682844512324) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 11543707692) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 14765514844) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 801722101559345172) (lf 16846250155) (lf 16846250155)) (lf 3293511))) (node (node (node (lf 1155205) (lf 1597504) (lf 1155205) (lf 1155205)) (node (lf 96218610196615) (lf 704576) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 1004423676470984774) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306159701) (lf 127555697705016) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3020136461) (lf 9297933718055750565916) (lf 3020136461) (lf 3020136461)) (node (lf 1071961176664227982) (lf 945830694914506760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407790235) (lf 9127297032) (lf 138003407790235) (lf 138003407790235)) (node (lf 1139548161054703836) (lf 8707908135768241799218) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1220629) (lf 9297996775047603634216) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 1004410480183771174) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449944167) (lf 7674674273965792755724) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 8707854105766852788298) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230805) (lf 6863008549512073887796) (lf 121506572230805) (lf 121506572230805)) (node (lf 5704818693) (lf 1004410480989077554) (lf 5704818693) (lf 5704818693)) (node (lf 132507057823917) (lf 8117450179329202356244) (lf 132507057823917) (lf 132507057823917)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 138552290541646) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 1099000918181838922) (lf 7583965201) (lf 7583965201)) (node (lf 138554908639412) (lf 120959433146436) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1140973575) (lf 837755298235498524) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376620331187) (lf 891817738975625228) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 139103053766813) (lf 8707664918298619166728) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 8707854095871248138296) (lf 2056415) (lf 2056415))) (node (node (lf 810733704834072708) (lf 138549740404776) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109979) (lf 909820589593149482) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908841) (lf 9002893890470824935436) (lf 1908841) (lf 1908841)) (lf 3195187)) (node (node (lf 221207) (lf 113261777895476) (lf 221207) (lf 221207)) (node (lf 15638077639) (lf 882810542673657912) (lf 15638077639) (lf 15638077639)) (node (lf 16175194343) (lf 101166210285606) (lf 16175194343) (lf 16175194343)) (lf 3285391)))) (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 2214830097) (lf 12214517814) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 120952655151164) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192074449) (lf 115460130095146) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11342520453) (lf 79170474868752) (lf 11342520453) (lf 11342520453)) (node (lf 102816082649227) (lf 122606687084582) (lf 102816082649227) (lf 102816082649227)) (node (lf 133055068520594) (lf 1099008064269221996) (lf 133055068520594) (lf 133055068520594)) (node (lf 16980599003) (lf 127557442535506) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389081661512728584) (lf 10469965852) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134702322573461) (lf 105013293056020) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925349) (lf 7231790286609372577804) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 1099005860212703292) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1080958476085624876) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 13289119814) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449976939) (lf 97866467393556) (lf 7449976939) (lf 7449976939)) (lf 3522881))) (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (node (lf 15369412781) (lf 12483231802) (lf 15369412781) (lf 15369412781)) (node (lf 6241787973) (lf 1004423676336767044) (lf 6241787973) (lf 6241787973)) (node (lf 7718199347) (lf 115460666966066) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 6862945485923151052828) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303820) (lf 860285394489851912) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104422856248573974) (lf 9002677715489687502856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658288700) (lf 7674728338052042227762) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570207763) (lf 810740296198815784) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1004423673115541524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 108861046964236) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 8707809066472044118084) (lf 3522833) (lf 3522833))) (node (node (lf 33537319477269) (lf 98967723868206) (lf 33537319477269) (lf 33537319477269)) (node (lf 96718788228421268288241696) (lf 15570108511) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584194667) (lf 8117369114535909539860) (lf 7584194667) (lf 7584194667)) (lf 3490127))) (node (node (node (lf 1613957) (lf 1597524) (lf 1613957) (lf 1613957)) (node (lf 127004935774343) (lf 16912449600) (lf 127004935774343) (lf 127004935774343)) (node (lf 131405666967751) (lf 1062972120894373958) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329169461) (lf 13288128572) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321394720901) (lf 6862999529118679597084) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 1062972116733624328) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 114358336749576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 1062950674377441336) (lf 1007735) (lf 1007735))) (node (node (lf 10182981046450943836164) (lf 1134999473396121640) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107974313) (lf 1004418176765280294) (lf 101717107974313) (lf 101717107974313)) (node (lf 7986798631) (lf 882782497342455820) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 8117513262709334491216) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682637) (lf 9297978767246163886132) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 909824987639660594) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9298240007368016167084) (lf 8707773011286746021908) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637749927) (lf 16107044948) (lf 15637749927) (lf 15637749927)) (node (lf 132505178595473) (lf 1098992671106433104) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986667575) (lf 114362497499206) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 9297996768450533867548) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 945832893937762316) (lf 1482805) (lf 1482805)) (node (lf 138553297944732) (lf 1062924286098374664) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 990899676335603772) (lf 2023615) (lf 2023615))) (node (node (lf 1237127) (lf 6862999537914772619308) (lf 1237127) (lf 1237127)) (node (lf 1126004372998013082) (lf 1044940128319766570) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642281) (lf 9002920912068589207564) (lf 66528037642281) (lf 66528037642281)) (lf 3326259)) (node (node (lf 86441664369572614215221262) (lf 12080300084) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15637995657) (lf 909828286174543928) (lf 15637995657) (lf 15637995657)) (node (lf 16040943791) (lf 114360350015526) (lf 16040943791) (lf 16040943791)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 927843783054721082) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173196812426) (lf 134153237332028) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9445818464107210014928) (lf 7305793452179133595690) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1187977) (lf 113259361976336) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204810) (lf 122608834625599) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327672045651) (lf 6567671468958578475016) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250203) (lf 129757136912476) (lf 16846250203) (lf 16846250203))) (node (node (lf 114908697043081) (lf 6641602578033813061672) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098979476296319124) (lf 1004410478975811604) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990887) (lf 8707529812508821061644) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 7748524331441874059332) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 113261241024556) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 13556768842) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181262891) (lf 108861583835156) (lf 7181262891) (lf 7181262891)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 11677319203) (lf 1409392645) (lf 1409392645)) (node (lf 125356406538372) (lf 1135009369001230394) (lf 125356406538372) (lf 125356406538372)) (node (lf 6241787917) (lf 1062972120760156228) (lf 6241787917) (lf 6241787917)) (node (lf 16443662515) (lf 134152364916786) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 756690507358601244) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 122604673794056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 8707610875103090622472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 7674755359649806499890) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013707411) (lf 6863008542915004121128) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1098983322371915796) (lf 1515577) (lf 1515577)) (node (lf 1908965) (lf 120955675049996) (lf 1908965) (lf 1908965)) (node (lf 3293461) (lf 9003002007648207601732) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569869) (lf 102266258800686) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 15839518828) (lf 581699) (lf 581699)) (node (lf 8389533805) (lf 909808493555843092) (lf 8389533805) (lf 8389533805)) (lf 3277139))) (node (node (node (lf 2617319431) (lf 1135026965952036954) (lf 2617319431) (lf 2617319431)) (node (lf 819750800968704134) (lf 113255469711438) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8191291231262545068174) (lf 990902981514461258) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 112434676543674628493180980) (lf 14764703804) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6346382602072256233604) (lf 8855247889082935050268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617462112403) (lf 12818939916) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725718605909) (lf 129751499767816) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 8117450199120411656248) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981059645553156100) (lf 9298086847040151207976) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717040857256) (lf 12819185706) (lf 101717040857256) (lf 101717040857256)) (node (lf 15638257863) (lf 1044912086343712780) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 9003002015344788996178) (lf 3326251) (lf 3326251))) (node (node (lf 990879889489084564) (lf 8855274923874838855732) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503843527) (lf 1004423675128807474) (lf 15503843527) (lf 15503843527)) (node (lf 1135039063399366828) (lf 8560235087493820203028) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342691))) (node (node (node (lf 1188959098322862084) (lf 6715425569931664982032) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637881001) (lf 14630469718) (lf 15637881001) (lf 15637881001)) (node (lf 50033618231379) (lf 1044950569250971730) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926621122665) (lf 114362765934666) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11745222795) (lf 85769960554524) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 1044912086343999500) (lf 33538661834773) (lf 33538661834773)) (node (lf 778331) (lf 8707745983091911983112) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 909835981346619452) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10134659209) (lf 9297969755648862617644) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026781) (lf 1099000916034355242) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196222757368004648) (lf 9002947933666353479692) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178809)) (node (node (lf 1564833) (lf 138550545711156) (lf 1564833) (lf 1564833)) (node (lf 1613961) (lf 1044940129259290680) (lf 1613961) (lf 1613961)) (node (lf 8855513644349823500462) (lf 129753513033766) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 102262634971194) (lf 417827) (lf 417827)) (node (lf 7315529803) (lf 1004411581708681284) (lf 7315529803) (lf 7315529803)) (node (lf 1153054011731804368) (lf 8707746001783609655338) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 2885787659) (lf 9664380944) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 1004379691844468744) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 8117197971152999383048) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084797) (lf 134156257230956) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 936828446616682632) (lf 94569274638376) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 909832138022010900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990851) (lf 8560036924712169029644) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 8117477227315245695044) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 1135001672419541036) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 14966980688) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 120956211920916) (lf 15906726059) (lf 15906726059)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 981891933365026870) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 119852807913536) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315431437) (lf 945864779774967878) (lf 7315431437) (lf 7315431437)) (node (lf 16846315699) (lf 111063023042616) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957888523) (lf 774704902110019612) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384938639) (lf 891787499385962504) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 8707628889501600137224) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527069) (lf 9002947954557074407474) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013756563) (lf 8855256902879259574312) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 14966636582) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443547845) (lf 8117369110137863028748) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 8117477228414757322822) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280076) (lf 11677646894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 860288695843356722) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 1062930883168141332) (lf 139104396091627) (lf 139104396091627)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 6198808649475800924176) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531652230) (lf 13825130574) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 1062960575552520266) (lf 1712209) (lf 1712209)) (node (lf 138554908754148) (lf 108864805060676) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 774704907278172292) (lf 819740899725983772) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619585683) (lf 1004403881369075724) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820701) (lf 7453286321284087955464) (lf 6241820701) (lf 6241820701)) (node (lf 2105567) (lf 8707773031077955321912) (lf 2105567) (lf 2105567))) (node (node (lf 10537312389) (lf 1134999473396285480) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 882810541734133802) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781959) (lf 7748515293456293724172) (lf 16577781959) (lf 16577781959)) (lf 3457327)) (node (node (lf 270363) (lf 981883680853590068) (lf 270363) (lf 270363)) (node (lf 14027382981) (lf 1098983324385181746) (lf 14027382981) (lf 14027382981)) (node (lf 7584211023) (lf 9003056024455457079316) (lf 7584211023) (lf 7584211023)) (lf 3309929))) (node (node (node (lf 1188972292932182020) (lf 98965710602256) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 32438747504683) (lf 131956025983066) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 1099000918718709842) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259417144) (lf 129755928952906) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892968591) (lf 981870486714220572) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 1099000914021089292) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827023) (lf 9002920909869565952008) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 1062960569982206012) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805747849) (lf 819749698234925100) (lf 10805747849) (lf 10805747849)) (node (lf 68723570860085) (lf 12819300408) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789404841) (lf 8707908114877520871436) (lf 132506789404841) (lf 132506789404841)) (lf 3244349)) (node (node (lf 1564827) (lf 837769594302578742) (lf 1564827) (lf 1564827)) (node (lf 1908873) (lf 107758515421244) (lf 1908873) (lf 1908873)) (node (lf 62129722695761) (lf 8707745999584586399782) (lf 62129722695761) (lf 62129722695761)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 1564815) (lf 1135007169977516086) (lf 1564815) (lf 1564815)) (node (lf 58829174300683) (lf 122609103093820) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132188991568) (lf 107763548586026) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11342520455) (lf 837748699823554576) (lf 11342520455) (lf 11342520455)) (node (lf 129204361732267) (lf 138554572243056) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361344659) (lf 1062977068226936936) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255135803) (lf 129756331606096) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 10469687324) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 14966489108) (lf 134702591025331) (lf 134702591025331)) (node (lf 942187) (lf 9003074032256896827400) (lf 942187) (lf 942187)) (node (lf 17249042672) (lf 990907372917112892) (lf 17249042672) (lf 17249042672))) (node (node (lf 1515681) (lf 9297996777246626889772) (lf 1515681) (lf 1515681)) (node (lf 35738221977629) (lf 13154902084) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175145129) (lf 7453250299084138692628) (lf 16175145129) (lf 16175145129)) (lf 3440961))) (node (node (node (lf 1597579) (lf 13087408144) (lf 1597579) (lf 1597579)) (node (lf 15369412777) (lf 1135009369000935482) (lf 15369412777) (lf 15369412777)) (node (lf 7315628107) (lf 945863680263340100) (lf 7315628107) (lf 7315628107)) (node (lf 7986896947) (lf 107764085456946) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 9298239956233342550032) (lf 10403029131) (lf 10403029131)) (node (lf 15906218155) (lf 12818907144) (lf 15906218155) (lf 15906218155)) (node (lf 12544308438262509764628) (lf 7231790284410349322248) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329235005) (lf 1044932977064640562) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1543675923) (lf 783718702192640040) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 945837291984273428) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258181) (lf 101164465455116) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 8707800059272789360708) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 138550008840236) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 14764728412) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 7231925398996240449556) (lf 15772246187) (lf 15772246187)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 113255335444515) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 14630469696) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 1044943972181205062) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 129754720993336) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720907) (lf 783712102706954268) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 990866691188293640) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 107761266884616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204256988) (lf 882806686598266936) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 46731190509587) (lf 92364614402088) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524279119913) (lf 1004411579695415334) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986815079) (lf 8117396131735627300876) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 9003002010946742485066) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 819754092523339828) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 891817741525762098) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091565) (lf 8560172037099036901396) (lf 139104396091565) (lf 139104396091565)) (lf 3178845))) (node (node (node (lf 11208417415) (lf 8855139796094808195088) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 704596) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513271052884099088) (lf 1004418179583852624) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023543) (lf 127556503011396) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 102265050841116) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177462849682) (lf 891789698409218060) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16913244378) (lf 9002812823478508863496) (lf 16913244378) (lf 16913244378)) (node (lf 2056383) (lf 9003056044246666379320) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 1080956277599633448) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 945860936517435434) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66528037642343) (lf 7674755338759085572108) (lf 66528037642343) (lf 66528037642343)) (lf 3227955)) (node (node (lf 221199) (lf 12080283700) (lf 221199) (lf 221199)) (node (lf 14027382921) (lf 882806688410271800) (lf 14027382921) (lf 14027382921)) (node (lf 16175194319) (lf 11140562982) (lf 16175194319) (lf 16175194319)) (lf 3375473)))) (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 4362346525) (lf 131953610063926) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 127556167467068) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 141303419347177) (lf 127554758180906) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1122437) (lf 9664200720) (lf 1122437) (lf 1122437)) (node (lf 837765199746654346) (lf 1564767) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1089990970752647314) (lf 1099008066416705644) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 129756465823826) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389081661512712200) (lf 138548935098396) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12416622741) (lf 122605479100436) (lf 12416622741) (lf 12416622741)) (node (lf 1990885) (lf 7453151215494289850380) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 1099008059235991612) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 94566053576748) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 13288333382) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255283307) (lf 101165002326036) (lf 8255283307) (lf 8255283307)) (lf 3547567))) (node (node (node (lf 872488965) (lf 92364614205475) (lf 872488965) (lf 872488965)) (node (lf 98967590600836) (lf 138550948364346) (lf 98967590600836) (lf 98967590600836)) (node (lf 7315529797) (lf 1044942878508122180) (lf 7315529797) (lf 7315529797)) (node (lf 16577896691) (lf 120958225186866) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 756690503600504860) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 860288693024784392) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 6272640657369000624136) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 8117450195821876772914) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570453523) (lf 810740297540993064) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 1044916484390510612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906709733) (lf 111060070252556) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 9002956971651933814852) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 9297969756748374245422) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 15571083368) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129722712109) (lf 828743699323617300) (lf 62129722712109) (lf 62129722712109)) (lf 3244369))) (node (node (node (lf 1105927) (lf 138551552344148) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 131949449314368) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 1098987173548294214) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389332) (lf 13556596796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 95117487743109) (lf 810733699129049116) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 1098983321566609416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 115457848393736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 1098979471933276216) (lf 1007711) (lf 1007711))) (node (node (lf 10182981059645553156114) (lf 927833887852838952) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12416639157) (lf 1004423674323501094) (lf 12416639157) (lf 12416639157)) (node (lf 6912794663) (lf 936825693676208140) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 8707854109065387671632) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 837768491032854580) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 1004417078058942514) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080994218402152620) (lf 8117504222524730900500) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3195235))) (node (node (node (lf 1122313) (lf 756683910288834576) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 983124) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174948497) (lf 1099000918584492112) (lf 16174948497) (lf 16174948497)) (node (lf 16577880247) (lf 115462009143366) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 85767544635420) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 1004418175020449804) (lf 33538930286643) (lf 33538930286643)) (node (lf 138553297944732) (lf 7453367386077380771848) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 1044942872669356092) (lf 1958111) (lf 1958111))) (node (node (lf 1499287) (lf 810742495222071340) (lf 1499287) (lf 1499287)) (node (lf 9224227823600260169882) (lf 1062942977796333610) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 8117504218126684389388) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359031)) (node (node (lf 1319067) (lf 119858847760436) (lf 1319067) (lf 1319067)) (node (lf 1712325) (lf 1004413779926663224) (lf 1712325) (lf 1712325)) (node (lf 16040911055) (lf 115459861659686) (lf 16040911055) (lf 16040911055)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1319057) (lf 102260219052090) (lf 1319057) (lf 1319057)) (node (lf 8634058124478159274122) (lf 134155384815676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731837160) (lf 7453367404769078444074) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11342585993) (lf 981863889644453904) (lf 11342585993) (lf 11342585993)) (node (lf 1053944579064422538) (lf 120959097626716) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995624981) (lf 6789032397843495747592) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250171) (lf 134155183489116) (lf 16846250171) (lf 16846250171))) (node (node (lf 114909770817677) (lf 6715389554328785485864) (lf 114909770817677) (lf 114909770817677)) (node (lf 1499191) (lf 891817739512496148) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 9002677717688710758412) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 8117459212916736180292) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 981879282807242796) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 14966931530) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040960235) (lf 111060607123476) (lf 16040960235) (lf 16040960235)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 11677491246) (lf 4630618117) (lf 4630618117)) (node (lf 125356406571140) (lf 113255335444544) (lf 125356406571140) (lf 125356406571140)) (node (lf 7315529741) (lf 1098986074036666436) (lf 7315529741) (lf 7315529741)) (node (lf 16577880275) (lf 12348522552) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 9297915703657241051164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 882810539452432392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439179) (lf 93467615510536) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 7748569357542543196210) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161191059) (lf 819747495453573160) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 1099000914557960212) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443613413) (lf 127552744914956) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 8707908145663846449220) (lf 3326229) (lf 3326229))) (node (node (lf 85835946946058649289785356) (lf 95663149285422) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 16376127604) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 936830091722719252) (lf 68727060930605) (lf 68727060930605)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 16107724912) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531660455) (lf 981897974504915022) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125297806) (lf 990902975072010314) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676557187076642734132) (lf 15570108476) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 702640716170477700) (lf 9297969746852769595420) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133602945179827) (lf 9396019212) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241869853) (lf 134149546344456) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 8707746009480191049784) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 92364748783656) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 860285396771553322) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 1098955282677465100) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 9003056058540317540434) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489084556) (lf 9297996781644673400884) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13893165191) (lf 1044940128856637490) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 9002956945263654748180) (lf 1957999) (lf 1957999)) (lf 3178857))) (node (node (node (lf 9740061023700435124228) (lf 6862999522521609830416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15637749897) (lf 16107044950) (lf 15637749897) (lf 15637749897)) (node (lf 63227757764691) (lf 1062964968028889170) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306077753) (lf 115462277578826) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 1134992876326354972) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 1062926485121916940) (lf 64325524299827) (lf 64325524299827)) (node (lf 778327) (lf 9002893888271801679880) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 936859778536783932) (lf 2105473) (lf 2105473))) (node (node (lf 1237141) (lf 6863008545114027376684) (lf 1237141) (lf 1237141)) (node (lf 68723839311931) (lf 11945893938) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282196226605860044840) (lf 9002956940865608237068) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3326265)) (node (node (lf 1826977) (lf 9298239976024551850036) (lf 1826977) (lf 1826977)) (node (lf 1908945) (lf 1062950674377728056) (lf 1908945) (lf 1908945)) (node (lf 1974385) (lf 134151559610406) (lf 1974385) (lf 1974385)) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 12148121769) (lf 1135009369000771642) (lf 12148121769) (lf 12148121769)) (node (lf 5436432397) (lf 909834881834975295) (lf 5436432397) (lf 5436432397)) (node (lf 1153054011597586640) (lf 8117477213021594533930) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5033271307) (lf 119856431841296) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 860268901815189512) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045637) (lf 8559919828922833928200) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732019261) (lf 828760191998033970) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 936836693155233932) (lf 774711502937882664) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 909808494965243924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089999768121016514) (lf 93467883945996) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3211529) (lf 8707773037675025088580) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 11543429164) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 14094426194) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 127553281785876) (lf 16040943819) (lf 16040943819)) (lf 3211591))) (node (node (node (lf 1122437) (lf 13087719478) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 688192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628045) (lf 1004418178912763974) (lf 7315628045) (lf 7315628045)) (node (lf 16309182643) (lf 114361557975096) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946263563) (lf 774704903452196892) (lf 1946263563) (lf 1946263563)) (node (lf 855780147877691534) (lf 1004411577682149384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733373595) (lf 9002776794681489833992) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975724) (lf 8560235103986494619698) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161240211) (lf 819747499211669544) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 1004400584578973734) (lf 66524816023607) (lf 66524816023607)) (node (lf 2007269) (lf 8560090967907697573900) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 8117504252211544850506) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663780156267462668) (lf 131953073193006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 122607492366386) (lf 1663171) (lf 1663171)) (node (lf 132507057873069) (lf 1098959680723976212) (lf 132507057873069) (lf 132507057873069)) (lf 3490135))) (node (node (node (lf 11208302727) (lf 6862891436130552741904) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 119860592590926) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 1062960569982378058) (lf 7583965263) (lf 7583965263)) (node (lf 1135041812513980596) (lf 111063828348996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 774704907479523460) (lf 100066027552796) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213631667) (lf 122604942229516) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 7748434226463977652232) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 8117504242315940200504) (lf 2105535) (lf 2105535))) (node (node (lf 12147990677) (lf 11274993704) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550665754) (lf 882798991828877354) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 8117450174931155845132) (lf 16577781927) (lf 16577781927)) (lf 3506479)) (node (node (lf 270359) (lf 12080119860) (lf 270359) (lf 270359)) (node (lf 1630405) (lf 1099000916571226162) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 93469628776486) (lf 7584210991) (lf 7584210991)) (lf 3342697))) (node (node (node (lf 9731907719) (lf 9297969740255699828752) (lf 9731907719) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 14630715482) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 1044956066809110620) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056315) (lf 134153975529546) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 10469670940) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 1004393986301149204) (lf 64325255864341) (lf 64325255864341)) (node (lf 843877) (lf 8117513223126915891208) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 1098989367538040892) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319061) (lf 837764092986343468) (lf 1319061) (lf 1319061)) (node (lf 33539064438813) (lf 14966784056) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257833) (lf 9003074034455920082956) (lf 15638257833) (lf 15638257833)) (lf 3277117)) (node (node (lf 1826971) (lf 9297996782744185028662) (lf 1826971) (lf 1826971)) (node (lf 1044949476048404616) (lf 122608700391484) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 111225898279995991999184976) (lf 7674737338654227218470) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 1826959) (lf 927841584434233398) (lf 1826959) (lf 1826959)) (node (lf 58829979607051) (lf 122609640030268) (lf 58829979607051) (lf 58829979607051)) (node (lf 132507192107241) (lf 111062083518506) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731907717) (lf 837748701165731856) (lf 9731907717) (lf 9731907717)) (node (lf 102815948431499) (lf 16912449656) (lf 102815948431499) (lf 102815948431499)) (node (lf 133055538421954) (lf 1062977062656868447) (lf 133055538421954) (lf 133055538421954)) (node (lf 16980599027) (lf 134154378182736) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389073414974177288) (lf 119857237147676) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12148170901) (lf 860285395295158292) (lf 12148170901) (lf 12148170901)) (node (lf 106994141370981130044981282) (lf 81373255860236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1062970465587003452) (lf 3162371) (lf 3162371))) (node (node (lf 1515657) (lf 94563637657644) (lf 1515657) (lf 1515657)) (node (lf 68723839311925) (lf 13154115652) (lf 68723839311925) (lf 68723839311925)) (node (lf 1080992019110461608) (lf 7748398204264028389396) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473729))) (node (node (node (lf 1597587) (lf 878301993364799516) (lf 1597587) (lf 1597587)) (node (lf 15369314437) (lf 12482953274) (lf 15369314437) (lf 15369314437)) (node (lf 6241738765) (lf 1004418178778546244) (lf 6241738765) (lf 6241738765)) (node (lf 8255332435) (lf 108863597101106) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476770955) (lf 6641584557038233780252) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 9127583752) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426781003847) (lf 7748299118475156291592) (lf 65426781003847) (lf 65426781003847)) (node (lf 68726792364093) (lf 1062947375842558002) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1812111379) (lf 6715425583125804515368) (lf 1812111379) (lf 1812111379)) (node (lf 135801968418983) (lf 990896931314827284) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 9395732492) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 8117513256112264724548) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 6862999539014284247086) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 14967079004) (lf 1564847) (lf 1564847)) (node (lf 9224444023324234301610) (lf 7453286327881157722132) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055))) (node (node (node (lf 1220741) (lf 13825064995) (lf 1220741) (lf 1220741)) (node (lf 100616656707719) (lf 16107044928) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 1062958376529264710) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867061) (lf 134152767569976) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95117487743115) (lf 95667980976156) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 1044909887320743944) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 108860778528776) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 936849882932019256) (lf 1056879) (lf 1056879))) (node (node (lf 46732801187861) (lf 11274813480) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023593) (lf 1004413778718703654) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274567) (lf 8560117989505461846028) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 8707908148962381332554) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 819754093865517108) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543813) (lf 1004411580500721714) (lf 15369543813) (lf 15369543813)) (node (lf 139104127590573) (lf 8707745989688981749780) (lf 139104127590573) (lf 139104127590573)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 9297861653864642740240) (lf 13355901063) (lf 13355901063)) (node (lf 12416524455) (lf 14630469716) (lf 12416524455) (lf 12416524455)) (node (lf 16174948559) (lf 1044949469739343952) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 129755526299716) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 8855274910680699322396) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376486105234) (lf 1004413776973873164) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14832844956) (lf 882780298319200264) (lf 14832844956) (lf 14832844956)) (node (lf 2023663) (lf 909834881834975292) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 1134999473396580392) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 990885382885965866) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 62129454243881) (lf 8117477196528920117260) (lf 62129454243881) (lf 62129454243881)) (lf 3277107)) (node (node (lf 188431) (lf 1080962874132299828) (lf 188431) (lf 188431)) (node (lf 1908935) (lf 1004410481391730744) (lf 1908935) (lf 1908935)) (node (lf 16175194287) (lf 107763280150566) (lf 16175194287) (lf 16175194287)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 12214796342) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 129749620613180) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057856721) (lf 129753781469226) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11342520453) (lf 79172890787856) (lf 11342520453) (lf 11342520453)) (node (lf 1053944579064430763) (lf 12818571324) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1089990970752647314) (lf 6124949611188743929864) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315739) (lf 134154512400466) (lf 16846315739) (lf 16846315739))) (node (node (lf 114908697059469) (lf 9298239962830412316700) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443187381) (lf 882810540257738772) (lf 16443187381) (lf 16443187381)) (node (lf 1876163) (lf 7674512144379207122956) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 7453376426261984362564) (lf 3252619) (lf 3252619))) (node (node (lf 3959660571) (lf 1135001672419377196) (lf 3959660571) (lf 3959660571)) (node (lf 33538661785629) (lf 14966898758) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742795) (lf 9932603412) (lf 7315742795) (lf 7315742795)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (node (lf 125356406571176) (lf 1080966173204283450) (lf 125356406571176) (lf 125356406571176)) (node (lf 5436383245) (lf 1044942872669577284) (lf 5436383245) (lf 5436383245)) (node (lf 16846332147) (lf 127555295051826) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 756690504942682140) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 1004403881100640264) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 91268592222216) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 8560172053591711318066) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1062930883168428052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443580645) (lf 114358605185036) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 8560280149878373056580) (lf 3195157) (lf 3195157))) (node (node (lf 51129237020685) (lf 100067235512366) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 15839256684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8389501035) (lf 8707691946493453205524) (lf 8389501035) (lf 8389501035)) (lf 3162451))) (node (node (node (lf 1006706695) (lf 1597526) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 1135039055815114816) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717199) (lf 1099000917913403462) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676557187077582389300) (lf 13959299132) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 95118293082253) (lf 810733700471226396) (lf 95118293082253) (lf 95118293082253)) (node (lf 92487031319405306755432466) (lf 1099000913752653832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 120955406614536) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 7453367412465659838520) (lf 974959) (lf 974959))) (node (node (lf 10182981059645083369476) (lf 113260972589096) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 1062972118746890278) (lf 12416639145) (lf 12416639145)) (node (lf 16040927463) (lf 945832893065166860) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 8707908152260916215888) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 837768492375031860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 945860937054306354) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399415980) (lf 9002947938064399990804) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260771))) (node (node (node (lf 22541129293831) (lf 94567664025616) (lf 22541129293831) (lf 22541129293831)) (node (lf 128104447402121) (lf 16912449620) (lf 128104447402121) (lf 128104447402121)) (node (lf 131955422773392) (lf 990907373118521426) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577781943) (lf 129755660517446) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 10469507100) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 990868890211549196) (lf 31339638579221) (lf 31339638579221)) (node (lf 16913244316) (lf 7748515291257270468616) (lf 16913244316) (lf 16913244316)) (node (lf 1958079) (lf 1062957271447273532) (lf 1958079) (lf 1958079))) (node (node (lf 12282159251) (lf 810742496564248620) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 1062972119015325738) (lf 35738222026805) (lf 35738222026805)) (node (lf 108807751488355205487820840) (lf 8560226075896518934540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424567)) (node (node (lf 1319063) (lf 131953475846196) (lf 1319063) (lf 1319063)) (node (lf 15638077637) (lf 990893079467360312) (lf 15638077637) (lf 15638077637)) (node (lf 16040911023) (lf 120957419880486) (lf 16040911023) (lf 16040911023)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 12482773050) (lf 319523) (lf 319523)) (node (lf 5436432453) (lf 891820491177246788) (lf 5436432453) (lf 5436432453)) (node (lf 1085498367919587536) (lf 7748515309948968140842) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1384585) (lf 9664364560) (lf 1384585) (lf 1384585)) (node (lf 1417261) (lf 129755190755423) (lf 1417261) (lf 1417261)) (node (lf 64327135158341) (lf 7231754255613330292744) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 129757942218856) (lf 16846119099) (lf 16846119099))) (node (node (lf 720655664502898824) (lf 6862963506918730334248) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 891794096455729172) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 91268860657676) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 8707755023276515573828) (lf 3326211) (lf 3326211))) (node (node (lf 10537361547) (lf 11543412780) (lf 10537361547) (lf 10537361547)) (node (lf 95509714816837451367415836) (lf 13960208464) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846266603) (lf 114359142055956) (lf 16846266603) (lf 16846266603)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 13087653934) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 13825065024) (lf 1368103) (lf 1368103)) (node (lf 7315628101) (lf 1099000917779185732) (lf 7315628101) (lf 7315628101)) (node (lf 16577880243) (lf 107764488110136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 6641602571436743295004) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 882780300131205128) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 7231889363602151653384) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 8117504239017405317170) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013723795) (lf 819747496795750440) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 1004396186532397094) (lf 31339772813353) (lf 31339772813353)) (node (lf 15906676933) (lf 129751768203276) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 9003056050843736145988) (lf 3473693) (lf 3473693))) (node (node (lf 85837127537679366701088780) (lf 11677466670) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 16375513183) (lf 680003) (lf 680003)) (node (lf 7584194605) (lf 990873288056471572) (lf 7584194605) (lf 7584194605)) (lf 3424597))) (node (node (node (lf 4765048839) (lf 1597560) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583082487942) (lf 13825114190) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092566125265038) (lf 1004423676739420234) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576181) (lf 15838576700) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 774698310208405636) (lf 6863008536317934354460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816485367955) (lf 14966423564) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725718605853) (lf 801715504489578504) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 7674755362948341383224) (lf 2105591) (lf 2105591))) (node (node (lf 12147925139) (lf 11274977320) (lf 12147925139) (lf 12147925139)) (node (lf 33539064487979) (lf 105014769451050) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 7453367388276404027404) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 9003056064037875679324) (lf 3359023) (lf 3359023))) (node (node (lf 990878240020267148) (lf 98961684168756) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503777927) (lf 1062947375842844722) (lf 15503777927) (lf 15503777927)) (node (lf 7584211051) (lf 8560280123490093989908) (lf 7584211051) (lf 7584211051)) (lf 3211625))) (node (node (node (lf 1188972292462395396) (lf 810727102059282448) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1044936279962468488) (lf 983126) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63228026216531) (lf 1062972121699680338) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515496) (lf 120959835799626) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745222791) (lf 927827290783072284) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 1062972117002059788) (lf 64324987412501) (lf 64324987412501)) (node (lf 778319) (lf 8117477194329896861704) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 945866977925742652) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237129) (lf 819749694476828716) (lf 1237129) (lf 1237129)) (node (lf 33539064504365) (lf 12819251250) (lf 33539064504365) (lf 33539064504365)) (node (lf 13282196226605860028456) (lf 8560280119092047478796) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359035)) (node (node (lf 1269911) (lf 837769590544482358) (lf 1269911) (lf 1269911)) (node (lf 1712265) (lf 1099000916973879352) (lf 1712265) (lf 1712265)) (node (lf 62129856946257) (lf 891803990382575654) (lf 62129856946257) (lf 62129856946257)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 11611218053) (lf 113262180548666) (lf 11611218053) (lf 11611218053)) (node (lf 6241738821) (lf 909834889686761540) (lf 6241738821) (lf 6241738821)) (node (lf 1990771) (lf 8117504234619358806058) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 131951059927056) (lf 5033385995) (lf 5033385995)) (node (lf 59927477723149) (lf 666607518017028104) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995510293) (lf 8707493781512778776584) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889558077) (lf 7674674294856513683506) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 936836693155233928) (lf 9297933724652820332584) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 1004413777510744084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 7231889365801174908940) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 9002920942854914785348) (lf 3260681) (lf 3260681))) (node (node (lf 14698111123) (lf 119858310889516) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 14093639762) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 129752305074196) (lf 16040943787) (lf 16040943787)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 13087752250) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 8053751872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 990900782491205702) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 115461069619256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946296333) (lf 94568469331996) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260774) (lf 909801897895477256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139035) (lf 97865662087176) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975708) (lf 8707809056576439468082) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161436819) (lf 837761893963087912) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 1004403883113906214) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876165) (lf 7231952416195958210572) (lf 1876165) (lf 1876165)) (node (lf 3440927) (lf 8707800062571324244042) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736230924) (lf 11677925422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 882810542271004722) (lf 1728707) (lf 1728707)) (node (lf 139104127639725) (lf 7453367392674450538516) (lf 139104127639725) (lf 139104127639725)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 702640711002193936) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 131955220676686) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465169) (lf 1062972121162809418) (lf 5436465169) (lf 5436465169)) (node (lf 138554908754100) (lf 114362363281476) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1171471) (lf 819740902141902876) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 882782499154460684) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369885) (lf 8117369107938839773192) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 8707800052675719594040) (lf 2056439) (lf 2056439))) (node (node (lf 12147925125) (lf 131952670539816) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558541550600218) (lf 1004410480452206634) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 8560172032700990390284) (lf 15503777959) (lf 15503777959)) (lf 3522863)) (node (node (lf 270351) (lf 1080962874132135988) (lf 270351) (lf 270351)) (node (lf 15637995717) (lf 105015708975160) (lf 15637995717) (lf 15637995717)) (node (lf 7449731119) (lf 8560054953404329705510) (lf 7449731119) (lf 7449731119)) (lf 3178861))) (node (node (node (lf 9731907719) (lf 819734301314039824) (lf 9731907719) (lf 9731907719)) (node (lf 90068884532266470469812234) (lf 138553095848026) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 1062970471157170268) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 115462680232016) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 1080949679992766492) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 860280997248581652) (lf 64325524299797) (lf 64325524299797)) (node (lf 942181) (lf 9002956938666584981512) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 945870276460675132) (lf 8658034753) (lf 8658034753))) (node (node (lf 1220745) (lf 837764094328520748) (lf 1220745) (lf 1220745)) (node (lf 68723570860077) (lf 1564732) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175145189) (lf 91269397528596) (lf 16175145189) (lf 16175145189)) (lf 3309885)) (node (node (lf 1237135) (lf 100061195796534) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 108864469516348) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 8707908129171172032550) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 8191210140627507527822) (lf 100063611879478) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 120959097602108) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107217) (lf 114360618450986) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 92918464454789) (lf 9297996761853464100880) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 122604673818632) (lf 129205167038635) (lf 129205167038635)) (node (lf 119860928987282) (lf 1099005865245966440) (lf 119860928987282) (lf 119860928987282)) (node (lf 16980599019) (lf 120960372670546) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389081661512728588) (lf 131951865233436) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443154611) (lf 828743701672427540) (lf 16443154611) (lf 16443154611)) (node (lf 1892581) (lf 666609714691473420) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 1098999263142838332) (lf 3187075) (lf 3187075))) (node (node (lf 828750302433935496) (lf 11543248940) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738221912093) (lf 14966882372) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925227) (lf 8117333085738890510356) (lf 1925227) (lf 1925227)) (lf 3506497))) (node (node (node (lf 873778601320824964) (lf 981891931620196380) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12148121733) (lf 131953878499386) (lf 12148121733) (lf 12148121733)) (node (lf 7315480589) (lf 990899676537126980) (lf 7315480589) (lf 7315480589)) (node (lf 8255332403) (lf 114361155321906) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 6715371533333206204444) (lf 13624254603) (lf 13624254603)) (node (lf 15906218125) (lf 14966390792) (lf 15906218125) (lf 15906218125)) (node (lf 12618104422856248672278) (lf 8707529810309797806088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419804) (lf 1098976173398392882) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3422724115) (lf 6862999535715749363752) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 990873288258060308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693637) (lf 107761535320076) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 8560235113882099269700) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025429) (lf 810743596075876398) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705601592) (lf 15570821224) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1941613) (lf 7674647256766074994708) (lf 1941613) (lf 1941613)) (lf 3408207))) (node (node (node (lf 13221666949) (lf 13826023502) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 983104) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300559) (lf 1062958370959122502) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528305913909) (lf 13153894460) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95118293049483) (lf 6715425576528734748700) (lf 95118293049483) (lf 95118293049483)) (node (lf 32439284424723) (lf 1062924286098661384) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 111059801817096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 990893079265771576) (lf 1056863) (lf 1056863))) (node (node (lf 10182836931262867980292) (lf 92367030321192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511308765289750364200) (lf 1004417077253636134) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7047274535) (lf 8707691942095406694412) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 9003074068540780544074) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682645) (lf 100067638165556) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357547602052) (lf 909832140035276850) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399416036) (lf 9002893894868871446548) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 6715371526736136437776) (lf 13356032135) (lf 13356032135)) (node (lf 11342766217) (lf 1080983764853276756) (lf 11342766217) (lf 11342766217)) (node (lf 14027448465) (lf 1062972121565462608) (lf 14027448465) (lf 14027448465)) (node (lf 8121147447) (lf 134153572876356) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 837755300651417628) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322962) (lf 1004417075508805644) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138553297944732) (lf 1044909887320457224) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023647) (lf 936856480001851452) (lf 2023647) (lf 2023647))) (node (node (lf 1237139) (lf 95669054717996) (lf 1237139) (lf 1237139)) (node (lf 1126004372998078618) (lf 1004423674591936554) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500754985) (lf 8707773006888699510796) (lf 66527500754985) (lf 66527500754985)) (lf 3309875)) (node (node (lf 778255) (lf 1135006070466052148) (lf 778255) (lf 778255)) (node (lf 1630345) (lf 1004411580903374904) (lf 1630345) (lf 1630345)) (node (lf 16040943823) (lf 111061815083046) (lf 16040943823) (lf 16040943823)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 1319069) (lf 1080963974181027894) (lf 1319069) (lf 1319069)) (node (lf 1053955576127045770) (lf 129757338239036) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 141303419347153) (lf 134151828045866) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11342585993) (lf 1134986279256588304) (lf 11342585993) (lf 11342585993)) (node (lf 1053937981860438154) (lf 107764958093380) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 51132995625029) (lf 76974940848136) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 127558113624156) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520417976457) (lf 1134992876326813724) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443154581) (lf 882786897200971796) (lf 16443154581) (lf 16443154581)) (node (lf 1925351) (lf 7748299120674179547148) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 7674737355146901635140) (lf 3260675) (lf 3260675))) (node (node (lf 6107144219) (lf 927836086876094508) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810925) (lf 13557555274) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315742763) (lf 107762072190996) (lf 7315742763) (lf 7315742763)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (node (lf 125355869667460) (lf 9298239979323086733370) (lf 125355869667460) (lf 125355869667460)) (node (lf 7315628113) (lf 1062957271447494724) (lf 7315628113) (lf 7315628113)) (node (lf 16443662547) (lf 129754318340146) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 92369446043676) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 105012487749640) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357961242) (lf 747672308961034248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 8707746006181656166450) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10403094675) (lf 9297969753449839362088) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1062972117538930708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241477) (lf 115458116829196) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 8707854102468317904964) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569877) (lf 837765193840148526) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 15838576735) (lf 565315) (lf 565315)) (node (lf 7584194661) (lf 882786895388966932) (lf 7584194661) (lf 7584194661)) (lf 3195219))) (node (node (node (lf 1543577607) (lf 14631329882) (lf 1543577607) (lf 1543577607)) (node (lf 127005875298439) (lf 138546787582016) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125297862) (lf 945866978798223434) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434528969722038816768052) (lf 14093533244) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95118293049477) (lf 98966515908636) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816619602099) (lf 666609717040283660) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241869909) (lf 127552476479496) (lf 6241869909) (lf 6241869909)) (node (lf 909407) (lf 7674728341350577111096) (lf 909407) (lf 909407))) (node (node (lf 83418980840616371454885892) (lf 927833890268758056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622761) (lf 1099000915765919782) (lf 12416622761) (lf 12416622761)) (node (lf 16577798375) (lf 990868890009960460) (lf 16577798375) (lf 16577798375)) (node (lf 3260715) (lf 8560280157574954451026) (lf 3260715) (lf 3260715))) (node (node (lf 8117288054694580748428) (lf 102266661453876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 990889780932476978) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413930598572) (lf 8117513229723985657876) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309923))) (node (node (node (lf 22541129293829) (lf 95667175669776) (lf 22541129293829) (lf 22541129293829)) (node (lf 12416524425) (lf 131949449314388) (lf 12416524425) (lf 12416524425)) (node (lf 1728595) (lf 1004423677276291154) (lf 1728595) (lf 1728595)) (node (lf 135805928259766) (lf 134153707094086) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13892722831) (lf 1080949679992602652) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 1004423672578670604) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826911) (lf 8117450172732132589576) (lf 1826911) (lf 1826911)) (node (lf 1827007) (lf 1098986069003108412) (lf 1827007) (lf 1827007))) (node (node (lf 12282159239) (lf 98967589650476) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026797) (lf 1098983323848310826) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282160193960349040680) (lf 8707800028486463782924) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506487)) (node (node (lf 1319055) (lf 12080578612) (lf 1319055) (lf 1319055)) (node (lf 1908933) (lf 1004423675531460664) (lf 1908933) (lf 1908933)) (node (lf 16040714415) (lf 127554489745446) (lf 16040714415) (lf 16040714415)) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 1080966172667019322) (lf 352291) (lf 352291)) (node (lf 6241787979) (lf 891820484734795844) (lf 6241787979) (lf 6241787979)) (node (lf 1153054011731837136) (lf 8117450191423830261802) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1138699) (lf 1134986279256752144) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 630578720997998600) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734814781461) (lf 7453115184498247565320) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 134155988795496) (lf 2072701) (lf 2072701))) (node (node (lf 7674566190327676371080) (lf 774711499179786280) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 1004411578487455764) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925315) (lf 6789149493632830849036) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 7674755369545411149892) (lf 3350935) (lf 3350935))) (node (node (lf 12550643867) (lf 1080958476085788716) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 13959422032) (lf 1564735) (lf 1564735)) (node (lf 15906726091) (lf 115458653700116) (lf 15906726091) (lf 15906726091)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 1135006070465912884) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 1135020364117164096) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241689613) (lf 909835982755938374) (lf 6241689613) (lf 6241689613)) (node (lf 16846315731) (lf 108863999754296) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957195) (lf 6862963500321660567580) (lf 1140957195) (lf 1140957195)) (node (lf 131403384971407) (lf 1004410478170505224) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 8560054936911655288840) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653533) (lf 8707800049377184710706) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 12819152934) (lf 66524279136309) (lf 66524279136309)) (node (lf 1941733) (lf 134149814779916) (lf 1941733) (lf 1941733)) (node (lf 3490077) (lf 9003074065242245660740) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280084) (lf 11677630510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 16376389748) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630956) (lf 1044916484390223892) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408215))) (node (node (node (lf 9597689991) (lf 16913031292) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981128999046) (lf 981897974504931406) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8781650092016033906830) (lf 1044946171204460618) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664461493) (lf 16375513148) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 774704907479523466) (lf 819740898383806492) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133603213615283) (lf 1004400582834143244) (lf 133603213615283) (lf 133603213615283)) (node (lf 8389369941) (lf 7231925392399170682888) (lf 8389369941) (lf 8389369941)) (node (lf 2105583) (lf 8117477220718175928376) (lf 2105583) (lf 2105583))) (node (node (lf 99516339626131) (lf 92367030485032) (lf 99516339626131) (lf 99516339626131)) (node (lf 67624059232307) (lf 122606955495466) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911015) (lf 7674728317161321299980) (lf 16040911015) (lf 16040911015)) (node (lf 3440943) (lf 9003074085033454960744) (lf 3440943) (lf 3440943))) (node (node (lf 990879889489035404) (lf 98961818386484) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035941177349128326) (lf 1062972119552196658) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 9003001981259928535060) (lf 7584211047) (lf 7584211047)) (lf 3260777))) (node (node (node (lf 1188972292932182022) (lf 810727103401459728) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1400875) (lf 16912449622) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 1098993770618060882) (lf 63227757748243) (lf 63227757748243)) (node (lf 13872528070710259515448) (lf 127556905664586) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706439) (lf 113260167282716) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 1098983321835044876) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827035) (lf 8707773004689676255240) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 990902974870536252) (lf 8658067569) (lf 8658067569))) (node (node (lf 1515671) (lf 100067101294636) (lf 1515671) (lf 1515671)) (node (lf 33539064504349) (lf 14966734898) (lf 33539064504349) (lf 33539064504349)) (node (lf 16175145191) (lf 8707854071681992327180) (lf 16175145191) (lf 16175145191)) (lf 3178813)) (node (node (lf 1269903) (lf 102266795671606) (lf 1269903) (lf 1269903)) (node (lf 15638077577) (lf 107764957872188) (lf 15638077577) (lf 15638077577)) (node (lf 70926084186217) (lf 1044926379994873894) (lf 70926084186217) (lf 70926084186217)) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 15369347241) (lf 9298086856935755857978) (lf 15369347241) (lf 15369347241)) (node (lf 7315480645) (lf 909834883244310596) (lf 7315480645) (lf 7315480645)) (node (lf 7852679251) (lf 101167015591986) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 9664659472) (lf 5033517067) (lf 5033517067)) (node (lf 1351139265865949196) (lf 1004384089891045384) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 64327672045589) (lf 9002641686692668473352) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366109) (lf 936846584397135922) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 936836693155217544) (lf 6715398561528040243240) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957927) (lf 1004417076045676564) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315726437) (lf 8117333081340843999244) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 8117504248913009967172) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 131952938975276) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 14966997074) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 134150351650836) (lf 16846250187) (lf 16846250187)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 524323) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 138546787287104) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 990900776048754758) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 120958627840056) (lf 2007157) (lf 2007157))) (node (node (lf 3020038157) (lf 774704905868115996) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176664260750) (lf 936823495659749384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410684874907) (lf 101164197019656) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606910172) (lf 8707854092572713254962) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 122606687060006) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892455) (lf 7453313345080875483148) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 8560280153176907939914) (lf 3473695) (lf 3473695))) (node (node (lf 86322065875085) (lf 138550143057966) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 882803389875388466) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 7748515297854340235284) (lf 139104396091621) (lf 139104396091621)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 702640712344371216) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 13825409102) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 1098989372571549770) (lf 62127843434513) (lf 62127843434513)) (node (lf 134706416615604) (lf 115461874925636) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1140973579) (lf 837755296893321244) (lf 1140973579) (lf 1140973579)) (node (lf 837769598330101906) (lf 1004410478438940684) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12839492372788973043740) (lf 8560090965708674318344) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056431) (lf 9002947957855609290808) (lf 2056431) (lf 2056431))) (node (node (lf 99516339626117) (lf 11275272232) (lf 99516339626117) (lf 99516339626117)) (node (lf 102816351084699) (lf 909832139498405930) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266164902) (lf 8707745985290935238668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419)) (node (node (lf 778273) (lf 1135006070465888308) (lf 778273) (lf 778273)) (node (lf 1712327) (lf 122607895019576) (lf 1712327) (lf 1712327)) (node (lf 16175194347) (lf 97867675353126) (lf 16175194347) (lf 16175194347)) (lf 3244397))) (node (node (node (lf 11342520455) (lf 100065222246416) (lf 11342520455) (lf 11342520455)) (node (lf 102816082665643) (lf 1135026961187274842) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020455122562727954) (lf 1062970465587028060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 120960238452816) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361898505) (lf 85769960718364) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622771) (lf 12819005460) (lf 12416622771) (lf 12416622771)) (node (lf 876647) (lf 9003001974662858768392) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 990906273405468732) (lf 8657969217) (lf 8657969217))) (node (node (lf 1515669) (lf 102266124582956) (lf 1515669) (lf 1515669)) (node (lf 68723570860061) (lf 778300) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789388457) (lf 93468420816916) (lf 132506789388457) (lf 132506789388457)) (lf 3350935)) (node (node (lf 1564823) (lf 12214337590) (lf 1564823) (lf 1564823)) (node (lf 6107553867) (lf 122608834625596) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323242064) (lf 101166478721066) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p29113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x742819c133091540c60cf8368a05f016c12b502d89ee1212815c55b0aae1bc2165c219059540a61078186a04f0dec1c38a18a04b0ef40998488a0471a2c1b34fb58e023ed2810c3bd0911407e29b822f0b7a146a80ec54500a615c403a87998fb21c7e3e2871e8eab154c12946238f321d522a4c0e305650c5e2a48623062e141411e87170fa10da61d08368a0370e843458368a033065c0e950178b4602c414850158dea191435450138422033408d42c1874a0b02808cd1b1a4a0a6469a500f8a4615c2806c2bd201717b42f4851aa00b085c04c827ca007400c8028d5b083e35da802d003200a10746af50098a460f0a803c26506560962802c4232007359c6b284351aa94006218842d08363c627ffcde504c2398a7fec42508423cba7fdc3a10c5a18c41b24ff9842e027c13e47958f8a1e527fbc53d009208c2398c7c50e613fd6020822a9fe701041194cff8f2e1cce3bf873299f70124117493b99f633fc24a8cee901b157449d42b18bb60e7c07182b08fcb203440787e49fe31be41d44009819a031c004805f004d3fbe1878fe89fdb047c395475f877213e41eb411f900e1d7a08cc11f03de04627f5c30b1fd301141184fe784263f960778116891b04f4246431b873a0c6a7f1c71b0f1d3f86298822e9fbf0ee403080f907ad3f7618f893a9fb7009c7bd82dd06553f662988fd785423f56020822e9fa7029c2064fd1833206542064fcf8f023f3640c87548f4b1e643d24fcb8d0e1a1428d40db81da047206bc0d7002a036a7e3c0a7081d3cf6741841f1ce135be6b78f231f8e3c5a6b7cf3d0842107c6b74f3d9e7a10e46b14fc983c6041a7e3c427083e355a7e2c5db0c01114e27c80f908a53f0e05384109f8313842244fbf9f7e3c8c21b8d6e9f7f10d421d8d569e9735ac7a584391e3d3ef62958fbb8b2e172a7dcc39d046e176c15981e506393ede1d086931f6b177c3784fb38c7604f417141d78c56197a0eac1d503d6075a404c2f50942049c0a7471b90121c6a7d8c5e50c2d3ebe02980749f5b0694255869709d53eae383878c9f531e443efc7f90fbd3e9e35086508e231c443fa86509f4b18e434a82e49f471264094814e9f370ed430f812908fd1cbe3f0872e9f2f07bc0f682c10dca0cb27c9c5e505813e4634484c69f1b14c41164f8b814a03427afc3bb1ebd186e03182568c2b185436b861a9ebf168c058840e92a336ec1868daa8e171c2c693479b8d260d923a5c51b0be218b437840ff825e04b4103400781fa001c7c98f9b01fe00bc0168d8f00521c2c06a80a501b6072c7238e651c06398429b823305d20c3c182830b1cce388c71a85210d4618847c586730c9a1d0e3af88070fe11d064a8874081ff00bc3858f8d01fd1c2e1538e6481ff00bc01680291b1e08cc0ad80da800f038c07f806f01ca03f406e80071f25114e2f784528d870e9415f46c189f217bc22b4009837e07140638207025a0022224c6c10da61b0a004c0d3004e06fc0e28f5e800f001c7cd802f005a00246c7427b82d60d2c0c34009805e00a47d1829505422e0c5c38e0304f61d2c38587430f363e5c0048de5089239640df81c5018e0ee40338207025a009a3d0c4f908a51d1e7bc8206800f3e6c00347178e2e1d1a386c74507db1f143d04007805e00b40038fa31b1d001e2d3802f000e000414a82a11cc60fb4701870d04f61d2c38587430476152c7c84fa3805e00a406d80d50396029c7d0cf9f1cb51e6640c87e28e0f1c1c3cc4f97800e00042a3823a9f17001c00282f31f2d3e263cc8951900e1f4a3b8c3b71f151d26403874884f7001c001858f04f51126017802d0052001c0018e5d1b1e37947c48295054e0a847328e030b1e09ec3a4874b0e0e1c2c3b8879b0012396422489511cce0c3c0698029004205827cfc4231cc125462ae80d300422544118893b05d20c2c1898f9f1c69254610d8160889315740338e471cca2e0c10f853b04aa399c15f86a10dae1b7c22486bb12a13e7e33983468ee71c5c3b94f9d8b1e16347094f939f263e6e29e83b700520f1a3d8c7110f61002600480011f3315141e64f858ae21f5638587d48e9b0edc1e3470d805e3e140168029000e00140018e651cc6363c6f2858f04d209ec118874d05d20c3c182870d1cce388c3b18f9786aa188416647658e221d927cac70b0f353e4e017802b1a4d3e4672e83e11cb10fb67238e4d07da394a7c7c8090e853e36298853d0a6e3cca7c5c539078d0aee1d282ba9f1300a406d4f878df619da7c2c5310a7a398a7c1c8070e813e063b18f7f8ff21d327bec5470ae11c9609981608ba31fac39245cd8ba214242e64f7b82de05b40134f7982d2059c0134f778d1206642634f7581c60422500c6170a56186249dc06704ad0eae1cc83aa86030c04330c13105c51976330850b0cb90cd619a834106660cfc49d43359eea280419a89469eeb0cdc1a189329ee70dd45094f7183da07d40e94f6f9ede3b442108ed69edf109421b8ecc9edb06540cc84109dbf3b7c76c84391d993b7e21384211da53b1636d86d90382071c1034e9d9d8a3db474e82f31dbd3db617c82eb1d713b1674f8ec505de3c027b5c1ef03ee074a7b4c51105b609627b3c6db0da60a141b44f659caa17e47294f638db61b647b0c05f1ebf018c1034f5d80860f1a7adc03f02c13d6614e82991a35) (ReplayFast.packedGroup 6 0x1ef43d35111832e406a887c6d50dba1afa886cd311a4e1074695510b84d23fba884c4211cc9441e1ff84418bba110231ac6350de1441629b85caa2070114119510187ea09d287fd0ff086e109472d50ff9cc2108473a50fd8d260da287dc0e30bb63ff2863c27f218e07dc80d50f98b0641ea87bc0e3020d43d60228186a1e709fc36986d706d207dc86350f18dbe0da2877c599051943b60ac8153004d42ce37f90b2a1d7078c86547239f9a1c8a874c08f0426435c873c1fd030d12c634183ff0961439614185a4810f021c0658118a1c73dec19650e18d2a132a86fc5e521bb160c30c50db8b82146a86cc0cb018a009a86bc08f21ab084c08a50d382d60caa868c50b05c5433e07190caa19b00fc06950cb875642bc08350c981d60472863c27f0d8542ce85986c58fde17fa355c5b10dee13740c7867d07fe1aac36284b0a18b1aac39cc7391029430e2c186148e6b06e439a8106a18305ac19650bf812241e285ec05b04a90fa607784550c320fa408e4fc99f9206e285dc55304a942e685783aaa16f14dc11650b5833213227f3c3e702391b163bf88128c0702447f345fd8c061b142fe50b3841642c637f83aaa15f1c9c3c3475381da1b0a14fc3ab053e1d4c3c250ad807608c2855c0ed213142a63f48600a14f39842168d30a14b00dc851c0a701b142862158d268fdf1e243f7509f8e0a1e3284ec03b2119426e2ec8600a133179436150978bde1b0a84ac5dd05651cd62e88734a1271ec43c950918f2a1cf23a8c7510e7d423e022908d8a6208c2806ce431c6a10e4691500987ae0fea02cc05700b2081a803c52b0b093ff608385ff0e531ca43f74ff18bc611527edc52920e53efe295904a9f6b178c3084f998bc618627cbc03b04553dd624a8d8e9e9734cc74a829b1c1520862358614903f179415e481d827a18ec172481b802600740b04009807e002215cc3a5057120668038254901f0e8c7ed4317842a0c5a404c3a52019201e7df8f4a895f13c425747ff884e3ff23fcc02f20111fd63438fb4878f0eec1e34549873e15223f5c3991fe11f1e0f88f968f8b0ec47cc47bf806a20221d6c399075909f610b827c8f1708347ba43c987620f221e7c3b1079d0c761ce831c847b085411e423b842a08ea159c39f05650c661ce8318859b086416643a987320ea21d3c399074d11f61da847c87970ec41e543cd87620f3223cc3b508f112061da848088f70ed423d44b189e212c2220c4f508811e263c587888ebb1e2c3ae47298f161ca239bc7c70e6d1ea63e387a88eff1f1c3df47278f8e1c9a008c77f00211c863bf87208ed31dfc3b447138f8a1c4a3f4c7eb0fd11d663f587588ea71fac3a947b58ffe1ed23dcc7ff0f711ef640787bc8f9b20643e6471590321c523bac8190ee91dae40c876a8fc31f843fa477b8fc21dea3d5c7f90f551de63fc87788f93201c3e44705900e1c123d6c8070f591b4640f86d0902f208436847d190361b423e7c81d0da11f3640b86d08a0b1f3428247cb8f9614123e4c7c90a091cfe3e885048e7b1f3c28241e98e7e07a239dc73d03d11c5639d81e880231c5400847138e260042387c70f00211c2638480108e0b1c140084047808e1d321adc39b06b50d761cd835c894f13cc25344a989e612a223fc3b508fd419e1db9066a0cb13dc832505b84d2416a828c3a120a13e4627b8f909ebb0edc7ae5039876e40e2811c3a1204540ce1de90329fbb15747ee4ff98b223fe27e8c3bb1fa13f4e1dd8fd2891b18ec2464fc387763f0a7e3c3bb1f8d3e4e1d28f928f370e843cd4f7789c23dda15ec3a50579115e27c8456a1170eec7ae44c389ee130a209c3bb082510361dd840c88170eec205445189f21142227c4f9089d115627c845486530e8c194432d87460cb2197c3a3065d12161de848486d70e841b5436587420d921b1c3a106c5121e1de8486864f0e8c193432b87460caa1ebc3b907ad103e1dd840e88230eec208448b877a122a265c4f70995131e27b84c6898b13dc26244c989ee13227b6c3bb1ed9418e1dc9062a07f14dc81f502d877a40b27f7c53b1fdd42260238770a10f049c1658fed029d421608e805f04a90afe12882570aae0afa841c035078542060a7907f99fe0f0a3b7c76f0f771f1c3dd476d8ffe1db283ec05f040d41ee2f28612a0f3084c08e5077832e073283ac25104a6004c2838230a0e7193c838c3c320df1e543fb506d824e4112835c7310fed41a602f906104a9419e29a83c6a0cb06847c842b98de20ae4103506380ce15741eb506181ea03c401343c3875e0f0a82fcd991ca206ac6984f67833e3d9a244c3bd09114176283822ea0b7154c7f0801304ad416624c8f24a0af128424c8f268e731e2c39c44af83221a0c23884aea0ab0244829c213030d41463458364a09f17842ef851aa09b0e8c0b583268ffb1ffc3fe504b8aa61612824c41f087235a267dc53d19f5411e6eb8f31092e3d42822c3af006a053467f83c2891318ec24448bf930223c4473836f117d410e0ca80c70399410638085c30d75409e5998c79092e30d26a6ce671b3e125c7464489827a12226a4c4d91211341e6a68d07092e35224c0d02713160dc44c0503f80820a9c117401f8a26007c12b436787420d9a81ec1eb03ea061a3a8c77f0ea140ee0f98201030d40e602483c6a06f40a481ac20f03ea)) (q (ReplayFast.packedGroup 6 0xb1c5e18aa9005e098c80e833103fe07c4339921f17b10b1e1d083a505260cc40ff81f104322a8c0178263187a0b1c03a87190e421f6c80786730676061c49e8fef05922bdc6258b6f054e47ca61ec3a3126d0b1e131802f04320ebc19881ff074207c403a87190e421f6c807833b030e056c49e88ab058e02ec3824b8984c600bc8fe4b5fa3322a8c8f28b8915c2086c9018b75170600bc5b49199174e096c570821b00a6087c1d78c3d0432311415382a118b2314407e80730e322d7c32f4c59a03a19cc608920b16dd2d7e2a28707079a10f41d183a50a22187428a82590f923f1c00d840123e62d7a628c33103fe1b8c36d81f107460e9432f865d030e144435f82590396477a622c20303e2045456880530a8a00bc622900f0ade19cc2f980750e321c1c1e6843d08b610e421b842118a211b46344c5187460e9432f865d0a22145412c801b081e314435c8c58988b00bc8fb87d8987b0e8c1d28013043a0942570cba716d22e0c8f28ae1187a311412d802f1f5e2e2261ec3a3074a09440098c3c988b46645514c3d87460e9482e825295c34664570802f15452fc629d830f04652b8639087db0f2e47941e18c7d17e2096c1328ae117e209948cc81ff03e2487c0ff81f117fb43d41194ae18e421e5c1e183a115c22de46228c4b0ce6126c2508c3d1626072c45f8bfc988b1c845bc87db234e19cc5d94ae18fb62de45708439084231145c48545234e15bc33985f31f76317a63ed19923ca07fc0f883a3074a141c29d853704a6096412d82650446089400e8b79030e058463e8ae1087231166448c8318892b865708af7190719cc8d34c7d83fe07c40c381cb18fa10d45d04c7d9912126c63e4c2b8a1e173a5f8c3a3074a0944009822e96d3487461585290a4e321c641922117e22da415191c8a4430e8c1d28265061a41d25f8d21d185614a4643919917e248849018bd32416302a910c1ff03e2487e1878186a43b148c5c1520b85d6482a8ccc2672331486e28785c6a43314cc32c85150b8d485e19c8a06a42b165c7e352138a661ae432c521189661212907c4a120d9483633989eea4170e841d183551396270419d89eea413145432d52078c5e4092902c3a306a147fe1f691ff081d47ae1d083a3074a0944129801d23d5480e1d083a3074a0b8416f8511003a0962900c0a5052547fe21e83cca3ef014c8fb51fd8f2e1c8403a51fb8e3201d28fcc5a301620a4a8fbc71f00e947d629e903898ef408463b51f38a8a0ec438387c90f8a16442c7843d081e31628f8d1470ae147be2c787c8a3db1cc40a751eb8a220b9a8f4c7b10f3d479e7ca8708979b40845e651e587460e948f1c55d00ce09628f0c01b04b1477e00d80d2836f447c0db452f8a5e011a8eec4431ebd476e2a283c8a3b312cc7e151d789420f0a8eac5391eb9474e3178658a3a30e841d191cf827a18ec17351cd8b2e171a40bc52f1eb9000e001800504fa3e04166475d8eba205a8e5c3a1074a46b28e4c3a1074a43ba8e1c621024e470c8e3c2cb0ece4716398814ca3870cf48e0c14d20d6193a8dfc537054e3fca8dec37113a546ee1aa858f200946e631791b78a5a197a8dac1cb1eb546ce35c865ca3631dbc8c351af919623241b988d2a35b029414551ab8a8a46a602983cea34f151480751a18a7246828d2c3a107460b8416f850b2347005c11851a1807a1d328cfc62f2065467601d919b8a7608c28ccc3a3074a016c12851978bb617fa7f8c4691fe11fae1c287eaa32b0e6c33f87cca1971bfc10690caa3271e2440b46358c7218d238ac02720c21c520dcc0bd041206e2220c0e70881464636a86e50c25463e0d18695098d463607480eb004d462e042807b004d42be85783aca3131b5c7b182c0a30f19a40b2831ca18b0dfc86251859ef6009c168832aa307029406c509b8ad2426a8c0c6650ced3d060c981cc8277400c3ff8f1908723d0209bc13b026e081a8bfc1d320320654148517d8026006c06c517b913e117452f51798742065c103512581ee178c8925177832e0da2500c6d30d1e1a4c500851aa2eb2a0444f845f14bd45ce2f780f908a945460b29150a2e30c14881516f814a45b62cc828ea2d345a444f516b832e408a8b4c461150122061998880a2cf18c432f5165841a0ac437f8fcd0f020eb27e4c2090e4e1cdc7e441e983d2041a8aed15d033a0b7a8b1c5330cb54586028823ca2a717bc8a9515d9f664574170515f87be115a8aec639098d3e9636e8fa50655456e0b68326a2b304c416f5157a0c20b028aac3bd077613128a9c0f905814546334831aa29f0674103514d8da61b5c264914b83ee1e828a4c6d50dae4512862c18d0cfe43140dc47398e721aa238ac2810d85058e1cd87750e2a0d6c0b182c30655451e3ea87caa28708fc15e82bb0dca450a8a2c23f0582450e0fe832ca28309fc84bc0f9212d44fe11a856104e944f60c9815303a144ee37186bea273010c833403980720164013513783ee047289ac5c30c2d44ce074811aa263068c1b34f3d9e7a3972897c5090a2a197a896c53b045944ae115822d002a14241475113850a444a894c03b224f14dc119512587a61152891c20f03a544861d581b9223f1cdc3c3511d81ca041a88dc0a52233010406a5117841e073288ac7010b863ec2889c2d9004d17460c98195004d07a62e881e88f4f) (ReplayFast.packedGroup 6 0x2f5a594c4590dc21b6420b841515de30a45eb90890d792c76594841716392f5e37586d9054e18642e64b5d83f61b841b48bab0db22d746148adf17f646fc1878305061630d435e8bc117ca1a8c1aa867314612db692791211606494c9278bab16da148c90f8c3096db2eac9278b2f245a31d49138b6d189202d427b84f90816161c284921f186200cc5eb878d078612549158c8a97af0ed410b90050f920a54314917117ad312627c85470a8a3122802c3b50e921f2480286290c3e0d4c5eb92431915494e92784f709f2102c2848439008e2e1a928c4271761493e9278bb1160648c45c384211725493e2138b92a49b0694272524b8a8e0144130823a989331248318b4c977316641484b178c620c245dc4afb89f2151c2a28afb20c62c5a60cc4f90a8e15145a090631831313627c8b4f20c63132924c13105c9491e23683fa96cf085c10c8b6717a214dc1519170988313e42a385451696418c620524586aa3fe2921c63102620c24172524185462fc291fc03b046548f627b84f91fa548ee3fe87cea47301542a583cca46f187c8358fa28f73010c83392348e771ee439d475f80ba1d7a91ac6e10db213dc35d84e28e231c443c94c2b8a0e30aa919c529208948c629a8046a45f07cc0fd84f7239548b627b84f9081a102c0108515091548ae1548bf0a45313dc271522789ee13e405885a30825489631882e4a44704a4910d07f0291487e27b84f9081a102c00a85090e99487629d8ff2a41713dc8e35203829a41ae8358650a3ff0cac19682d3048e146a5f8c04517e142a637f85d9041a117c1d690a90f0947ce29b8fe8a39313dc8e451ed8942125c57c8aeb23d718bc81651cb839a13928e4c133090d2f66310812707861e343cb8793023e1ccc5ec51c7877a12328e2c5372159469e29b9102a24313dc27c90eb8b2e102a37bc4dd08c202f410486f7071643ac890510d8d2a068c1b450ffa1fe44328d2cd051b2610846c7519988ca11528b3c34d06593fb67f682cca1eb04dc810507585fa06ac7d1505d8d12130a807c5990b953f8e2cb840e9f770fac30a4fa78a1e0952644c5a30821321e0c18177040d320e271819909d931f627184ed18ef06642654c698a8a014c1e64c5f85fa2c340d587f70e623e8a62cc31f04ad314634586ba9897151c8b04c458a8a15c261ecf8f0e111ece3d98733029930ce36e86d5183b195c35d4c15850a067c1b14c0b8612459a5fbc03f02c22f8601080d897bb12cc8194bd98fc20b343df837f0ca12f363e687fb0cf12f1e01080d49787082c8904bbd825618a423f4bb98d72458a5cdc09705252d8e0938146801b00341664b598b2e173a5aac37312d52d4e3c488048ed30b343b4873e8eef047c3bb4b378dfa19dc402878907592abe1c58982918f0e841d189c113860dc446349c9824e00d48e347178e2e1e5a4c0c501059520de382872a84732cc45d98b691662260459b83a307420b8428a83a505be00841498aaf15fe187409085a716a6474437186db0d7608e45ac8b6317722d5211cc2fb0b1e08e43508b7c84730b1c10a83a3074a26ac4ef89c9106e08e419d87c90fe21932557cb6915fe0e841d18b3705be0b8428a83a500420a4c30e8121234a26045988b5323a22e0c5cd84a1075e169c16382150dc61b6c35d8bb917ba2d5413782710b1e2abc60587f90a8e42425dcc4a1006a0e8417e86a1161a274c4ef87f706e247b259bcb3713022da45a991d117062bfc5cd8b7d0252128401a82e9161a47143fb4981966226045d94b3187420e8c5984981970626045d64b6f8542472a4c0cb5313022b425b4c3a107460c148ac4b5f8ce622fa4c0c53723a20a9c8df917105fe2de45be91bf05d20a9c81f83a115fe2e6c01a84a10c3e04a439e8273174e19cc4c0864f20d6053a5a9cb370a522e0a59bc3a107462ecc598c631060e0b82592c01b01a92c8600b802101a52c6624b8b9a96270dfc4fa4b0d8932187c7d34b0580a201d257ec6730c9d2b862a285f90add2b2e03987990add000e1aa8002956715142b74aab8c5e4082163cb3707460e9416382690ea92a6e3068fbc8e7b07fc0f8818684db0e8c1d2875504da07fc0f8826b030d0f3e7d782c99fc60f0a163d1f5166e0b1c164826516f10b261638b6923320e8c1d2825320ea47ac28382e905922acc5558aa91fd6488454d920f15950b261d083a50746094c287825100360a4c83a82e90a7e141c02591eb058e2b8414a8b6923ca0b2460a8be1177a2d641d88feb244208645868c3317ee049c31083550ea20b3460e91ff0ecd0b261638ae1174e2da41e782c888ef0fb439e43cf852a2de48f283a5074641d417482530a0e094400e801b00963fac91083cf1626483c62543cf843200bc1d783a10a1e0e94149853f079e2bf45848b3106aa188423b812b16421d4458c840f082212cc21e8b250f8a126c3518af78e221e7a3a8c5910ea23fe223bc3a1074a0a4c57e8219059a1d9c1f68713079a027c21e840f16310f3e2888127208a125c2508c76859300bc8f283af07420e941d182530a1e094400d82930a7e1444283801d009647ac1638b6917862ee45a98feb2442085c5828bd909420f0c3c68707079a0f3c21e840f178e164404f87c90e0a11dc5e642c795c22e9c5b4919923ca0e8c1d28b8316be0944129907523d6012c00d850f0a7e))) (q (q (ReplayFast.packedGroup 6 0x1e5c390878d08ea04a431f84050762063c1328faf150e123437d84ef09f2252c4a985d9094a48ec8c0448d8f5a189423f868110561f2215fc2bf08eb47ac5cf42bf857e150429184050ac22bbc2b3803502520f0c3cb87330e4211d4174814c88eb010429d804f046246fc12d8faf159110fe29d830d087d0afe20282bf0a760c34020843f84ca08c215fc405087e096c5bd82630dde081410086e7154e14ec02d847d1fae0afa21fc5410a4615845778567006a0f0c3cb878f0e421f545708b991f5e0fd455344058ac22bbc2b387cf080a2d042918475169e10fc30e904505d214ec32f443f8ace10145a085610d32148c1e1878d0f5a1f3c2468b4908fe1e5c39984f702920694269843f09ce2d2a21fc567080a2d042b086990a460f0c3c687ad0f9e12345a4847f08ea2d3c2698b4b087e1ae45a2841f169911d62b384051682148c3e7904505fa2cfa21fc541076201349139121166a2bac5a64405891a2d243e785670282150427b84f9140a46841f58aa1168e00b490f8b45087e1014529851f095a2d345a59139245d101602983b1009a13dc27c843f108629445298c6908ea1e8c7ca8011080a1f2a502c48d1692159c2a083b1009a13e45a785210c3e0fac5a3921f168a10fc42183f115422814634858708ed2816016854100a612345a4861f0a421f3c2b383b1009a13dc27c884318d2294c3d18f9500221f2c04b840508262d12246c5670282150410086e709ee13e41de846f091a0cbc5448b4107d60fc45a3902d090e40ec28a80210662104c5a2843f14a2281433481652362129a544c4f7077a123459d87cf0ace148c8f58b4f05ea41123e7c4f70252049c5a491c716751a6601a8aee8acf159c3e78a89028213dc5488abb0942409c34c8b4e957713dc5a08c250d330994243902d002e0074288850b0d3208c2548c14104021b9c27b8abb16822a446124abb8282080437384f70942409c5a78a91877a1234816903b065614445eb4a898f9e159c0a086eb040207ec37391eb184a2d2429d8a8917ce192e01d805b04ce192a544d1eb093a31bc29d830d04ca197411886b9008231d4537c43923d91f3e2b381410db207cc0fd8561092e124c24c8b41186a30a429d873b17ce0c34132875f0cba08c428886310d722fec009804104aa2f041788adf039a41ec4f781ab114a15a4468475f8a760c3432f473b8a7611bc375820103f61b9c01d805b04ce063c325c47d045e0cac09f801f0e2a09422b3d0390a1640b429c85670a6a48d22b3c567190212646374567893e124c63c4565805a3eba2a1c1cd0d76139a2a0c4f9171a418c59c44ff8262058226ac31f06a10afe19582be88fb0c1c027418f861a013a026c53f0a8e15140268abb0ebe2fbc2a38545009a2aec2a082e91686013c3e78c4c809f099c8ce404d8ac22bbc2a28547009e31345488c19005e1504544854309f6140427784f709420bd41e1878d0f2e1e4c3d687330e421f8427f920b180604a423e814908fe06940c7804d0ace192c34b84d509d2310227fc4f91875013e2a28547178a05fc57d8a91183200bc2a082e91512150c27d850109fe13bc8f5865d18061a5c24b812907861e343cb87910f5a1ccc39087df08fa11fc0a4818f009a096c2b2856714de14ec11682950b8616dc624404d80f201d4104804f009a1cec2544bc58ac22bbc59ec06b17cd2a462a2854715222cf45e28c4d0a7240e25e2c5410ac20bec5774a9196ce0f6c2a082e90a8a151c5488c4d0a72197c3188bc505e22ffa548c5410a8a1f3e17e8bfe8a8315142a08c1907b62e3234cc34b04ad19c618682651fed15062a2854718aa15042508497189a47ac601454198aa15142a384fb09f21504831906d1676482c60181292089150662a803509f62f442a285470a8231341e1878d023e140429f8b430ce241b45e2863106060b8c00e826504ad19c6189831f178a049c165454198aa00d42a2854717a2150c2a084fb0a0241cc3388567167200d41e187930fc219441988a8909de13e483182650d321f3c3b6906d178a0c6417f831f12491a6627c90630d322ffa544c4f91522418c5444c5596ce2f4261dcbc520c62cea601c4f91692418c61d4bef8ac22bba5e8c56115de2f445f3c14120752f465e8817d15f60fc460c920b0a8a0f9c61d8be7025213ec8224beb8a760c1c8564be78a8a151c24b8499183246846264bd197a20804373832b0a8a151c29f903b07ce2d0c5ebc095205d2f462b0856d828215b255dc4f91576418c5504b3d89f22f9c8318b3c96cf05fc5814b5d8a2a142c2e74b29814a0a3a58ec7210f452bbe581856d8ada2bbc0e584f709c92bbe5b68ad495d7085c28f91ee95cb04c418290d122e115b62b68b6d09ee13e456a8bb1174a108c7e98b9294ff2e4c2118bb08adb2db458e8b030a6e2eac37086d915ca0ecc53f8aef18822d9c8df903f054e0c3c182830b04b61af46408bd117de17342e785210c4219cc2f98587228e15b253fcae5083a29fc920908916b929fe572841d14fe46fc56f8adb87d62b9a53fc6e10db21af4572841d175613dc1858b2915b62be456c91c90d4619cc57584ad14fd2ca629b82a70b9e166489c8b5c95cb44845d586e10db22b9462a8c03237e0c3c18586bd18c22fac351867315092c765b686e10db211648908b1d16522b948df830f0d7a) (ReplayFast.packedGroup 6 0x2d520d9d11f036549ae0b4817724d5234694d88d106e2274294dc38306da2392934c51324d14a4637686df0dd61b5c94852998b36103a935c54d24d54a5e37686eb252b028c050820681f7004c00a80faa45b028c9165293815a081a948d02b04b149ee7bc927b004d15362a6855704e94a3e107815b069e40dc0e8808900fe1742946c1bf01b14a2e23590c2a26f07ac89b5289859e408c0fa832aa50f166c7e34dd581de024c6ea52858bca496a7c5c0411f1531d616b8c74a507195431e52818caa1af293fc16b069a434c8b88186a4fb057406c527b82aa061a915c34b245549e688684e4a4ef0d3c0ad83cea4eb0fe408c45f18a2214542f8526189ea064434192608eef1ddc1ca52738dbe1b5c35e513185ae44c24b4cfd5045e00ec08c48b7916e22d41b88968916f0e0c1b688b6a4e30cac194816f04a949be0cf828ea4db07f408e526b84b209d2934c5170be1499e2c985c8a4cb065c1678366a4c71674594525d8dbe1b5c92e52618f7a1f4292fc54d0b09497635d925b8b26172a312c5eb0c49496616b8366a4af1bd43218676a4ab006401180d8a4a70e4445c5237869248da927c24100d1490618686baa46f08fc91b50f5a1ea1fea91dc6df0dae1aea91bc2d3065118ee1de863b0a3548d6417851aa45b070c06c522b85a6434a7f3c3df1fcd487e3328678a3df0dcc33f86430d5147b607d8206a39341e41fd80eb07ad470e23591bb812204624acc6470c8a25628d8c0a9051d466681084ca8f4f06443d384b0a31319244f7492b8c8a190c495516f96520a3c0548114a17b11ac2be8614a10b42f484250b589c242d28b3c021003a03ea883c091220d45460b284a6963b2c740394c3d813630f2640c33b1901453e38d8708a28f1324261819d204144962678a429eef014c7bb8ab298bf291c62f89fea20f03bc2339078a1ef04e41034edf9dbe351c69e841f1a7d3d160d1819b0915076636f86d70d7d06f67a28d7908423cca0ddc1bb03b206f260ec6df0dae307243ed0631fbe0aea43ac87d066e21d287ac76b230d434605380d4a19f09bc7cb509d83460daa83ac06704a91d062a3924b0e8215ba77bc2131ded41ce6e1882b1bb140e637a86450ced401680289790666262a38bc717169540b63fd88050ed61e2418e81db0751401619b834112e93fc62a3856e9af735ec7dcc1fd02293dde3cc80729e8f17bc2364ef78be203bc6eac467023935ee28485070dda313408a876f01da17c2640c6670cf131d60cb836698bf1bec62f4c6f8cce2f3262fc6670bf619e43fe87e698b303b415d4b558c8a0d04765498396aa247648e838506da260a48ec97b06f2263248ac917123a0dcc48a4c55814a035241bc837029d31360f581f70229312e79b8f47084235ea624c36922ee067c06c4b5592e22d544b44c41806e035261dc211039930a62228fc6984b25241be893c9833188409382cc980725241c988aa97ff0bfc1b34bef842204525f3c127057d2f962858507063e316400e82e697af064c09f4bd1893248da5e2c52320892f068f590f48ea30ecc3a84b8d85f6470a500c6df1401203e28c880e95fb148457e4b0d85fa2c325b6c52518bd2d3610690ce92a715344a94b4b8a46420a5a4c03120e92d1e14c91ba968b03d48c444b181ce441a0c8c19109612d0e10690f6915b05bc45647b9a3aa1ee25a0c26118952cf60b591669677178c8cc460388ce180a3fcc3af0ff12ce619e86671f712cd6139909c94a300ec5284afb854a45ba570c0ef1fe12b66232912495af13dc7bb411b83d607dc08d4abb8086428a556c4b3082103fe07f8160954315342a786f0860718c4181865e8637199c18d4a918a6209d2544c0a501421b0a543c021002e044c0e480d294a309cc7f04a058332131a4a9c5930a56146a4a5c061040d22b6122832c9087084407582069057126c2508dd48477151c11d47d5a0563d8412b47cf8c6a0b923b7c4f901de081a39dc1650cd20ccc16284a70ede4542377c3b90aba3f2a34cc699086a107c77b46999dd2108c772468186da0dc446746718b4602c427084108c973fd413891bf0c2918962f3851a8acf18c432c44a5815e12ec208447d814a0a4223ac4f7229d101634582cf06ce07d419343cf841e43a404780c901863de40c342bf8c420b2a0c7c2a501a90526202856115de05040c7856115de159c0a082bf029247ac2028541184a04a439d8ab7005a0f3c5f28faf0e3a1cbc0a682f717f50f3e577843f04ca010456f814103e607ec5fd81cd035622b215fc149080a2e1c12d8fef031f4684338903a82930afc23a8149079e098c29184050ac22bbc2b3803502520f0c3cb8733031e1294027847d05d22eec3128ad6879f05241988475057e148c8f584050dd608040fd86e70ac22bbc29d81410ace00d409483cf07861e5c399864b094b2ac454c82f70c490f3e01785410a46159c1e7418f82520bb4822414988ea2dec0bf8b030252159c0c7825b057e10140a4830309a9052601a852307861e5c399904502922e040d582f115ad123629d830d0459063e15f85410a4610142b0848d15b22bbc0c78567006a0f3c54c448d88ea148c202856116da00c42b3812907861e5c399848d094a2ab402782e917be18960d5814e894b158459e8b6c891b150402685230ac22db4018856707861e3c3ea85710ade)) (q (ReplayFast.packedGroup 6 0x44c634a9130a16b19ac9154c758d1e31d283ac689216935be2ae90749853166c614476984321da26b3cd6f1ace10ac21984191aa93b7676e9241085610cc69e52419a8210e47674edd9dba3b4c2168d46a2df38ec71a842d1a4542ce21b84291a8141c601d8c58a0ab10a420b8e5aa007166c2054d679ace106c2168f1a9acf357c20a8d66803f024400f4f758a56172a6ecc05b2589358e20e8d629ab3134c5324d4d893235624d7c9af13660dc44614cb79ea6125c6ec46538a5200d425090710ca5317e8018f751a99316629b822e941710c421b8e5c93bb27746cf849b1b1d277624f849d1ccd0ad63038118803f0ad400f893588d604623eac33b12690ad600f82b513b9174e9688339068a283215ad241003e277400f8c59042637f494f845902fe0ad41a587d50662169c65b86df0ba6313461d82a306d2282c5238a450ad2317a505d0551376282c4838a27046e0dc46f150558fde1bfc2ff820b0fce242446d87fd0ad232026fec0ed02291f5610986ed0dbe1bac36b8c4d0fa937862ab8252996f007c65b924113b932de62c8229003e0ad436f85d30b4e0a8c08c8c4d13ba11641b48feb187632dc4a24d7b92620dc445349dd84263a6c08a905301d203ac076815d13ba49ea3f7c7ef258134061679050996f22bc4ae893f216532ae65f8e4104c2378264dccb704be32aa646cc9b04be3232489c91712360cec4894c59803e31642ce8213022a03b48b74c59803e3a6c6bd8d0118b22774109905502aa05748c681149a03007c15a8d01258a03ac86a4d01803e3a6c62686df0dd61b5c3728213057132c66fe8d0104be32c26fec26304ba37f26bdcd7b24831b7c36b9240a5ab10e466151ff9cc6107c73b482fa3fe20ba969c7ef21614b46523833d13fd24de4a289370676257a3f7c7ef25754b3e4c288bb06e225f2832d0651fc54b1e24d848f19f935ee92d801f042635ea94fc01f023149562949254a4ef14d492d525583562f4260ecf7920a5007e36f801f08d63074820911f061a0c3c82951c99c6a390c20f8e3892eb0d1419e8974983b007c60e82b5217a3f5260ec01f227211ac30285e30bc2472200fc2b50dbe1b5c60e92c701960314066929f0caa1d3492f92550d7e007c7eb830d061e31644ee92c9253249dc086811309ca1bb436f8bc1207a132a966c129092e411200fc2b5183a4a7c32a86e5061a0c1c96690d3003d4a7e94f92c6a59b1b942ab900b24e2094a93bd27707f54b1e60e82b51fa94b162ab8254a4ff3a642508d9c995300bc7ed4ca58c3e188466d4ca3a4fe328c6528495195149fe93f84a1092e33f293fccf3093233b293bc3df24d7447c82a52699c76390c2158e34983b307492ac2b5207d400e6a684990942397a5f0c01717c137ee30f86508caf195c6fd4ef78dbe1b5c35d8c1d1bf71954827493f928a22bc1b8893e91cf00d42508fda905f4b14476454d80a601446fd42b5856a3bdc94542b58426023c1a78ef70dda1b7c2a680ed21ae41e41f983eb0446086c13a88e7056a40f41b492c70caa2f048059003105e391c6c68e4f092e2122801c54d04464b1c32a8841201520be41e836f105d1536883808f069e084c93492770a9a0fcc08c911f0436400a2a6c21b0a99239e0ad821b24aa239a2a6c08f069e153410986e5044609d4935927f2562400c6268880a59710642158e5a8537380414d8e549eb30a5c7ac8e0ca5931b7c36b86bb183a195431252c79dee48ea4eed26908ce2772962ca1506f6261a961c221004d373e09b84869b83373c24a8dc0a5071b7c37292829def164c77b85e524f94b0637f83aca57f34cc3398d368633199c18c52bd9ce2397420e8e7ea5771bfc2ff4ef79dee181c30285e30bc21bb437592bb012644dc88f8119108644e480452bb9dee16fc2e186070c0a178c2f080930232088406c801b252f1d348044f759eea365a77bc593011e0d3c2a68ef6a4fb088c10d85caa3ff47fc471836f117949be3f790b0a3ff0e1c1b8897e86bb1b241ae50f7869247fa83ed05124de408a801c187252e49f2518ca3106e60e2c4714a3194560dc4485490fa1ee0b9a2f6c5ed11ce195483e463d826618f2473c6df0dae1aec60e865520151ffe3ff83730716239a3ffc90f06e228c21adc85b111d0c6e04a827483c30c6c0f0835a8277400c09d87ff087610dc78d4883817a431202ac0550479216e42d885d06fe220a95cc37706f223ca955c6fd25554ade26e8a48a4c3133c930485b86e60e2c42d4a5d88ba2972935c16b02ea49aa3f5c6450dea08341a087eb256b2d4c8c050398ff640e2959c5930b8d4a7e36f86d7054e1aea83ec593111b171428d48818dda1bac94f907d04b121d636f929d0b863074827487190e221d4446487191020d0419d8870910322044f752b182b640a20ddc73703754abe1e98068a3bf004c8ef52ad82ae0732955c6f514914aa61678c14a54f1ae490c52a58a66171a87bc6ed0dd604d487b43a98dfa0ea24eec3b913b915564768a1506fe29221ebc55507ad285e2108dc493bb0eec93488ef81de1142468c8d113ba285c1bb88eea5471bf452252a181d601a294fc06325213ee62ce82929d97084406681149d3707b47dc4a4d949a23bc1bf8a169b573b2c6d582f51d354a7632a9040a53722b4407526d86da0e0c1c288e8a23f07b49364b55870a) (ReplayFast.packedGroup 6 0x13bc8498fe5151f2a3c2158a94a1c331cc6178497085a2cb401f8af2a12710a42178c2ea06713bc7f2c6f1097231c698e8c2698db14b432c4c57877614cc9924c4380ba14cc29c8c4318b610546174c43883210ac60f4c23833a009a5b2c1f70896132a477c2111fc9118e1e885eb08a9017627884f314e201742318bb508b2043c4779323089e114436f8b5b83ee132a477c10f00ba11645ad844f00ba043c5ad85e309e623bc5394b5b8f56118c5da83e507b630b424d8c5718f523be279845911de2bc6230889895c31a242654ab98986131436f914a8f63068c870468d8d1a1a4428d479f8bc61e821e4c5b118fd01761e483bb08c601745da84f109e611640878a71080e1024531879f157245cc57083ef15e21ec45938c2718da10ac2168489097e04cc63f8aed15f600fc0138ad916ca2f3c27985c725fa28941aa8c0895e313cc5318429085e10c426c84d7092230bc56e890314ee308c57d911109122d6c5fc8a2506aa2efa570c46300ba31ec2148431185a422c5784ab987ca0f6c63d842918591e7e24f879f07de31ea3d8c49507de309a3cfc4a1093e309a1e4c463176a4cac1e4879f0f5713cc531479f89664c8c0878ae1080e12e4279889914ea190c53b8ad72082240c99380bd15a50f2622c8bb500ba118c99584b30f560fbc1e48c23085610b46398ae9054e3ef21e4c459176a118c99584b3264601743d583f907de2ae41e4879f0f624c7c24a8b849573305c8198ab8879313d427983c9079613ec000805321262ad23d5d32309ea13cc6218c710f560fc46168529092a424c98f800123d11eae6389323188613d427983fb158a1eac029931f23d347a41e5532387b60f9c1f28ac5185a31c4819c02f165714a48494a59815e10423d5c04707de31c424c8b2a8f3b16c461746418e021aea2c3c4b3155a1454242446388c640cc2158b8488c70f6c819842b08c6161c2178c268b0f40cc231805d0ad710bc219874d00862bb2231d0330856118c8fa8c1688c740cc2fc8419176a10ac29084f5076215148ed879f0f3a1c1c7ca87e10f621eac3e984630ad610cc07e858723ea308c60f8add014e29622c3c52123ea307c56e84b323b2471c9918587177e190410c87caa65b010c05380d2a65713c42798a70a64b165c28d532188622bca819d1f5170a10b45c2932b176a1484819849521264c7c01787af158e3e548ed83e7188d40ce819841518b540ce21483fd18e631fc99084b30a2a40cc9928b2ca6572ed4996842d08520a9c20a8b910b2e1484576932f15d21254849931f005e4cac3d7532f89662ab40108486a6574cac7ca91daa65b2ed402e842d085210545698b910a42165c2e585cf265a00a401f9093265e47645d1532f89e62c8c2508a62a65b428c0538fc700f20352995cae307ce2a5a994c50f0b954c6e17d8afc80bb14f402e4a59a6364c7c0698499007e2c3a02ecb8500ba296298ec42b18fd29662148ba2821f13d42798a5880bb10b498e8bb50a1a142428e84ef26524cac24a9093263e00a401780350f5e3e548ed842b082a14dc5968c47152a2b1c62d81cb00ba029c7e38027025a043a995c537099a1424215841526414ca629b842b15e54c9e8ec8fc315ae035a992c4a12645315e259841518ad4c8e2788a6480bb13d4279804b00ba0f2c6235093892a0f0c849931ea64331fc5798c5b23b231ca98fc4f109e6187c23c531d8a622ea2087c0371f86112c05384bb040e043c069531b83962c3c5868bf8a633029c01353178142029c3d051db89ea13cc8ed531580a60f2a989c62905954c46151916c971301445c4530f809214f4119530d8d4214942db457f81ce15fa985c45f13c1436e2dd90da991302c46444bc7802e2f1a7b0cf6104b14c062f28f9326020af2984c63505c146263219188a60f3d7c981840e8c6718dc31986f0a60b3f8c7af930381e21b0a980c0f105214bfe316862b0de14ad610686fd256a0eb297ec68b06d54bee33e84d10d4d4be60ab815f20c14bde106836f07554bd653b837314494bce1b3813f0d2a1a3c242509581ce4252042c213010a032c6fe488d8b7a2232978c2a322854bbe022822a8d9b170c83d43e98d9a180203cc5e308d21c0410883e880ef01e40008076a5db14a43df862120d505462ec815092cb1564378495992b225927a9c48f09363d4a975c15902a60e948308207032a43b24b2c9ef12ae19244b2524f80fe493a974c379070a284a973c20d07554b960ad81d48bff176c2ff8623056515fe2ee84410afe0aca3aec4f5073e17743ae82b2a15f42bc08350b982d6061a081c20d2172040a971c62f09093dce72e8e7f093a36524becf7325c625b41b6897ca5c70e041b789cc9ee726147b989d4996f32dc79a4d9993ba398474984a11b314b8624e8e5ea5bf141c28785c8a5bb117c86552db9d12398c24b8d9aa5b3398474384971b314ab60f781f7019a30ec956815f23194b5e2cf840aa5a316542e452a38dbe1b4c309529f8aee15f47e546c58dbe1b4c30b457f8f521d6a2bcc5790afe3f2a0a4c1491755054637f86c5074d052e0a88005029528c61868ff691530dcc4544949835a06c46c6493d915625241bf893c921b0dcc48645559462155294ece631a66108473b4b0d8a4a2c325b6c03116d940c61429030a4831bec95152378d0a4a72915c66b246d)))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc3e2533587e6185a999c08f20a5046e62683f502354cc6332884c97f317645fc4ff98c523fe2997c6ff0c0103e62ec85db108e03e441a4efb88423bea6d6c4611b5906de0db92e6a65707ec3784761862a2a343b08f8f00a93fe60958f8186aa0b347c08ff8a4db065c1b1448189e613c424051bda4da46f2993c01f0ea52bc61678329064e1b7457840558a960152990c6dd0d752b861dd83bd15c10ee62f183bb07724c82992c3b907764c4a990c465089d404e04891369d973b2c1fa9012a63b215437d8852a0bb0eec1de905c81f317bc1dc83bb01f2115a98cc6bf0dbe184a989c5e3089d4bf60cc915490a3135c2678850a5eb03e436052dd841e056c0e852d3841e45e2936c38b18e946f663a926d23794b2635b86b10de1486e2c985950de147b694a91ec949b141c90d4a2f870e2192486d00b0a36166436148e5949a2434472838b145d24361b8890ca527454c7af4d6d8722286a6aec30d04de4672504ca091af228246b68a09085635725dcc5991771496622e8a34a1f7145487d524b88ba2532904c0ef01d2103a771c5290a463b8a0d3c2a1165104960d38125029d470636a86e50c3100361aa800d04f92ee65dc828d01520b028d7c6b923990f5e2f183d6a33f03b4160446981de178c23487a0a32f1664152847ca29b0cf44e1514b8e0241ea83fc461232d186e0b5861a847b1884177823c829741fc0a54f599eb240421b5c69306d543ee1418808a1c347d421c8e22a07314ec117470d98d21c349254fa7882240cc7d344b98b3e12e420850339912425c2064fe18156111c2064f9f84ae1d5402f86c29e9b1c1c6344f21887a31a24acc2e912b1376678384a11dd136b610480bd21f535de284920898eb46bc93692b911bd31c6259919e9887052497f4c238c6a0b9a604c50b0b8d2fe622f92d296cb14cc2e547858c3e04a48e041dd9bfe387c1aa8e32821708440e84105820a077408543e98df61e0c3c287fd0fd20fa433c4af183ea0d9a567c0e525b92ae620f8f9e8f4b1a3c92c464b8c9604620f0c37903c112c63d284b0952b0a2c0549292896b12d42424a939b5a125c769492b925624ba547c431085e357a546c12b262528965128a8d1cba10847384a8d883610b472d4a259a5a349c20a8d2a9413282421684391e99282679984331e4125963728dd9065925262cb841091df391c692842d1c9915c621585709107149c29185291ead205629585c70f6f143c28485848f570b4419347478ba2073239cd04f0c2515c61df8807085a10a46bb42cb929234140d78d24847b151c18a825f0ae21f4c7c1811f047a002c165462b808a3f822b5c2a318b111fe10b80990e090b1630f847e83c30cdc16286670cfe40e43b5877503c115663de87b689df413c30c41a18342308a26dc03726310f26055840e807b00f408743a9860e0d9a02ec7010cb100f602e803d075211641e487010cb214cc29686148793017401e83c90d6a1c0a1e4d32b007a017422c914d079231c429986b323990f2601e932b08b245341d4805d0a72422c2b586590d664c821d4d32b007a116436986d700ba18bc1d4918f140a131c0f581f708aa077c36384f307b631c42d386b31fce298c53b8903144a226426c8882875300f402e86b50d96077c36384f309da29dc531863f14ea19745208c7525ea1ce440a878907520cec85a8a08807b00f43d5419d867620443fe9256807b017427884f308b229c40ce803d0792240c22686590a7214cc638444d8c5a18bc50243c989e629dc27784db15260f242f192ff229619621e4c4f314ee29cc90c83c8807b067402e803d242613b432e84f309de31d490c85e325fe2a3497a8a40807b13cc0ce8a77109a13c4538805d09de116401e85390a5a3ed453984ed1906310c54784610b621024259889921c203bc2ac43dd83461ec4244931c807b01740ce86590c5e18b426684f109e629c4277845909da320c63b844d21161d3401e88ef1132118453985e30c224bfc1ee820308a9113627884f314e20174317862d18ee1024315819d14ee21342778a8f2066178c2268a7308c216c444c90e10ab308443a3419d89e213cc538805d09de1164344896509c21ae42ac8c43033a1e84227820301de2d9497f9021002e2c843a68d66833b13cc2788a7118861384481805d0d721a2442684590c4a4b2431789e9099605140ce8ab9236a42246b3455989e6116402e89650d7215642968fb514e6118488388988ab313c42798a7108b201744b284bb09c2240c35c8689152a2ae48448c0b06ce28942ac89e906ee2fe42158c0c8ab313c42798a71080e1a24426805d0caa4b242ac851a952b13c42798a71080e116402e896509c2240c35c8689109a05144f486552592146c2ac908b25fa29cc2bb86108ab313c42798a7109de11645478a9515421564308845514e603bc5784ab980ba2cb4219842b159e4754587496589e213cc5388689109a13bc55c840712ca240c26c8c09264e463c9925327981213c42798a710d12122425f8367264b28941b88a4092cb1a2435f853303322b5c31792070a3618940e881ef03e2259422a5321a64231fa55cd1470c5e2ae2991c1a3263b1a541b352fd89e611843018898a3d331cc24b8c2e8e73135c35441b98e7206e28a5c5330a5a1842849c1ed039931c68498c709fcb21a4230895c952b) (ReplayFast.packedGroup 6 0x7345cdc0c301922a4a55dc45f10d1063e052818e80f309c47f54043814e010c06a8abb0a6a165c2e780790b95002e000800b029911de23b83cc921b154c2a88069004d208e34486ba8e47242446d86fd10460cec333902c8e0b1b6436b8235058e081c7b1816b15262a2412c457581464a322b9c2ff04ca2f94118455982a61c8a27dc57509f615ca11dcf8304761c141558b9a873715641cd401980322432446c01911193be600c91568bdb00642f64ef7803243ea26dc01909b51a3600c868c8e73006439c41a1803206823a3c0190e8d13be00c84ee8ba300642e84e7580324ab22bcc0190af139ce00c92f89ab300649754d4b8032438a683c019253d340600c90da983b006460e46578032195a67ec0191ded329600c90f6990300649614875803221d2632c0192225312e00c927a988700649474625803218921e7c019079d254e00c89528e2b006438a4c21803246325fcc01923092f0e00c90ec978300648054a018032280201cc01900712e5e00c90d8971b00648344ae18032413a404c01910112b5e00c901e801300640044abf80323f2a3a5c0190e952ae600c8f7a952700647bc40278032009a28dc0190a3522067af903320064c0a311c6231f890fa62b483e890fb049c310876890af1b7c30c485583f24caa429c20d075921462ed932e909f0b1c621457188b215c2426c0f5249d12d631b84b49097083496047ab82da1eaa424c03d172d211e01e8c20908300f455f483d807a319241dc01920c120e6335929a906b18bc5e04751842e1d42407c66b101d20b626c8d5890530db495c48278aae2202412c0f7255d208e37e8c809023425c43e47d19c9e123c72347a988c202fc2da8ffc88831e1c3d484408f8315a430047bd9c4e0d54703478b841a2fe22acc559095d1c8e00c821302b243b48c680c3022d01ee00c82130e4601ec8c590d922651c8e00c811920f203ac86c46f58032023c60e46cd805e0c5402a91f70e891aa601a852917191a660e580a7219919de303860f25fd19a601a92208a3300d4911451783de07dc0e84513a57a4154286ce75082a3982275cca519c618a467e42cb8596417a258c37f13bd06b66a58eff035a36ca238c20b0412222a1ffc4cb098a1a2427643bd877a0e141c18900877b279c1c588cc877734ac72d84391cf10ee629483c2873719a41cd43b78bb612c495d43018f161c8c2a4411b8c8e0d0495a401980320c0442480190a1a146408d865f076d046e00c884902360c041dbc3bb077a39cc1dd84951cf5046e00c811b06030edc1dd8e5a823700641dd83bd1ce6212400c8497061e0eec6c9401980320eec1de811b0f6220f208dc11b07720c021a9c667067619da180c84f07fe211a0ddc3f5205106de7b78d428237046c00c883c8237212442a850d076e0eec1de87b1036e046c0dd83010d720d4c272916b10820c0c605833b1c6a38e420f8a92860306ec08d8313077a0eec3d8884910aa14641db8c5f09ca45ac42083010676391471e84951c6906ee08d83bd07761ec4271411b877a0eec3d888490a32143408d865910a213aa08dc3bb076e43fc424850d0a2e0ef4238811b03764b642e582a51816414208dc3bd07761ec408d4471877a0eec3d88512836f0ef41dd87b1109221340db84710a27046c275c3b7077a3a4c74384951cc111c61db8849077a317c1dd87b109ca21241db83bb077a072c42784711cbe39cc2108d2e836f0ef41dd87b110921464286865f0cb206dc345835308e220e4932882709ca13640dd4353876e0eec1de8e5f1ce6107c74541bb876e0eec0dcce91157239d20dbc50d0a32197c4248517076e0eec1de85cb242643fc152911120a234044128c0b09b24b620cecee9092a3c0a0c8c6dd0d79046e267884e81f3007c30b4019909221540c884d70032210499886f523de067441d40259896412478e84271ac1006608d801925fa03e200cc11b0322135c42a86430dea006401284ed267205ac42091ef109a20443fe918106620d147d2882d012a4ac208dc19109ae215432185190a1a006432c8e930032138a07cc82903220dfc33f8019034a03e4275811b0a32143432c885510921bd41db83bb077a190c7a18f511e621aa421084970376204a0c8c01910ad046e26e84d9109503e60d2801909da4ce48aa867b01f2144c08d83b70776062634c8ef91dda1074782411b8a1a145c0db85c681f3144c0c6801910aa212442b882309b21bd432181b880330d4c07c905d099a2b840c488550322006407c811b15c10d4e07c83bd15ae20a20dbc46b2025006607c83bd15ae00644144023a29e01d200cc85506a603e482e84cd15c20624420820b06e200640a081b7104500661b88849004603e400c83bd15ae034c41183b7077a02f4683451386e221021a9c6fd1081064642080b50dfa0dc45e140f9909e03e4420835308d60d4c42a86fd1092133c232882308b21c0428c850d0a2e144c42381910f4e1f0441a878925ee48d41f986cc86a7215437e8849099e0d4c28c850d0046145c2899325108e064493087c10bba1e2441a9115246a0a4497b90ab10450e6e238915081f3214c98e839b10aa213c27886832662212407c87d1099e1ef4257884ca4c30e6c42a933124c2212299cc3bb077a132c64184c29f133e24622519f803e467a99bc523169615148484af78a42)) (q (ReplayFast.packedGroup 6 0x308a3e7c04d1b9d1d2e02687ce8e8701346ac46f1809a4a52319c04d0c651bae02692fe8dcf01347b040ff809a03fa370c04d10851b660268aa08c6b013431a464f809a45e209bc04d026d00e6026803880b3013402c42b9809a0ae22b6c04d0fe9152e026902a801301340044543809a3eda2a0c04d0e9513e602686f0840f013410342018332138489141fb99ea33ac21b8c968087029c0218fe282931484100864e809b07ec0268415172607ec026842d0856448491e8af4809b07ec0a483f91756148c1fa817d009913de2a587c8809b2c7c02692cd18c647ac9058c6b0e2e2f2a196c62905990816285858484033e143f941f38c420c545f38743263505260a482010dce07cc27b856d008a40cc2988231065a150c026820509f20fcc2c190790a8113de0a4903a83e7052410081f3030e29fc5d284f702b613922a1c14916f515064388b99261627b2209c3450ffd05260a4825b04e22bbc0fd8bab0a4600d4553854108262edc25091fd0771104e02691eb259a2e7a0fdd1f5170d05262a186d908261bac5778bab203e01340f981fb061a28c40a481cd15be2fec4528ab68a871b64558901f0a851b6655886e10db2252a209cab10dc21b64209894b80822a7c4a54a6f85423fd2209cab108262b2421c8a9888272ac45378af50826108462e44139562407c209854394fe2e9437086d903e607ec27b8542882713dc27c8a9f0ebe005428a8412914b09840d588a494df1bac5778a6f0dd62eac5778af909ee2b540908487173d2b563fc87970e6600d40268a7f174a13dc56a4af9806a013453f8ba509ee04a424b87f90f2e1ccc56ad24d029d11fe094847e959b187c5754ab1a03e40fc53f922f17492a7e186919a8dd70fbc375494b8d7629fc9148ba48f73014c23f46eb8dd6407c17f830d16062e1c5db8b770e2f14a482447098a22197a375c1f30a6208c4020901f03f6073437580171f1a3fdc37082010dce0d44197870905ca0da41518b87176210e456a470994fe2e9437084f70a2218c42c2904109cd1bae10285310462004c7c686eb0db242ec36182a3266a412a11dc71700a9013611d8ab1009a47ac9058bda809b013411d8b76809b2ac44a582e90dc207ec27b84f90e120da402682710a623fdc1188015002e010417292250a2a2be461a841308423182026c70915620ba402680b50f720124585930e8f732bbc01887b91756252c80f8a9f18f22dc45668c35204e0ed409482170132150484f87f88f73252c174826f1aba3fdc8e28c350872322a026cab1129601346ae8bb6809b1b840fd870906d22ac4174804d00924c3c3dc91d51617419c15447b994fe2e943dc8af8809b2eac026894b203e0ba454f8c7915f22dc45668c35204e0ed402091bf0ff215cc645878d169e3e0c575826122c2187418982e0953f252c29d83028e132ac44a5901f05d22c2c5978bb70c62357429d8149153e2b544a58d5d04b60ba455381491756013457792270a822e4c04d83b3006208d410286eb058208543188b9f02521c247c7916106260b8c010931124a12a7e10a8aef1756489c7fb8231153e005c1718313154e2e7c56a8b930a822d041da812918792cbe5588bb705d22c4631891b6961701044a582e90dd6081415082331fea142413282c1034d2ac655882fd17012ac65b3894b92962dea11dc2e904760bc44a582f316162ac45bd4b0b96662cd42b64ab194fe2e94577817f23660fbc1f98b2f162210ac58f423b858608644a582e90dc207ec585812705ea2f7c1b38c1323d635746028ab10c5200b459f8bab02923574558805104c2013453f8ba523d630141da875f2366145460780750e322bac11d8b56967f29fc5d2853b028207cc0fd84f704e208c402091ca966b01e45fa4b0b9616252c0bf8bde9297252c8278b3516ee41542988c0a966b0bac5c0494ba09e0ba459f823517fa415482f82ef05f20cc402286e704020cb459a86e103f6252c5dd505f8662413c1749055008a2ff43738201167e08d41968b350dc207ec60982eb17b6252e098915906d20a1401383e512954156198820105d2413c59a81f3030d2ff61988201209e14c41748b3503e62ff259fc2e9209e415417d82f9161640cc59f505d8026095282ad04f05d22d3c81990551665413e57782fb209e415617b8c12a09f2bbc17682f705d214ec32f86311775412617a920ea06714c41348fe8a05b0cf47d74a9fa05a00d40178a9ea05b2c440168ab6a03f01e42b6414b806a052a809c2f525d93f2e1ef855e98cf0d1490b4ae79f96295256dc5150a16172a53fcadb172610745c38a7f15b62e4c212841707d644e45734a7f94fe2b6e8908ada986314d42e5454180a2014c2a04b2580262c9256dc4f709f23f4c6188c67085e10ec56d4c6798622bd421883eb18cd30c68098c3108762b7a809c435086e2bd2805c32d065e0d2c17250038e0244d27fec23f2456088411187ab17823be20a8c45b02a13f2e22f8a6890eb1c042e188750c2d01e629880789f93188429286a10b1e19443f88749023e00327c4d1ab04c63e227bdc1a30d2a44341b38f311f661ec27bcc16b065d3d8e21d8e649ea3178c23290dc92970804102806880cb01944a54f43817a3f22798c0b10b460a3a78ec20f207a0732782c0f7004d3c0e0cc84e125b930ce44682871866146a5f2c20f03ea) (ReplayFast.packedGroup 6 0x10568238dc920b22a8202dd1792002105200fd0850c96007c047827508d6084c325861520f2447c08c805b0a6e03a41088ff28af315e427c51238e0208d4163912280b708d4163805b226e018a325c46b0c9542162c1801e8c97421400f808f0c9542161a7801fa10a007c48c48b592e222d44b548c19182494c4c651ef896613928f6c61b0426018c58f82549e1708d41638213226e3c2a8c2c7010d7d42168c2825b210947ae02283050455475e89c83faa30b024412d846b2309472e1a18ce71315466e057840ca31b15f428d518b8186032401351858c2a40fc08c420b84160eb28c0c37f12f5432637591b69bef35bc1fd4ce7867e0d144f74aaf86e22aba45ac38b1169057e0ab815f004d23061c28383118132be6578ce704ba37da657c26304be32ba784c6fd074d25e60ae8155004d25d64ba898b067225e2775c15d0e993a8e11a82530a970b1c2a5401f852a007c864853708d625a26dbceeb1b6e3c2438b8ea2a2fb284c1bd88eaa2f33c7c8008d5a899307e426448d383ea02cc55c48cba226232c1c488d2a2af0dec465436186c204e417348c986de0e1c4644a598d2a46623aec1a114b1039e073875c8a1b143473f51558862105c2148d54a2a30b3c7c44fe787f640240758fe6a29f1bac32c50b3a1663b6c2168d42866b0e84103416d85a205b2032c33500c9432623590c90c2922c601f80fe914f22c4453833b1155414e829821125dd2b2e1308acaa0bb08b4115850720b944ce28385110cb1432614a801f210b427c8644f0b963e4212479c0a709761032049d1330126237c1be88f29ddb0a6468e4df580a601446fa4ea58746146c778863524e136e67858eed1b721c5c752514d845a08ac2848015081d419e205840d0a120054117406580ca27bc1a2914ca023394c66082611bc53d66958905496cf37fc72182991c6523a66918e43053a38ca14dcf5905364042108c21320ce414a049c36f071223a200fd0f7251646fc29b846b0126356489b911f00820a545b385830422007c6159296a26b3a3c71f86731d2544ce1c3839306f6286a891c24714f544865a88299175911a6699829d1d2908466ea84690422428a59fc393167d444e1c0838d071e23ca53dc5b90b7e2afc7db4a2994f6297c51487a7137903e638080f8803f1c0400f861889df1c042df84eea1f7148c28f8e64a1ef024c49a50f1a56e23b2690cd2121c238ba876cef10655439e77890d2a1c714ac2e750db87f22cd286cc5a50a354326235927480fb01f4864509f8a623f5284ec6fb0cf1420e0538456a0d7028c67a506982e64152833c15d189535ce0898575807e15d22a1c3a109f2150c6b94ed58dba419a6a0cd411daa109476d4415882a3592833c5a51de1418634a909ca0bf1c0430950558de20362827c6eb22c541263199020a077276c3228a46a05707c4101811490af1b4c42b502780c6094280fc211039d3f2e3d8813a984701143928c228227044c08682069f6f3bc427c4f8f874a13e41608ef10ab6095a7c4c34b21a53df62a582569ec313e42a58ef104ad3cf624e8aa09b932a8425090469ae71a3c28d4bab9756291a689c6731f11344624b84a11ae5343e09b90209a13342468984951a1d285e50b8dc89a173424688841f1a153bc6336866b0a35167e2cf84f89baf128424f8f2e9ba719bc27c4dcf97720af26e3ca95027d370609f883a834f069c2848fd49b7f14dc2e74d5d83de07f459781869ab307c4101811c9aa31b6c376861299ff41ac0a746858b9e1a1428d4cf582e605ec103423d8ce6148411e4c8b946222942e74c879f962afa63cc66f114930ee6268c3a98d70fcc08c4c639ebe359a630c0af1fc531761d883b31de128be3808cfd0c251b0623683df0d812176517885c97b72f6c6a84325846a0b1c31a83251462146a61ec2e7062130d62838ff298470ffc2724c138392070c103488f911e0e241c38900945f0e24517488f947e0e4c475485d90ba0e4c4474c0fa12e11b2601cc03070e0e244594c0585aa009a5ddc5bf0e0219dc3568bba97fb2a4c4a54bfb8d661baa5fac45708d92f9e375851a959701442a38aca92a717c44a94bdf82ea06041034bdb8ce6354a500ca0106d12f2e37880d49777152c28d4bb78ba2081a5d8c69f0d4a395a5d5c33713fd2e960d084c6973f02cc0134b998d1a130a5c9c6d50dca185a264c6e309912e1e1d883b51cd52e0631a82e296f7187c3a84b778d1a13220cfc19f16e3066c0134af9807e05c40bc86f115f2034c0df805896cf1b848be4b5b8446086c2e74b579e7a2d3e9658e79082a39920b6c16d027d2cfe1c389de822f308408b4b3583de439a599c3a302d6081a597c15502ba20ea58fc21301da081a348c4070d222d6c22b4b0b86964ac2581c289033e43c43614af98de200fc5e180d280c7018c02f820695eb14848eb4aef854248722b2c2630ac92b7e2908f7c95ab00ec81c4ac988b6264255bc52921051efe25087bf19fe0ee2558c0ff154f06fc1034aa195422a9c6e9849b1b7d2a9e24784911b8d2a866e08dd695331a2c35e4925815a081a3d8c40f081a167c263463b83460da41b38f5f0c761ec2032c335124a27bc19d8928809b01340324677809a19da54ac04d261129fe02691ec9463013490d494b809a4b4a452c04d2591210e0268c868feb013454a47f3809a))) (q (q (ReplayFast.packedGroup 6 0x3e7a6a2c02f00e1345e29d8fd49927351464982611a2d3ed609a82e69e173c2c8314f2f808a08ba78bc13906d13b3e09a82e48fab1f548598ece96e3118443c48e58c4a113a1b3c36506ce0a245b848078e462394403856911e135b647d8a3b06e228826b1d2c1075a293e9208a809433273c1b989f091e323c450c837f149d22b69548b7106c50ef61de88ad13a9172628a85c89507358c4808a3f06fe284a1bcca1506f22922403c72311ca15a43ff4571900e15c45414a5d88c229726b1c90107160dc45114a8fa4b2222a541ca8f1e5e10cc6ad46118c223ed494c405b80b635b46b18f1694c32a0c450845f14c149ee5358a690ad22552416c82d11f549d60d0919aa12727fc5218a41073628527a4c8bd031a25fa79dc45b13c138767a48e1d1e763fe475a50858b36146c1e8840a930b26141c588ba91e31ffc4784d63886e358a840c1f52125114e229906295432a847204fb78342132a7b7cb8315fe2ecc3df8b749dab1b9476a474b85ca17c43a54d3f9b1a395c17a8e209a1700d48404135826a4212550c5f91c8528066c68e471cae1efc7104415882a2a8424f8a00836f3dbc0db8fb7083a34fa50bcd0b142e109c21c8dbc8817166c205527189da3d8a6cbcd8f091e365a19ac139026a0cd417051558b3610427b1d1551a4e3d8c7305155a2aa10d421b8d34a2ab3a44884c4391a6141ce7af83bba2120eea415d073105645522cfc5f10dd5166e2cd859ea4cb142490452619b3212cc62f52539b2239bc17e8e48a4a312cc24351c3a38600d40198d049e2f355c2128f16a49f27b498588789a5735dc952441ba49e34ac20d8d349a5710cc20c8d2aa49f34b473884271d05106e20d8e789f6f3dbc69e482ba0e620ac24e8f549b970e8c7db4b9f8ba22e7a6b5ceff1ad606ac6e54c63a2e6318a917d3231911442691791091a6949367af82a8a45f107c9174dad8df636b291ec3f512ad48d625c84f8a45f109c693522b89c20752354d22b1cc63a5c6cd86a91c5943c614190f0a02f425c80b92f4816302c4154522b84be377c6f28d7d0d5237ca914cd95093e3a12913cc89264647e2912ce571b1a12847235223a042317a102c511040948867228d8b094238d290dd20f242e097c96d52179afa379424b8deaa41f38d46c584971c79473e09e91cf050a009a480c8e112020dcc475520b83e207322e4c50b0b912aee4ae8abb129947de3128454a3af2f0416051c39a4e00c46c751799a5a36540d5911aa2ab3cd424f8f2ca23739747138e850f7e3652889c4ed1b3143de2839328a1e3093428d50bd9de2352a855c34522e9302628a8c08a14335bc84dc55d102141667338e7b084234da809c66b0cda34048c8500b9c72348c2108e349ffb164423b41f385f607ca1a4c3491ff93f260b5900a91930bcc7e44519892e14621dbc45b076d1d0e107874280b7116402d48b7919222da460d113118123261c088c895eb00d457a49538c0a254a3dfc0350f7d0d4e37e83528d5312843544ef78a123bda7c5c4a1202533de0228cf69b9341645bc468f8d1e372258fc2a11f151a46150911a834f0a840d345e78bce1a42581c0f116052c2e1d28b1e909b05ac585436182d22132046c63906c1020e0468083004d411e2df85b90a35152e11a854a8f0b12643c24fa98df6426a3a0c2610e813c2e2298d6e98cf3f8c51249358b823404570855e8f634a64512446ba08e135c48543919b320ad682388fa81f3319c4fe833d147901ee49a8391070a0e2c467401f88d603e40b5801f23861ec415a807b003a3c2c2dd85c1054a3bc4855832f1ade42ec04891d69e1703e40b587b1056a18545c990d3065e154c0c28f0a9e7b10d473f4f2b95720caa78fcbc3222d35b66b6805ba2aa016a3d8c46b0f6133de18292490a1608c2500c4931e7a3caa3d8cf1f0c2a007c03d80f9004204e48e1816b04260fbc1d1876f019a04f416e857d15c2400c27687b116ad255e4ab8d35214234b24abc9571cba10e47414957886610b47324943803609521c8c9db072223b249ac90b14920e0c4f848ad947e0e4447548aba04a132a15ac0f90746007c0b58213011e0d340c3928b0b76170477890e7167a22b40988247172e01ec68082b50c1e18d2410cfa90b6d1f5685988ab086234f207cc0f92516007c15390f701f108de4ab87d5128503e600f8821046e032c2e1846b217a03e41184821926a0fe400f8cf7046f2804235823700ca007c8e180c51042084c1fc807d223e084276bc41f1dad2806235801f2386208415080cd046e15dc1fc91371c6628042aa50d99f8e2d5a3aec75d040d421609c8206a0b30b1c12e8aa29b930b5c1b2493d975a10e456848e381d6084246dc8f1067a235a454cde304be394a391c8a90e4522ae8598ed0846f007c11b85c3251622aa340c8db0d02276c1bb8a148d031a041c189ce91b723b434088e2915708dc6e4801e915324f41c5837112811c8e45988a9115508de78f928b1042007c8e1818502fe0d4415090ab05fe05dc2b080cd08d644dc03d84ed25e6155472890f1208e236c45788c5046e1c8a410cf1f1041411e26c84dd14d93c7e00f82a7238512c625889ca9adb3cec78f84211ad520a64148d6c973318cc5cc500195c243626e4c35108d621d267bc5c31041325e67b8c97083e327267bc439084233da325c0ad0525) (ReplayFast.packedGroup 6 0x7145e545718392070c53f443b8ba233d2209ccb720ae374424a8dc287fb1a3426542978ae20a5c20982750ffe10ec14b84130ffe15c413a88a702b20ff42e0823091b7256449589ee914f104c14b885da5763c72209c5710826217413a92ee90bb0a5c78e84130ae2236a209c413052e15c40ad8f1d114e16fc42e48a7882615c45174337883e36c424b8ef486670cdc4e283410666281a42ec2751fa9104e2098297114e2172209c29710ba05642098ea711ba083c7b881d31ed617441ef806891bb21742b8829702b2007c0df8d5101a9236e13a8ff490bb0a5c81b8413852e104c42e88a782b6469a42ec41310ba0a5c39e820f166a42e42b88b5d2426343c13a8c5f046d217639e8297041e2cd420981a50ae22d747208e351b16148c28c8d0f1c791fae3f58a62882715c413a84128c2318446844337938a27f419b8a3c8c2334446a68d608a87054c0ac81c1107633d2209c413052e3c74220c15b25dd104e14b820f039640a485c8167082601942718ea708ca21747ea8d170a1630f2209c29703962cd475384590ae2007c6558f931c8638d4232841f08810ce619c88a6846f03e411b42978826236c2df85b91626150c2b88c0311ba104c46d85bf0b722c4c2e185430c2215c413a891321fe32342328f5f052d32363808857250213ba46ec41311b616fc2dc8b130a8615c446e8c0384ea019246ec57104ea104c380857111ba11947cc48dd8826236c2e184e50a8616fc2dc8b13122618442b8885d260243bc14bc297126d217688691311ebe217246dc57104ea236a21dc43b00c9236e2b884130a8628bc0329191218121760d1932305aa29622a1c57104ea104c308854310ba170c00f8d2310b3216448c485d8c2245bc1ef885d1db20aa242ec5710c2232322a1c571195510ee80990c08827150c2b88275082610ec42e85bb0b822c4c49b485d8876104c2b882752322430449b443b90ba11642a185710c22119471b861108752176209857104ea18448e090c1126e45ba209c5430ae209d43088c931b9232ac9548c03054616ec2e08b1300ca104c95e868f221a1b7436984e9126a421487f45438ae2184400f854304ea246476e84ed12aa4ab44b0454391ba21742b882750c22372464992a909da300c30786071856236c29b90b7229e41342a182cf21063b8414b92ce980710e465848dd90ba15c43088ddc90bb15c413a8611003e47048b790c110b9236e13a833912ea0b2a42ec91310ba32bc49b433991b60d1419c88dc887713b421d4b1f90da02f445e485d9806346442e46118c2215c413a903e8c2315c47ad86110ae22c7c3809318963f40f42b882750c22007c58f92a323220da486092c919561c8c7618ec69aa302846a84ea78ae21852308c01f01ae15c43088ea71eb7007c86680a1014635466a88cf49e5f028467a46118ae242cc3088ea78b8613b2308cea7014e13b438086111852184a753c01f164240f427684e50e02208c3448aab099515c61f985709d4b28344f789db0676271a6ddcb211eb5368643c888b0682227a4e2c9ef13aa0cec4e2491b92360bec1778da0923736ec1768ea6922f02a467a47ffa5861ffa488c91712360d044884d47930e268419d897699fb101c2724bab957e1aea2b8c5830ae128365d583330682283243ac70119fa185a3eacd251c9a04046604571a4d24b2c6a38ea500ca21d43ff85710546207c2bb8d010d1e104c3ea4571a4d24b2c6a38ea500ca1ffc43a84ed0ae1351e2988f2f24d23e344ab860b0c0a1cf478e8d430aee411c6a352cba2de49a684f903f05424a7c43a8ea50d8a4af49619269259324dc209c4131dc14b0e0ad92baa57b0da41b2830520793a96860866b0a9e34045c94b139de24302501c06516f11f562dd860b0a5618142bb84ed1d4a24dc3ea47ff82b63c72209c7ff08260cf446d8b1314054aee06780c725732a4c81449258152249295bce351a4610dc71f52af87e6255a956c4d71a6147ae2238206a3934c8c2715083891247ac20a50319cae395434f8e509dc3378c12e8cc09dbf02848414bb98b2e28922a1c5990a862ee271bc5c3195609d400f8e351a460a8c40f8421088137761ef8c8d995609d42f98e35197e39046918e370a4600ac7bb80bf12310ff68068c8d04ea1854232845923223544655801f0d22207c8e483fd014e103c2b684409937072c8664c8d87e649a214bcc8d195e0a5c64d494d8dba352a220c86912be24844a68945255611044294d478b9e165c276805a91a707f44694c9b9936098c12e8ddc9a8718d43758310887710ec6a1843708723b826a1cd47086a350a76ec0bf0182218276ccedd1dbe11947af4ed783aa2fc42244ed3a2ee443496b4ecd8a1608ca508c37d07122842764cecd1d9210d476b4ed18dba157a766ced31dc2107476c4c05a06230141b24ec99da2108c7664d3d8de2034a21dced31da210ec69e4c6d8dd631b2761cec3086a3b22954ccc304ba379294fc0412119208629388210785492e0d2814a936323144d88371136923c692588688fff1ffc4784975808a3162489c97512254a6e06080bf10bd4a5e20e8e78a52b072c06b528f87c22fd2946c26308d1472e67391cb12d54a2e22a80f72175496636c851a90b3030405f88588a873bc42a150b3803e035a68cc0bf1927324c646cc8d04c6097468c4f9f8aa6)) (q (ReplayFast.packedGroup 6 0x2fd26dace311d1a383c7fc8e7a9b67239422d4db19a4a10b47234a3394660d4223fc49f08fd2986530924e82a306140a84daf87420b7a6bace631b363a5c38b8e2c94fb0ef465848159572136c22844d39642136a1dbc4d314f905461db81511aea20526a9c1af036234321dbc2a702a231ac1db81511aea01e415381d50d621adc6a94dad802642326a9c52b200e497c2a786d910aa482a22bce7311250ede6ba8d530d160e840a8852b0b4e401c92f85510a9e1b6486388a50d663d9c03c82a705463664165901b221a07dc4a48457076d354e6ba81511aa614ac7df9007040a0d442a791a31f9136a61f98a0a9aa70c34153815100f235d4295900724be153c1f98a0b114a354c5ca4da7a52647e26bac27102a1342668489e29ac320ec15d4d519bd23a041308cc895eb2bd46d98f0105ea3a7a268c8951142134444d4d4d9a9a3a4c6da82f31b51353674982fd05ea3a82695c9ef1352233c4f68dad10f132c66928e470842392a42fc85f1ddd192e0e990190c95320e72f8e6709223982229c45307f5317684b8c8925e930f696c849325c10546151815096ef229487f4b0b99063c7c2764885991233b20a8c2a702a120b635686b30caa2232301c59f0cbd133e6848cb684a3133c4164151910a094474d8c4d20560cc40bf818304360d2c86a8b0b0ede409c18682ff1cea0d8c86a80e90b4e3f8c3018d5102a1180e87f8e571c8e36342508602910b31741288e9b189a40ac0bf8183161622143b784ed0b4e34ac6048b77090a105461e4c5d84a2046474d8c4d2056119c62e875f0d662c2c2cf4c5d84a23134442817f04a2313480d85bd21aa482487f84e507fe20746a64b778a6e29348e684ed16ed28ce77888fc84a3094418682510a6646cc32f862f1ff605fc0ea8a3325b21a043e84a339ada32c2510d1e307f525468508a20865f127424d895084a30cbc12888ef05fe0c2c62e8537146531768bc8c5d18be36646a9922b090e00842c38a249aa731746cc84e524c2289262ec89508c229a2128c32f061614dc12892b3239a33b44498af789da43fa128c32f061611b484b843d07be089c17f821b0b7a41441288d9915ee3174449908100d217444424c5d9b3213949308c5d1aa324fc82c91a5253a128466182611bc92bde35b86b10a960d2c12942518d2e10f41748af71ada224c84081830696445c3a38f6d04a201a257bce571ca633047108e490c42014c57b4d1984ca3f7257acaf51b4e0bf475c4af585e20bcc6e64a219012144440847ef877a12c431b841488ff126c6d7432f8a6e05fc197881d08fe28cc23f853707be171c8e6846d0bce138c87f447f98be278c23f889514421f5223fcc5f07be2e1c9298a212386395c6c68d251ca633047008e471c9e2bd4029847e865f14dc3f7832f14674734512432f8fde0fec0bf90510b7a14dc197821d04ca35446a681a508b6446a197c35102ee3bc4197909b14651fbe0bf85370fde171c8e692b30f3633b444984ed09620b2c50047ef88da425c22c817f0b4e0cc42de90510fde1ac435b8d189a23469417e905898bb31746884d198a6e346410e82651aa305dc0c188250e8e35363408d3f1cae363472384a113c53466118835100263bc46e592c511f91fbe0ea82cb1b32278c3f78a009a23395c7298cc11c0238846f18e491c9614846fa82170c42151c7fe48c3982a230a676d15f08d9282e50590a71cfd282e5058d27085234b2658cd251c8e10dc7284c759942330c65e87bf19a5299e4148b7c94a70aec0fb81fd1b8128e600c889383ee07bc0e6478b94a6224c51c878b14cd18f615e880905761b9436f883b026218f2610c83b0d85303e61090d494bb02ac7f1489da12e2274109846c913b37f46074829874212c62588c75237a20a2128cd6f04a2378402f8456896346f42588c7488bf117c51a445b94ba224422d889c94c32984322917488ff11fc3c64ab981e63c12519d04b1bed04d609a87f2942727b465889a883231b540c849b38cce2cda4d7d1ed11fb3de41a848d1a0ca43aa446c54b1119225e25291ea911313b4641888582fe445a3f7c9af11a2176c3f7485f9df6354a0e3c1c70382081a3f7c85f0fde0e0c1bb8a128f4f28e44d98a130f4e28ca3f7c8fd11d608343f7485f9112217c1b888848717222444b838b10bd180e30184e5221a05424d3d283178123e643b89d5134e27941068cb091eb27bc4668877134e36b44f246398c7245da461cab9065d0ede46188eb11fa23d41db88f8991b3d4c64648b39d56385c7928ff91e31135e26c84d71165323679384911e6928fe7aa8f2d092a3d3a0cec19d1e0d288e9638ced092233ca212c425086e3b921b6d2e9147e0db45114a1994320de61bc838506da28aa510ca3b191a0db48888a20943328644ed4637a21a471c31b4d0989b2233a31bc36506c618dc7a24cb79bb236d2658c5db0fdd32be2b485fc99273cb46ba84211e7d24162b48fc4899f133c26c89049217242c2688904987b30f451d4151947635b4534815114a9323651d838311f530f653489b714ca0edc52a4c03899e27aa40ed1c7221a20725b8d10d22b9298e05e8104866b0cd4171475d8b2e111c3ae4a3d9292281e272805a93fb2dc44f649599f4a31da488d1cb122124ae16791510dba0d9246ec235058e07240e180630ae1229e5e190288d1b) (ReplayFast.packedGroup 6 0x5fc267c88903a9074e1f5815d08ca181c30780950b0616ec2e0827505460a9c4a881d3103613b43f784cf09122dc420a825106663b1a267c4ed0fde246c26789e283a709d44a88235058e0a9c151821d02f605cc0e984ed01fe297487f41d38c7a074c7b690fe8c7b179c11a82c7038e297431e900b13de4a74339905892a3439c123832492773a1c24a8e92925f412420a82b51ca106b66a081ad067124a61fd8d6f052d249e493892f06e624a249bc1d51ed6055c5cf469587461a5248ec5b91775171e12f85c689a7477c26948c99ebe3b4a2cec29911910e061c0891c856f167415b473584121cd223bc3b108ed1a563808a7a8c771a5431d490f807e2ac243ec2f510f9242e1d89336915322a471941a383462962277c4ef0c2923e68928a3a91c3323474745c98b924b443818dd28f43242c47d4367839a3d0478e81950f410b5e16b836683d303940f448df95ce2252469c88f130919861b788e0871f0b041c6cdcf03ee408a1bac38d116e0dd446f438187020dd41c78a1a8c730b8c78b82e0835b06b46b545e78262198431c82de8997288413a429f89ba3424728419d92ca243a0aec29f033a057429b8cfb207e2ee42e5429f833a05744ba846d07be0fac0ce85cd02ba43dc56d853715ae40fc2e5925b002e165c8108ced0bce224c27290fe82bb0a7c0ce809502ba132c0ad923101ae2ee493e44cb869e173487b8adb062240f429b927d23ea12248078abf0b2e132c46980d7140d234e78e884d0849057623688f902ba055455c88d291f302541a78b3511a714dc93e925b0b2e33b2195c8d306551d1e62e9323202d10965e380d722220b9a14fc19d234e067485b8747033a2b6c2d384250a6e08cc987801724460a7a212c09515b61734212834d0a6e172c80788f90f361a0469f442595b6173459a903d0a6e08cc2e5925b201e005c2cb901b19da0b9421248f985c60b8409c901a91eb22dc4e5915712d50a7e466896d10ee27944ea929b04121bfc1c3829e856f0adc8d84747a37e1d1a1cdc39b113b300c4f1439b93c6273c4f589e90736271a3dec34d21711d1e0ce91a70e8d1e2e924866102d6252a3a3c19d216e445c56d81f90b9a075435b80951e3a0d3429b85cb24b6322c287866e8577122c1728c5f12fa28020cec9d70576067410787ff02b600ec04082a70e8d171e3398ade8aaf02043a342bb93ae0aea248c7bd1c990aee2ab8c09033a0a542d38537054e0a8c2e391cd256616548bb881b02a649248108c7709c63dac15d8ced08b62fd4248463d90ca32c417c9058801308d416380088a870e942a145c59e9a1e322abc9d70b8a06742ab82a705461e2c40d804523ea18f240dc20f10ba410c7a087a181161d2e04080268aaf06742e285bd0e9627f415382a322221e2c42e91f30aae439c50688648f1702548e2474ba3ea06741519111054e17142de85a70f161e8404a8f1d0402155c873874b099a300c4e292b68f4306743c5821d0546444415385bd012a3c740a981730aae3a7423683f3157209d411a82c7038e33d49398f6d19d91e2e8e291f310b91d2e75288f91386284c10688788aaf054c0ac820f2492456441c83a3032a074c59986b701e61d2a26bc4d7056910963d08af4833b275c0ce85370546155c7fb91c523e6109426e893a884b425c44e846d0849155e15385370aae47348fa8af68aaf206c11382a7033a275c2de8697062214dc8fa84890f16317c11b83a31de22c4c85a8ad70aae229416588fa9157406c173489da0960814404481b854e14dc40d91cd24622bda40dd231060a16f41538537033a275c0b9817b21ce1d745bc8d231c6a10dc805916f1c7e225c236475d8ba624da366c25d0d9910964a883fa85774acc8e68ced0f410676151842513ae0aec10d84dd0746275c918817b1b76206c10f821d01fe1c940b081f7004204c440790d321ce0d8c36e85bd0b2e12c445584ed14fa09440ce44258546086c4eb82bb25e227bc2d3821f043a109447a874d1b32317c27684890b7a439a212c21d054e087c9188d0902c204c4097904d21ce0d8c81985bd0b2e13b425884251c7d0aee10d89d70b4e02543ae8b35054e0a8c8fa82bb1a56137642d84dc8577025444e82bb0482425c134824320111d7604a821b13ae206c9188dbb02e605ec10f82a3043a0584098812f06c618f4511846d07e609d411a825925220b1c526855b114a1d72511c6810faa21c4719493b8b4e34aa3aec75d21fd18f644e90970c7a418c81983fa91ff11b422d8e3a91d7236447f833b11d50f56511893a84930f541248068934f05ac42fcef11949109642f8bdb0ce61094649491b923636aa443c04501fd21967198e4505e6387a42dc85b1b3e0bdc72b485b85f20bec6c6478b85d20c442448e331c8a348c6c58e352386495471e44dd9c66391417e8d8a895b269c36143b789ba0eda1adc35b10b6221c1b8886489233bfc7808ef31dfa1244256878a8bd70f442f5844e8167065405944c98a2213245cc4dd1a2ee49e26e6d09314752bd622d8af49b9309846be48ada45239fa1dec3bd0faa2252127c68f115a093c28d4dc3957218943d04d539d0a1a8c73f49d988b62e520d6cd530359275e8fa81509387272c4ec89c30736275a6e0cccd020234c238ac2410e292fd63d0845b1d0a389c7388e7d1c0e0bcc7fc43d987b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c460a88c08b93499c96f85c88cef25742d889608cb7399c7018e230b3a399231ec1fd027e2ae231ccd07254517be74891091cc117b67288e55086a391a16cd323221a0b6416d8f5f0345174e7238e55087234922e0c041046116f61308e968b770dbc1c489408aab10a473244d79dda357a268c6bb1da22eaa264ccb31982334c2ce8cbc898f41cc15444c399c210d466e446b99e233ac2138c9488bf1ae40ae43fd81ae07245e543d7847e454a1eacb3f119500a61fe853307ae00a402d83d487fb00a40ae438f9116117c522402980520e3c30383d707fa1c047a885bf00b63fcc119801518cd0e3e1eb802907fa1c047a885bf0b06016c30c838f098611ac8d38ff3046600547f186bd0ebe19dc26481d504a22e82261c26500510e3e01483fd0e020f5c7a885bf0b72016c8d986b11b9609948d38ff30466005400b8fe308fe0e3c83e84c31a2234fa261c39b1962138447a447f9b5e2e02235c6dd0dbe321c42b43fd82fe016c5ae83d722c600a429b8ff30466005c1a682e32042222431e841512a10f5e1a7802887234c142cb91e1081d0e3606b803f0d190ce624d848f1d190b2e8e18adb21ee172c81082570b2e0b2a014c029071a0ce41c8805b216e1ae432a90f718ae144a1eacadb0cbd0e360ae833980520ce4299838d0dca17943028ae10c6206141fd83d51ade23f21eac339071a016c2c985330cae173a1c6c3390052016c1ea838d0a662d7432d43d5867200a41ea87010caa18642bb904687ab0ce402d83b78a662d7432c4339830a016c01483390bc618141fd83b707ad0ce619c839100520e3638086190aee1a541a84339830a0e4419c85770c0a341c1f2817f207e0e4434a85bf0b721c04014805b18b20bfc0098015071a41f46338b3b2626224c4a49261112a20bc3ea433987221c040148338876f006c59287b0872300a402d8391207e18f21c8c0d709da282a19cc3fb00b618642f183d700362c9463341d380b61732014d03f0052074c02d8adb21ee057435c8c5721fd00a60e983f507e6119430385bf0b721c0402d8c59216e0bfc7f58013002a005c014830d1fc60ce487f82e90d2e1ac41c68ea3059641245c18ad108422e3a165cc5f059625521c6c3a51efa0e347c743398b7e16e438083a31de2322c87f42cb99624a7482c91a50a4207ec0d58c7517a20a961308dea83f7323c1308d1483a7016c2e6805b18b200542328fe321fe016c62c801500262c2a0d6c3af07623c32079c42103f5016e07985c305960e940e98533035a0a9432f8bfb0bde47d4236862f0d72234402d42a58b7a170c93e41ad83a603cc1c8853305960ce41d285c3035a197c0328bfb0bde23fa0d6c1d301e60e4429985bd05960ce42e186b9105a19542f6915323ae2024983846d08b607dc59782a525ba06b2165c1d301e60e4419c82cb012a1acc2e186b90a660a9c10d91f50cbe36a413a84cb046a11b4427844521fd0ce635986ad0b7a14cc8738b130c622232165c0f30722074c35c82a71fde075416583391c7e362c8fa88fb093a38d21c8c0f30b86275a12cc54b04b10e2e70f8e3305e2362a1adca83100e4b6a079c0f32432074a079c1d3071603cc2c1860b0c0a31b48fa83a507461d54127c3f9052d03ce0e980f30cb9016e153805a81e7086c0e9865d03a63fbc0e9838b23ea14cc32c90b50c5a474c89985bb07220fd40c083e7011640bc151903f06ce1a3c27684c3049e0edc1ad8a3d01e62cea1dbc8a925b22a0a1c8c297046a0b1c2998659226619dc49483fb05463f7c84c438b871619740e9438b861a074a1adc72311e23bfa14fd13323a60ff2127c3b70f41074e0e985c302b9074e0ae824f07f20fd442b83f103a616ec1518b5b207e089c0be81850102206c1888c0509da122420a82b515063942127c15d049e15dc68086050c1a074c2dd8b5b207e0a8c85a868f07de3e7c14b830b11124b9414f85550fa90a7e1ad89651129093e0e9815d0b762d6c81f82a3049e44348fa84e307160a7c434438b82ba16ec0e98b5b0546093c88684e30c6e47d481f838b053f4b94128829f08ca43ac87f438b89c647d42688e5125ca0e2c20a83d5147e0c2c13192b6859f38d46ff8e391c8a38f47718b7a849f093c0ae85bb03a62d6c16784ed072211ac8fa82b50aaa174c719830b08fe0cbc777446b8aaa39421c8c4ed09ae18e2167c1d302ba16ec5ad903f0c7a1ffa127c1d3044e0a8c0ae85bb0b823bc41c882cf049e230a1c8c1d302ba16ec5ad903f0b8211ac1c844c3898e2e9426180af15b2103a31cc7231ca10e4631c84ed23ea0e441658e511b32240231cc30b060a439a235c84d03a510ee23582b4877b225422e8a54853f370473f41d3a3ea074c0ae85c1215a074c21d829f02fe40fc1de443b83a605742e0860f0c0e0a7c0bf835107460a8c81f8231111218f400b87ef125d0a7e21d885d09da0a8c3f7829e8877074c8f942dd82a600220e9d1f5054e057404a81d305ba10ec1dec8890c7a36641de443b90ba0a8c15384ed0fde23ba16ec0950b060fec8e0817f02e6087413a91e520c6019c2ae82a3212e34042658819101e0b74079843b02c1074e0ae86070c1e160c1f583df03a60d340bf891b05460994533896b0c6a24d436e863892d713b43f784ed12a2259665b847f1cad254627689e3056a353248dc2a70c7b) (ReplayFast.packedGroup 6 0x6844798c2908921d4c381811c83430bfc06c8227010a119c1f9801f02a205fc10982c903421124381827b023b047420a927b1ae9068600f80d902a20fcc441817f012203f427284b70342012c62f84c885930364042801f02a20fcc44182ff044e05fc1988db71b720b2493d832f196d0b2604880fd09ca12dc0d0804b0591091e06c8077010a021c17f846707e6007c0a8817702fe084c72382d9021a044c150824708921c0c170827b8d861b7c1b2827a85c3047420a865a848f05fc00f80d902a2391c27284b718be196a042ca9f010a1072043c213010e0b6408680770b82142c68784670a123f1c06c82a102ee044c00f815107e6220c0bf82e1048e0a8425e8dd118be35b2170c01f01b205440c4817f0122084c03b85c10a16343c06c82a10196007c0a880fd09ca12f46e881a11d9e012c6dc82c9866e0b2216cc46701b206de00f8151098d021e00f80d902a205dc0bf808702260a8472381b7048f11243f741b7897a37443404087803e03640a880910426313408a82a901d2119c7af80d90122084c6fe801f02a204ec03b835108ce3d7c27284ed07fe0b64411848905261b5428789ae80ef47d404880d90426375403b807d01b606dc1238581217e03a488f8211010e2cd427f8725226e007c13484cb0cba46dc30185150d6a482426282e08d573ad476d82eb1c39132e048911f064e007c26587231d4a2192265cea51c75091e2659009048e09d20dbc0d9003e275c0db468f877e2d5a0dbc07704e247d4048821300fa42fc6ea819ba012143c079d20916ad01de06c82130436066c10e8077018a043445886f480ef03640cd821d0122303c09090d701d2086c87484ff0e4a31341f583df0426375412d829501fa1a3c61183ff1f9606dc12882a30d5601dc0798c9880ef01dc38c87490d66347c69c8d65248a353a359c02f075e108479c87b91c351aae7748eab05d622ca347c0d921ae084c6ea8a5d2499066e06c809102ee0f7c347819b172e11d613292a0833705dc3478113021a0364065801f07d605440bf82131baa00740cd8475026e49d4272825103124b646b6468f81b2007c1f5815104263754263468d9822128458445f19c763a0412f8de88b430c5449844c1888a02bc26088548b3f201c4708a828a1b011418280fe89cf366c6e48ca0897b12f4272441d861a2a7c3af853b0e12004c28a863104aa28ca13dc80710562a0a0face0b1d2e38b47318e951b3612842ce411d83f207dc2f840d981220362076cd8d1c9e125c72340d9842607d420e80d9023a447c13d40d981da04340fa8fd50a161424020841d0426441c5f080d91f8e408405183ff16661394128875d1c7d1076076821302ee10746ac804120a910760bb81f501da084c00f83f3008240fc68b905505171b6c37186bb0d1d07d6076821303ea0a2c08e911f01d203ac59a821117ed0cd601f906883eb09c40fa42e184a21432145c3f303eb084c14582751baa418c0fa811d00fa447c1fd80e904224c3a0fac0ed0516010406c80a7014a084c13a8235058e41540b9816b03ea0fac0868dd505c2088c19a8307106a0d8c1ff84e504a2107496c8994883b0b2c71f92d911190cd6170804101b2029c1098235058e41540b581f517c2007c19a831109121acc1ff84e5089210544cc898f132e22ec4c988d30d550cd602080d9014e084c11a82c720aa05ac0fa8be1003e0c4424486b307fe317c2728449111e0b2a170c04101b2029c1098235058e41540b581f5243a3fcc283850b0dce343c58183ff09ba0e6a165ce511c8e1074725428b81da084c0bb834d069e010498791bf243a3fcc28385090a1637547f38213021a0cd45f0905501b23f1c81081f90db60e8437183ff09ca09441cd86bb0d1a301a076c0ed05c23a6c109811504f703ac074905281db084c08a80ed01d2313413d91b1051616845ff8213022a03b413d82e1225509ee0bf801f02320b841f98213022a03ac27382e904f633ec17f830d0b3e316429b85cd002e1a5c165459f853626547b183bb23de317a273c2e104260454626930f216e08ac11680170a12142c810920907fe139409d42e18426045407682e1236214242738213022a03ac0748e9b030e084488144e78426045417080ed2362142428a80e922da3cc414580ef189a0d3c9878233002e068c81084e51f950b86109811501de03ac07481191d3631341f582e1030e084402291a722061c94284920918463f2a170c11907d6084c08a80ef01da03a4815801f02fe0d341a782e10b9a2b6c87b85371fc619bc92d8b7685c304641f58c4d2056007c170875f0cba18bc2cf86b51f950b8662688c30912139c16f82e11197005c76644e789ce3f2a461cc4d06c60a6c3408d3f12dd1ece3d98f9a8be304dc2f848c18b66291245cc507201122d6057840e915708d416390b9207a1b9a260c4c1082117c668785f120911c262838708911b45f41c388ea89cf3dec80d84e68593391c1648cc08993196c16484c919a1213e441884f1e6a1494799484f8a3e148479b482d8db644ea1eac8c107a90b266a2802f0591206e02080d887ab0f5445a47b185f648323d0c4bb23350dde4bd8377117117162e287f88e2314a4388437586ea23d23aaced51f111c8e79d89ec8d67173456d900f11551ab6564899e8d2b1b8c35d468f87422df44038ba68d1b)) (q (ReplayFast.packedGroup 6 0xaa41bb8269058244bc19c444d81d2064c13582a909c2322410e877104d6064c1dac3f31acd0dde10d80e884d714b4074857b03260ddc41680c7019e06dc107809518862a4c32f912f089a18bc318916b083a009c1da826b0012090445543b5818e033c549841d004e03347e1809518860a54412846d08b609c41da889d1c9a38ec1758e26883b054c5eb43b5812a2a4c621820f206e229c48783f307ca017c1b088252402116c3558efe86ef03a40e581c30d6a031c067857b0a5a06dc10d826904e209cc577865f225e075c317863114a61cf42a0863d1526304a0c9c05b019a024463540e9876a033402d8193036e10740ad80e8832706dc1f783b5019e107423a852d018e0fcc3db925f0b0a0ddc1fc83e5206a064c0e881ef08aa436223ac82d03962a7c1fc873c88d71b54990441d876a06dc7e087b71f860fbc1ffc3f316ad0ed629883b48117083c045855687c3012c02d43b587f20ed48408893036e083c814894b20863d042c2904b040a153c4868fc9044e0d421e7c6b50d5e1b642c243b582b6423a1bbc6b50d5e1bac92c426d819e1d320dbd1f506ee1c0468390410afa15dc2c183b50a3648dc318908d253e42b40099081079e28cc13690bb036e44521e7d0ed04ae0a5a1dac5df07e6400a1bbcd072082160c7f743758d8a19020b6c66f090a05b20dac2710369064e0fb819312190ce6107864a866f1c2429d8be6865f369420f8da286530fcc13a42e199060ce449d42d9957233d216bcce119aa1a8467142cf89b22652165c3b515990b266c885191cd50ad629b903f237e010416482b5232e1664052868b0596467c06a42cb8482090c16b851a8593010429b82c91512173400f80d48593179493342b5808246fc29b9327178e4a14610428f8c1a3dd2145c5b90b7e217a13ec621024e33fa13dc59716c9094e19486310a35091e2c7827c842749bc42842118a26485450541dd8ac619320dbc609219106d61348273052d066e549819a834305640a980270ba2245a0cdc291051e20ec4a5413f85ea306208ec01f0051045e98780288227170c0a8410d83ee18f2085c3eb005103fe2108cc681fb082405e81b481e710441dd40ef9a6e10e473340eb8c8a29aa06dc5f91595032684080c90fe9036626681d48193420432740c5916e0dd41bb88f481871a8c5d88e98811f3a443508e92810b46044c6407d8a4a147c74b407799224384670404b810a01dc03e815b00960e8c9028a02810b023c02581ff058e08d403b807d02a602148c592a101860f846ac40c3811e012c163823504ea05fc03e4085811e021203ec091009601dc0fc9117019a01f405a81a51ab20fac11c8d171edd01f603b804b03f2445c06681ff034a4ccc1a780b523ea487411c8f6e8097012c048807701b2033406180c904262e6c4538c1d1eb203ac487404b809601f403b80d9019a427a03ec17702fe012c1f9809100ee036406680c30426007c2c0834f069a036c89b807d1baa042c8c58817018a172438184e316ae3dec25992991b8d03162708fd316ae254c06240d981b246ea074c205236d03661f9804b8122012a065c2651fe9021e8b591c8809701dc10980870196012a043c0770426012c0ad808517360362025c213009601dc5f281868097012c04380e920f203bc0758077019a47d445c896881d3012c08c40d9821a243a025c17f0095021603b8bef189a03a40758f1e80970fac042810d00ee119c043821307be05dc421894b1826064c0cc8fd10f9e462c02592a100ee033406180c901fa345c81f8fd50ae6105428e85090522132416540c595b643dc63c408780ee084c04380c524d6032e0ac81530ab2045c0b486e1019a15d2062c08700ee0f3c0228153018a303c0b4918a810f0d3c04380770426046403e8dd5019a47d461a9008818b01dc0a98159018a35cc60740c580ee0334607408782ee05fc1ef8077010a032408984750ba1021661d8077812201dc6ac8077058e08d404880d9003e0fcc042873d04ea40ac1538fef0515021603b83eb07e6036400f8151010e0214145408781b2007c1f5815102fe021c03b8b830dc61b6c10d86bf10521974603868d0569021e03b809103fe0b1c11a83df25420fcc1d180d9010e09d406580c50422280a065c091205601da043c4ed09ca01dc1f586db01b2007c0a88087010a208a043c01f07d60fcc0a8817f012207fc163823507be4a8437486ed0abe080c36d81f921ae02d45cb821f047204fc241875f175501de8fa808701b2047403b80f3019602440628c1d1526084c883807d042203fa08ec0f3237503fe7f4908f117103ce06c808700ee0244109801f07e60f7c23380f3018a032c0868a93183a03fc6258207254203fc14a82a705423fbc2868229023a11240cd8fc71fa612fc3cd859f1ca21f4415a419b8eaa1d74764411d89ca13b425d84b70eaa12b4129853f0eba07741674115992e11aa079c0f30122084c233808700ee313408a811d01d22cd402291f30e4a3f2a079c091010e03cc08ec213022a3a6c07488e281e7021c03b80910426313408a8b351fd249946114087a3ea021c048913701b205dc1098087003e054403b8207023a1edc079411d82ee084c10380eb0ede0364043801f02a202440cd408788ce0fcc00f80d902a205dc0bf80770426021404382ff048e06dc08681130542) (ReplayFast.packedGroup 6 0x11f68fa832f809600a20eec32f08720c2c0ee8d04865f0cbc23e80490a7a0f1a23ec30b1b1d0cbe0ee830b0b4e285c0ee830b065e106421383eb1a190cbe1858d9283bb47d423e830d0616367c355868b05fe0ba40ee82710a6217b419786ad0b1e0d543108525001a1f7498685f30b0a14fc3a88d928d5b360c20f8d8083bb11f4186830b1b3e1aac34582ff0b920cbc34686210d42149417486ad1b7a36047ce8355001a1d443ee87f103ba4c32356c41f1b2500363a4811f001917b61388fd8801b1884006447d861a0c2c6cf86ab05fe47d423e86ad0d661afc2f646c5809603522f6c2ff08fa1ab48fa830d0616367c35585ed18be16722f6d1f51b3e36046c284950bd91afe8ec851524211ace6cc859d1b0e10d46c046ad86160bfc6c445ed8bda362223ec2a10b4648bc23e44f7876213da355c30b1b191a2e185868b1b191a56328906f0ff11a2e185829d0d163414346c04b0d211a2e1858d8d053235fa342cce5053232d2325cca719c2340c3df8cf08193224c06446099f9a1dac59c42b38bb60aca301c6fb0f8117b62ce8d7e8ae71ab400f85728bd302ac55c840e8bcf04c427f924911922ae428c45c99cee107c7318e7708320fac74045c5824e188490145bb89c2471a2b6c2fd024e18847c045358406243a19ac203066914660ad878a86471b9419142b5854e0ad220ec1670839063e025818e835b0ecc0d640d1807e03440e28203154d122e01b8814871b0bec9194371850a0aa21acc09120550ca629a8b5882071bfc0814137a3b212cc28a8fe109162a1c09b43218122016a0dac1b50c290b8602991e7235509b6101803f039614620d9cb1915fd030e1f78296801300240d980d6811f40c4061808e83d710d494b41b382b61a440d9800917e246fc2e481cb089207140df930f040607ac10385ed06fa49b4190856c83d7002410181fd071906ce0be85c9038a06fc00491031fea080c54880631e5e2f0a023ce211cae0bbc719400982fe0024171821b1b75002600482e30436080c16e8af904ea03a432e40098bd20b8c10d8609054e02d40048e331caa395c1368e2105de011c0e584491ca22ec443d89f313be26ac23086ff1699011e01f82a105c6002413681eb1cae38cc71082ef1c02087c10d8609016a05040b081331c9e06cc24a80471c8d06ce4e6887713aa279446683590dfe4b9c10681b283d7086c0f5426d85c6086c1508131007e09b2004c2e304360a8401f8009026209b627f80c70bce192c301400985c6086c15081eb0cd20b8c10d82a7001227344ea837306e2279c46681cb0891002633482e3043e086c15082a70012383474c8e2f0d0a16ec1aa85c513a61a8c74840098cd20b8c10d82a1054e0a540048e0f1c620d5413684490d3217146da426d8962274c0e586a51d25002633482e3043e086c30482a10d4216ec258887b13a627cc0e5826d05c21184099817d0922002419445bb85c6086c1538449039616ea32dc46d16ad17a6171821b0cb511d62f484748cb736ec10181bf038a031c5e1804d06c10b8e0bf82e286c738b474a8e0b0b3a3a5a171c363060a00fc09882a119ee170428582e302c2192e01f80c722ee0b744a64363807e0d8c846815b0b93433410180a120d50d8e2e48fef0c120a841538203016a05cc0bd86f10c9619a432d81eb06c6326c22443638962249c16e904d00ca32aa0f5c1eb06c51a167458495008e3992334c86505d60be4718465b840600fc0ad85188c9733047198e531cae098c3398963128e21ac7b286ff169a2b3c4919097129d1826304817f040600fc57c865b0c960a5a32dcff70a7a3baa304c17f0c12193e101803f15f209d4325c2dd0a3118262c182a1007e42340ad81550c12154c5c6909923be42ea304c53102fe011c2e482968c0720e417245c984062be22e2c1332369080e5b78203016a08e416383a107462dd45be8b5106aa05fc5bc831513ed0f6602580d684071724025820302b63fda101c5c50dda080c99690cd07b24c5c4ec45c982fe0fc4163823507de09d22e2c6ed0db6171430c8613003e0b1c11a810b07d605f414b45c5858e08d41fc83ef02fe0a5a2ddcb212369167e16383a107462dd45be83151af624ca2cac8bf16f9160689c802883d70e840f581f7032e221a2bec53b18150e063348d9486fb0e041be89df12e20dbc4e9437d8d2e260c1be8389139515ee7118d8f05ea399a2bac0cf15250b261648e588ae721b422e89908adb065c2f38362856f113c15b84508ab3122473e45579e523cdc24c8dc48a9f165c6184541833e406a23fc5bb12290c8e36a832308fd14be35c8b5d242514762ca86848a33012c0bd81731a7901ce13080728a1b128455b44cb835622f219ac17b066913261348dad217508a611482270502203c87840db8202036a08ec11d02a1131e138908c898b12cc64444bf803e0fbc01444bd968e0d543a7877b072912ee74a8cd10b8a39b2256c46d0ada103a241cced16ad11d634390e4889b03342b8437797823ee219cc63106121e2a135c449038e3b1434a41b7841e1f3a0c9d23b20bd03a60748271032609ac22481b70396033c0638a9307f240a20dbc19304d611241548671247606dc19c88931d964a3c0c9826b08920aa433891f516ad0ce60c9826b08920aa433883f30a5e359a135c26b089a3dac0c981d901d2))) (q (q (ReplayFast.packedGroup 6 0x1dc16b812503ba0ba403981a900621a84292862105320d542c7813f001a1d8c3ee87f11efe16dc32682470ac6003c43e4031806247d40ee82d705d201dc310812500e61a841668e0280631a3401841a98352026a13ec6a10a4a127c0d7827c8353049416b80730d4201dc31081dd05d20b3204dd1f51cc501ce8fa82d700ee0774039809b027e1d9c3ca850c813701dc16b8621024a077417482cd06fe1efa039c47d061a00c403b82d703ba0c2c0d4813f0ece01cc6eb85570136161c0ee8003005a01dc093821908fa3c6c1d9871300a2014c6fc84eb1e29026e185830d08fa155c16b81dd1bae11f42c38f1b013e026a039c1dd05ae01dc01881a9027e047c23e830d109e049400182e900e506a6092807708fa0d5404dc68d1c3101ce02080b50c4200b4093872b0fe2053c32881a50726048c70c86ad0e16428a018c07705ae188409281dd000600b4093821908fa0c3417491f5109e00c40d481ab097a3ccc25a86b3029e3864395870700e63c541d880530a8a31a441b87c9087a100c7af8f1a80e7077409281ab000600b41748077024e053c396871b05ae1b84189847d01361ba47918df90202014403944b588fa00c417481dd00ee000c09282d723ea0c3442784bd0352049c1858dd70aae161c6b385571bae0f7c78a8f33035600b417484b5009622240a386410e5611b43838f208137077409281ab05ae000c0168077024e086423e82e90d661b840a78e1906261cbc8ee86e91e3637e41d9809b00a21c3a25ec1a90356049c2508d0a8353188401681271af2357c250868b1a160f0c16681a90f1a1a7486286f48063049416b86a108fa0c348fa884f00ee18840ee830b05d2130c01882cd1a3a135c25e859d06aa355424f86110e06356c0d291ee897b347426b856c80631a840d5829d16da00c425e8f8b093e385470b8587084e384a261c12505ae1a8423e830d23ea213c03b81dd06160ba426180310a4e49846444527a3ea11f41dd45038fba4c32261c12505ae11f418691f5109e01dc0ee800305d2130c2508d2689d70f7c37544c38d4200b42e24429a646414427442d788fa0c3474c91f503ba01dc093830d06160ba47338527086a3a4c16b84291a16317c5d9841f087239ec09b8d3688530c348fa8e67009604940ee81a5035634dc02080d3014e07a216bd1f5061a0b16733842b1d0907a620f8e7a824b0c3472b91f500ee077438b8e46822b110c7e3400380ee061423e81dd061a000c6818ce9022a32e41aa813f0ece1e5428691f519e1045623e8185000633a40ee82ff061a0c2c08a91f50c9504560d281ab02463272001c185198201dc0c2847d03ba0ba400181250c42149435082cd03d247d464a81ab053a00c425e849f196a33bc262811483d30ba40ee812500ee188435082cd000606140f481a5035e47d41628cee859b00d425086a2858b048c65a86850ada47bc67541e9824a1a8403b818503ba0ba43df91f50d1a32d434283550e0504960c2830d19a5048e02082a12305000e0c282ff061a0c2c27581250246000c64f843923ea33ca001c185061a077403b82e9058a07a409382cd0ece1cc414c858f00060532162c077030a0c341aa81e98d1a32ea091c30b061a0614092807703ba0ba429286a10062048a092d1f51945048e3508525061a061417f84eb00ee0774174859d0ca21fdc3ca850d024647d464a4123830a1a348fa8cb4806300c40d5827c80ef061423e81dd05fe0c34174812304e204940f482d707de38c466b8035094201dc351909f0a0613ac14a8821083e130c2f982c519b107a609183ef03d20bfc71142c58f6e47620f4c2ff061a38c40ee84a1005a049429283c30f261f840f487190d422c340d7842b05d20bfc1868e3103ba1284351861d024a048c1f98eb51d66484420f8eb083d3077409282ff061a38c417485250942052a092c47d05fe38ba091c2ff061a061423e81dd05d21c440918ec119c247d47578e310a4212843fc878d0f5a1e5c39987930fc2049475e802d208a0484810861d0d461a5c92584ec824b00b41624123a3ea0bfc18687190e2210a40c281dd05d2048c66f8ead005a012c09284391a7504965e98e310d42149402091ff014e034c0d2813717a23aea091c2ff061a1c643888429030a11f40ee82e9024601dc025804119ae00d45548e310d42149420f8cd9014e034c0d2813717a2336a091c2ff1c46012c38c82ff061a38c40ee84a1005a0ba429283c30f2e1ccc092878d0e0e10a487083df1c4a2dcc8ed82ff061a38c40ee84a1005a0f0c3cb87210f1a1c1c22c82e907be38940298c69208a052c6a28471024607a238cc2ff1c411c4621482ff08fa1c42261c4c319ad1c4671783eb1c5610d4711442985fe1c4423e84290e3247d4755842f1d511c6621a842b1d6910a675b8ebf23ea10a475747118e220bfc8fa8e228e230bfc1868e3103ba128423e8883006a0ba4286878d0f2e1e4c3d687330fc20b1471485870d1d0b160948dfb058a3eb47d14587a4a200842c347038eee04fa37ac11f027d1bae1328f0a8dd3099440646e79d0a040469b46e382521eca370c621210d1afe6ab81ab1dcd1ace0d58031024e18841aa8fed029d1ab62ce856d1e351aae31086a28217012c08546a38e220ee234ac1ab16f91a2e290868a83bb0c2c0ee847d1b391a2e351849b0d29) (ReplayFast.packedGroup 6 0x12c1fa861500b631620a8c0031795053e1898fb2823b06140184097801a3fda018c00304b6025c1158cab001a3fdc7ff825f0062047469991bf14de01042e08e9520222a7c284850b06c6172421a842b1f8e3f0c7478d51088e44347678a8705c90476018809704b608ac655800d1fee053c74a811d216d053e04b825b045632ac0068ff708723ffa018c09704b608ac655800d1fee3ffc130814f09ce47cc6f882c704b6053c2738097045632ac0068030829f025c12d822b195600347fb8fff04be1fe43c887df04c2053c15f81511a2a46fc5378ff51be240446ed82950d420bf42c786530ad24c320a8c14f057e025c12d822b195600347fb8fff04be1fe43cb873304c210e421084371be2379c6f685370b2e08c4808801516922ab40a8414f812e096c1158cab001a3fdc7ff825f0ff21e5c3998261005e14ec2e081fb054637ac09490110356053c17883031bbd0a8e04b822b022a32aa12fc097045632ac12f84e70942125c15f811502a1097e04b822b02fe32aa115c26304ba37ba0a8c2a51d110456317875e812f000c667825b195a097c655811519a62a7c02081fb001a44b47fb8cc30456334404b8151085a33243078607209d08ae667825b195a097c655811519a62a7c02081fb04b608aa08ac11505c2334208ac003199e0b5c2738115008207ec00b801504b632b412f8cab001a3fdc66184a1216e0544151901119660bf43598cbd064610b421084371992331c666860f0c0e48d2170cccf05ae139c08a804103f6096c656825f195608ae00682e0822b096c6568ccf04be32ac0068ff71986128410a82310456142429b8cd105c6323c1508cb30b1e10ac20f84351992331c66691d9022a332c662861f12150b8e12d8cad199e097c655800d046214dc66882e19fee4b5216bc25b195a333c12f8cab001a3fdc66191f319a200c4163c43903f500c601892ee857f334c2de8df2856f45cc79882b6855f178c8b9928a855b09a4825427d84e2044a123c07f030d08e62e18192840709046b040478cd2011a0ffce811c763a143d88d9483f33a042a28e688197003406541f1801a0c420d9c5e51e8d026604c82e0820714f47ae4003a3ea0b1c1d081f103f20e8c5c181ff00062de40d9823915a22dd41018b6f062a2bfc5a882ed02060b5c5d98b7d06aa27044fa821b12e644841c3838911aa27ec35c81d08207091c03581b315a22dbc5a882c700062de411c8b75062a07fc12f85610dda1b6c1d183a5012240fc13e8933123e219c3098355055a040c49c424783662b4410180030e7906ce0ff82c700062de412f8561046a07c40fc80b5048e09d40d98bb316623fbc0e6859e848f06cc5d9824717e22e0c05a809100b624f2123c2c700062de40d98bb316622dd418a82af016a07fc12f81f103f22bfc17681cd16fa091c2cf821b118d06ce5c1803300062de40ff8523058e08f42e38b750fb247445b4879503660f0a157c00316f207fc1638295057e2ecc157823d16d22dd215fc295016a000c5bc82c7074207c40fc83a316622fc45ba81cd16fa0b8c18a88d706de2352157c0b500062de40ff83a103e207e45d98673039a1652123c0b503e207e417f40039706000c0258b83048e0abc014893c855f02d410180d7243a08e40d28f6e848f012c12380290615091e1988a8b058e07fc2a38b830a4615841d783a10dda1b6c1cb83a5016a080c5b7823915fe2d445ba800d030a0a9c0938aa3175a184c5be805104c2163c1aa82f1062e272c3b489a510e6274431382af041a17dc8c992c083ff2e9c5be81ff058e0e841d182bf016a080c5b7823915fe2d445ba824705e20d545bc831513ea270410d8931068a27e215fc1ff170624f41ac805a83ff2df415f8ba7061a07fc0f88ad10406091c5288186861b2e0c210842d171e2a6c5ca42bf87420e9418580b5235a08e48908ba7058e0e841d1824716a22dd415f8b78861724f45c142ff839a22f4171c69515fd091e138824685af12840f942cd809621c215fc31506aa25ca13ec2c707420e8c12f85a0848f0e8c006835084171abc35a854a83bb1bfc10541258ce6098c6224113801a3e3204bcff7022642da03bc00d0cb901ce2e082a88063012c171400f801e00341388ff71cc9003e0068271253e34d421683f31d05003617f847d00060034732400385ae04940ee8003005a01dc17484a10a522f62006c07705ae188409281dd05d21a8417f82cd00ee04940ee82d700e61fdc39882e9006209c4298800d0be6003c001802d024e0fcc04b81a90d7e051a0d4c4331a4d025e7ec8e0280e70ba40ee8077024a0b5c01882710a6200342f9800f00061494350802d04fa1584310812704320cc458686510c9a128437d91f50b0a1edc825853f0aa206a418583f3012e01cc2c485f50bb2153423b8f0e812f14941ab858b10f901ce0d485250c42086412382bf0eca14142c6809700e50c2e1f98846812f014c10c8247057e1d9c1f68713079a46a404b843d0cca103c60d8bcc848f0e7463741a987620ecc039c1a91c21003e292829906aa163c09f87631efe091c00785850a7e21f2006c2d7024a01dc17480730532163c006850280e70ba40ee807705ae0494350862105fe0b3403942ff87de00c2039c0731c0506a67898f0d098a3c42039c0310bda11f417f83e507e6359c63192268063)) (q (ReplayFast.packedGroup 6 0x42c1e681df0012042c1e68111176a0f2c0008b27086a2cb21e6c091021600a40008bb509e22b746178c270d3e108c60f80a7079a1f0c26f81a50082034a1e6c707109204440cd83df182d0446088844d156904460858849176a044424d83ce82230444048810b088e2b0c1e68009164d0f360858849176a00d41f18c3f079a0fdc63d444d87ea2122223c849000210d4216c3f5158d044608581de812310b4088802901222a5a088c111109110b60858b85176a10b4223849b1745111e0178849176a10d41ef8c3f03363eac1dc442d80022eba1e5c447085a212421a83ca885b2124000842c888f066c7d5850c885b0f7c62343cb87be30fa088c1111549077e014800115e610d4576410b970a042c136810b10920fd44248bb5051e2cac0ef83df0795077e5da828f1656212421681df00062c8a0efc4a10a1a077c226878c885b2ed41478001088e1284216444d8e0e066c5604447965a107c58d442d909200045da83cd07e6172464243cb80022ed458a8c39188e12840ef841f186d0a3e01780351539077e27884b314c9042e5698029909200a41f58b848053042c1ef8029176a108401980010872316c62383cd0942126c5968c7f038b04cc928410b80020fcc21c8c8480532ed40198b2b000210e46394001976a07141f091f5021621240148001006610842198b2b189e165c882400189ea13cc574849516564c7c000802f0f5e2a5c7ca83e307962b8a014c1c515a62ed41f091f502162124294842d086610dc025859707ea0f7c14784f30052077c2598c7b187e2b0c6898bec886713d400f81e708ca02fc448442da3ea042c2108b9088173dd487185770e02411c30282be8217211c5da84f307e60f7c1fa8c2d182e2ad42908d1302162f8a201c60724b50ff629483b91fb61e3c2808f8487db0fd455a43cf87ea2b0a1e6c3b907673eac8ed41c5854e012c0e243a98936128459341c5838a173406b81df20ea010486841c5803e016c424801f0d1a035c5bf846509ea13c490a899114b641d488681c486ff012c0ae41e789ea007c232805b1321077e36784f103be079c363899d11361ea453c419b89ea13cc98a40598392070c02c837e815305640a9916b22221464054819a874b006c0d043739eda0c321b6c36d13aa27341b989e6874722ac14b42af841a42ba03fc08900fe05c2127c3e507de0abc12743a1a16a24ac6199150873b15840184387a59e0e1c33042b384fe1a2418841dd85663f3c0ee439798d2014c58e43938a96096428d8bc10b4904de6cf86731b35000e00181368713000c7da437f800611321b8c00312490cde0018336836f000c0db436f80060f3a1b2c0030959032600180c88343000c0d0436380060ff21afc0031a79071e00181c6826b000c09a435d8006225a1adc0030ae10d660018c1286af000c6a143238006412218ec00322a90c5e001859a8623000c205430d800633d2185c003204d0bfe001891c80c7000c03142f38006322a026c00300990b960018a9485c7000c53f42e1800628c216cc00311490b5e001884285ab000c3f942c780061bc215fc0030c650af600186d8854b000c31a4039800600e202cc00300b10a8e001881884ff000c27c42078006081a130c0031ec1097e0018d0e838b284450f836f146d033618484fe8127000c4928292810b024c45e8aaf0109018695d8297038a033406780c70ffe2a4c4538535104a018492341bb952606ea11bc2f105e6367a0e0c00302a605640e082d884571664025805b0b9d067e3c187810eda1dd41ae831c82f3016c86141718006083c5db41558e2a3be209cc5c32322000c2e187010af2184a08ec0030db2152c13a40ad87d6398a021c05b008500c601881850062096c01d811d22a6012c056903900b60fd42f8861508b502b601883f1006200ec08e8081027205541159153009602b440f819f07ea237c2f840ad827200c401d825b023a02040aa822b22a6012c2b580ad004e04f41fa921b0be2185446f40ad800602b40788bde82ab000c0b8817902aa25e44928d608273096c018808102721b94860919d023a17947fb9153009605f41fa822b0be20194244920f11bd04e612d80311f2e047415e82c114de09fc14081f711523c7c340411d80620fc4001811d04b600c40c0803b02ea31640258bcb0271067e2448c5e827348f4018411d8006067c08e80310076096c02582a304be00241158081046e06040ba86f114fe04e40134237a07e213c025800909ba0f9c040848b024204f462f89e30f5608dc71a90451b15097e12f804b00b607ea12fc003023a067c018803b04b606040be822b09ba097c8e282a906be016463291cf18be278a12fc031007604740cf817d0456012c16a808100b60dc401341fb855247e41dd419f8a76097c32c803107ce096c018804b007640e408e81fb0a7646745f5825f00b602040cf82a30be236cc8fc82a909b6098420e8f0325c50a8e1fa803084c3369c26982a8833f067c018825f0a7607ec08e804b0dba1b7c349851b0abe0f8c1e8845b0be1067e12d8031007646740cf83a884bf096c018811d17d622a401d9039233a3fbc0fd85150c5a18bc32a825f04c21e940cfc081033d09861ad820f2086075414992a70551097e01d81a706ca0d6c1079043083a1d2a115c6a91c8a38d46c587171c3d07ee018803b04b6) (ReplayFast.packedGroup 6 0x4c46b390f715b6469c29b8a38826301045e382b50d2220ec91d86c2822f13843389097110104462a1802900ae025442e410f89c200a402581b3021e03a409c8116821f138402b802900960444380914908da425c62e83e30d223c74572916b021d04460888057234e44a415a8f1c822f11b41ef8c5c8223012c01481b309c2015c2358c51228a0b94087c0470735042e2c1819280af015c014827108fa064a02bc10b23ea00a4132827102fe012c087845908da10f402b821f1f82112491d8111016a1a440e183df09a21bcc16b80dd069a444422484cd001a47d4014827104de05fc198825b009606940898c5f244a16ec0fa8c75022e21e4929857b07820e5a08bc2af1b99044e44a82af1475044615488931109015e025800d23ea043c014826508da454c085817f022248ec915889300ae0a6c7988cec80af00348fa817f01b2015a088d1f500960694020869121a23fcc5e3911120ea142c15d410f821600a4138826504de05fc12d804b021e0b1474c410f87f6043c72e8de9199200bc088850d1b29044602891fc821f116c1e98957169e05dc020844b02e1042e006804b13ae045a06cc48711961212066c3f1247902661dd83eb083502460ac817080530264014809125dd032685c816b006e0d8a04cc091005242dc107923b0132032444986c321020244014907706e20a44284822c819302440148ff4813302440148ff50052024404c829b12de1374089905d0062246204cc20f0191024604c809101d208e4025846d00b607042244099812205640a980e9047200a4025809915720f840b9826a8133116c7268e811d0a05fc71d867305f227ba048c0e9047247d402583e1089248ec0488893055219c42414091841e410c1f08fc1019e00a41188509082247d45ab80cf005208c4285850714de012c04883e10892070c16b8fc101d208e48fa846d212e03dc242825518be00c44aa409181d208e4014804b00c321741fa81ff09ba27f2014c00d0052056c107836680b30fbc957405798be2652014c041001a00a201fc18f15b61092014c04b001200a402581f1207e112491d869109c207248fa9111007e04d41c487010a2a3f0c241403fa07e47d40f884490b76138402581a503fa02841b180e90472213c59a83f500ae009c090803f1f4e2d5a01fc0311fca397462f83808053012c01481f703de07f401f834b012207c40e882d106c647d455c883b01d2016446e8060812302840e5815f0322017c6a5403f806e2132014c041005200f60b58170805305bc1ac903f0891001661e8d9725b10006424800107be2e2a000c005173a00fc5c2884907e62ea404c80010c5e197c8ed87070f1a1e8c390852300020454187844d051e00a41e1803d160e098c7d7403da3b61e8c3908001109200f42b2849d17da000c0488be9083e2fca014c001109200f454e8029093a2b0c0018091157a107c56340998a760002043c05b0a5d001601f8005010e2efc00086310a760c1c32f4087800a042c3d78f95108e066c1f6403f8002475401e4005800a123c24b846f007e0264085403f960200f400084f509e213cc01f826d179e04c492180cd231e2ae452b4005800a1e343838086800b13c4279809908f611e400284fd078502663d78f95010f476c043819b02220fcc420408787ea0fe441e403d95a600f406080d9087202640438849021e077c59681ab1819077e0f38000821f2b4c06c8421010e2c6c0d58c00807b00f42798902813300f44248ad30132007c23284f511ee02f4448409981320a54000830904f6077a04cc04b007a2b4c58f805b03bd00f604381d501322124000803d0d720ce201ec4f109e629c404c884908ca119c08784e10132212423284cd15a6036422184b30872021c06c83bf000218fc01e86cf0d961b1c5968c4723d200a45348a6d0bf61f943534099810e03641df8ad309ea13c452d809908720ea425984e114aa0ecc8f48b2c8767212456983cb00010ea642484f509e2296c0cc808715a6077c80f843308d9026642480d915a6000421084390612316c21992a6810f0364569800109ea026421084390612316c58b85330d722f24276808718020ea450e822b06aa2d821d4c0990612000456980d9084210e462d86b910920ce6233846503a50c2606c8ad3084210dc629410f81b22b4c0008421087210dc62d810f18a5026619c884915a60ea400088490132110c638830901b22b4c21c8c4718e62f5408587af1f2a066c2164099800231c4424830915a6036401983af09ea13cc7af83b3108a10e41d483f507e6311c6398bd516d63214563812b01310f2e2cb843325490ece1ef884886132124569800109e213cc318830924860ce42f380150766119c5388899017a240c270865c87671e842078f5f21f90ce64248ad30752077e06c8ad3087210dc63f40cd86720332087c6b903a503661d98ad309e60364481810f08ce02f444c40d987960ecc06c84f109e629c408784e108ce119453b81d30f3a29ca06cc3cb03be036461343cb87d60ece8fa884683cf14cc0f391ae83bf077c5c243a9800214cc2cb843307c2172a0efd089000104468ed819b1589042e314812b09010246317921280530ecc5a5400190920fac0148bb502160244000811115ba309c24f8009161d04460008091021600a45da849b0752002457640018122)))) (q (q (q (ReplayFast.packedGroup 6 0x3a041378e3b028206540a891a11ee505461378e3b04ce37a47138e7f062a05040d6821b1c9a06bc0d98027117a236457881508367393410d82671bd209bc71d8e27062a06cc5788327206a02120d9cc4311b106b61378e3b04e63a041338de91c4e065429d8e3b03371c24199912f03ae094a0cac1411d0a22b40f9419385ee393205fc0bd017e22f20c8c19123ea16fc0ca819315c2411c27782d90ab60fd414b4193803e1ae43589041004e035c2df8193080645ba0c9c61d0d72065435b86970c320afc15283f50325065635b86b10d721a5c15e819107de410430285b9208e0fe4205861d054a064e65f8e351c8a38f4432802f092a1a8a0c8c6b906fd063e23888ec82f3255c8528b5682df092c11440db8056147c06d416d8dfa19e45a9885282c7392c723841f1ca9057e4ed807b02be233c104887882bf26a410989ec82bb02f4865415780b60ca20aac05b0a9e49dc22740a38146028416b4151870e45f209cc45f03a504d623f8c25122904c67c1811f1302458208ec00d098d045e05985cc8227188417a88e682231284731410f9b2a33247428e811cd200b4290901c82171abc35a827e81ef119425f824e81eb007c0bc40f39f423992078ce8104c63322074c6d70dca0b847ba405f85ba017a068c36d0311032677b90bc8167009c06b40b187aa45dc1be405f82e605ec163833501a2017c5e14083a49e45d41a0838e80af18e48c24029806e0542013c057004e00a456a8bf1091a345c78e4057804e00a402b86b917e2020c0ea407fa06e40d428b807e800300048ca40a98002058a046c0010da1022600087cc8103367424e8e9080af00a401380570102020e621921c8103015c0138ed680af009c01484e100ae2fc48fa91172102224c0ca807f1e3a0d3c89780f280af00a4013804b164a2f1c8ea8057243a320405383fe80af00a40138057069e487202bc0410096009c94a820f019200a459286af0d6a315406a80a7243a14ec32a83930635011e0238e830aaa3a42023c0471cba10bc730404788563cf2013c3e101d247d4014804b041e011c8218027040207541549081112641dc644853b0d6a015c32a8a2f06ee33b46b34057a25e0cdc04981b31acd009e023820f2086033c01380570ba23db40148081225d015e549820f0052074410384e10d6a3f0c18e840d225e143c28a816d1571009e01483e1054214ec025820f008e410c0678a9301d247d401385110106074410386b504161c2439c8809001a015c95c835b07ea17aa041c0cf004e00a42e8820f008e410c3848081801a020495c402780520f8429d91f500962afc01381f7038607648c28482804f033c023802907c20a8429d804b0106146c32a8231041e410c3178631083a009c5498247087e0cc4101825b0c3a41d488880b501d247d40d281d1040e18f402684cd01ba015c2f981b508b206b4044921725b608542a390fb0ade0b243e9870709ee48e42008e7915d63812044c7a702261bf4514408380520f84150853b0096083c0239043019e2a4c8fa850f0a2a1a1c23a90010b4a076431281c306b2015c17140619b1e364c20f8d9c80af03dc32d404787c2083c07491f50052012c0ad815302b244bc0238057236a031c0df81d91526417c1038ab90cb5015e0ac815300520aa47f7857d22d6015c5e18a93052603d40e381d902a9015e1d282a8808f083c2f48f6d040e2a4c06380b0807f0bac17b8e270afa3652014c04b007e016c014803f00ae03a411c821d23ea012c224923b008e0aa43388d6708da070407840478436193c030403f8106056c01f808300ae0234023403f807e020c0e58089234e440c284808d22d60a3414d896e811b440c285850901524922041c03f09c2015c041808d01662b6c26e89e3090a4c3c62f40b3811a020c025805709ba27f491d8029016614c4112810b03fd02ce0468057247e3fcc78e408d810600a4111925d0096020c01f805723ea00a4110808d0d6e02cc085c46d01e306ec04a83df1dbe3c72059cb5721a2255a046c08d0052088c025808302ba1aec34389a6811b012c041815d009607c462886bb05aa02345e39116810700fc02b80290e02020c0f8810b0d6202cc86e82a5208e0fd408e40b38052015c8fa80890bc2025410783a2810700a42c18193007e00a42c191f500ae1c0427080890d6214dc2dc91bf224e44a4009801504ea09644a48dcb0c0e289201fc449010602cc04480f10a6e012c93981d51fe601040f8803f0e022f1c16a40f1a2222bec0ea40b38892020c014804b016640d4145815c8167020c22491bf03a9020e224837f011200a402587011532160c93990dd0c2616fc87791a7008a002423281910d7a055c7b58f7105662afc059893701060922044c089041e043c014821d24e644f40aa4089821e03c4044844881e3083c087819722220a2454c81d1168a2f0a044c1110112043c9394089841e043c02b80290096373c361824103ee07f40788743114e073c04481508223083c0878599232e45fa087c029021e086c02581110366043c08b8057005204c422b82c1048608fc82d81350d821c040c98357208d04d60ad810e8223043c0148135022248ec2c9927c8223043c014821b022e012c0148135021e47d409882231ace115c80786c2821f00a40878111026b1c0486f4111821e045c088804b23ea) (ReplayFast.packedGroup 6 0x44e1fa800a821f0eac8588a4e809301247b1410d81de3a62078cc691cc501264ab8049077501d62bb918c80a317942f085e312864a62027c6fd0df62622024cf5f0b460d7201fc8e508a218bc318810c801747d400583e502a1002e8fa8e5d007e01240bf8e3b0016013c6648e6900a209a46f486cd021d0146734803f0092481c74291f51cba14a40278cc9005e05fc71d800b04b63a04339901c809300fc6ca800b009238ec24481948093002c02782710251002e01f804900160fbc72e805100ea39fc24d92071d0901d6028826d001601d401f83ef07c228942cb840a80eb01d40058205003e014400583ef0012255a03ac00b007e0fbc0288e5d17ba1a3a028c00b07de3974024803f1b2a3dcc2508e850c5e14b408c400b809203c46ca800b00a23a1425083db1cb9014601f862f07b639747b9921300e9002e078800b00a23652005c00b01e2013c6648e811cd23654016803f022a14ec71d85650e3a2aac244872f0242051c72681ab1a5a3d74098400b809e3a041748ff7001503c60bf8fef009200fc71d811301e2043a089ce85008a3a0401f83db1cba126c0978e7e81e33fbc74282ef0c4208647408673009e03c42908045007e04cc6648e6903f20ec409291f10fae1f843268e4d1aa61a849288e831ce215ac2c88e068093013c0248d9502263a040a8809707b63fbc7fb8e3b03f23a14174830501e219cc0a486211c4d044e0278cc9009236541f78e5d005e3fbc8478e8505d20c140898e4d1c4e3a0c35086aa82270f84315404980921cbc0278cc9005a00fc089862f0a76197c1748307029a049c713411382820146028803f1d0a397438b810f8912389a028ce85009e0f6c04b83ef1c763a040788673021d01260278cc9005a1e4c024877d0e620144174814d024e389c1838e8523ea044a028c03f009e3fdc00581131d0246e474240498f261c740278cc9005a0124742811307b6025c7348e3b0aca0142089c3b91cb9012638e803f0c5e14ec024811302a204668db8659242621d41b74113807e045471d804f19920fbc1ed8e810aca39a2024ce7f009247d450540498a7640fc7ea85c11fae3934741829505d20c1c35281af09220e5201fc0491b2a47d401f85a701f2255a01fc0491b2a3a0c01f80f98096002201fc03f1d0a01246ca804f23ea39f472e849500163a0403c8e3b1c9a0be42988cc9005e187c08c83e51cd20ee4654878d0f2e047c390902d151a389c02d9170809300fc09683ef036900fe73e80f9009200fc6ca849723ea397201fd089009e38ec09e857d1c4e3fbc12d910b1bd20f947348761007e3932024c0f91cfa05fc6ca84971cba14e47ae804881f3044c12d80f902fe3654006853b0b8201260dd804881f3044c73e804f1c7603c41f78e5d01f20c1c58840f984b63fbc6ca8e3b1c4e0bb431489c9062603e2089c1131b2a42240bf8e3b02a214b4885830f03350546027813d80163a02089c11305d204b48db86311c4e0bc4726412d809e04a674091f50015044e73e8129009e3324016814d0e5a1c6c0898e81178a3ebc0bc8e5c8227013c1f281ad199101461f78e80809f06141f88e3b02fa365472e83f91d0204b4713804f1d0a19cc089404f9c7605f46ca812d1c4e0bb409383f91cba00ec740804f00a240e409e84971ee639f4317804b00b606ca09ece5d178a3a02028ce5d006a096c0a881be809f14ec01d8231009e0142096c12d1d0a02545f5412d9cba05f46ca83f91d02148c01a8e3b05f619cc3c2855880eb1a3c2c3804680173974664856107f601d4005812d1b2a04f40c987171c4d064e3fc87970e4200bc2b08d191bd200c4582413d9cba3a1408a8e7d0a76148c1818e271c9a0bc4966412d80ea05fc00540758ac20fec72e80751b2a01140968e850936125473f8e7d02fe04be0998487096e12247138e851c7608f46f4906315720c32096c045061e3fbc903853b0afa05840eb8e7d02fe0084097812d1e56123c13a91e31cfe197437786b502f60ae203ac5611cba128424b8e851cfa04545558e3b027a04c2005ce5d199200bc71d856101e21fe43cb87330e4207046ca80750326002a0e0c56107f638ec6648e5d0ff22e246f4855d00ce1e343d680f1005e06fc02281c11d0a2fc4903853b1cfa15f40eb8e27177a12ac0b08021025a0a8c4088453050610420b0c161004e19720e0c67307fa0be472641bf9cba06fc6ca82e90a46003471d81c11d0a0c1c8368e2680a301446f441c18ce60ff20dfc2e91cba148c1e187930fc20c141878e271d0a18840068afd1c75012608a8e7d1a5a012473f84930a7600340a08e4d03aa0c0c46682f11c4d012608a8e7d0a760034181865d2366389c72680271d060bc446684971cba01241e384271ce106ee69681ab1c9906d67428e7d036a3974298800d04e21704696850d0f2e1ccc5a48e4c836b397473e849702520e3471d41b3a4222d5a0d6cfaf1cd106560288de904d247d4098417987b639a2098ce811c4e0bb409381411cba2f1438b84971ee63a1473e862f2422484c34740519c4e0bb4093825b062a05e4664802d00a204c48fd417984e63a047138179047a3a120bcc561066208d413a81511c4e0c5412d91a11cba08ec0ca41518a7605448d08e5d092e39f431791d32426197c013821b02f106561f38e6882a3389c1338de904e6)) (q (ReplayFast.packedGroup 6 0x944a280010f7a3a944ff8a41016a012c4c3800b00fe0594333888b148a490423685b51f0e10f440187fb10021eec393876b0fd212a4082918720fe1c342fe408980be00944a2804b111611642308a4501ea01fa014c20f004a251400087bd00be012c445834f25621ffc0b4903d02ce47d4014800b151e118484b846307462912014c3f307be01fc640827508da048484b8826804b096c0128a4700be083c025808906861d744ed816b00522132044c02504b6017c044808b213e3902045c025148e017c2b4807f148902260448a4700be012c2c0808b0ac215a430a8a448117022c02f802504b6427a045c05f009616040448025130e009c30a8e9511822922044c025148e017c01383f300fe29244c38a450b9a15a42d98e9481070d2c5fc40258106012c02f80c7019e2a4c000802508b22a3c02d8ad90c2a05c408e90da804b002c0138a4900be031c0678a93148e00041078089073a08d4520866507ea061c1988a3b0c86495c3fd876b230e27fc1a5831f13b619740128e3081130fd4025805b148e009c9558a4900be031c0678a930002083c0c391f507e629041988a3b0062487c32182350ff61dac8c389ff069619747ab84131056000c2e44083948e012c4458a450ad21184013800b149216c402d83f31d29018e47c8dcc80bf0004840805f011640a202fc001222e017c4ed81d5099a083c83b834b0332373202fc0270002445c0cc81d5099a083c83b83791486285451d8a490d06291c80a88130efe12bc5204055804e2922026c7bb0e4e129c0f281db020d00f609f8e2280730bf46c44033846e34fa012c2371cae08dc17a8d8c801347d414b400180660094000815302b2056c107804b046200248f98509007a05cc01c403d800205640ad82310a1247cc02580091fee054c09d85e906e500e60e382a91076024a019c17f004a012c02d8025009600cc00482a88067056c013865d004a065c0008153041e0a145e18039009a018c01e88db006500f68478030806739146698df31cde019412e831312be01543a2871f1fee423c5378faf1cce00cc0984025888200060bf815302b2056c02580270122020c11a817302f202349558001004a040443c89db135246244f48665256a3a94122803d0ba22f0c0d08ab901562784073867b0cfa19fc4f589cf20c20b6c8cc40258002009c0ad89f08003009c046815b009600045248a6d1142017c53b8647256900060ad8027011a19743228b550202009c04692ab012205cc0bc8025010608d40a9815902b626d4520866501d6091401e85d11786068455c80ab146a1774000880b25f6290c4ac8fa52332122428a850b21cd00064da839f0112000433e8a15148641847b481a281d7199475289ff21ea495a046c15b0096023402d91a6811b056c4f78025004e19747218e5505f23a62012c08d004a056c013865d01d604060ad804b13c629ac51d87eb112903ae8c48e44811b009c524808d02b6009c02589f114da228408d8a76811b009c542402582b6009c012805f93e229241a08a84804b012c0a9815902c2020c122803d157208fc11a802702b6368401289ef13c2276c4d492ab0bba42541cc89e91f9a1d643328781011a1a6c973402582b603ac0258da1004e05f4041823502c208fc02f82451786054c0ac803d157202ac012865d0202297c52389bd212a0e1437c8fcd0f024b9a080c341136a28d4080842719f1040608084270afd03ae8c4903b13c60d04535402582b6197407589e323120092075c025231203aa012c5a71ad200941f584191ae105860ad8ea48123020c0b9815302b2019c0489062810705f4041827481232ae40484083812a160c0a9815902b6012c0b9817f07e60f940bc802702c20654005808314c239120cac17302b613240a98159157220940b8417986c21d0a06bc5650f322aca06ac29d099501fe00f80d70082007c86891f5032a009c03f91bf25463154624819c80ff007c02080d501422c942e8807f032a05e4309800d041e066c288850b0e0a0c6c7ea419b8082007c59280d5014200f40ca8179254631548bb8bc700120b9c0f88d17044606540bc807f00ba184a0bcc02702f2010400f860f207e30ac5ae8b5b164a035417080a1007a19ba0bcc1950c2a40fc29b91f500fe010430c8701003e18548688bc7164a30ac5ae8dc3012a402203fc195003e177c03f853d1f76066c0bc407f8bbe0654859802700fe36fc30a407f8dbe179493190b322ee009c020801f0c0e434403f819d86fa058a03fc01f035a42cc2f29263001200340f881af033a01fc7ea419d8a2e40d400686df22ee17942858223041e067481b41af803e00240d681f10dbe179493190b322ee01041b181c903fa06bc285816b071106be00f8041216607249168009035a07c400685e5032a3f5457082d3104e44020d6d0b3004e1b7c020801f001214ec90e8d1715c2003431790d118fa01fa0cdc0270b9d02ce00f80b2832b160c84f413d8a1604f2094c12922a1017e025805e83271bec482416982d2091a0bcc05b01ad03a630280e881ef160c07b416f8a620ab20a3c1fd028d054600690ce829b00340b74149862e13020a3c1ed04bd05061909070827b145431890e682672164098d2bf1a4504be24c86e2825b4a24094c66d074104961f5800a82433b7c23640c387f2030a08cd29f0c29) (ReplayFast.packedGroup 6 0x32fa032c4a506ba0f24103405780ca015c2728709225e1c040df801f002614ec31d81fb018a174a02bc701003e004c0ec910f00ad0196032853b0115073e66982fd1941073626c8f42802b082400a4149862e0522027c5f3009d072e009914a8393000488b41c78026184a0dfc01321f1003e23e800e837b004c95141a185ea17120c7d26d0851051e00092b88273005c1f58066826306541c280b2822306840de818e8183122481281f080330f8400c8139004e0f841ec8013018223ec0a38907017e1184698800b07d6349c87f849b04f634da060c139004e0f841ec801315b6044423e80c11a620944344914704f63ef409881be8273004c09c411187c2064401383e10026044445e8139059e02fc698408988ca02220e0c569213906fe6a48a6a837b08340a340779aee3f1a025c04b00ed04660258118823b012c08e40638096018a0c7c04b031d06ee025916682bf012c0af4139809604e20dcc04b163d06d60258cec8367012c1b241af80960d7a0d6c04b13f9069e02590d08347012c86641a1809611c20cec04b1fc903ee02580fa8337012c8ef4197809645a2069c04b01a5065602588788323012c4364169809621ba0b3c04b113d0596025886882af012c43f41558096218a0a3c04b10c104ee02588a28217012c44540f5809611b2059c04b114101ce7298263198101160228305000213fa02bc10b056604ea00fc017028e02cc03980f50026417c6148027003e477c951870100ae139410f821d0e7218bc7db4147847202ca039c0130e0202cc83d81a720be48ec517853b00e5050619f834112bd015e0098056826b05ac07980e88267004c8c841218026012c0aa41178026012c0b341118026012c08b40ff8026417a07bc9a1068a261a079c3f907ea019a064d10d22ee13a2061c0130551022600b8066810f0444042d12f066d019e00986148087004c8614021860e207200ec2650111006600985cc802b02f40904013802a11f400983f9018603cc0744013802647d400c4015a3ea005430280130033116403383fb012a050200ac01308b2006486e8701003e00548bd858307c211f41db84ed087644d200cc01308b2019c00c91f502810066009801508b2010a00ac3e100261164033801f0bc64c4c22a82b701ee18640fb81ef10ae1c040ab83fb02fa0da40b481cd010a36c2009c0c90226049423e829707c2002c00986070c1e14dc00a82f30ab6183403f801f010e00745ae85cf0b2e1b7463e84ed02ca051c00c401d88fa16e4891802703220e442728cb10c764a745af90588033008400e88a6802b0f84005807f0a6e183c30390ff0b2e31848758fe30b9e3e4401083228027002c1f0853700fe08bc00a80130c1a11f47f1900b253a098c66180ff191d004e1f08537045e0054009807f00160f84306847d052e007c7f18019004e0bfc099895e803311f43078607052e2d74615822b0b9e095412b8019064a07dc1b581351961019e23e806707ce0f6c831829682f3160c13a406787ce05e423e83df07c2019c29b85cf0b2e2cd43cf417982f21b541e8847d07b60a5c1f080670a6e08ac2e7807f008a45c440885970656478a0bcc3e507be3e62033c47d0b7e1c042dc83db02f2178c1f3829700ce1bbc7a8826082f30f6c23e906307ce0a5a0b4d317188105060a083fa82ab116422d83db02a9059e1f0811680ef029c03b4091843a087c11f809082cb1b5419141618912456c8104149829222d2030d26100c1056e01783c282b30fac1dd404f8dfe013c4c541538b9206f209fc12b065904f678487830ffa0d4a090c45d223904761c790ab1575023e276808e8233083443641118d6a1972082c5db0df6180200bc3f3002d04060258b2081e7154c2c1861a81d711f415440e9800240a2054c0a90f01039e2b9800a81931194005409380ea3f1c7b140798a76159a03ac1b903d603ca02ec0011e39016e009801b0496352a00bc01700870fbc0218211008d010e02583ef07f2010c295832f00b603a409c85770c160a5c28e827f00ba19ac82d405d8b0601d42cb903f1449010e005845b00160fbc5a78957250e3f1c28a85091fa61a6430b83bd00ba498200bc01700160fbc025804300f22d3c4ab80a70192024c88c40c987de012c021807912ae002c5a786990192033e138800d253d03261f290db0a6247da049c0a707f20814049805500960874069409384e2081200bc583002e093a03cc0f70271010e023851300b603dc7de40178086160c006811d09924a7c00a801707e609f425f82a90b062e4c1a888fd00f201d41438fc880f3145416d829280870fcc021407780024332021c077008609f42c1801f097e0fe47d890f3001a01e404b8119099e12c43ea9225112901de03b804387e612fc2b0837507de024c2c1929f00860fcc43a4093a55e010e19780430096021a021c09307de012c1f5800b0862105c69980431ced024e1f78e8e8123450c14080c8811b0034987408b827a197a044c00d09a9018e02d844880bf0cc402ac00110b900a674b81111b3500960128945012a00a4346805e8053015401481f72222000410781d1221a138a02ac025128a00040148b35069e276c10787bd13fe291c50a81e100a900a6000820f004a25143de805f0052033c0638bfd25720b5c0cc80628053022401489db148e28ec323805f041e))) (q (q (ReplayFast.packedGroup 6 0x1fe004890680f300240aa40778012292a03ac00913d901a60048a4480cf002409d405d801226ea02bc009150101560048a0e80a3002467e80f4809700640014021800a023200ec5f90005003e001803b09ba008417e801d1a0a003c6be8d9b00960fc40e780db0249012e01d82fd008e000a007c271012e003c06780479b1e10e468240438a8e3e0c1658b41029e397a01dc03b1cce137423e8003021a001402081a703d100fe34680ee80770fbc74b8d9f05d20fc47fb930f19a6096c002802d07d6002c3738121000601f42fc8f7707b639ba01cc00913e216c44f64033801206b2017c00901e9008669f8033007238c2002c2a700420014013804123ea074402140058042001401d853b008200fc0e1829f09c50016010802f01f247d429d80048077008403c802f054e000c29d82a1008203e414a908b007600168e980048077029c271818f01a612cc0d280ed008e012c01d835500a1011e0238e0280a30024513404b80a2388a01dc03b008e012c1aa80519c52125c6c4404b8b6228aa023ce09092e35fa01dce031b1e388c72f82f106aa04fc3b187790b620e52017c02f054e00ec001402f805e010401381d0805f011c153802f0005011e08182a700420104021c075007f13b427286af0202066c5558fb6805f009c01d4021807e0a8402082a70042010c081802e808700fc153808f14da0086010803f854e000c15080f9004e47d401d922518be18dc24481f1143100ee0048a690b6229b2017c1d1033615046b681628043002402082a7004248ec08180d303a202840da8b56804347d407c9112803700241ef80f51cb210f41f980f08027000c21c83bb038a34ba001c00319a205f40094003a3ea000a009d1f50026000c668401387e239946ce818507f2390c74a90fb00263a6400d83f11cc9006e0048d9d012a2fac717812700764674174853b0036020424b8e8b07ea0f9c317800b242200fc08e401b877e411487d83f91d29004e0c287171c8638bc17d92cd09123a2a001c003002e3a52001c0090026006c732800307763d8c1ef8e6d01ea014c21e84450f8a1e8c3908021038a3a2c24a8e99061e021a010cd9d24fe125c2b28e8b022a390a001c009005e0ebc07c868d1b3a49fc0408e0d092e0f7c10b8e8b01ea39b40018021087a014c73c8e2f18d2027c09391e6803739944ab868f008e03e40208d9d03a2125c013805d1d15004e0048e6500d6004c1ef83f3097610f407a40139cca255c347804700821a3405381d10972070c72a836900821a3c0e88027014e1b140358043001a0db2004c01b0012004c02581390769012e03383eb00360024025401b8112006c028800d1ebe01548a6405180a23d7c02ac0090185014602b805107e6039a028c01b19f601a414b805120ce01dc0e380570012004c369870100fe13b402a900c80ff00240098a05016101de004801309663d8a034c11300af015c00980090535015e0448f5e803f0384084400980120fd403383f90013005c004800d0012060c0bb801f008206ba00fd1f5001205dc0bf8069003e004c044807700ae0b5c1ac8fd1033206dc20a80d080af022402b801b1f8e14242e040578012007c0bf851709c605dc0448077034a47d403481bd18ee122402b40779296232428b83dd09c501a600f865c80ab006c09a8912808703a406385748013006c02180f923ea0a5c81e8009003e004c0cd82550a1e13b404480928013006c09a820f06160022021c5e51512010c02a801b166a29bc84c40559aba4264150807e808700040d1401b8036010c03480f300aa01fa034c01b003e004c1ec84ed054201048fa80f90436074432e87ef0311010e00d80410086028c06940438036007c07c91f500fe086c132865d034a160c0de82a122ee010c1a681c305ae207c04481bb05be015e50c8a008087006c0218265008209bc07c8517206a0f7c03481708037006c04480571ebe207c132909903fa03cc0a985830396004c074927080af004c0a983ba8037010c1f580890096006c02b80af01560b5a02bc0ad0096015c03b801b081e142411980fb01923f4416b40ad815a012a03bc00d0035015e025801b0b0603fc2f19299015604cc021870102920b5a025c0130775006e021801302b203cc0bc81b90e02160c0de8133008602240d9801b04b20c4c18880ff004e012c12d80130be6434c1ef91f5008a43ec03b81bf026e195c02b41bf804e012c12d85f309f61f6c3b9834705d2015c9308a6a837303240448fd1039104de09b867319a6035c73740c9802647d493840b1887617ba056c013249901de009900c80bf0094476405d8966138a025c0430b06004c0258d331d2a10e4056404b8b06017400f80131d2a022402585c9043601da025c05d0086160c1f5801f002606f40448e631ca63a542e48435014e3d7c206804b1d1e086c064926106d901760448583002601747af81b880bb017c2c1805d037a394c00f834f016106e62e48e9480bf160c6998583037210e4009805f00160fac2c18e6280bf11648fa8a0880bb160c72081bf00ba017c0448583037217247af805d043a004c15481d1814e034a0dcc58300263a5202ec05d02a70fac021405d837e054c03f805c82a702242c1801307b2054c7af81d103720f642c18d3283a3160c0098f4a837f0fd402141138ae6044a062ce3507e2) (ReplayFast.packedGroup 6 0x1344df8013137a00e4462802d12ce20c4419816900ba1bfc01f89b700a626c409489ad0676212c3c387370e4e118426c80070316050c07e405380ba05a401c88c5136e014610680a70f0e11840e6404d82d201740268039805a004c4b3803f12420d3c01c4013806605a400989b6809b1bdc4624045843600ca01fc25b00ba00540b4820d0dfe248401f83ad08c20fa44de403f868a26f201ec0111b1500e601a87fe805704c4085402392be00540a089550c8e02ba00dc05100c9004e4da89bd023626e2008c0f9002200640214011803203e401191f5008a03e401a80190006005c04c8d21005e07141ef8219087a2e1c01c90fb0026330c693801b1cbe396401587a31f2a18a4095854500a600443e580b7017616a42d6807900cd004e00c8017000603e401c90fb008a348410c8035002610e43148c8f1a5215140298c6908ee1c1c2d4858f0fa615bc0048d1b04b612547f7803e8073398c21c8d32803f47d4806400d801a00ca00ac10b002a082402f401580be01a44a28a47147600b44c3883f021601cc5208665002a10f40378603195e17542eb803910061eec393801f0b5e02f4026810708e6079401e4039928a01a45238073005a261c51d8a4100de064c4da8caf0cca06940468569003200e490f867513fe0cc41a1863f0c8600cc52490b500c611ac06084e52182016c03a824d0b921024203808312f2146c1e2841280df1994046856902161f9c3f687fd0e6e1c9c3bf8039243e19d44ff8331068618fc3218033149204b40318a15099a063425780bd14c603f4026806f025d00560858015146901d6298808680e701a4230810a80e301c45358649150901c6322864714d901b63238b3680d70d3c0194015802a1ca47d440618bb61d6c3f685490c0208d42b0831a80b30064058404984ee010200fc06d003d00e6333833d038100ce02489db0072339c49689ef00723a9403a8033066202444f4866502d6025407488cf13c626a44ed819500320164339806100f6197472b406181c6176c10686ff00c208d42a485ff0eae1d6c7e687b50e4e1e045a190b1035606c421c84a280c32cf436a86e5010a11aa02cc0751352176c4ed86ff0066065400c810501461f9c3f187fd1f9a19d42a4863f046a11ac59e404b8dfe176c180854904c6188a01cc02d12de016403a8033032a276c37f884b009601844d4806b055e078c0f280e513c2454c84b914107ae08d413b89cf138e067c01c80270d0101ae0258195007202f401388ce80c3065403a89db10961e1c393802d12de01840199165168609dc05a80ea80b3065402c807480c3012400c803300160fac002900c80b3276c42589ef00660fa44964049805a25ba020c005055100f623b84a8806f00b40554035806a0fd401e403587ea002c04a8035006e05d41f88181030a02240d78e35011e0d1401240358856045c001402d805a00648fa80f9006a0a6a01ec019004500d60b9817b009100b601e8295003200b401a930f005a0a5401e8019006a4874474818302ee012414d4035852a00344748b670082345c8c180a5012a051a016c019007a0a54016806b14a20fc40a88095018a3b8c6c592211f2e0ba40a581a511d2048c5b3402da3ea0a5402c827d00420064001807d07be01cc6ba806100e2317c04e80351c46330c01680c2813b399c01d92cd1d1901c600c8059052a09f401083df00e635d4030800300fa003406c80711cce00ec7188127208a49840f44071852a016400680d9003209f401083df00e635d40308459000601f401a857b1c46330c72c82190c42049c01683b100a6151406189dd1b32498425b8e5b05ae163406e873f0ed21ccc390801116c601c405c809d06f61cd2061c0090b66068201ac0350a1a128438b8797001232f471287211f5e15a4535406180060a5413e807d001a32846c78d9f1b12364410c86210a8a030c62f806101b1030e1d7800902b616ac84840738032000c2448c5f0185016600c8003007a362c7228e350a4a1c5c70f84891c7a1374966403d8032005c001803d05320164020829523ea069c3468e03083e381201ec03d00063634724807307e20fd40638e4680e7394c28f8cc100e6034201ec05907ce0f7c1f2803c80b3000c02c80c907be008a02cc003019e016406580d3053a033464740d3819633041f885d28197000c06580d701a6394a06bc0cb000611a4069c51f01a316d406b40cf9b1a0a7468240cb80d64a3403940c99a520a7472440c38b6a0022011d1f512ad001e05e8a63055e037c0708007004502a605490b0813700147fa4043a3ea3d8a01ec11723ea000c0028021007a02ac06480411c8e0a647018123014a051a01ec003001617e40614021819e00848fa8cc2804311f4001800b0136033c006802104b600c47fb81a9000a032a010c47d0006147c00585f9001a02b413280d10042001407c8de5015648747f98d8f1fe21d0473385090fa60aac08f8b291c0609e4021803c81a311f4001800b0bf202b413291f51bca036c693409b8136033e23e80c98006031e215800a818710ac7314079804e01e2058c5b1000502be4a2895b256a0592004c00914d102b6004895c815700244cf40a78012043a051c00902bd0286004816e813f002433b40938012358a047c009033902360049240811300240cb40878012412a040c0091459)) (q (ReplayFast.packedGroup 5 0xa418d40078002096c009805b000200b46a38036800b000413e400380a615ca000c0170022000400180390662087c42d806d1419000e0018001008a005400e8345006208d402b8167003a0d14044804a800700440008331000600e40038a0c8007000419883e1008a00d40208049007e2a4c0c3875d00ce013a000c0110006000410f804509ba01a4318838a8007060c008800104ca0d3401a804504b6001401083eb0036009c83b806500760024012800280370f84002818302ee00d4010804300360262004c00918be191c2378a7500ee015439d808080470994001c059005d0006000800507c2007a000c00d00060004013806500e200ea001c0350042025c0068005006a0f8400880030046011a014c029006500961558024803b0aac00e40138556004a003c091000d01b6174808a80d30ba432f406780660534003406585d21972031c2e9216d0186174891080bf0ba4977405d85d244b202dc007069200ca02cd153000d014e8b9800680a30ba404d404f8f8e001a026c2e91f1901261408006807f089c019402b847e001a011c0150222024c22c83df004600ac0a2807f07d22422015c0150056255201cc141002900de01c898680570024088809307f611641f48a6a805300a411a8191130e02ac4d0802700560cc41a7834b109624644bb880d0f061e042b486090eda42a4003831913220b0c3a3402b930e02ac4d0802b12320d142b480a11c8100ae12d8013105e0064001823f160609046a389791b16035440d8d228053064401388bd132a02ac0288986804b00740098029004a059c04a820f00021ef40ab8095041e00043de8037004e0b34019802b0166191409e4037869e1ffa014c025000e00740098095041e00043de821b006628341f0804922c9007600983e10006027c00983e1000e007422c816501c6009c00a80ad115e05740138015070601040198277015a005437f916505621d747e681290f0224fc973401d811e002a009c02d123200dc01680950026009c45e8111000e00fc003802d006e009c1a6804d0222176c0c889871342038c1a080330052014c00e86630d924a247a4882f015225fa00ec02d1342261c0c88037009e006401380070cea00740308727017e2d0a029c1110ff620147e687890a92029c11a8405105d00a61a08033216a265431f8673005200441f7834d18be09a40b04029a3ea0044014404d802206444c389a1132a266c95a863f23ea488201fc191007e0cc41a78033130e26844bb89950cce01b201fc0e3130e26846a3897703ba199c89f816c807304644d189a112ee265432189b28027004c02c8036802700b44d14007936a) (q (ReplayFast.packedGroup 3 0xbc028800f074e002c01a802108b2001c00440058002000c0178051005a00a400f4003802e00040068015005a00e400c8037000600149608aa1000f0fa40034005805a00ec001c001005a0022000c003000a000c0c2802104b60004011400380060044016825b002e0c6c000802b003600f4009803309ba009c0324013805a000c0a2803080030004009403b800203da01cc001023100de00080aa8067000445e403180022652017c00100c500a60008060804b000402f401d8002017200dc0012009002e000804c8013000448c400780022682001c001000e00b412d83e507e6004c001800a800f0004016800700d6) (ReplayFast.packedGroup 0 0x5000200b40018029002a00dc37f801d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29113 : (runProg 6 (evenMask 217) (s29113,get4 s29113 0) p29113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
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
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h76 h82 h88 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z5606 u96 96) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1874 38),(R Z6503 u94 94),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2884 u24 24),(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4836 u124 124),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1052,(R (R (R Z5869 u48 48) u112 112) u124 124),Z1052,Z1052⟩,⟨Z2109,Z6700,Z2109,Z2109⟩,⟨(R u63 Z3138 63),(R (R Z7549 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z366,(R Z5177 u106 106),Z366,Z366⟩,⟨Z1317,(R (R Z6115 u24 24) u88 88),Z1317,Z1317⟩,⟨(R u49 Z2515 49),Z6881,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7717 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5361 u124 124),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1511,(R (R (R Z6360 u24 24) u88 88) u94 94),Z1511,Z1511⟩,⟨(R u100 Z2689 100),Z7072,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z904 82),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u38 Z1931 38),Z6543,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2921 49),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4900 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1108 82),Z5968,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2156,(R (R Z6734 u24 24) u88 88),Z2156,Z2156⟩,⟨Z3195,(R Z7584 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z406,(R (R Z5218 u48 48) u112 112),Z406,Z406⟩,⟨Z1370,Z6146,Z1370,Z1370⟩,⟨(R u49 Z2543 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7751,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5413 u48 48) u112 112) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6386 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R Z7096 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4540 u48 48) u96 96) u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z949,(R (R (R (R Z5739 u48 48) u96 96) u107 107) u112 112),Z949,Z949⟩,⟨Z2001,Z6588,Z2001,Z2001⟩,⟨Z2968,(R (R Z7509 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u38 Z267 38),Z5087,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1180 u88 88),Z6007,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2341,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2341,Z2341⟩,⟨(R Z3228 u94 94),Z7630,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z459,Z5257,Z459,Z459⟩,⟨Z1407,Z6256,Z1407,Z1407⟩,⟨(R u49 Z2595 49),Z6975,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z7813,Z3498,Z3498⟩⟩,⟨⟨Z704,Z5509,Z704,Z704⟩,⟨(R u38 Z1730 38),Z6412,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2792,Z7133,Z2792,Z2792⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4764 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R (R Z5834 u48 48) u112 112),Z980,Z980⟩,⟨(R u38 Z2046 38),Z6628,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z7527 u24 24) u88 88),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z305 15),(R Z5131 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1283 u81 81),Z6066,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2384,Z6816,Z2384,Z2384⟩,⟨(R u127 Z3255 127),Z7683,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5309 u48 48) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1492,Z6319,Z1492,Z1492⟩,⟨Z2647,Z7000,Z2647,Z2647⟩,Z3555⟩,⟨⟨(R u15 Z731 15),(R (R Z5562 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1850 100),Z6454,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2837 127),(R (R Z7308 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5639 u48 48) u107 107) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R Z6519 u94 94),Z1912,Z1912⟩,⟨Z2891,(R (R Z7405 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4852 u96 96) u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1063,Z5890,Z1063,Z1063⟩,⟨(R (R Z2133 u106 106) u107 107),Z6710,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3153 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z5188 u48 48) u112 112) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1324,(R Z6126 u94 94),Z1324,Z1324⟩,⟨(R u113 Z2526 113),Z6891,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R Z7731 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z5370 u96 96),Z618,Z618⟩,⟨Z1515,(R (R Z6366 u24 24) u88 88),Z1515,Z1515⟩,⟨(R u49 Z2701 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3619⟩⟩,⟨⟨⟨Z35,(R (R Z4176 u48 48) u112 112),Z35,Z35⟩,⟨(R u82 Z908 82),(R (R (R Z5703 u48 48) u112 112) u124 124),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u38 Z1935 38),Z6556,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2932 49),(R (R Z7495 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z5061,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5978,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2214 u44 44),Z6747,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3200,Z7590,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z415 1),(R Z5224 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z6156,Z1389,Z1389⟩,⟨(R u49 Z2549 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,Z7757,Z3399,Z3399⟩⟩,⟨⟨Z683,(R (R Z5427 u48 48) u112 112),Z683,Z683⟩,⟨Z1629,(R (R Z6391 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u38 Z2756 38),Z7103,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3686⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z953,(R (R (R Z5749 u48 48) u96 96) u112 112),Z953,Z953⟩,⟨Z2009,Z6596,Z2009,Z2009⟩,⟨Z2984,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2984,Z2984⟩⟩,⟨⟨Z284,Z5103,Z284,Z284⟩,⟨Z1248,Z6024,Z1248,Z1248⟩,⟨Z2345,(R (R Z6799 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R Z7641 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z5267 u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1422,Z6272,Z1422,Z1422⟩,⟨(R u49 Z2609 49),(R Z6982 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,Z7819,Z3517,Z3517⟩⟩,⟨⟨Z712,Z5520,Z712,Z712⟩,⟨(R Z1786 u36 36),Z6419,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2801,Z7150,Z2801,Z2801⟩,Z3765⟩⟩,⟨⟨⟨Z139,(R (R Z4780 u48 48) u112 112),Z139,Z139⟩,⟨(R u82 Z1000 82),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2066,Z6650,Z2066,Z2066⟩,⟨(R u63 Z3037 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z5137,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,Z6079,Z1288,Z1288⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6837 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7693 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5328,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1497 u94 94),Z6338,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2665,Z7015,Z2665,Z2665⟩,Z3561⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5573 u48 48) u107 107) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1854 100),Z6463,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2847 127),(R (R Z7313 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z5655 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1922 u102 102),(R Z6530 u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2906,Z7444,Z2906,Z2906⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4879 u48 48) u112 112),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1074 u81 81),Z5918,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2142,Z6718,Z2142,Z2142⟩,⟨(R u127 Z3164 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z392,Z5194,Z392,Z392⟩,⟨(R Z1337 u94 94),Z6132,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2531 113),Z6899,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z7735,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5393 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R (R Z6371 u24 24) u88 88),Z1519,Z1519⟩,⟨(R u49 Z2719 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4353 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 (R Z914 u81 81) 82),(R Z5707 u124 124),(R u82 (R Z914 u81 81) 82),(R u82 (R Z914 u81 81) 82)⟩,⟨(R u38 Z1939 38),Z6564,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2947 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z5071 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z5988 u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,Z6777,Z2319,Z2319⟩,⟨Z3211,Z7605,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z440 65),Z5235,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z6166,Z1394,Z1394⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6955 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3418,Z7765,Z3418,Z3418⟩⟩,⟨⟨Z691,(R (R Z5450 u48 48) u112 112),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6396 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2767 38),(R Z7120 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z964 u81 81),(R (R Z5817 u106 106) u107 107),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2025,Z6614,Z2025,Z2025⟩,⟨Z2990,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z294,Z5112,Z294,Z294⟩,⟨Z1264,(R (R Z6046 u24 24) u88 88),Z1264,Z1264⟩,⟨Z2354,(R (R Z6804 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z7648,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z485 u12 12),Z5291,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z6294 u24 24) u88 88),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u113 Z2623 113),(R Z6989 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z7839,Z3525,Z3525⟩⟩,⟨⟨(R Z720 u94 94),Z5529,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1797 100),Z6436,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2805 u102 102),Z7160,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4813,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u82 Z1011 82),(R (R (R Z5853 u48 48) u107 107) u112 112),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2084,Z6663,Z2084,Z2084⟩,⟨Z3082,(R (R Z7539 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5146 u96 96) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,Z6091,Z1294,Z1294⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6846,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7697 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z593 76),Z5339,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1503,Z6348,Z1503,Z1503⟩,⟨(R Z2671 u36 36),Z7021,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3581⟩,⟨⟨(R u79 Z745 79),(R (R Z5583 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6482,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2855,(R (R Z7318 u24 24) u88 88),Z2855,Z2855⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5661 u96 96) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1927 38),Z6536,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2910 u88 88),Z7451,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4890 u48 48) u107 107) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1085,Z5956,Z1085,Z1085⟩,⟨Z2146,Z6727,Z2146,Z2146⟩,⟨Z3184,(R (R Z7566 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z5204 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1363,Z6138,Z1363,Z1363⟩,⟨(R u113 Z2537 113),Z6929,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,Z7744,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z648 79),(R Z5402 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6376 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4452,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z5733 u96 96) u106 106),Z935,Z935⟩,⟨(R u38 Z1943 38),Z6579,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2956 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z255,(R Z5077 u96 96),Z255,Z255⟩,⟨Z1174,Z5995,Z1174,Z1174⟩,⟨Z2329,Z6791,Z2329,Z2329⟩,⟨Z3220,Z7617,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z449 65),Z5244,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,(R (R Z6240 u24 24) u88 88),Z1399,Z1399⟩,⟨(R u113 Z2575 113),Z6967,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,Z7772,Z3458,Z3458⟩⟩,⟨⟨Z695,(R (R (R Z5495 u48 48) u107 107) u112 112),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6402,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2781,(R Z7126 u94 94),Z2781,Z2781⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4751,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z969 u81 81),(R (R (R Z5824 u48 48) u107 107) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2030,Z6622,Z2030,Z2030⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7522 u24 24) u88 88),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z298 u102 102),(R Z5120 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1273,Z6056,Z1273,Z1273⟩,⟨(R u38 Z2366 38),Z6810,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3251 127),Z7665,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z5297 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1464,Z6310,Z1464,Z1464⟩,⟨(R u113 Z2634 113),Z6995,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3540⟩,⟨⟨(R u15 Z726 15),(R Z5537 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1845 100),Z6446,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2814 63),Z7171,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4822 u48 48) u112 112),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1025,(R (R Z5863 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2104,Z6672,Z2104,Z2104⟩,⟨(R Z3096 u44 44),(R (R Z7544 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5173 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,Z6100,Z1301,Z1301⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6862,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7710 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z5350 u124 124),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1507,(R (R Z6354 u24 24) u88 88),Z1507,Z1507⟩,⟨Z2680,Z7034,Z2680,Z2680⟩,Z3601⟩,⟨⟨(R u79 Z749 79),(R Z5596 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6495 u94 94),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2871,Z7360,Z2871,Z2871⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R Z5607 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1887,(R Z6504 u94 94),Z1887,Z1887⟩,⟨(R Z2885 u24 24),(R (R Z7401 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4838 u96 96),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1053,(R (R Z5870 u48 48) u112 112),Z1053,Z1053⟩,⟨Z2128,Z6702,Z2128,Z2128⟩,⟨(R u63 Z3140 63),(R (R Z7550 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5179 u48 48) u107 107) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1318,(R (R Z6116 u24 24) u88 88),Z1318,Z1318⟩,⟨(R u49 Z2518 49),Z6883,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7719 u94 94),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5362,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1512,(R (R Z6362 u24 24) u88 88),Z1512,Z1512⟩,⟨(R u100 Z2692 100),Z7074,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4036 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z905 82),(R Z5692 u106 106),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u38 Z1932 38),Z6547,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2927 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4902,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1109 82),(R (R Z5974 u24 24) u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2162 u44 44),Z6738,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3196,(R Z7585 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z408 1),(R Z5220 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,Z6147,Z1371,Z1371⟩,⟨(R u49 Z2544 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,Z7752,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5414 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6387 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),Z7097,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4621 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z950,(R (R (R Z5743 u48 48) u96 96) u112 112),Z950,Z950⟩,⟨Z2004,Z6591,Z2004,Z2004⟩,⟨Z2977,(R (R Z7510 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z275,(R Z5095 u106 106),Z275,Z275⟩,⟨Z1235,Z6015,Z1235,Z1235⟩,⟨Z2342,(R (R Z6796 u24 24) u88 88),Z2342,Z2342⟩,⟨(R Z3229 u94 94),(R Z7633 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z466,(R (R Z5261 u96 96) u106 106),Z466,Z466⟩,⟨Z1409,Z6260,Z1409,Z1409⟩,⟨(R u49 Z2596 49),Z6978,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,Z7814,Z3500,Z3500⟩⟩,⟨⟨Z706,(R Z5510 u96 96),Z706,Z706⟩,⟨(R Z1736 u36 36),Z6414,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2794,Z7134,Z2794,Z2794⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R (R (R (R Z5839 u48 48) u106 106) u107 107) u112 112),Z990,Z990⟩,⟨(R (R Z2055 u36 36) u48 48),Z6632,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3018,(R (R Z7528 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5134 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u81 81),Z6067,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6817,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3256 127),Z7686,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,(R Z5310 u124 124),Z512,Z512⟩,⟨(R Z1494 u94 94),Z6326,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2652,Z7009,Z2652,Z2652⟩,Z3557⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1851 100),Z6455,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2840 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R (R Z5647 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R Z6522 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2896,(R (R Z7408 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R (R Z4855 u48 48) u96 96) u112 112),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1070 u81 81),(R (R Z5899 u24 24) u88 88),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2134 u106 106),Z6712,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z5189 u48 48) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u82 Z1328 82),(R Z6128 u94 94),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u113 Z2527 113),Z6893,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7732 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5371 u96 96) u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,(R (R Z6367 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u49 Z2705 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4225 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R Z911 u81 81) 82),(R (R Z5704 u48 48) u112 112),(R u82 (R Z911 u81 81) 82),(R u82 (R Z911 u81 81) 82)⟩,⟨(R u38 Z1936 38),Z6558,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2940 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5062 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z5982,Z1129,Z1129⟩,⟨Z2295,Z6764,Z2295,Z2295⟩,⟨Z3201,Z7593,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z426 1),(R Z5228 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z6159,Z1390,Z1390⟩,⟨(R u113 Z2568 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3412,Z7758,Z3412,Z3412⟩⟩,⟨⟨Z688,Z5430,Z688,Z688⟩,⟨(R Z1630 u24 24),(R (R Z6392 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2757,(R Z7107 u94 94),Z2757,Z2757⟩,Z3691⟩⟩,⟨⟨⟨Z88,(R Z4672 u106 106),Z88,Z88⟩,⟨Z960,(R (R Z5750 u96 96) u124 124),Z960,Z960⟩,⟨Z2016,Z6598,Z2016,Z2016⟩,⟨Z2986,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2986,Z2986⟩⟩,⟨⟨Z285,(R Z5104 u96 96),Z285,Z285⟩,⟨Z1259,Z6026,Z1259,Z1259⟩,⟨Z2347,(R (R Z6800 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z7642 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z5285 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1423 76),Z6280,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2610 49),(R Z6985 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,Z7828,Z3519,Z3519⟩⟩,⟨⟨Z715,(R Z5521 u96 96),Z715,Z715⟩,⟨(R Z1787 u36 36),Z6424,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2802 u102 102),Z7154,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3767⟩⟩,⟨⟨⟨Z141,(R Z4782 u124 124),Z141,Z141⟩,⟨Z1005,(R (R (R (R Z5848 u48 48) u106 106) u112 112) u124 124),Z1005,Z1005⟩,⟨(R u100 Z2075 100),Z6652,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3057 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5141 u96 96) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,Z6080,Z1289,Z1289⟩,⟨(R (R Z2399 u102 102) u106 106),Z6840,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),(R Z7694 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5329 u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1499,Z6343,Z1499,Z1499⟩,⟨(R Z2668 u36 36),Z7018,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3572⟩,⟨⟨(R u79 Z742 79),(R (R Z5577 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6464,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2849 127),(R (R Z7314 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5656 u96 96) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1923,(R Z6532 u94 94),Z1923,Z1923⟩,⟨(R Z2907 u88 88),Z7445,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4884 u106 106),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1075 u81 81),Z5939,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2143,Z6719,Z2143,Z2143⟩,⟨(R u127 Z3165 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z394,Z5195,Z394,Z394⟩,⟨Z1341,Z6134,Z1341,Z1341⟩,⟨(R u113 Z2532 113),Z6900,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z7737,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z5398 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,(R (R Z6372 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u113 Z2727 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4355 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 (R Z915 u81 81) 82),(R (R Z5725 u96 96) u106 106),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R u38 Z1940 38),Z6566,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2952 113),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,Z5072,Z244,Z244⟩,⟨(R Z1154 u24 24),Z5990,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2326,(R (R Z6779 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3214,Z7612,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z441 65),(R Z5236 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z6168,Z1395,Z1395⟩,⟨(R u113 Z2572 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,Z7766,Z3420,Z3420⟩⟩,⟨⟨Z692,(R (R Z5457 u96 96) u106 106),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6398 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,(R Z7121 u94 94),Z2768,Z2768⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4712 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z965 u81 81),(R Z5818 u106 106),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2027,Z6615,Z2027,Z2027⟩,⟨Z2991,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R Z295 u102 102),Z5114,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1265,(R (R Z6047 u24 24) u88 88),Z1265,Z1265⟩,⟨(R u38 Z2357 38),(R (R Z6805 u24 24) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),Z7650,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5292 u106 106) u107 107),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1447,Z6298,Z1447,Z1447⟩,⟨(R u113 Z2624 113),(R Z6991 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3531,Z7841,Z3531,Z3531⟩⟩,⟨⟨(R Z721 u94 94),Z5531,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1798 100),Z6438,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,Z7162,Z2806,Z2806⟩,Z3793⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4814,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z1012 82),(R (R (R Z5857 u48 48) u107 107) u112 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2086,Z6667,Z2086,Z2086⟩,⟨Z3086,(R (R Z7540 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),(R Z5147 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,Z6095,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6847,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z7705 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5340,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1504,(R (R Z6349 u24 24) u88 88),Z1504,Z1504⟩,⟨(R Z2672 u36 36),Z7026,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3587⟩,⟨⟨(R u79 Z746 79),Z5585,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6487,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2859,(R (R Z7319 u24 24) u88 88),Z2859,Z2859⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z901 82),(R Z5662 u96 96),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u38 Z1928 38),Z6537,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2911 u88 88),Z7464,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4894 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1086,Z5958,Z1086,Z1086⟩,⟨Z2153,Z6728,Z2153,Z2153⟩,⟨Z3186,(R Z7567 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R Z403 u88 88),(R Z5206 u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,Z6139,Z1364,Z1364⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6932 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3352,Z7746,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5404 u48 48) u107 107) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6378 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4456 u48 48) u112 112),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z940,(R (R (R (R Z5734 u48 48) u96 96) u106 106) u112 112),Z940,Z940⟩,⟨(R u38 Z1944 38),Z6580,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2958 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z256 38),(R Z5081 u106 106),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1176 u88 88),Z5996,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2330,Z6792,Z2330,Z2330⟩,⟨(R Z3225 u94 94),Z7620,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5245 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,Z6244,Z1401,Z1401⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6968,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3460,Z7799,Z3460,Z3460⟩⟩,⟨⟨Z696,(R (R Z5503 u48 48) u112 112),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6408 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2783,(R Z7127 u94 94),Z2783,Z2783⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,(R (R Z5828 u48 48) u112 112),Z970,Z970⟩,⟨(R u38 Z2033 38),Z6623,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3013 u124 124),(R (R Z7523 u24 24) u88 88),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z5123 u48 48) u112 112),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1274,(R Z6060 u94 94),Z1274,Z1274⟩,⟨Z2367,Z6812,Z2367,Z2367⟩,⟨(R u127 Z3252 127),Z7669,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z497 76),(R (R (R Z5299 u48 48) u107 107) u112 112),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1470,Z6311,Z1470,Z1470⟩,⟨(R u113 Z2635 113),Z6997,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3542⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5538 u48 48) u96 96) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6448,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2815 63),(R (R Z7293 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4825,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1046,(R (R (R Z5864 u48 48) u112 112) u124 124),Z1046,Z1046⟩,⟨Z2105,Z6691,Z2105,Z2105⟩,⟨Z3124,(R (R Z7545 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z349,(R (R (R Z5174 u48 48) u106 106) u112 112),Z349,Z349⟩,⟨Z1304,Z6108,Z1304,Z1304⟩,⟨(R u49 Z2509 49),Z6870,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z7711 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5352 u96 96),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1508,(R (R Z6356 u24 24) u88 88),Z1508,Z1508⟩,⟨(R u100 Z2683 100),Z7036,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3602⟩,⟨⟨(R u79 Z750 79),Z5597,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1867 100),(R Z6496 u94 94),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2880,Z7363,Z2880,Z2880⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z5625 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1891,(R Z6512 u94 94),Z1891,Z1891⟩,⟨Z2886,(R (R Z7403 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u76 Z178 76),(R Z4842 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1057,(R (R (R Z5871 u48 48) u112 112) u124 124),Z1057,Z1057⟩,⟨(R (R Z2130 u106 106) u107 107),Z6703,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 Z3151 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z5183 u48 48) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u82 Z1322 82),Z6118,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u49 Z2524 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7728 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5366 u96 96) u106 106),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1513,(R (R Z6363 u24 24) u88 88),Z1513,Z1513⟩,⟨(R Z2695 u124 124),Z7076,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z906 82),(R (R (R Z5694 u48 48) u107 107) u112 112),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u38 Z1933 38),Z6548,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2929 49),(R (R Z7492 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z226 65),Z5059,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,(R (R Z5975 u24 24) u88 88),Z1112,Z1112⟩,⟨Z2203,Z6742,Z2203,Z2203⟩,⟨Z3197,(R Z7586 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z411 1),Z5222,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1382,Z6154,Z1382,Z1382⟩,⟨(R u49 Z2546 49),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z7755,Z3395,Z3395⟩⟩,⟨⟨Z671,Z5419,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6388 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2750,Z7099,Z2750,Z2750⟩,Z3680⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4633 u48 48) u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z951,(R (R (R Z5747 u48 48) u96 96) u112 112),Z951,Z951⟩,⟨Z2006,Z6594,Z2006,Z2006⟩,⟨Z2978,(R (R Z7511 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z276,(R (R Z5098 u48 48) u112 112),Z276,Z276⟩,⟨Z1236,Z6019,Z1236,Z1236⟩,⟨Z2343,(R (R Z6797 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R Z7636 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z478,(R (R (R Z5264 u48 48) u96 96) u112 112),Z478,Z478⟩,⟨Z1412,Z6264,Z1412,Z1412⟩,⟨(R u49 Z2597 49),Z6979,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z7815,Z3505,Z3505⟩⟩,⟨⟨Z708,(R Z5514 u106 106),Z708,Z708⟩,⟨(R u100 Z1754 100),Z6416,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2797,Z7135,Z2797,Z2797⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z998 82),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u100 Z2062 100),Z6643,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3024 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z5135,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u81 81),Z6072,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6829 u94 94),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R Z7689 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5312 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),Z6335,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2654,Z7012,Z2654,Z2654⟩,Z3559⟩,⟨⟨(R u15 Z735 15),(R Z5569 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6456,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2841 127),(R (R Z7310 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R (R (R Z5648 u48 48) u112 112) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),(R Z6527 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2897,(R (R Z7409 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4857 u96 96) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1071 u81 81),(R Z5911 u94 94),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2135 u107 107),Z6715,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3162 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z383,Z5191,Z383,Z383⟩,⟨(R u82 Z1329 82),Z6130,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u113 Z2528 113),Z6894,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,Z7733,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z621 15),(R Z5372 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1517,(R (R Z6368 u24 24) u88 88),Z1517,Z1517⟩,⟨(R u49 Z2706 49),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4240 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 (R Z912 u81 81) 82),(R Z5705 u124 124),(R u82 (R Z912 u81 81) 82),(R u82 (R Z912 u81 81) 82)⟩,⟨(R u38 Z1937 38),Z6559,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2943 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z5066 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,Z5984,Z1141,Z1141⟩,⟨Z2300,(R (R Z6765 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3208,Z7594,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5231 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z6163,Z1392,Z1392⟩,⟨(R u113 Z2569 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3413,Z7763,Z3413,Z3413⟩⟩,⟨⟨Z689,(R (R Z5439 u48 48) u112 112),Z689,Z689⟩,⟨(R Z1631 u24 24),(R (R Z6394 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u38 Z2761 38),Z7116,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4680 u48 48) u107 107) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z961,(R Z5751 u96 96),Z961,Z961⟩,⟨Z2019,Z6600,Z2019,Z2019⟩,⟨Z2987,(R (R (R Z7515 u24 24) u88 88) u94 94),Z2987,Z2987⟩⟩,⟨⟨Z287,(R Z5108 u106 106),Z287,Z287⟩,⟨Z1260,Z6028,Z1260,Z1260⟩,⟨Z2348,(R (R Z6802 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7644,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5288 u48 48) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1428 76),Z6288,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2621 113),(R Z6986 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,Z7830,Z3521,Z3521⟩⟩,⟨⟨(R Z718 u94 94),(R Z5525 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1788 u36 36),Z6426,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2803 u102 102),Z7157,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3771⟩⟩,⟨⟨⟨Z147,(R (R Z4795 u48 48) u112 112),Z147,Z147⟩,⟨Z1006,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1006,Z1006⟩,⟨(R (R Z2080 u102 102) u112 112),Z6659,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3062 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5144 u48 48) u96 96) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1291,Z6087,Z1291,Z1291⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6842,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R Z7695 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5333 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,Z6344,Z1501,Z1501⟩,⟨Z2669,Z7019,Z2669,Z2669⟩,Z3575⟩,⟨⟨(R u79 Z743 79),(R (R Z5581 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1856 100),Z6479,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2850 127),(R (R Z7316 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5659 u48 48) u96 96) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1925 38),Z6534,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2908 u88 88),Z7447,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1076,Z5947,Z1076,Z1076⟩,⟨Z2144,Z6721,Z2144,Z2144⟩,⟨(R u127 Z3166 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z400 u88 88),Z5196,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,Z6135,Z1343,Z1343⟩,⟨(R u113 Z2534 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z7739,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5399 u48 48) u106 106) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1525,(R (R Z6374 u24 24) u88 88),Z1525,Z1525⟩,⟨(R u113 Z2731 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4356 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R (R Z5728 u48 48) u96 96) u112 112),Z917,Z917⟩,⟨(R u38 Z1941 38),Z6568,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2953 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z5074,Z247,Z247⟩,⟨Z1168,Z5991,Z1168,Z1168⟩,⟨Z2327,Z6783,Z2327,Z2327⟩,⟨Z3215,Z7614,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z446 65),(R Z5240 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z6236,Z1396,Z1396⟩,⟨(R u113 Z2573 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,Z7767,Z3455,Z3455⟩⟩,⟨⟨Z693,(R (R (R Z5460 u48 48) u96 96) u112 112),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6399 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2769 38),(R Z7124 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4716 u48 48) u112 112) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z966 u81 81),(R (R (R Z5819 u48 48) u106 106) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2028,Z6616,Z2028,Z2028⟩,⟨Z2998,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2998,Z2998⟩⟩,⟨⟨(R Z296 u102 102),Z5115,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1267,(R (R Z6048 u24 24) u88 88),Z1267,Z1267⟩,⟨Z2358,(R Z6807 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7660,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z5294 u48 48) u106 106) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1452,(R Z6306 u94 94),Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z6993,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z7850,Z3536,Z3536⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5535 u96 96) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1801 100),Z6443,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2808 63),Z7167,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4815 u96 96),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1021 u88 88),(R (R (R (R Z5858 u48 48) u107 107) u112 112) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2095,Z6668,Z2095,Z2095⟩,⟨(R Z3092 u44 44),(R (R Z7542 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5165 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,Z6096,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6859,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7706 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5341 u96 96),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1505,(R (R Z6350 u24 24) u88 88),Z1505,Z1505⟩,⟨(R Z2673 u36 36),Z7031,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3589⟩,⟨⟨(R u79 Z747 79),(R Z5587 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6492,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2862,(R Z7344 u94 94),Z2862,Z2862⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z902 82),(R (R Z5683 u48 48) u112 112),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u38 Z1929 38),Z6538,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2912,Z7470,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4898 u48 48) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1096,Z5959,Z1096,Z1096⟩,⟨Z2154,Z6729,Z2154,Z2154⟩,⟨Z3190,Z7571,Z3190,Z3190⟩⟩,⟨⟨(R Z404 u88 88),Z5207,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1366,Z6140,Z1366,Z1366⟩,⟨Z2541,Z6936,Z2541,Z2541⟩,⟨Z3355,Z7747,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5408 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6379 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4500 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R (R (R Z5736 u96 96) u106 106) u124 124),Z941,Z941⟩,⟨Z1977,Z6586,Z1977,Z1977⟩,⟨Z2961,(R (R Z7506 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z5084 u48 48) u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1177 u88 88),Z5999,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2331,(R (R Z6793 u24 24) u88 88),Z2331,Z2331⟩,⟨(R Z3226 u94 94),Z7621,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5247 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z6248,Z1403,Z1403⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6972,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3463,Z7801,Z3463,Z3463⟩⟩,⟨⟨Z697,(R (R (R Z5504 u48 48) u112 112) u124 124),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6410,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2788,Z7129,Z2788,Z2788⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4757 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z978,(R (R Z5832 u48 48) u112 112),Z978,Z978⟩,⟨(R u38 Z2034 38),Z6624,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7524 u24 24) u88 88),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z300,(R Z5125 u124 124),Z300,Z300⟩,⟨Z1277,Z6063,Z1277,Z1277⟩,⟨(R u38 Z2368 38),Z6814,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),Z7671,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5307 u48 48) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1471,Z6312,Z1471,Z1471⟩,⟨(R u113 Z2636 113),Z6998,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3543⟩,⟨⟨(R u15 Z728 15),(R Z5539 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1847 100),(R Z6450 u94 94),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2826 63),Z7304,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3810⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4827 u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1048,(R (R Z5865 u48 48) u112 112),Z1048,Z1048⟩,⟨Z2107,Z6694,Z2107,Z2107⟩,⟨(R u63 Z3127 63),(R (R Z7546 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,(R Z5175 u106 106),Z353,Z353⟩,⟨Z1307,Z6110,Z1307,Z1307⟩,⟨(R u49 Z2511 49),Z6873,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R Z7712 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5356 u106 106),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1509,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1509,Z1509⟩,⟨(R u100 Z2685 100),(R (R Z7054 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3603⟩,⟨⟨(R u79 Z751 79),(R (R Z5601 u96 96) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z6498 u94 94),Z1871,Z1871⟩,⟨(R Z2882 u24 24),Z7395,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R (R Z5636 u106 106) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z6518 u94 94),Z1911,Z1911⟩,⟨Z2888,(R (R Z7404 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z179,Z4848,Z179,Z179⟩,⟨Z1058,Z5874,Z1058,Z1058⟩,⟨(R (R Z2131 u106 106) u107 107),Z6706,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3152 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z5187 u48 48) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u82 Z1323 82),Z6123,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u113 Z2525 113),(R Z6890 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z7729 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z5369 u48 48) u96 96) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1514,(R (R Z6364 u24 24) u88 88),Z1514,Z1514⟩,⟨Z2700,Z7078,Z2700,Z2700⟩,Z3618⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4172,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z907 82),(R (R Z5702 u48 48) u112 112),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u38 Z1934 38),Z6555,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2930 49),(R (R Z7494 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),Z5060,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1121 82),(R (R Z5976 u24 24) u88 88),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2212 u44 44),Z6746,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3198,(R Z7587 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z414 1),Z5223,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z6155,Z1388,Z1388⟩,⟨(R u49 Z2547 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z7756,Z3397,Z3397⟩⟩,⟨⟨Z677,(R Z5424 u106 106),Z677,Z677⟩,⟨(R Z1628 u24 24),(R (R Z6390 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2753,Z7100,Z2753,Z2753⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4636 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z952,(R (R (R (R Z5748 u48 48) u96 96) u112 112) u124 124),Z952,Z952⟩,⟨Z2007,Z6595,Z2007,Z2007⟩,⟨Z2981,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2981,Z2981⟩⟩,⟨⟨Z281,Z5102,Z281,Z281⟩,⟨Z1247,Z6023,Z1247,Z1247⟩,⟨Z2344,(R (R Z6798 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z7639 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5266 u96 96) u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1418 u12 12),Z6268,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2598 49),Z6980,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z7817,Z3506,Z3506⟩⟩,⟨⟨Z710,(R (R Z5517 u48 48) u112 112),Z710,Z710⟩,⟨(R (R Z1763 u102 102) u106 106),Z6418,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2800 u102 102),Z7136,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z999 82),(R Z5844 u106 106),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u100 Z2063 100),Z6648,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3025 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5136 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),Z6076,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6836 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),(R Z7690 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5323 u48 48) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1496 u94 94),Z6336,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2656,Z7014,Z2656,Z2656⟩,Z3560⟩,⟨⟨(R u15 Z739 15),(R Z5571 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6460,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2846 127),(R (R Z7312 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z5650 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1920 u102 102),(R Z6528 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2899,(R (R Z7410 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u76 Z184 76),(R Z4858 u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1072 u81 81),Z5915,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2141,(R (R Z6717 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u127 Z3163 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z390,(R Z5192 u124 124),Z390,Z390⟩,⟨(R u82 Z1334 82),Z6131,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u113 Z2530 113),Z6895,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,Z7734,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z622 15),(R Z5390 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1518,(R (R Z6370 u24 24) u88 88),Z1518,Z1518⟩,⟨(R u49 Z2707 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4300 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 (R Z913 u81 81) 82),Z5706,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u38 Z1938 38),Z6563,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2946 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5069 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,(R Z5986 u94 94),Z1142,Z1142⟩,⟨Z2318,(R Z6768 u94 94),Z2318,Z2318⟩,⟨Z3209,Z7595,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z437 65),Z5234,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z6164,Z1393,Z1393⟩,⟨(R u113 Z2570 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,Z7764,Z3417,Z3417⟩⟩,⟨⟨Z690,(R Z5447 u106 106),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6395 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2765 38),(R Z7118 u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4696 u48 48) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z963,(R (R Z5752 u96 96) u124 124),Z963,Z963⟩,⟨Z2024,Z6607,Z2024,Z2024⟩,⟨Z2989,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z290,(R (R Z5111 u48 48) u112 112),Z290,Z290⟩,⟨Z1262,Z6031,Z1262,Z1262⟩,⟨(R u38 Z2353 38),(R (R Z6803 u24 24) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3244 63),Z7645,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z484,(R Z5290 u124 124),Z484,Z484⟩,⟨(R u76 Z1434 76),Z6292,(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨(R u113 Z2622 113),(R Z6988 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3522,Z7837,Z3522,Z3522⟩⟩,⟨⟨Z719,(R (R Z5528 u48 48) u112 112),Z719,Z719⟩,⟨(R Z1789 u36 36),Z6435,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2804 u102 102),Z7159,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3773⟩⟩,⟨⟨⟨Z153,(R (R Z4809 u48 48) u112 112),Z153,Z153⟩,⟨(R u82 Z1010 82),(R (R Z5850 u106 106) u124 124),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2083,Z6660,Z2083,Z2083⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7538 u24 24) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5145 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1292,Z6088,Z1292,Z1292⟩,⟨Z2401,Z6844,Z2401,Z2401⟩,⟨(R u127 Z3262 127),(R Z7696 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5336 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1502,Z6346,Z1502,Z1502⟩,⟨(R Z2670 u36 36),Z7020,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3578⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5582 u48 48) u112 112) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6480,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2852 127),(R (R Z7317 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5660 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1926 38),Z6535,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2909 u88 88),Z7449,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z194,(R Z4888 u106 106),Z194,Z194⟩,⟨Z1084,Z5955,Z1084,Z1084⟩,⟨Z2145,Z6723,Z2145,Z2145⟩,⟨Z3177,(R (R Z7565 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z401,(R Z5197 u96 96),Z401,Z401⟩,⟨Z1356,Z6136,Z1356,Z1356⟩,⟨(R u113 Z2535 113),Z6920,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,Z7741,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z647 79),(R Z5400 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1553,(R (R Z6375 u24 24) u88 88),Z1553,Z1553⟩,⟨(R u113 Z2732 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4419,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,(R Z5731 u96 96),Z922,Z922⟩,⟨(R u38 Z1942 38),Z6571,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2955 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z251 38),Z5076,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1171,Z5992,Z1171,Z1171⟩,⟨Z2328,Z6790,Z2328,Z2328⟩,⟨Z3217,Z7616,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5243 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R (R Z6238 u24 24) u88 88),Z1398,Z1398⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6958 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3456,Z7768,Z3456,Z3456⟩⟩,⟨⟨Z694,(R (R (R Z5490 u48 48) u106 106) u112 112),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6400 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2775,(R Z7125 u94 94),Z2775,Z2775⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4720 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z967 u81 81),(R Z5823 u107 107),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2029,Z6619,Z2029,Z2029⟩,⟨Z3009,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R Z297 u102 102),(R Z5116 u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1268,Z6052,Z1268,Z1268⟩,⟨(R u38 Z2365 38),Z6808,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3250 127),Z7663,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z491,(R (R Z5296 u106 106) u124 124),Z491,Z491⟩,⟨Z1454,(R Z6308 u94 94),Z1454,Z1454⟩,⟨(R u113 Z2633 113),Z6994,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3539,Z7852,Z3539,Z3539⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5536 u96 96) u107 107),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1817 u107 107),Z6444,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2811 63),Z7169,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3797⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4819 u106 106),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1023,(R (R (R Z5859 u48 48) u107 107) u112 112),Z1023,Z1023⟩,⟨Z2099,Z6670,Z2099,Z2099⟩,⟨(R Z3094 u44 44),(R (R Z7543 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5168 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,Z6098,Z1300,Z1300⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6861,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7708 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5348 u48 48) u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1506,(R (R Z6352 u24 24) u88 88),Z1506,Z1506⟩,⟨(R u100 Z2679 100),Z7032,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3598⟩,⟨⟨(R u79 Z748 79),(R (R Z5594 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1863 100),(R Z6494 u94 94),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2870,(R Z7350 u94 94),Z2870,Z2870⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z903 82),Z5686,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u38 Z1930 38),Z6539,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2920 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4899 u48 48) u112 112) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5960,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2155,Z6730,Z2155,Z2155⟩,⟨Z3194,(R Z7581 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R Z405 u88 88),Z5209,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1369,Z6144,Z1369,Z1369⟩,⟨(R u49 Z2542 49),Z6942,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7750,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5412 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6380 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4537 u48 48) u96 96) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z948,(R (R Z5737 u96 96) u106 106),Z948,Z948⟩,⟨Z1978,Z6587,Z1978,Z1978⟩,⟨Z2965,(R (R Z7508 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z263 38),(R Z5086 u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1179 u88 88),Z6003,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2339,(R (R Z6794 u24 24) u88 88),Z2339,Z2339⟩,⟨(R Z3227 u94 94),Z7628,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z455,(R (R Z5254 u48 48) u112 112),Z455,Z455⟩,⟨Z1405,(R Z6252 u94 94),Z1405,Z1405⟩,⟨Z2594,Z6974,Z2594,Z2594⟩,⟨Z3464,Z7812,Z3464,Z3464⟩⟩,⟨⟨Z702,(R (R Z5505 u48 48) u112 112),Z702,Z702⟩,⟨Z1712,Z6411,Z1712,Z1712⟩,⟨Z2790,Z7131,Z2790,Z2790⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4761 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R (R (R Z5833 u48 48) u112 112) u124 124),Z979,Z979⟩,⟨Z2040,Z6626,Z2040,Z2040⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7525 u24 24) u88 88),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z302 15),(R Z5127 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1282 u81 81),Z6064,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2371 u48 48),Z6815,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3254 127),Z7672,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z502,(R (R (R Z5308 u48 48) u112 112) u124 124),Z502,Z502⟩,⟨Z1490,Z6318,Z1490,Z1490⟩,⟨Z2645,Z6999,Z2645,Z2645⟩,Z3553⟩,⟨⟨(R u15 Z730 15),(R Z5541 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6452 u94 94),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2834 127),(R (R Z7307 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4834 u48 48) u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1051,(R Z5868 u124 124),Z1051,Z1051⟩,⟨Z2108,Z6695,Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R (R Z7548 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z360,(R (R Z5176 u106 106) u124 124),Z360,Z360⟩,⟨(R u82 Z1316 82),(R (R Z6114 u24 24) u88 88),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u49 Z2514 49),Z6880,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z7714 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5359 u48 48) u112 112),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1510,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1510,Z1510⟩,⟨Z2686,(R (R Z7068 u24 24) u88 88),Z2686,Z2686⟩,Z3613⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5604 u48 48) u96 96) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1873 38),(R Z6500 u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2883 u24 24),(R (R Z7399 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29113 ok29113)
