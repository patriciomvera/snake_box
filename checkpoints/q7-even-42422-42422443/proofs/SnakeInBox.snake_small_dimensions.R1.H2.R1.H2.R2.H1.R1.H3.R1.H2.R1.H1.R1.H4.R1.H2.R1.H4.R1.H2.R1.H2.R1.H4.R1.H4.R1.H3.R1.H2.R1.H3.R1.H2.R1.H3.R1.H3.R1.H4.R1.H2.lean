import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s28870 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 8560199078488010473528) (lf 90117)) (node (lf 12953329817) (lf 9298122867041077215256) (lf 12953329817) (lf 12953329817)) (node (lf 120410282221707) (lf 1135026961187029076) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974511) (lf 8560036922513145774088) (lf 1974511) (lf 1974511))) (node (node (lf 83572548509830) (lf 981874339434151964) (lf 83572548509830) (lf 83572548509830)) (node (lf 1581201) (lf 918833285130780712) (lf 1581201) (lf 1581201)) (node (lf 958549) (lf 107758515421196) (lf 958549) (lf 958549)) (node (lf 66528306077753) (lf 1044926379994693644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 131952334995540) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 9298122879135705120814) (lf 1515577) (lf 1515577)) (node (lf 8389402709) (lf 860285396503117862) (lf 8389402709) (lf 8389402709)) (node (lf 8658034801) (lf 7748515297854340235284) (lf 8658034801) (lf 8658034801))) (node (node (lf 828750302635278472) (lf 1116971880478933008) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516151) (lf 1135009369000935482) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1004418178912763974) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 6789203551122010554406) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335431) (lf 3219847) (lf 9003056050843736145988) (lf 1335431)) (node (lf 30239724216359) (lf 85768349745180) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167947789) (lf 1135026961187078234) (lf 5167947789) (lf 5167947789)) (node (lf 16846315731) (lf 9002812823478508863496) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000833945388945089052676) (lf 138546787147816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929061901273753084066) (lf 105559559241768) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951382) (lf 122605478903828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410180968632) (lf 1044942872669356044) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 83418980840616371656237060) (lf 1135039058432458864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279119897) (lf 9298023803242437673012) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 1098983323579875366) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 828753594659684388) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 819738698689347608) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 8043744292016778559552) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 1044950575089516626) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 9002920926362240368678) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 810737552788455440) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 864776895999770652) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893214353) (lf 1004393985495842824) (lf 13893214353) (lf 13893214353)) (node (lf 112434676557187077582258228) (lf 891787500258377736) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892722831) (lf 100066497560630) (lf 13892722831) (lf 13892722831)) (node (lf 11363716797751741530132) (lf 138546787287080) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 991317) (lf 1044940126843371540) (lf 991317) (lf 991317)) (node (lf 2072701) (lf 882786895388770324) (lf 2072701) (lf 2072701))) (node (node (lf 3691175955) (lf 79171279978512) (lf 3691175955) (lf 3691175955)) (node (lf 1116998273120780468) (lf 8855401024664405458996) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876131) (lf 860288695843356722) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 1044932977064558628) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 810731502253277208) (lf 778263) (lf 778263)) (node (lf 5839118407) (lf 981896874993287244) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930661) (lf 828737101985054728) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260747) (lf 1098987168514752554) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355901063) (lf 963859940656201752) (lf 13355901063) (lf 13355901063)) (node (lf 58827831894059) (lf 1134992876326518812) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 105012488142856) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982748852) (lf 1044916484389896204) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805715081) (lf 105564055797824) (lf 10805715081) (lf 10805715081)) (node (lf 93694038668630720082395158) (lf 8043645202929371578414) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126021967331868874) (lf 122608700391460) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105583) (lf 1044916484390076436) (lf 2105583) (lf 2105583))) (node (node (lf 1677893641) (lf 918813495263854608) (lf 1677893641) (lf 1677893641)) (node (lf 12953542837) (lf 981884780365381686) (lf 12953542837) (lf 12953542837)) (node (lf 7852564549) (lf 891820491177246788) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 909835981346619428) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140627507527822) (lf 918817892505059352) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581641) (lf 1080977167783460942) (lf 581641) (lf 581641)) (node (lf 16175194319) (lf 666607518889443336) (lf 16175194319) (lf 16175194319)) (node (lf 3342685) (lf 9002902918560800620594) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 90119) (lf 3539313) (lf 9002956965054864048184) (lf 90119)) (node (lf 319523) (lf 1116976278525444120) (lf 319523) (lf 319523)) (node (lf 8043708269824413548682) (lf 1117024657037197396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 882780298319052808) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 98960543219752) (lf 5033271307) (lf 5033271307)) (node (lf 131954281660560) (lf 1135006070465789992) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852433429) (lf 111063492804620) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554793) (lf 828760191729549324) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29139004465171) (lf 117658683703382) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136309) (lf 6863008549512073887796) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402653) (lf 882810541465698342) (lf 8389402653) (lf 8389402653)) (node (lf 8657969217) (lf 8560181044298291658772) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 6641530511643681980440) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 9150503900445091135552) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 122608834936902) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 9002812839971183280166) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3539325) (lf 1044943972449714246) (lf 1089541)) (node (lf 56628540153895) (lf 783712102706954268) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758972100) (lf 9298276037806919712880) (lf 13758972100) (lf 13758972100)) (node (lf 2007157) (lf 7748461248061741924360) (lf 2007157) (lf 2007157))) (node (node (lf 9887797112474236461060) (lf 819754099167117364) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1482805) (lf 112155823800360) (lf 1482805) (lf 1482805)) (node (lf 712789) (lf 801722103908155412) (lf 712789) (lf 712789)) (node (lf 8255332411) (lf 108858899480588) (lf 8255332411) (lf 8255332411))) (node (node (lf 86321931657349) (lf 684626314640162832) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279021593) (lf 918833286473154612) (lf 66524279021593) (lf 66524279021593)) (node (lf 794657) (lf 105015708942378) (lf 794657) (lf 794657)) (node (lf 3326211) (lf 91266713174052) (lf 3326211) (lf 3326211))) (node (node (lf 1946329101) (lf 963853888912687128) (lf 1946329101) (lf 1946329101)) (node (lf 1663171) (lf 981890278326222912) (lf 1663171) (lf 1663171)) (node (lf 136355080093924) (lf 127556167499880) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522881) (lf 828760191729549354) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 89619862028304) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 918820091528314908) (lf 57728185999399) (lf 57728185999399)) (node (lf 16107815056) (lf 860288693024784392) (lf 16107815056) (lf 16107815056)) (node (lf 139104933028083) (lf 9002920909869565952008) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 1080963977066709046) (lf 13892706439) (lf 13892706439)) (node (lf 12148170901) (lf 131948912312360) (lf 12148170901) (lf 12148170901)) (node (lf 794649) (lf 81371108990996) (lf 794649) (lf 794649)) (node (lf 16980599029) (lf 81371108507668) (lf 16980599029) (lf 16980599029))) (node (node (lf 10268893331) (lf 9297942718657935556624) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 1116991671688233012) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1004411580500721714) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 891813885987192868) (lf 3227925) (lf 3227925))) (node (node (lf 1319063) (lf 819738700702728216) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 1135019264605585484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408012) (lf 1044909887320064008) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490127) (lf 134148204101674) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13745036271623) (lf 1080953530968047640) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 981870487116922908) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 105013292728332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 2818867212) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 112155823800355) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 918829987938271278) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 111057050353700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 7231925398996240449556) (lf 2056431) (lf 2056431))) (node (node (lf 84626873552489231146975240) (lf 981863889644453904) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072763) (lf 1135007169977679926) (lf 2072763) (lf 2072763)) (node (lf 15638241477) (lf 1004413780731969604) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 1044946171204288548) (lf 3326247) (lf 3326247))) (node (node (lf 4362346525) (lf 927825091759816728) (lf 4362346525) (lf 4362346525)) (node (lf 7046995977) (lf 981897974907617358) (lf 7046995977) (lf 7046995977)) (node (lf 16040911055) (lf 801715503818375176) (lf 16040911055) (lf 16040911055)) (node (lf 3228003) (lf 1044932977333436466) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 548883) (lf 3342709) (lf 7453376426261984362564) (lf 548883)) (node (lf 1466531) (lf 783712100156768284) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 8855419057754612645974) (lf 1679437) (lf 1679437)) (node (lf 8255332435) (lf 74774038790152) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624369291) (lf 105557613084712) (lf 13624369291) (lf 13624369291)) (node (lf 63225610018867) (lf 100062001020968) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135043605) (lf 127556167467020) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 891813885987192844) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46732801155093) (lf 1135024764781297750) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772715033) (lf 9150404814656219037748) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389238813) (lf 1004411579695415334) (lf 8389238813) (lf 8389238813)) (node (lf 17249018097) (lf 909808495837659156) (lf 17249018097) (lf 17249018097))) (node (node (lf 6107389979) (lf 7895909108658213191704) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320504) (lf 927847082797678656) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047274537) (lf 945866985240674378) (lf 7047274537) (lf 7047274537)) (node (lf 3277113) (lf 828753598149492774) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 9003056054142271029322) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 810733700471226396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198023) (lf 105012487356424) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867109) (lf 7305793433487435923464) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3154255887) (lf 927840490224205876) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 1135019264605519912) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967255) (lf 1004410478975811604) (lf 8120967255) (lf 8120967255)) (node (lf 16980599019) (lf 1044950569250865164) (lf 16980599019) (lf 16980599019))) (node (node (lf 6641530511650192507012) (lf 7526974222785304559632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 927840485727911988) (lf 101717107974297) (lf 101717107974297)) (node (lf 942183) (lf 122608700391466) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 108856349114404) (lf 3227913) (lf 3227913))) (node (node (lf 87971467575444) (lf 783709903683698712) (lf 87971467575444) (lf 87971467575444)) (node (lf 97926681115943859833552900) (lf 1080969471202164800) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 1099005860212703327) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 1044936275599491114) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79187223900077411688054791) (lf 1134996725959720976) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727112224777) (lf 9298077833243826683932) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 1004410478170505224) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028021) (lf 9003056017858387312648) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 102265520816186) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443187381) (lf 6715425586424339398702) (lf 16443187381) (lf 16443187381)) (node (lf 1794139) (lf 122606686879780) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 6789149498030877360148) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 810727104206766096) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 864791189650931766) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 882806688410271800) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 101162317971492) (lf 3424537) (lf 3424537))) (node (node (lf 1269911) (lf 837753099212242968) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 9150566957436944203852) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211051) (lf 6124985639985762959368) (lf 7584211051) (lf 7584211051)) (node (lf 3277139) (lf 8560118010396182773810) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677860873) (lf 89620666974236) (lf 1677860873) (lf 1677860873)) (node (lf 11142328850567594852366) (lf 1134992876326617116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5704933397) (lf 6375637004) (lf 5704933397) (lf 5704933397)) (node (lf 16712130743) (lf 108856349065228) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1135020366734786638) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 927837187193028654) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510305309) (lf 127550328922148) (lf 6510305309) (lf 6510305309)) (node (lf 2023647) (lf 7231952420594004721684) (lf 2023647) (lf 2023647))) (node (node (lf 88520954912905) (lf 1134986279256752144) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482909) (lf 1135007169977778230) (lf 1482909) (lf 1482909)) (node (lf 7047274567) (lf 1044942872669577284) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 1098993765584617508) (lf 3162411) (lf 3162411))) (node (node (lf 6509830169) (lf 83569326850072) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 981902372551442516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 909801896485879816) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 7453367412465659838520) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 8560199085085080240196) (lf 1204357)) (node (lf 10773348921001831055364) (lf 927827290380107804) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315497035) (lf 1117010363385905238) (lf 7315497035) (lf 7315497035)) (node (lf 16443662547) (lf 7305712368694143107080) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143932939) (lf 119857706909736) (lf 42333143932939) (lf 42333143932939)) (node (lf 63225878437907) (lf 918839882200645672) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 134153237331980) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 101162317971468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 83418980732527781374738436) (lf 136350381572192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953542169) (lf 7896071253637961613364) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492371139302883356) (lf 1004418176765280294) (lf 12839492371139302883356) (lf 12839492371139302883356)) (node (lf 3187075) (lf 9003056024455457079316) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 9150287705672744402968) (lf 14698127515) (lf 14698127515)) (node (lf 1581217) (lf 105559559405632) (lf 1581217) (lf 1581217)) (node (lf 7584161833) (lf 1044957722653294666) (lf 7584161833) (lf 7584161833)) (node (lf 3506491) (lf 9002893904764476096550) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 10939433027) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652258) (lf 7084369465202851627036) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893165199) (lf 1004384089891045384) (lf 13893165199) (lf 13893165199)) (node (lf 68727329300533) (lf 882780301003620360) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5301985295) (lf 98966986031156) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864357) (lf 119852807913512) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120885273) (lf 909808494965243924) (lf 8120885273) (lf 8120885273)) (node (lf 16846250203) (lf 747678904554389524) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733705035423876) (lf 8855139796094808195088) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 136901614297241) (lf 1080962874132299828) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892581) (lf 127556167467050) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 828760191729549348) (lf 3293453) (lf 3293453))) (node (node (lf 778273) (lf 7084360455804573614104) (lf 778273) (lf 778273)) (node (lf 1026932878448541828) (lf 9298239982621621616704) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 666607512983797768) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 1044942872669356074) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 819744752580083736) (lf 13355786375) (lf 13355786375)) (node (lf 10920940888539839889416) (lf 981870486714220572) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 102158438020456222074355730) (lf 1004413776705437704) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513076) (lf 801722100888010764) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784712) (lf 105558753960000) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 810743596881182766) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 122607492284452) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 9002758786880050085908) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 864770298930003984) (lf 14429905047) (lf 14429905047)) (node (lf 16845856947) (lf 9298023804341949300790) (lf 16845856947) (lf 16845856947)) (node (lf 7047258149) (lf 1044940129259290680) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 945863679390810148) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 7896071238244798824472) (lf 1237135) (lf 1237135)) (node (lf 581701) (lf 1135019264605683788) (lf 581701) (lf 581701)) (node (lf 7449927727) (lf 7231790284410349322248) (lf 7449927727) (lf 7449927727)) (node (lf 3178845) (lf 8560172053591711318066) (lf 3178845) (lf 3178845)))) (node (node (node (lf 84122371432583) (lf 837759151358033948) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664227982) (lf 963865983540641832) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 105015306240012) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 134148203511820) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 6443139107) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1080959575597416494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389353549) (lf 134148203995172) (lf 8389353549) (lf 8389353549)) (node (lf 8658067577) (lf 8560117993903508357140) (lf 8658067577) (lf 8658067577))) (node (node (lf 6789122479188201341064) (lf 981863890047156240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1135012671697354908) (lf 918836584202731578) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16040927463) (lf 1098986074036666436) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 801731996492840998) (lf 3359023) (lf 3359023))) (node (node (lf 10805813401) (lf 8043744270026546003992) (lf 10805813401) (lf 10805813401)) (node (lf 120410416455883) (lf 1135024762163740756) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200723048) (lf 747672307753074696) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3309933) (lf 9002893914660080746552) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 909828287046959160) (lf 155653)) (node (lf 864779649611399312) (lf 981868288093667352) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 129207314800843) (lf 131948912312404) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 747672312182259720) (lf 17248952553) (lf 17248952553))) (node (node (lf 83572548509828) (lf 89620667432988) (lf 83572548509828) (lf 83572548509828)) (node (lf 1974465) (lf 98961684070440) (lf 1974465) (lf 1974465)) (node (lf 696341) (lf 108864469516300) (lf 696341) (lf 696341)) (node (lf 8121131065) (lf 91266713174028) (lf 8121131065) (lf 8121131065))) (node (node (lf 7748434236364146507923) (lf 136350381572180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 1116988373153349678) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256157) (lf 1004400584578973734) (lf 6510256157) (lf 6510256157)) (node (lf 8658034785) (lf 8560172037099036901396) (lf 8658034785) (lf 8658034785))) (node (node (lf 828750302635262088) (lf 1134986279256850448) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516143) (lf 9150566947541339553850) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1044943978019749958) (lf 16040911015) (lf 16040911015)) (node (lf 3375413) (lf 7231925408891845099558) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1098986069003436100) (lf 1204363)) (node (lf 25841275035655) (lf 1116978477548240924) (lf 25841275035655) (lf 25841275035655)) (node (lf 59928551661581) (lf 9150666044325327929434) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315699) (lf 7231952413996934955016) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797105876965343236) (lf 95668451049518) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929043885775664726162) (lf 1080969471201902632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 860278798225293332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 107759387836428) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657363) (lf 5756068777307456864272) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953443865) (lf 918833285667848244) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 1098969576328912934) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 882796790993436708) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 864774695634141208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 963875879816708160) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 1044957723190165586) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440961) (lf 1044926380263669798) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 819744752043212816) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 8043645193033766928412) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107815116) (lf 105012487602184) (lf 16107815116) (lf 16107815116)) (node (lf 112434528969722038816768052) (lf 9002902895471056437256) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222795) (lf 963870386754863158) (lf 11745222795) (lf 11745222795)) (node (lf 12416622771) (lf 117654187327528) (lf 12416622771) (lf 12416622771)) (node (lf 696345) (lf 1044916484390510612) (lf 696345) (lf 696345)) (node (lf 70926889558125) (lf 891794094777729044) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691175943) (lf 1134986279256391696) (lf 3691175943) (lf 3691175943)) (node (lf 9150449853405433594008) (lf 981883681256456244) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1925351) (lf 882810542271004722) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 97863783039012) (lf 3490065) (lf 3490065))) (node (node (lf 778255) (lf 8855247886883911794712) (lf 778255) (lf 778255)) (node (lf 5839052807) (lf 112156629172300) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930637) (lf 882780298318807048) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293515) (lf 1044946171204288554) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13356032135) (lf 963877532842246168) (lf 13356032135) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 8043744272225569259548) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 981902380672499858) (lf 74774039224328) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 81371108376588) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 105559559266368) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407855654) (lf 864786792409727022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999919527894007962) (lf 108864469516324) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105567) (lf 81371108556820) (lf 2105567) (lf 2105567))) (node (node (lf 3825410069) (lf 9150503874056812068880) (lf 3825410069) (lf 3825410069)) (node (lf 1581243) (lf 100062001266742) (lf 1581243) (lf 1581243)) (node (lf 7852564517) (lf 891820484734795844) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 1044943972181000228) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 7896125281440327368728) (lf 1318945) (lf 1318945)) (node (lf 7047012361) (lf 8043744299713359953998) (lf 7047012361) (lf 7047012361)) (node (lf 16175194287) (lf 9002677715489687502856) (lf 16175194287) (lf 16175194287)) (node (lf 3318163) (lf 8560199075189475590194) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3178869) (lf 1044936275868319800) (lf 155655)) (node (lf 352291) (lf 1134990677303361560) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 1135039055815114836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 891787497708011528) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 100066497314856) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 864791188308672552) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 111057050353676) (lf 7852433477) (lf 7852433477)) (node (lf 136905775554745) (lf 97863783038988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29139004497941) (lf 117660831187030) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558569) (lf 7084369478396991160372) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389304397) (lf 882796792805621798) (lf 8389304397) (lf 8389304397)) (node (lf 8657838145) (lf 891794097328144404) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 6715317487938654404632) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 9298077853035035983936) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 1098987173548294214) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 7231952430489609371686) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3359103) (lf 9003056051943247773766) (lf 872488965)) (node (lf 30239724199943) (lf 9150368772665060474908) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 12818571276) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 8560117987306438590472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 819754092724666420) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 981896874993221672) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120885333) (lf 1004400583371014164) (lf 8120885333) (lf 8120885333)) (node (lf 8255266875) (lf 1098987168514752524) (lf 8255266875) (lf 8255266875))) (node (node (lf 99516339658901) (lf 702640709391581200) (lf 99516339658901) (lf 99516339658901)) (node (lf 94298575369917379513745432) (lf 8855355988668131672116) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 876645) (lf 122607894986794) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 1098969576328445988) (lf 3350935) (lf 3350935))) (node (node (lf 10477894764999764770828) (lf 83569326489624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1728707) (lf 8855419045659984740416) (lf 1728707) (lf 1728707)) (node (lf 136355549880550) (lf 127550597431391) (lf 136355549880550) (lf 136355549880550)) (node (lf 3547567) (lf 1044932977064558634) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 963859940119330832) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 8043699236229295472668) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107798672) (lf 1004403881100640264) (lf 16107798672) (lf 16107798672)) (node (lf 136905641320629) (lf 8560235080896750436360) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892968591) (lf 1116992774085738550) (lf 13892968591) (lf 13892968591)) (node (lf 16443154611) (lf 136347495694376) (lf 16443154611) (lf 16443154611)) (node (lf 8120967193) (lf 122605479493652) (lf 8120967193) (lf 8120967193)) (node (lf 17249050869) (lf 1098959680723779604) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893319) (lf 7084360451406527102992) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 1135006070466150452) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 1044940128856637490) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 909828284765110308) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 819738701508034584) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 963882476886474828) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590604) (lf 74774038544392) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3539279) (lf 7231952437086679138354) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1677795335) (lf 1116982327987077144) (lf 1677795335) (lf 1677795335)) (node (lf 1433647) (lf 9150566931048665137180) (lf 1433647) (lf 1433647)) (node (lf 696403) (lf 81370235961356) (lf 696403) (lf 696403)) (node (lf 16712130803) (lf 97859890610188) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 112161125564492) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 9150503890549486485550) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510305365) (lf 115461539381284) (lf 6510305365) (lf 6510305365)) (node (lf 2056415) (lf 7305712375291212873748) (lf 2056415) (lf 2056415))) (node (node (lf 84122774184073) (lf 79171280338960) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581237) (lf 963870382258569270) (lf 1581237) (lf 1581237)) (node (lf 16443547845) (lf 945863686705791044) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 111057922768932) (lf 3424553) (lf 3424553))) (node (node (lf 6509830173) (lf 927825092565123096) (lf 6509830173) (lf 6509830173)) (node (lf 860169) (lf 1080977167783559246) (lf 860169) (lf 860169)) (node (lf 16040911023) (lf 828737101985251336) (lf 16040911023) (lf 16040911023)) (node (lf 3260771) (lf 9003056040948131495986) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 8560181070686570725444) (lf 77978150488493595035746308)) (node (lf 29139809902597) (lf 819740897712603164) (lf 29139809902597) (lf 29139809902597)) (node (lf 5167996997) (lf 9150566962934502342742) (lf 5167996997) (lf 5167996997)) (node (lf 7718199347) (lf 1098953083654062088) (lf 7718199347) (lf 7718199347))) (node (node (lf 111061010333835) (lf 113260637044776) (lf 111061010333835) (lf 111061010333835)) (node (lf 32439150206995) (lf 1116992771199516712) (lf 32439150206995) (lf 32439150206995)) (node (lf 1761367) (lf 127550328922124) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 909828284765110284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46732801187861) (lf 119857706958938) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 837768492375031860) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492374438240485452) (lf 909832139229970470) (lf 12839492374438240485452) (lf 12839492374438240485452)) (node (lf 17249018049) (lf 9002920916466635718676) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361555) (lf 8043483061248158040088) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 9150512907644345892928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258153) (lf 1004418179181199434) (lf 7047258153) (lf 7047258153)) (node (lf 3359035) (lf 9002839861568947552294) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 89620398759960) (lf 1098989367538319434) (lf 1409392645)) (node (lf 100617059360903) (lf 7896017197248293535772) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714443) (lf 74773166129160) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867093) (lf 7453367386077380771848) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301739535) (lf 98961684070435) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 113256140750888) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510272537) (lf 891794096455729172) (lf 6510272537) (lf 6510272537)) (node (lf 16980599003) (lf 127550597431308) (lf 16980599003) (lf 16980599003))) (node (node (lf 810733705035423890) (lf 702640712344371216) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 136901614297269) (lf 963869282075836468) (lf 136901614297269) (lf 136901614297269)) (node (lf 942187) (lf 122608834625578) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 111055640805412) (lf 3178765) (lf 3178765))) (node (node (lf 270363) (lf 783709904489005080) (lf 270363) (lf 270363)) (node (lf 125907840311429) (lf 1116998268757999680) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742795) (lf 1099005867393450088) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 1098979471933243434) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 734172511369134104) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 7896134290838605381660) (lf 57728185999369) (lf 57728185999369)) (node (lf 102157552558725185994768402) (lf 891817738707189768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205941) (lf 1098953083654602760) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10035172900632860393480) (lf 102265520914490) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025301) (lf 7527082325669036064814) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586635) (lf 12818137124) (lf 6107586635) (lf 6107586635)) (node (lf 1056863) (lf 7231871355800711905300) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 819734303461523472) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 8043645207327418089526) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315726437) (lf 1004410481391730744) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 1098979471933243428) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 9150422813661565763608) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 9298140910026889052236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 666607514460258312) (lf 7584211047) (lf 7584211047)) (node (lf 3293523) (lf 828760195219259442) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2751602697) (lf 85766403588124) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594819598) (lf 9298275991627431346204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933445) (lf 105014500835340) (lf 5704933445) (lf 5704933445)) (node (lf 16577880279) (lf 111055640756236) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 117658683621460) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 9298086850338686091310) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107603021) (lf 127558314950692) (lf 6107603021) (lf 6107603021)) (node (lf 2023615) (lf 7305739396888977145876) (lf 2023615) (lf 2023615))) (node (node (lf 101715631349909) (lf 8043744265628499492880) (lf 101715631349909) (lf 101715631349909)) (node (lf 2072757) (lf 864793388674187322) (lf 2072757) (lf 2072757)) (node (lf 7047274535) (lf 1044957722250641476) (lf 7047274535) (lf 7047274535)) (node (lf 3260715) (lf 127550597431332) (lf 3260715) (lf 3260715))) (node (node (lf 4362346513) (lf 1080947480969510936) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 117654187327572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946281) (lf 1044909887320260616) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178861) (lf 7748515317645549535288) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 909834884116725828) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 85767544438812) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167996941) (lf 1135024762163822678) (lf 5167996941) (lf 5167996941)) (node (lf 16443662515) (lf 7748434226463977652232) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559941) (lf 10939531304) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 105558753935400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 134148203995148) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 1098979471933243404) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83418980840616371656237074) (lf 136352529055840) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524816023605) (lf 8043645206227906461748) (lf 66524816023605) (lf 66524816023605)) (node (lf 794719) (lf 1044940128051331110) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 1098959680724369428) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 9297861658262689251352) (lf 12550627475) (lf 12550627475)) (node (lf 2105537) (lf 1080969471202066496) (lf 2105537) (lf 2105537)) (node (lf 8121032745) (lf 111057922941002) (lf 8121032745) (lf 8121032745)) (node (lf 3522875) (lf 8560181054193896308774) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 734170311808974864) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 819740899725983772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 105012487553032) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329169461) (lf 9002893888271801679880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956875) (lf 1135006073083625524) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 6443139112) (lf 64325255864341) (lf 64325255864341)) (node (lf 794709) (lf 1004413777510744084) (lf 794709) (lf 794709)) (node (lf 16846250171) (lf 81366679322644) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 9150287701274697891856) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 1116991671688134708) (lf 136901614280857) (lf 136901614280857)) (node (lf 1925349) (lf 127558314950698) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 882803388063301668) (lf 3326221) (lf 3326221))) (node (node (lf 221207) (lf 810731501447970840) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 9298276011418640646208) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 74769206706184) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 1098986069003108394) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 864780748853870616) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 85768350105628) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605361377491) (lf 945860934235734024) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 828743699054886924) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971768328) (lf 963875884313002048) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772796967) (lf 819750795330633774) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 105015708942372) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 801722100888190996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1253401) (lf 864770299735310352) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 918834385179476022) (lf 16845856923) (lf 16845856923)) (node (lf 7852630117) (lf 1044957721445335096) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 1044942872669356068) (lf 3195173) (lf 3195173))) (node (node (lf 1564823) (lf 864774697781821464) (lf 1564823) (lf 1564823)) (node (lf 7047012421) (lf 9298276018015710412876) (lf 7047012421) (lf 7047012421)) (node (lf 7449731119) (lf 7305577260705321746440) (lf 7449731119) (lf 7449731119)) (node (lf 3244381) (lf 882803390747803698) (lf 3244381) (lf 3244381)))) (node (node (node (lf 684626317392527492) (lf 864780749122306076) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1581231) (lf 95663954444328) (lf 1581231) (lf 1581231)) (node (lf 46734814781461) (lf 97862910623756) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 801731996492808204) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 10939531348) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1116988373153251374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107537437) (lf 134155384815652) (lf 6107537437) (lf 6107537437)) (node (lf 8658067569) (lf 828743702544842772) (lf 8658067569) (lf 8658067569))) (node (node (lf 720660063086346376) (lf 9150566924451595370512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 927843784262795322) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1098986069003329604) (lf 16577798375) (lf 16577798375)) (node (lf 3440943) (lf 828753594659717158) (lf 3440943) (lf 3440943))) (node (node (lf 10805813393) (lf 963853889584152600) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 119853210615892) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200706664) (lf 6789149491433807593480) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342701) (lf 8560181064089500958776) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 9002920936257845018680) (lf 286725)) (node (lf 1335331) (lf 9298140881439586730008) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 136347495694420) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974505) (lf 9002758780282980319240) (lf 1974505) (lf 1974505))) (node (node (lf 1138699) (lf 1080953531236483100) (lf 1138699) (lf 1138699)) (node (lf 1974417) (lf 963869282075574312) (lf 1974417) (lf 1974417)) (node (lf 7852433477) (lf 108858027065356) (lf 7852433477) (lf 7852433477)) (node (lf 8121032761) (lf 1098969576328445964) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 136352529055828) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 1135002771931267118) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402701) (lf 860288695038050342) (lf 8389402701) (lf 8389402701)) (node (lf 8658034753) (lf 882786898073387028) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 9298275985030361579536) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 918839882737614912) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 1044957722384859206) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 8560090982201348735014) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3391869) (lf 8560199086184591867974) (lf 1335443)) (node (lf 56628003282983) (lf 1134992876326158364) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315496973) (lf 1117024657037197408) (lf 7315496973) (lf 7315496973)) (node (lf 16309182643) (lf 7305739390291907379208) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797112474236461066) (lf 95663149309998) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929061900174174208146) (lf 1116998268757737512) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 1004393986301149204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 1098986069003108364) (lf 8389615707) (lf 8389615707))) (node (node (lf 99516071190675) (lf 7084234350616960499728) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524816023593) (lf 7896125296833490157620) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 1099000915765919782) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 891803990382395428) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 927825091356852248) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 9150548936441364922432) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 122609640243282) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473729) (lf 9003056034351061729318) (lf 3473729) (lf 3473729)))) (node (node (node (lf 107762072748165) (lf 864780748316999696) (lf 107762072748165) (lf 107762072748165)) (node (lf 57727112241189) (lf 864776896805077020) (lf 57727112241189) (lf 57727112241189)) (node (lf 13826097296) (lf 122604673646600) (lf 13826097296) (lf 13826097296)) (node (lf 112434676543674628493180980) (lf 8560199052099731406856) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706443) (lf 981884785264377910) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740181) (lf 1117010363385823272) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120868889) (lf 1044957719029415956) (lf 8120868889) (lf 8120868889)) (node (lf 8389566573) (lf 909808493555646484) (lf 8389566573) (lf 8389566573))) (node (node (lf 5838659591) (lf 783705505637187600) (lf 5838659591) (lf 5838659591)) (node (lf 1116998273120780440) (lf 9298140896832749518900) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990887) (lf 882803389875388466) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 1098976173398310948) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614215221262) (lf 9150395792063801491480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 1080976068271833164) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 891787497707765768) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342667) (lf 1098989367538040874) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7305658333200028598407) (lf 89620398997528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380318601250) (lf 963856088607408156) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1089988771729391762) (lf 1098983321566609416) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 1098959680723648524) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 1116998271643877440) (lf 1319057) (lf 1319057)) (node (lf 93696104730989123407855638) (lf 9150449847353957941294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868826) (lf 122608834625572) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105535) (lf 1098959680723828756) (lf 2105535) (lf 2105535))) (node (node (lf 2214797321) (lf 9298077826646756917264) (lf 2214797321) (lf 2214797321)) (node (lf 1532085) (lf 1080963973643927606) (lf 1532085) (lf 1532085)) (node (lf 6778560549) (lf 1004411581708681284) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 108858899480612) (lf 3162407) (lf 3162407))) (node (node (lf 2214830105) (lf 918817893310365720) (lf 2214830105) (lf 2214830105)) (node (lf 860229) (lf 963883576398102606) (lf 860229) (lf 860229)) (node (lf 16040943823) (lf 747672307484622856) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 909824988512075826) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3277173) (lf 9003056044246666379320) (lf 155659)) (node (lf 417827) (lf 9298239960631389061144) (lf 417827) (lf 417827)) (node (lf 8634058123378647646346) (lf 1135043453861691476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 909801896485928968) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 102265520603176) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 918834384642424872) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704818709) (lf 115461539381260) (lf 5704818709) (lf 5704818709)) (node (lf 136905775456441) (lf 1098976173398310924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46731190542357) (lf 1080981569252753494) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 819754093865517108) (lf 35737953558553) (lf 35737953558553)) (node (lf 5704884253) (lf 1004410480183771174) (lf 5704884253) (lf 5704884253)) (node (lf 17249050873) (lf 9002902902068126203924) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644179) (lf 7084252369413516525592) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 927847081992372288) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1098987168514957382) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 7453313359374526644262) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1098987168515063878) (lf 1409359877)) (node (lf 56628003266567) (lf 6715425576528734748700) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322920488879339945998) (lf 105014501302310) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306159669) (lf 828737105475076104) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1140973579) (lf 837768497676632116) (lf 1140973579) (lf 1140973579)) (node (lf 31339638579221) (lf 112156629106728) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167513) (lf 1004403881905946644) (lf 5839167513) (lf 5839167513)) (node (lf 8255135803) (lf 1044946171204288524) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516071190661) (lf 6420169578360718196752) (lf 99516071190661) (lf 99516071190661)) (node (lf 94300641436780481776877608) (lf 9298077846437966217268) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 942181) (lf 107764957872170) (lf 942181) (lf 942181)) (node (lf 3408135) (lf 97859890659364) (lf 3408135) (lf 3408135))) (node (node (lf 10537361557) (lf 1116976278524985368) (lf 10537361557) (lf 10537361557)) (node (lf 1613893) (lf 9150566950839874437184) (lf 1613893) (lf 1613893)) (node (lf 136355549880548) (lf 127558314983528) (lf 136355549880548) (lf 136355549880548)) (node (lf 3178821) (lf 1098976173398310954) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 89619862126608) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 918820092333621276) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 882810539452432392) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 9002956938666584981512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7600842263877932630150) (lf 1135007172595253302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 138546787385384) (lf 134702322573461) (lf 134702322573461)) (node (lf 991257) (lf 1099000914557960212) (lf 991257) (lf 991257)) (node (lf 140754468946164) (lf 747678904822841364) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12282175639) (lf 810727103401459728) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 837769591886659638) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990819) (lf 1044957721042681906) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 945857082320945188) (lf 3293461) (lf 3293461))) (node (node (lf 1564833) (lf 9150404799263056248856) (lf 1564833) (lf 1564833)) (node (lf 127008023044231) (lf 9150548943038434689100) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314358860) (lf 1098953083653816328) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3162451) (lf 7305739413381651562546) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1140924421) (lf 1116999920173121560) (lf 1140924421) (lf 1140924421)) (node (lf 25841409253391) (lf 9298140883638609985564) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933445) (lf 122605478772748) (lf 5704933445) (lf 5704933445)) (node (lf 16712130791) (lf 101158828146700) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 113260637093966) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669491) (lf 927837186387722286) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510305357) (lf 122609640030244) (lf 6510305357) (lf 6510305357)) (node (lf 2056383) (lf 8560090972305744085012) (lf 2056383) (lf 2056383))) (node (node (lf 101715094462613) (lf 1080943082922999824) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581213) (lf 1080963973644025910) (lf 1581213) (lf 1581213)) (node (lf 134155989721284) (lf 1004418178778546244) (lf 134155989721284) (lf 134155989721284)) (node (lf 3457321) (lf 1098989367538040868) (lf 3457321) (lf 3457321))) (node (node (lf 2214797329) (lf 963853888913047576) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 1117005965339394126) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 882780298319003656) (lf 16040714415) (lf 16040714415)) (node (lf 3309923) (lf 1098976173398786098) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 891820485607211076) (lf 1106053)) (node (lf 10773132748219717271556) (lf 864776894657396764) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928551710789) (lf 9298140915524447191126) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 6789203534629336137736) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 10939433000) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878454323) (lf 1135007169977434152) (lf 63225878454323) (lf 63225878454323)) (node (lf 5839151175) (lf 127558314950668) (lf 5839151175) (lf 5839151175)) (node (lf 141303956185273) (lf 945857082320945164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801122309) (lf 1117012562409111619) (lf 46732801122309) (lf 46732801122309)) (node (lf 66524279136281) (lf 7527136372163099492404) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839366270349736509468) (lf 909818390569893926) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 1157563659344281792) (lf 9002956945263654748180) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10537361547) (lf 702645111196188696) (lf 10537361547) (lf 10537361547)) (node (lf 1441222253865320480) (lf 963875879145603136) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8121098345) (lf 1044946177043005514) (lf 8121098345) (lf 8121098345)) (node (lf 3391803) (lf 7305793449980110340134) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 10939293736) (lf 1099005860212736104) (lf 2483134469)) (node (lf 127005875364007) (lf 810733701276532764) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197967) (lf 860268901815189512) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 7748515291257270468616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154239499) (lf 98966985932852) (lf 3154239499) (lf 3154239499)) (node (lf 64324987412501) (lf 1135020364117164072) (lf 64324987412501) (lf 64324987412501)) (node (lf 991319) (lf 1004411578487455764) (lf 991319) (lf 991319)) (node (lf 16980598971) (lf 1099005860212703244) (lf 16980598971) (lf 16980598971))) (node (node (lf 810731505810817156) (lf 8043483056850111528976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719513) (lf 981883680853753908) (lf 106115288719513) (lf 106115288719513)) (node (lf 942147) (lf 111057050353706) (lf 942147) (lf 942147)) (node (lf 3244301) (lf 127550328487972) (lf 3244301) (lf 3244301))) (node (node (lf 270359) (lf 9297942723055982067736) (lf 270359) (lf 270359)) (node (lf 125358017388738) (lf 1135012667535917120) (lf 125358017388738) (lf 125358017388738)) (node (lf 7315742763) (lf 134153237332076) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 891820483057057834) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 89620398538776) (lf 10134560903) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 927827291588378652) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 102158438002440724053245970) (lf 1004411577682149384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 81366276538380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224988445433233416) (lf 927847087293972544) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443154581) (lf 7600869301964008489006) (lf 16443154581) (lf 16443154581)) (node (lf 8255135819) (lf 14965620772) (lf 8255135819) (lf 8255135819)) (node (lf 1007727) (lf 8560036929110215540756) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 837748701971038224) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 864791190456238134) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852597349) (lf 1004411580903374904) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 891820483057057828) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 7527136356769936703512) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 1080976068271931468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 6567707497755597504520) (lf 7584211023) (lf 7584211023)) (node (lf 3342675) (lf 9002839868166017318962) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2751668233) (lf 810737553593761820) (lf 2751668233) (lf 2751668233)) (node (lf 11745419407) (lf 918829986595848232) (lf 11745419407) (lf 11745419407)) (node (lf 7852433491) (lf 122606686879756) (lf 7852433491) (lf 7852433491)) (node (lf 16577880247) (lf 127550328438796) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 117660831105108) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 963865983540953134) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389353557) (lf 12818677796) (lf 8389353557) (lf 8389353557)) (node (lf 9445859000902036996286) (lf 7453313349478921994260) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 101715094446217) (lf 963849491537641488) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980025501) (lf 8043645209526441345082) (lf 16980025501) (lf 16980025501)) (node (lf 7986798631) (lf 107764958199876) (lf 7986798631) (lf 7986798631)) (node (lf 3309867) (lf 1099005860212703268) (lf 3309867) (lf 3309867))) (node (node (lf 6509830161) (lf 1116976278525345816) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 1080981565829988436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657386792662171752) (lf 74774038741000) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3244397) (lf 8560172056890246201400) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 9002956971651933814852) (lf 1138823)) (node (lf 10773348927598900822020) (lf 963856087935942684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 1080983764853325914) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 8560090965708674318344) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143965709) (lf 131952334995496) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619602099) (lf 963875879145439272) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951430) (lf 105013292859412) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 891820483057057804) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980840614172431630340) (lf 138549404860512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638497305) (lf 864790090944610356) (lf 31339638497305) (lf 31339638497305)) (node (lf 778331) (lf 1044957720237375526) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 91262283989028) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 783709901133512728) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 1116998268757901376) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 1098989372571549770) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 891803992932794406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 734172510832263184) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 9150404801462079504412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 122604673597448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 7748524298456525225992) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 837769597188259894) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 131948912214056) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967253) (lf 945837291984273428) (lf 8120967253) (lf 8120967253)) (node (lf 16846119099) (lf 801722100888141844) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 9297861653864642740240) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184537) (lf 1135006070466052148) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990885) (lf 14966161450) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 891810587452260388) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 7896017195049270280216) (lf 221199) (lf 221199)) (node (lf 1026932878448541828) (lf 927853679867445324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 137454927306954) (lf 747672307484426248) (lf 137454927306954) (lf 137454927306954)) (node (lf 3162443) (lf 909835981346619434) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 89620398899224) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378424328) (lf 1080949679992766492) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 133605092909203) (lf 1044940126038065160) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498612) (lf 882786895388639244) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956873) (lf 981890282822516800) (lf 9731956873) (lf 9731956873)) (node (lf 65424633258023) (lf 837765193840148526) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 107764957872164) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 882786895388819476) (lf 2105595) (lf 2105595))) (node (node (lf 31338296188949) (lf 9150449830861283524624) (lf 31338296188949) (lf 31338296188949)) (node (lf 138001260109979) (lf 9150503894947532996662) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 105015709368376) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 107759387836452) (lf 3227941) (lf 3227941))) (node (node (lf 1826967) (lf 9150449835259330035736) (lf 1826967) (lf 1826967)) (node (lf 4765294601) (lf 981897974504915022) (lf 4765294601) (lf 4765294601)) (node (lf 16175194347) (lf 7453151213295266594824) (lf 16175194347) (lf 16175194347)) (node (lf 3277149) (lf 9002893911361545863218) (lf 3277149) (lf 3277149)))) (node (node (node (lf 684626317392527492) (lf 927831143905607708) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433745) (lf 819754091852234792) (lf 1433745) (lf 1433745)) (node (lf 64327135158293) (lf 105015708942348) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 828753594659684364) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 6443139139) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1135002771931168814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389353501) (lf 105014500868134) (lf 8389353501) (lf 8389353501)) (node (lf 8658067553) (lf 7305793440084505690132) (lf 8658067553) (lf 8658067553))) (node (node (lf 828750302635278484) (lf 9298140877041540218896) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 532543) (lf 981886979388637242) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1099000917779185732) (lf 15638257863) (lf 15638257863)) (node (lf 3506479) (lf 1044926379994726438) (lf 3506479) (lf 3506479))) (node (node (lf 12953329821) (lf 8855401009271242670104) (lf 12953329821) (lf 12953329821)) (node (lf 113813212455051) (lf 1080983764853276756) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194345) (lf 7231871349203642138632) (lf 16175194345) (lf 16175194345)) (node (lf 3285391) (lf 891813888537444408) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 945857084065988664) (lf 548869)) (node (lf 303139) (lf 1080947480969609240) (lf 303139) (lf 303139)) (node (lf 8634058124478226456770) (lf 138546787385428) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105585) (lf 828737101985300488) (lf 2105585) (lf 2105585))) (node (node (lf 2885787659) (lf 98966985670696) (lf 2885787659) (lf 2885787659)) (node (lf 16174817425) (lf 98962489376808) (lf 16174817425) (lf 16174817425)) (node (lf 5704818709) (lf 122608834625548) (lf 5704818709) (lf 5704818709)) (node (lf 113643749955258445950943288) (lf 111055640805388) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29138736029715) (lf 138549404860500) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772813337) (lf 9298276001523035996206) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510190621) (lf 1004403883113906214) (lf 6510190621) (lf 6510190621)) (node (lf 8657969249) (lf 9002893894868871446548) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946378251) (lf 6420169582758764707864) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 918839883542921280) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 108858899685446) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 801732000385220646) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 8560235114981610897478) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 7600842270470639566876) (lf 30239321546759) (lf 30239321546759)) (node (lf 13758980293) (lf 1135043453861691488) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056519836713138) (lf 7453313342881852227592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797112474035109892) (lf 95668451147822) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 1135012667535654952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272597) (lf 122605478952980) (lf 6510272597) (lf 6510272597)) (node (lf 8389615675) (lf 1044943972181000204) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626131) (lf 684626313834856464) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023577) (lf 8043699249423435006004) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 105015306240042) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 1044926379994693668) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 83568521183256) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 9298122889031309770816) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 1099000918718709842) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506497) (lf 1098969576329019430) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 927831143100301328) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 9150449837458353291292) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955221430416) (lf 860285394489851912) (lf 131955221430416) (lf 131955221430416)) (node (lf 112434676557187076642734132) (lf 909801898767892488) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222791) (lf 100066497658934) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025331) (lf 119853210615848) (lf 134702591025331) (lf 134702591025331)) (node (lf 991329) (lf 105013293449236) (lf 991329) (lf 991329)) (node (lf 14020102025499227619436) (lf 1044916484390027284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838921751) (lf 783705506442493968) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120764056) (lf 1080962874132398132) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1892515) (lf 1004410480989077554) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 882806686598234148) (lf 3178773) (lf 3178773))) (node (node (lf 1319067) (lf 7084369463003828371480) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 1117004865827668044) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429734148749317144652) (lf 909801896485683208) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359055) (lf 127550597431338) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 107212585041944) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 9298122869240100470812) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970752647314) (lf 1098953083654496264) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 91262015537164) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1135012670153392192) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 918829987132964910) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331803290) (lf 111063492804644) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056439) (lf 6789203541226405904404) (lf 2056439) (lf 2056439))) (node (node (lf 3825410057) (lf 927820693713305616) (lf 3825410057) (lf 3825410057)) (node (lf 1532061) (lf 1116992771199762486) (lf 1532061) (lf 1532061)) (node (lf 16443580645) (lf 909834883244310596) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 1098987168514752548) (lf 3211559) (lf 3211559))) (node (node (lf 2214830097) (lf 9150503878454858579992) (lf 2214830097) (lf 2214830097)) (node (lf 565257) (lf 9298122896727891165262) (lf 565257) (lf 565257)) (node (lf 16040943791) (lf 74769609555976) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 9002920932959310135346) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 286739) (lf 3309941) (lf 1098979471933669432) (lf 286739)) (node (lf 1368227) (lf 9298275989428408090648) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 981902372954128470) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 1044909887320309768) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 105564055535656) (lf 13624270987) (lf 13624270987)) (node (lf 30240126951443) (lf 100061195714600) (lf 30240126951443) (lf 30240126951443)) (node (lf 7852433429) (lf 122609640030220) (lf 7852433429) (lf 7852433429)) (node (lf 141303956283625) (lf 882806686598234124) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29138736029701) (lf 1117010366271782998) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524816023607) (lf 819754094670823476) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389304349) (lf 891817740720455718) (lf 8389304349) (lf 8389304349)) (node (lf 17249050865) (lf 8560199058696801173524) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959644171) (lf 702645110390882328) (lf 3959644171) (lf 3959644171)) (node (lf 1441187619047669792) (lf 8043708263219759530048) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66527500754985) (lf 1099000917913403462) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522871) (lf 8560118003799113007142) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 1044946171472969802) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 7084360458003596869660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920488879339913230) (lf 107764958093380) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329415221) (lf 9002839845076273135624) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140973575) (lf 864790095440904244) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864371) (lf 1117004865827602472) (lf 64325255864371) (lf 64325255864371)) (node (lf 794711) (lf 882810540257738772) (lf 794711) (lf 794711)) (node (lf 16980599027) (lf 111057922768908) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339626117) (lf 7084252365015470014480) (lf 99516339626117) (lf 99516339626117)) (node (lf 94300641436780481642561560) (lf 927840484922605620) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 876647) (lf 107758515421226) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 101158828195876) (lf 3211529) (lf 3211529))) (node (node (lf 10805813397) (lf 7600842268271616311320) (lf 10805813397) (lf 10805813397)) (node (lf 5704884293) (lf 9298140903429819285568) (lf 5704884293) (lf 5704884293)) (node (lf 1925227) (lf 1099005865245966440) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 882806686598234154) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 1116982327450206224) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999397) (lf 9150503880653881835548) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 882780300131205128) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 1044909887589253128) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187857) (lf 864793393975787578) (lf 1187857) (lf 1187857)) (node (lf 12416622741) (lf 1135043453861691432) (lf 12416622741) (lf 12416622741)) (node (lf 12691900407449786155032) (lf 105014500835364) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1056891) (lf 6567788569145960087572) (lf 1056891) (lf 1056891))) (node (node (lf 14429659287) (lf 7896017190651223769104) (lf 14429659287) (lf 14429659287)) (node (lf 11584834533905444192282) (lf 7527136373262611120182) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8929278100447367282850) (lf 882810542673657912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 1044936275599491108) (lf 3326229) (lf 3326229))) (node (node (lf 1826977) (lf 9297978751853001097240) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 981896875395989580) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 666607514057605128) (lf 1957999) (lf 1957999)) (node (lf 3227987) (lf 7748461271151486107698) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 1134996726496591896) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810471) (lf 1116978477548699676) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433491) (lf 12818087948) (lf 7852433491) (lf 7852433491)) (node (lf 16712130775) (lf 107756703219724) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 113260637192270) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 7896134300734210031662) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402715) (lf 127556167467044) (lf 8389402715) (lf 8389402715)) (node (lf 2023663) (lf 801722104780570644) (lf 2023663) (lf 2023663))) (node (node (lf 101715094462601) (lf 1116971880478834704) (lf 101715094462601) (lf 101715094462601)) (node (lf 2072769) (lf 1116992771199860790) (lf 2072769) (lf 2072769)) (node (lf 1892455) (lf 1044942878508122180) (lf 1892455) (lf 1892455)) (node (lf 3506473) (lf 1044950569250865188) (lf 3506473) (lf 3506473))) (node (node (lf 4362346521) (lf 981868287690965016) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385855918146) (lf 1135020364117311566) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8855513644349823500462) (lf 891787497707962376) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342691) (lf 7305793459875714990136) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 9002902928456405270596) (lf 1138821)) (node (lf 10773348927599102173218) (lf 918820090991149084) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 42336231399437) (lf 1080981565830070358) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 7231925392399170682888) (lf 16846332147) (lf 16846332147))) (node (node (lf 42332338626571) (lf 117658683621416) (lf 42332338626571) (lf 42332338626571)) (node (lf 32439284424723) (lf 102261024309288) (lf 32439284424723) (lf 32439284424723)) (node (lf 7986667591) (lf 7248535564) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315284712) (lf 1044936275599491084) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83417800140907063963435012) (lf 131952334995552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542185) (lf 864790090139303988) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839492374438240419868) (lf 945860936248999974) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 3162371) (lf 1044916484659019796) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 8855139800492854706200) (lf 12550643867) (lf 12550643867)) (node (lf 1581241) (lf 981890277923520576) (lf 1581241) (lf 1581241)) (node (lf 66528037642281) (lf 1044946171204460618) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440955) (lf 8560172046994641551398) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 100066497421366) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 8855247889082935050268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 666607518017028104) (lf 16040714439) (lf 16040714439)) (node (lf 66528305913909) (lf 8560172030501967134728) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3154239495) (lf 963869287243235380) (lf 3154239495) (lf 3154239495)) (node (lf 31339638464533) (lf 117653516222504) (lf 31339638464533) (lf 31339638464533)) (node (lf 712729) (lf 909832138022010900) (lf 712729) (lf 712729)) (node (lf 16846315739) (lf 134148204101644) (lf 16846315739) (lf 16846315739))) (node (node (lf 810733704834072708) (lf 702640713149677584) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 98962489638964) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 122609640030250) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 134148203560996) (lf 3260685) (lf 3260685))) (node (node (lf 270351) (lf 6715425574329711493144) (lf 270351) (lf 270351)) (node (lf 112163408068740) (lf 9150666030031676768320) (lf 112163408068740) (lf 112163408068740)) (node (lf 7181262891) (lf 134148204101727) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 909834881834975274) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 810737553325326360) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440740) (lf 963856087936303132) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 102158438020455122562727954) (lf 909801897895477256) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 747678904554258444) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784716) (lf 105564055699520) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1098979476296319124) (lf 810743596075876398) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6107521051) (lf 105015306240036) (lf 6107521051) (lf 6107521051)) (node (lf 974959) (lf 747678909252026388) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 7527136352371890192400) (lf 14429642887) (lf 14429642887)) (node (lf 12550824091) (lf 9150449851752004452406) (lf 12550824091) (lf 12550824091)) (node (lf 7047258181) (lf 1004418177973239864) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 909834881834975268) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 864774696976515096) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1117004865827766348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 6789068426640514777096) (lf 7584210991) (lf 7584210991)) (node (lf 3277145) (lf 7305793456577180106802) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79790579942186610048679940) (lf 819744752848519196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452263) (lf 95663149137960) (lf 16040452263) (lf 16040452263)) (node (lf 5704933397) (lf 12818137100) (lf 5704933397) (lf 5704933397)) (node (lf 16577781975) (lf 7248052236) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 119857706909780) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 95663954755630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107602973) (lf 134153237332004) (lf 6107602973) (lf 6107602973)) (node (lf 2105473) (lf 7748461254658811691028) (lf 2105473) (lf 2105473))) (node (node (lf 101715631349897) (lf 9298122862643030704144) (lf 101715631349897) (lf 101715631349897)) (node (lf 2072733) (lf 864793389479493690) (lf 2072733) (lf 2072733)) (node (lf 6912794663) (lf 107759388057668) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 134148204101668) (lf 3326251) (lf 3326251))) (node (node (lf 6510092321) (lf 1134990677303263256) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 1117010363385823316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723052) (lf 1098953083654012936) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260781) (lf 882806689282687032) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1044942872938086468) (lf 1204359)) (node (lf 1368103) (lf 981870486713860124) (lf 1368103) (lf 1368103)) (node (lf 7315497029) (lf 1117012562409160794) (lf 7315497029) (lf 7315497029)) (node (lf 16577880243) (lf 801715507710803976) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 138549404860456) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 981890277923356712) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 81370236092436) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 909834881834975244) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 83418980840616371454885892) (lf 1117024659922944112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119913) (lf 9150449850652492824628) (lf 66524279119913) (lf 66524279119913)) (node (lf 778327) (lf 105014501408806) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 801731996492808228) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 810731499300388888) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 1135012667535818816) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1098989367538212938) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 9002902911963730853926) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 89619861667856) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 837755298235498524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174932173) (lf 860278797419986952) (lf 16174932173) (lf 16174932173)) (node (lf 112434676557187077582389300) (lf 8560181037701221892104) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745239183) (lf 864791194952532022) (lf 11745239183) (lf 11745239183)) (node (lf 11363716797751741530148) (lf 136347495596072) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510256153) (lf 1004418175557320724) (lf 6510256153) (lf 6510256153)) (node (lf 9298289549712696230074) (lf 828743699055018004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 918813493921382416) (lf 5838675991) (lf 5838675991)) (node (lf 864792845495992472) (lf 963869282746941492) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1876163) (lf 134155384815658) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 909824986230177828) (lf 3440913) (lf 3440913))) (node (node (lf 188431) (lf 8043591147639215128600) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 963882476215369804) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 801715503818178568) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244363) (lf 1044943972181000234) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 107212584943640) (lf 11208417415) (lf 11208417415)) (node (lf 32438747488267) (lf 1116978477548601372) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361344659) (lf 1044957718224109576) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135041812513980596) (lf 909808493555515404) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187983) (lf 105559559241763) (lf 1187983) (lf 1187983)) (node (lf 65424633159703) (lf 864786791604420654) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407790235) (lf 107758515421220) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 909808493555695636) (lf 2105591) (lf 2105591))) (node (node (lf 31337759285257) (lf 918813494458548240) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 927841585239539766) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 1098983324787834936) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 1098986069003108388) (lf 3260709) (lf 3260709))) (node (node (lf 1564815) (lf 9298023787849274884120) (lf 1564815) (lf 1564815)) (node (lf 860231) (lf 113256140800078) (lf 860231) (lf 860231)) (node (lf 16175194343) (lf 8559955857719852957704) (lf 16175194343) (lf 16175194343)) (node (lf 3293533) (lf 8560181060790966075442) (lf 3293533) (lf 3293533)))) (node (node (node (lf 79174032212100) (lf 89620667334684) (lf 79174032212100) (lf 79174032212100)) (node (lf 1974447) (lf 864790088797028392) (lf 1974447) (lf 1974447)) (node (lf 696389) (lf 107764957872140) (lf 696389) (lf 696389)) (node (lf 8121131113) (lf 882796790993436684) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161240211) (lf 13087014996) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 963865984212058158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256205) (lf 122606686912550) (lf 6510256205) (lf 6510256205)) (node (lf 8658067521) (lf 7453367392674450538516) (lf 8658067521) (lf 8658067521))) (node (node (lf 828746454143238280) (lf 1080943082923098128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516155) (lf 102261024522298) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1004413780866187334) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 1098969576328478758) (lf 3162419) (lf 3162419))) (node (node (lf 10805780625) (lf 9150548914451132366872) (lf 10805780625) (lf 10805780625)) (node (lf 129207314784459) (lf 1117012562409111636) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194345) (lf 7748380183268449107976) (lf 16175194345) (lf 16175194345)) (node (lf 3375473) (lf 9002902921859335503928) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p28870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7a11ec20f047908e61078238847f083c11f429f84220a7a151c211054511a61d5846888c70eac2314237841e08da1eac3a707a9129629284a48947149425144a18a4a128217bc38905ed0bee1c482fa854f084415342a184220a82152c21105490f5e1d383d687a70e9c1e943cf874e0f3a1e8c3a707a1102e1d4840a881b0ea420644678756119a24ec5250939127e292849e89d3148c27444e58a461392271c52309c5139e29184e6818f0e9c0635129867244a2887c3ab221d42062929080a1570844855509587124252177c20f05dd44ce021905c8ea320643a85131890e3e62897c5450cb11dae40c876aa23b053c88e817a8f1720643c5512d80b6030c11d512b8b0e15fc34c40c780c616241eb40c3818e030c0135129871219c40a682faa24f11bc24484851e0111961d584648bbf12242428ed2877701041dd45dd8bbe17742a751258712053417b48179032205a891d123224a268c18789a0a24b0c9c18a8a8aa2470ca41898325138d448601f807aa23f3c1c238901c95271b7c37386cc88cb189423249cd9526273288ec5252092444433b84a288cb0404232511b838e07440bc4b578b6a021c29b82670fde1dde3ce877695272d5c191830d15252d5e552831116ad44660e781dd02f127364e689ad0616277288bc0f708cd44568869110a227007c03d511180ae08f2887c5230a4a1182886c5870b061bd214dc20d0535442e0fc8178a2130eac07b8464a15f1c3c857510787561192882c1ff0301440e1d3857d07a541d6107857f04711de683a8778a20302c413945758aea183c16e90678a6e08c439587eea08b2c4458f42638416021c1314e9f8bd6179c2a74b1f8416021c1344413963e3a7c2098ea29d5f021c20e90669d3f106458fceaf083e3a7a588d0710e65271682289c5163e2c2c1938b10963f0c3418a8b1e938b41144e289b7061e26e287fc6e70dba1a7a87ec14f0941419e1d085b720ce43da87dc03721e943e60e381d102f543de105808d04d143d62ae83b0a1e7108c2ae85b5073a082c043803704d21dc41d847b38fc61eca878c1c703a20602877c0eb00720af423e908321db41f408e474d8fc61d32875c211029603e411e8545054543a63da874f8f3a1d3a873c48f08ee3932872c5430a8a1afa824c5892091438e2eb8383016209c2870c6ff0725437e2af85b50416021c10e826721bb41c43ac50db8c1a1224074811d05361dfc3a350d9a17a1c3437a50d7874e149c29283d6a1ab1a3434a86f4a1a70584244811ca1a30234133477f903e1dfa867d0cf049a091c79150cf9f16090c7a341838306158c2af902283073d742ad8f5e82ff05fc0e48182a19b040423442e587020b92865c4a70966278281bc37d206d43261749048a18f1e7c862c82d0ef1430e10090c1829e060285fc5f920ea1f1a85ec6b10d5e153a85dc5b90bdd08ee107823aa093083c82450b98ace1a4c2d250b78bae17e285ac5d7044209ca859c381061640da858c14d04020cd40c041918d5a06441a950af8bba1bd2856c523070e1af437a43b980860ee2855c62502020a8a84fc537213e172a854c2b5092203a408f48218ab2086a397c75b10421cba350c6b50de91a7635086df0d39429e38786cca14b1fd43ae50a384a20862850c6c5084a172a29fc53f0a720f4a84fc7f3103e1f9a84ec6c5091e191210ec207006a087284dc5b30b8d42662da85c6a12f07e40be508b8f5e1fd640987f48ee3422c3b847238e46203432250958cf6056417d509381c601fa848c219211f16642e3508d840e08723dec7bd2117207c3d65089803a005c03f50878f7a207c3ac416b82e205ac0f0508588fa03ac08f50838ac60af410e50818cf60564250507f823e41f63af874b8ffa1d2a2e6c0a70b931ef440f873282731a2434786f482671acc27240838272006409940818106005404042ef8afe0bbc02f823c8a57173429585c8a0f741ec0b98130a0f703c40f0816d026141e62d984190b9503c607980f103c141b63bf881f1015410e29385ed08791da610882cd2085001e003800120d91cae39587688f731f8c3dc5061a0c21dc283bc6db0bf220ac83ac82d0ffd1ede40f87bc877b0e941de47198e321eda82ec3a520b941ce2da85b31e6541c640f8770876f0e941db506f872e0d1a834c5b520d1001600280010b6a099a3f8c14f03c11f4639187d08e3b1c743f8506d8b660fca835c7bf10261f3a834c7f30b95419e1f990598e4e1dd282ac031005e00ac014905520b141962e590638f7a418640f87f2a0bf1bec2fc476790421d9a82ec56b0779416e30285a68f8703d409b47278e4e1f0a82cce6f20af0e941dd50559cde15a473a4765903e1d92829c0f7026d1d064028740a0a3054c0ab8026a09f05540a88026a09b052c0a48026a09702c406c504980c608f21cac37d0729198616280f50545196e330853d0cb5411e823831b06060c5c5495047a08e2d5c1828aa4a08f0c2418f8a8aa08b411482383210612271a823d04516ae0c1c4ee504586360c0c18c89cca08703d430d82a2a083279c5eb84b3179940fe0fc814d030140f681e900308463fc281ec41d082e3fda804c48b08e6402210cc207043140ee81d84bd0956303a81dcc1f094e304a81cd039207600ac0178e54a07740e46e780351b7140e60168033007236ea81bc1f70725) (ReplayFast.packedGroup 6 0xe1407192218c0a0a2290fd215243e2a1a88bc619222d487e90a921d89762a0a90dd21b06160c444dc521b933e0c3453f5219a42a0e241c28b3b06823414187831314fd485e37286f30d2d48566679213a41e34041c4838505560ac41598d051946348419f834102ea1a4c61f83eb1a35483e1c38389241d484668d86931a41483e15091c10c36328c69082bd199d48361c4838b2417015c11b52098bae17da903c37f0d4e1fa20a3c1470cd20a3418182e5102648163c3879ea4071c248b5c1f322d548068bd821888bb15141e9845d094946463119190a3ff00e410a51938172464a8fec14f02f547ee0de80d8a3f3068435e84e4a3ef02ec05e8026a3eb44f41c951f3831247c63538352a3df19e417f51ed8cd2051c17351eb8f161e5a8f4c5091581479e27e84f7180d479618a813d0cce0b9a8f1d1e320161a0c81a51e38cfe1a1480751e1a3c2282425a89faa3c312dc2668c18a3bf131c25d89f493ff13244ff49a9895e26a28eec1590949476e277899a93ff131c25789fea3b3132c82040fb81fe03ec0f051d78a0a141c2768a6ca3ab141428384ff14c1474e27e83f4a3a307bc37f83190725473e1c3819703c146ee0a391ba8f431e543d0513b83ee44ea2d6c61b0cb916ae2d585390b5947268e4819d053d47360248230a39342ac8e482a0a397472c537851117ad472e2848505149d472631184e4a38f0bdc33a82a4a38b0a340c851c3851a0d4a8e0c0f5053d46fe0ac84a2a37b053c25151bb8cd20b928dcc401033e139a8dbc01f026146d635386a5170546ce024857321a1462e217842d0ae2462c1fa51b18e761ed28d7c7250ee946b601f8055004d46ae0ba803f00aa01ea8d4c041076d469e0a6817ca34b14ec2a4865ca347159c32e51a181de43428cfc5d7216a1de42fb519d8326065401350e18b3201cc870519b8ad619728ccc5cb232f1cec3fd51958ce61bd28c9c5db0859464630f86f4a31f176c138518d8e3a1d6a8c5c7270e59462601b80a6a30f1c5c3ac908ca30b06243538354a30715ac82b47f18a4a1fc23f7c7ef0f4146060948123004d45fe03880d8a2fb1acc0cc914ca2cf1c248b3517b8ec61ed28bcd0c50e7945de82782fca2eb02e421751738d7a13a28b8c14d05f544b62ea912ca2df02cc21783e30bf145b6058916b872a44f406b51698bae459e8a19165969217da8b1c1cb03b205ea8b0c14d05f9457e2bf915d80ae08ea8adc57f0475456637f8394a2af066427351558baa10b28a9c07301b145462c483d4a29f02cc2ea80d904a217e28a6c3f909cd452e2af9137229342942e55147900e17e28a2c1a10d7a139a2fdc6ef094517d62fd86d10be9450e0f491418e120e5289fc0b3072a036489ec7430f4d44ee3858394a27305fc0a68340a25b02cc21651238ace16a288fc7fd0bf1447635984e6a22b17541e0842e96931ea44044b3b969212ec59d510180aa01fa87dc5990baa17e287ac0e3010143be2ed8272a1d715fc88850e181b242bc2fc50db83b20602869c7770ea90156029805503c14346392872ca16707143f550af8e8a2022854c0b301b1428608086250549427600a801f026d2d5e1058b56a107083c88e4575841215d2825c20f2229273610690da9063083c896482fa24e447a416c02d21a520ae2ad909c904f156c8504825884643ea358c6b1215d20861c19100903f448c4e64819829a43aa409c37d21c1203610390ee900b0e7487a48038b6e43423f2c03921051f8e10388208f931c2c85947ab807642a210ac207042909c61c1827084cb082c1324269841609a2133c20b04cd0fde1d083f6870307cc82542e787020b9a118c209046108be104822e84e70e0c13943f387420fca171c38105c50b861c082e086a30dfc1a8421b840e086a10bc207042d0e4e1be839287230df41c8438f86fa0e3a1d8c39d076111561d1845487930e7c1e444518746114222cc3a308b1114e1d18452885b148421647a98f561ea23cdc7ab0f351e3e3d5878e8e8b1eac3a241c58fca07123a9c7e50ea51e763f287c88e871f943a140138f3a004a3b1c79d0ec51cee3ce873a8f031e743c047258fc61c923efc7e30fbd1ce63f187388fa71f8c3e947fd900a200a3b6c8050ed91e1640c87848fdf209c4124795904e1e523f4c82d0fd11ca641687288f8f20b43e34793905a1e4a3c3c82d0f0d1fb63fe880c8fbb1ff43ee47d78ffa1f5a3c8c7fd0f211f6e40987da8f7f204c3df473590261cd23abc81f0ead1c5e40f87168f9b207c3e646db90621b6a3f5c82f0db51fa641586da8a6f1fac29b47e78fd214da3abc7e70a6d1d563f785368e5b1fb429b41c58eae0712394c75503890146396805080271ca400947258e4a004a390c72100251c7e38f80128e371c6c00947178e2e004a1a7c37f069d0d4e1bf835286ab0dfc1aa442f8a4210ba1f8c3a107e10fd61d083f487df0e841f744578746115a1ddc3a5077504ce2918132a223083c88850fd8a4a43f288bc3ab222d43262c490c8a06f1c2c81b50f78b6e43da866c625219944de2af821c8a7f016429f419186fe06421dcc3a5077144d62b4905689c3010c1db4279871609e221ec5270879103e29184e0876b0e941da43a98752103a204c3a90811101e1d484068cc3084433042f987120be217ec38905f90bfe1c482fe88c30eac230435f870e)) (q (ReplayFast.packedGroup 6 0xc461d526d81d203ac66b924b19d549ae0438d2ca4d319f42d145b78b6e434c87b525ba4b615642ab8cdca4b735bc2b28cee9947328c92d80b4a4371c742ce4b6786162d9a4e2d21b14f90d0e33e89c50686353a90fc015003e04d28c6c389070a487a10bc217231a1672629c3e918a5499e1c38389071608dc00f82a70a8a08e211fc2a1053e151400f823ea4cb0e1c1c48d79246e350a931c61b05960a8292dcc3f24b635bc6c1920d07ba3172930c13724bf0ddc32f525d810e028a92dd25b18a631369068c4c98a730fc1ed920d18a5496e61f83e307d23582651c0b507120e2c65185390471496601782b30fc5495e2da8756a4ab236405a5253802a0ef240fc389070a207a928c5b707e548fe017802d193948e638b8759043541062499041096212e44f252118a86102a651cca3016934862658c0e9a0b155415a8d049a3f12cc60f4d1b8ac60acc10d472f8e5e086268bc52101720712689c0e905624842687c42b1a13033c2f884469a0b18345b94d018ac636ba67ec7590ec21c5c3a68099023d333e3e9876099470e241c583bd002a08da639c7250ec130fe1c4838b0b12018c11f49cd939a1a143418dae939b356433f8d5e91b30e241c590748f1b00e415b815f242102d605a8d09199e31cc01a878d0eb21d843ae87b70e721fd461f8411084e347c689855f247e41e404491d3014d1e366678c73139a0aa489b8d1e816b1e3446c8ca3139a02d42459238816b333c01e856511b2328c05a89cd05520ec43da87b10ec61fb410d82cf05aa341469083251a02190a61fc8d91946345c68d92511a1230fc1ec8d0e987f23646518d171a3649446848cfd00b20f9c61f4cfd9a2e346c2be88d9194649446848cfd090a34842b3905a99fb345c68d857d07a610c468988d91946333c4e682a924a2342401e8565211a1d843d98cfd076149462b483b8a49f0224921c7610e72029a91cc2d51a4148d6071807c9a2f236465183e509c2342267ec4151a3d236646c8cfd0912348267ec8d9249e333c01c89cd0552345c2468d090ad60eec67e87610e9a045c0d48c72a42b01641ea51e5811a16dc1fa4d17a4a62732616c089014d2366667820711b234843f288d91a4234044e682a90ebe1fb492148d9a49e333c01c89cd0552236461f8cfd0ec21d3408e815f185933f661f8ccf0072485466789cd0552086c1268c2d85a2341246ccccf00722734154922f1a12159446c876121192366667856500721ecc1d8878d883e347a197c39f0ae21d5a05ac8d91a12333c05a8d1b0ab22734154878d007242343b0874d249e30b408f848f065e3482616cc7303521e325b9c67f0912190a197c2d10ad60eec19748d998e6333c05a8d1b0ab22734154878d007242343b087b3073a347c24688248f1b273465182cf0f1918fe3af87ed0c7d1e364e682d5199e02d468d8d05049e1b9437983851a421a643408aa4865f02d468d8ccf187e094408281db039a0e146828179247102d66679215199e48d401c89cd055242343b092511a4233f405a8373065d02d63a6924f199e00e410389cd055230b41c3837b07120e2c1c2811d023e07945cf8b7315be2d4446c8651031204f45ce91e50f1a071405b80b50e4933f63609255065f48d49288d21090e34242b38ccf139a0aa401c908d0ebe1e443b08739076a1044639832f245a33f2197c567246a333c4e682a9021a0b446828471090e345c68486190cae19f4197824d244a30fa92ad2511a42333c4e682a9246a00e484687610e9a493c08e925385a2058c6825251999e27341549235007242343af87ed1a02490e4158d1e9a0318349218d00a49f03ac0748d1724963402926c5690769492e1c383892493040431282a6a48f15a4922c0410779490e1c383890c12182c15381011a2d48d66398ca3139a347c66782d51a42158c3629234a483010c89a5235a47e333c4e682a9226e48d48a4523f8b6a33f291ed22b014548d62118d090ad248d291dc38b070a488291cc15f134548de30d82a0a46b104421183b91a1148ce8cb80a6a45b021c053522b8e6a1d7290cc67f1675484608e907d0fc5483e2be83d4961303dc09a49cd870e0e241c29211199e273468082a121564704907861b1a2e328c5858a7d1a4220340ad83232459273666792110dca0e243798385161234841598b0b14fa273468283250d362cea4e6c38924220e146678b091a420acc3069219067e0d040ad922b02ea328c01c89cca45719f461f802f2455484e3f6875e9613333c9098ccf24220e241c28a7d161215ac2b38d091a36093c1288d05187e0cfc0ba8ca3090e2c32584c38924220e2c56883871612333c90c8c731a3e33f401a913704c2097c3b0875d0e721fd4919841108460ed46845233870e0e142e580a70d8206941bc522d867e341290fd2170681486666792158abe347a908c389070a4864667921f067e48b40ba8ca3246648542ac8563242148ce24384891a123484917c56b077548561c48385243e0cfc9168175194648bc667803902b64854918c11d0e961d7c846522f870e0e2407380e9053e3402916c389070a487c19f8ccf243219f490a81db070e073461f817b005e470468083eb1a361a4c69085630c1a48ae24092298c8620443b1908ca44f2a0c1858b16a44b15a41dd521f9a0a333c90f824f049a346c61f92238716) (ReplayFast.packedGroup 6 0x82c40184550fa61dd23b3c53d0a720a8c11e85b785863c820afc24b04a60f8c1d1815f0eea1f4c22a8457092613441ea840d0b6d057e1a4806b02be0ba479740138a7215442c7860b01d614f429d83a300260aa415d82a3054a1d9c3ea845508ae124c26883d5081a0f8c2dbc3491e923d947b082e9083a3c9479888e90ae616da3b3c34905b21ddc395876702be0ba47a8806b1e5d057e1a48f291e3a01ae2da8b1e802714e42a8858f0c1603ac1d188b31016203c40887cd0e9a1154842811d0926057c1ea83e300d63d2416180129167154404cc60b16e5004e59188b30132004a38dc3e31ec9163e07583a3040e0af41288cfc88a7182c07583a30b1e1c6c229882d84a2086c3b087818e9a20b2229c4530f02094c1258e6d1cce1e36174823c88a7182c07587d508a611523c0c3a30c161c6c075874f0e5604740af8e6d253e0b641748e670ecf15cc8e6471b85520af415d82a31cee39b416c82e91cce39a41048573049601242da90668b1f163c15a82bd1cd5163e30580eb07461c6c12582511cce39ac73b823d041a0b6414d8e690efe1e042da880b0eaa163c321471b8c1603ac0b0811d0e8e1d2c3e6875f08aa1f8c229c49307aa0f8c738400981d614f42a885390052006400a80091cf2373412884531d1a184c158821b0eb21f3422a849307aa0f8c755445381d639e4128878d1d36114c1618a8288a7094415482a305b20ba47428573009208c45a68218801303ac29e8551005200641d180091eee394c10382510f1a403c2298fed1d5e0aa415182d905d23e9c7e485730092021c11887670e353abe7bb82071ca633f667e821a88a7094401481611a250026075853d0aa200a400c80091bee114c89b87610e9a06a408f445385520ac47108453054a38141a48245254e384a229c2a9056e0a8c1748e2e801314f429d85510a7200a400c80150012114c20e8f6d252e0f8c7b3445381d60e8c47483e31ece0f4c1ea84310856124c7b680890b660fcc3e287c10e9e004c3e8806b08aa04743098f45055210ac15283491e6e3abc2188f6c801303ac0148019002e00541d1820704a208643c687590f6e1f3467e82a905623f04004804900963e7c1e983d50856124c22a84530a6613442068fa1254b10741f94f9f9ffe3f8494e8f9e9f4340147f38fa1253b0ba41514fc18f9a1d940148019002e00541d18717010e022494e82a305b20f8c7e083d509261154229853109a208c42068fa105d2401294ec017002a3f9c20684d108a6124c1ea83e31fc133f63b0874d023a01ac67e8aa8a53714f42a885390052006400a929b1e2e3c647638ddf1cc24a9415482b305724a747768ef9054a0ba41a48ed51dc2090c953c5b50432437458f52a58c164a8689b875f0fda1b14322529f85860a8a94ec2a905660a8c776529b889a4a741ea849321024a8494d8e4f253e40d2950ceb51b924a7e0b0929ea53703ac950816125354a86075929f1eea4a84951d0ed226d4a8615482b105463faa94fc0eb0c1611543ea874f023a0aa415a82bd05463d0294ed29d1ec640ac71f816110194a76075849507c24a6e7288df30c16081c22a8ccf999e1f9294cc47108de3c628eec67b23b94a5e29d853908620f4c00e840aa47300f48465065811216cc20e906507e531de01a802f1b8516b616685ac985702d41c48385048a090c19f834102ea1a4c62e4b4d8ece1d6a114c22918fd2c4e14d877f0eb108a6637928118f231a45898c76844f0824113822921a12c4e07482b11856159401e839d090e2c4c5a68c7d05a24a5c64c4b4d816a08241c3837b07120e2c1c282db04822d3456d8b5104360d2c136825f06e20dcc3b0872514762da402681e922b21ca43cf4b13816a0e1c1c4838b161a2c4c91c8ad6a52f159401e80b504121f9430680e90ec21d7c3a687ed023a1334321523984be159401e839d041208841159238a52b03bc3098456a52710542d985ca903b1ea440e52918fda1fda947c70507254a3616a865aa5034a04637528b8e2e1d1a835c4d308ae41ac1fa52898862111a931c3870712498a940c28b250215942b19265059635e2943c5450a7a16a2942c3b12116171a940d25518d24a0463f80b5007a090415b821b0ec21d349258c8d01d611ec6ca528198fe495463480b5007a492c1048c8d18fa4a0c64c82bd25021f92941c3870712186c16382a0a503182c23e80eb0eb21d843af87cd0e9a1fb493fc455023a49f625c8642a4ab0e1c1c49254a4ef0a142d35255859247028d0c019003e48d26b0c38b070a0a22629c5b5104d313626983f491b342942e340b5816a23641c4838b24e930fe00a853920ad236605a8c53189a236405a8c3f1ac1314e62988d9816a483446c4d9582c6047246cd25511b236a26b7c08907e5236692a8c9124ee317401788d90822157c93d8d6f1b2a02248d087590ec21d743db87390fea499e1fa80a709fa172a8d0d25524f649dc2af80b5187e360c025802f073e081c0ed83890de60e2c89b823924ce15142b78d4b0562330425191091b42184c8d04d6f91b2109c92a8d6f016a30fc1ec8d82a4f716d469c52798ff21ce492e5277816a49546778c3f19c648341f18c3a9ac30f8c6b05275847214e411b801520ad49ce3ba87392459314e62980b4a4e300e491f8c349947186488348d9816a2364651526f807a))) (q (q (ReplayFast.packedGroup 6 0x102420380170a760ef24dfc6e30de21a5c820437586ea148c4df85231a1e280a502c7ef0d8d26fe2778dd486eb148c1ba8a0514c6282a1baccf306ee2f9c6628375137e0ac46a6880b1b4611dc738c5231cd1202e29285231015377629285230a4e0f3c1e88543003a0ea25f3c37506ee020a529c03d24020ec2326c4210761115607a813486eb0dd437586e305a21b321bac3750dd61b8c3668be70a4637721bac52314a626fc1ba864d08aa39c45018509140939c627884fd14151936291864d221e368c2358e6993de27c4278898e86eb294c4df852306ea2f9c6eeca03140a375628089ee97cf2f9c5058d0f89ea27c25f3c4ef14c713ac4fb49bf8a4627044df84eb1375294e6ad82a914a633cc15b82ab198a353430d80f506ce0a92529ccf30552356c15b80831989287605c918e93f32874292852314a627e45318c0f09e62f2c5f388b31b46134c2398d99084e35ca5f3ccc52232123c2468db3245e35ca531c52509d6148c2818a63039e075c0d888b30252368c23984751ae6460c6d949f98a4a148c4fc84eb13f5294e292852317e22fcc2788a5714ce0ddc5194a1d94a62f9c2928523143a303c5f984f709ea29941bb8c1a943b32542088a671466343c27883771439343e292852309762fc2533c5250a4613bc2808bf0946714942918bf909d6305250ecdad0be214ac3fc87390a4a299c1b98a33143a34ec6798213245933f6874811897cf294c1428be698eb361412180c71a39304664a84231b592f9e293844496e720b46d14a5394a614942918c1118ea305a529ccfd16e6148c293852517c613bc2788be706ee294a5b9c707072e0c042ea85f910121ea45b94cfd872e0c04292852717ca2e8c667897504fa2bfc293852517ca02e41808ccf12ea1c242ea85f901c6201c62f879d07c210ba667c7090baa07cc643cb1f072531d62758bf4989b1c241c84b738a4a148c81b8ba109d62e5258fd11f0f49264e067844891d3015c01f8175246922ce2928523102120b630c910e902303dc231480b875643323f2c2bd04351f8e64380c718e91f5602c83d08f9f29843cac4ef14b11d2e2d987218aba4a12350c06322a111564c991db13290f1e388869e845b1c3c35041458112106c62640518eae021c1059071163e099c1d187cd0e2e115c22a8145016e08b41e381910f2a0142308c79506a50fde1fb82b3056a373a1fbcdd5057a37a21e2c53308ad0266308861306a50026020844d078a439c02080091bee0f1407583d7082200a400c83f70c12184c7108e53035202640098733055241c4152834900d6384a2dbc74b0e6d163e07581a909a648b422b87cd0e650fde02080091bee081c1e283d7082200a400a83a31ca6157c04c87330e7241c43b082191c2616d404382670eae09ac112856f0b6d02660d4922d1c25004e83f913680130f1430583d7008200641d180090a8a15bc04c8df50026182c014882b0b1e203a009c55b05520ad46f482a50692379c1058012813311f430580eb00520af42b183f70ac60af410380eb008200a41d180990faa393c2bf857d1c06390402787210112109c7234009878a002402087cf1bea026482d8e4e8fab11f430580eb0fda1d2c3e8927e8133158c15e860b0132057a3e9c67f0c791f3e3e983c50f9e0f1423e860b01d60f5c2088041084e37c4044906a8fa70f1402083d70f9e16cc2138df08f9f156c23e860b01d600a415e83f7a26e4a8c3ac875f0f9a1fb493e8454878b010c0208de307ae11d46f080410086373c3058563040e104400a83a3084e377404485b30d8a209c269909f0fe615bc1e243d780120ed21e2c3a30f6e1f343ab83f708a210ac1e2849307ae376a3b3c44d0ecd1e06359840e8ecf103c269841b1781132e4f084cb1785057e10387e4801301040218029002e15ac1d98569001211c40af45b784763812229c5b3083a0f0c22983f381121074051415fa532057c2378de282bf14ec2a8815f0b6e11bc1f945b78b6e11d478d45b78b6e11d476545b7883a16cc044825104321d643b0875d0f6e1ce43fa83c30146114e68785c682bf11bc732400980324a6c00483eb02bd0fce789840b08620f8c78643c3811216cc952415f8aa20e8c6f08dcf1bc636e430592a1040e14f42a882a905660ae46ea8dd705460a9417483491ba2374c2b980138b6a434c03540098a7a14ec2a885390052006400b801501d60024305801302be37d46dd83c30faa1f343bb880b07e60aa415a8de9054a0d240358de687e737d4305882a87870e8c22a8457092613441ea840d1bde37c42b880890b66107447483c321a1057e30580eb02be0fcc22b84d1081a134c6e343f3840e333a0afc2bd0c16057c3ea87cd0ec6202c3f1859b0c85057e0af860b01d6115424983d5092a39020afc2bd0c1644dc04cc75f0fda2dca009c0eb0a7a154429c84530026026415e882c8133182c075855102be0fcc15a80990b1f1d340d4908487e714ec29c85b70f9e1efc1f9841d1e7e102c218858e87e714e41f18f3d07a64a5c2158f3f011216cc1f945b788aa124c1ea858f87c63cf204cc80f0131057e3058f43056a057c4078b7282bf03ac3c040138aa214e42c7801304a6092c0af8f510f1a3ca20afc24b04a6182c075853d0a76154429c876707c6057c15285b705d208ec7a4826b07aa4a5c79784931e96) (ReplayFast.packedGroup 6 0x148c39987f3188a48b22c8c3a30ece16d404380350ab2081c291852720e21d5c03582670c12182c1a4826b199a0b2c15280e70046007c38b83a90a86435c65a804f04763292204c099001e083479883b9084e32c21dcca4f07b632d204cc64d0b6a003c01a820d0ab2148c29380991e6210242038017003a008c2a1853b21ae0ee43d58219226e298c12782450552164484747ab8b6a149c3b0875d0e721fd492e8d090b8d0ee621183b9006a15641038d650f5635b41cf89930eb20864531824f048a2dca4c9c5b520e21d5c03586130c160d246a384791af9164604387f30ff241c439c8267245a09ac0d2823b026231040ba8d068133104432685b5006a08342ac8099245a1cec39c87fb0ec2424204cc00f0c9a10442da8035041a156429384270132171c2f885910ec21ce44c9925c8b2300d42ac8599043102662da8087006a156410387f30ff21fec83887390ec601ac133925d0432298c0c480b103ce093c1228b7301b20e7439e83db0b221e4c4598ddd1b0202643ab4c458b9613f4284850f17f5304e1cb82888c9b003c6538d3d041a10942ac82070a46149c3268f310812101c69b801d0b5e150c29d85490746435c699857118261d643ae87570fea182c2e58d3f0d823c92326c20d084e00d42ac8d3118261d843d9864d08e622cc69b4c13806a156410c824f1a5600d42ac821914c6091462288e919fd304607a813097cf0ec48d880a696e731446a988e91a19298e2ac90a2937f156410c4727807e424a237ccd1018e3392007c20d08de1c9c65d800f196226fc65a8a4f9f920fa461c49bf87b632c23b3c5250a4e15cc2b88ca5018e32d2007cccd001e08322b7ca4f09e22f5a007c55516e632fc30584750ade32d42b8800e8adf149429383cf0ade003e00785b319951c9e23787270ece22cc37186f10a461a5c4df84d308d62ffa4dfc6eb0dc6148c6d3848117fe301427786cd18191d9e23787271166149429189bf1b4e11ac3b349bf8cfe0832393c20d07d60f7c62c8fc91afd003e26983a1028a1f0439387d10e5a003c22b47ab8a4a149c2b985711a1a031c6b2476789a62fec2588bf08e9314942938d25018e363a3a3c0f5054918f6071844888df083431e89f90e8e1bac21487490aae1d9c23f882d08de36923b3c4730ecd1d2620d882d0dd6148c6b684d30ece2f3c280850317a60ddc5254747905a364c6b484730842148c2148bc1178613bc2788bc906ee292231ec82d039e075c65d81b1197e332c2a985b3028a1f143db87770ec61fcc83c86c1194e32840358035226e08641a482a9049e18f41bc421d8ab2087231ec397195912e6269929488df109401b83b10f5a1ed43d787b70e761fd423744798c3603d416682a488df02242d9926686eb48b48d88804841b08345f38d730ad60dd48208cc486eb08345f38d730ad60dd40b083bb18bd0e9654d830d151d083610683a5182235ca1d2c20d192a0e946cc841d1b590e962088a62841b11bc1ba86e30de21a5c10684b909663012106cdb308f235cc2378c950c7a1bc43718697182608346cc8375084e056c29287aa841b02247e48d85073e01041d2837502b6149429184d31b4643344598d4d198a083415a80e9006606a408f87470e921c5c39a80470142033c03d463d8c7a366423c8d7306ea056c37185250de21a5c21389be8c7b317c1ba8c1302c2134c687446f9b6611bc2448cc488df36cc459846f1b4511e66d984790c7a00dc64a463d86ea133431e49bf937e1eae8ec8bca8c7b36cc3d5860b0ac20ec43d887ed0c7a1b146d647ab98ea36cc2b083b10f621fb43da85250a46368c1d590cd1a9a3cfc306874f0ac20ad43d584fd0c89304e1ba86e30a4a1bc4291869719e6347c6094cf38a4a148c25c8d2098eb14942918fa117e10dd667983751ae641fc6d1847318ea36642698dad082a16cc01e88050f5a1edc1fa808d1a7541fe6d68c751b320dd46b984150a4a148c1d590cd1a9a22cc662803b091a03a440287b50e9e04640d48c94a0d7016486b45cd8b9a0fd223cc49108f2343e6878cc4a0cf1d3c08c437596e6368c1ba8db31b5a31d46cc86eb0dc6148c366847509a61b146004b738a4a148c231910f003214f482b437586ea2dca4fcc56b20810dd62b5837513f207740e784951b0a3f240bd90418086415a7e4c5250a4e1f525f3cbe707b236127e0c41707613e862918bfb0dc61bc434b84b117fd3e7e2a282a29ec30ec48bd92389e7f22cc6624f318a4a148c2938409080e008c2a4846898eb14942918c751b46149c79883a90046118a798cc751b4615248874c7598ea3252792c2d50cbd356e2918a61180213c46034cfd86920de263accf31b5a109401a837519fa33146d6855f1a76021c2da89f90a4a149c6ad81a50256029c39d87390ff61d842e5882704321b046d9865b1e4a05d462f849518e93c9637186f10d3d356e67e8cc51b5a157c69d85b51e4a1ccc39d873920e21fec3b0806b0b9644dc1a48d5a9e4b00d467e8cc51b5a149c92e80cf1e4a35cc21384449e4b0e8c23985b50abe209487987b50f5e0d243b187f5226e172c6adc2a90d820de41cb8d5b05720aac6d98d4d1d5f03d4755c61b054933f66d681a919fa35cc6eac42714c533f601980eb074611ec67e88249a1f22cc6d14be78a4a149c1f383d100b2317a531c5230a4e)) (q (ReplayFast.packedGroup 6 0x2b1293ec4a917392e965d284c11729499e4ca81131381496626484c31809237610888dd1b46233a92bc50509de2c9a91cc10b022228ea913c22123d9189e2bc85a688b7116c313521d8a8a15242f7521386322cea903d2070f3d483617d82f902aa08ea900c20f04220be22d1c5790b4531562f48c54a3cf128424e815707a5477e1d583a70939476e840833ea3b3053419c9104a37f018417f51b19ec60f747ad518f8abe08628bdd051094545be30c865ca2db13045cc5169833206c28acc1eb125d43a625190e90939447e1f6919286a31a9c1a84e5982b20bfa6d9ccb519760f8c1fb4a379cb236cc51b4e598216043459c4db3822229726c9c2b31cb132d665a8db3223e3dd21fbc3f71b250d861b09151854e0b5a88fc2b5057a3d02887cdf305663872879c1fb10c543a60a98466a1cf04f467d50d789ce103c0ce91069b6732d47634cbb997636ca869c3e907c63d52866c4b317e9431e01e83b0a16b03f40f050a3a07a3a6474784151d2542467278e45083a3722847c5770791421e20a8804a0ff06840cd8466a0df056417e506b8ae21672754c03d04353a8e7598ea307b63aa2825c02f006a372a80aceb31b960f8c7544fc99c9e407c1ee9028800b1fcc3fd90710ec6001410c4fc1a05e3acc20b901e9f433b3c1598ed89b0b03f46c24f6781f6119a7b2c0351eca4972052c035014a3d9691582189ec33c2c1f18f169eaf3d5c72083d91c713d5e1f383e120290fde1fb8de30562388279fd08707e93cc601c821889230af424889a89e4b017c11e4ec3867a02026eec2b51d7536ce7b38ec3056a3cf26d6d0a105fd36967ae8e77082e3daa6d1c1a106bd3666031823a9b2b108c7334d9387ee37da6c7ce431ca20f6c71d4d8586ae0a926bec4c923bd35367a38d4d1bd535ce7b98f6507b63d726b4c2b51e3d35566aa8ded07b237ba6aac3e107ce3d526a9cdf707ba3d9a6a6c3dd1e911dc668487710739352607a82a29a8f03c409840a987c60fa480a40a5815200040524d3f80b2440a69ecd3d1eae10747374d3d884610547394d3ba516047a69bc05907a534c608f8d2b801a029a397c02f0e5d004e01a8012999707cc6654d138072344a692c70922d134860f9916c9a3f483482549a98aca26a2653c559194d347601a8218985700dc7e0422d870e08b2533c2d3185528ce5338a329a3315749494d178706345a688c4f123cd343e1c190b494c700bc5314c77807a31da412c1e922b10e761ce88249007082c4014d0d81323472684c0870b6a099a683c0f1026d340e33d91be99ff15e42bd86f499f7199c1724cf3856e0aec6fb489d8b36165444e4ced80c20f420e4c1d1039206c222ec01f02a61172672c5b9075133862c083d299b301740f04cd5897613244934cd1897613244f44ccd999a301c2618a0a999b12ec26489f699970e3c8638820998b0ccc11c4cbb99760acc1588f0c99773bac15e8fe0996b32d47f582bd1dd932d615982b11e3132c680b82b31fad32ae05a824504823562652d21d150d1cbe121872f00ed32568c882a490c7149c06081e090c32184431854e924707a40f981ef124531d663a8c95162e042c4eb4c95822604344dc4c75931a28bc0888a4098db2c0c058898098bf0a341604c598baa02cc3d387a50e861e743fe916f01b131562f2854e988302cc2ea842e935300f47b049698dc21ba4366480b8e1a1a5a3e7c60d05351ee616382a28e9713c44b44749866a05f2340c7cf14b516b6168906e878b489c586414589a60f140a2409987be026223dc397068111be3dc876081330264234c5250a4e11ba04cc58d01323152222c2e90681026604c8c4102c2094408281cf03ba05ec2928409935226aa04cc0e31f92344402b80990a8a150c29285230a4e163422484450be2104403f8d89002e0064014803f00820ea423484091aca35fc62f847b0e9502668358ce520d634442c6809918ea315204ccc5918da3254628906b0dc61bc42c680991aca329420485ad0e921a6434082c9167516b637186f10ad61a7c2d6409998b231b464a8c51049e15644058c5f074641ac2c6803d04361d843d987e3013211ec4128d88994b3164636880b18be32546288039049e156410d87610e9a03ac2388d9498b341ac688805703ba1bc41458c5905f608f262cd06b1a2244448ae8ce518b21564158826b1a2234cc3f18039010e42343ac90710efe099c2998ca4992b41ac64a4c7585620adc6368c7518a131b6292852718d9329e128821a994b0b641748d4901d20a6a650d213043532566888c7580ae1e3208ec039023931b66a480c71a05317e29285271a32031c6c04c598b1a315600787e2988314942938c55018e3102628c5250a4e35540638d06988b094492c47e38a4a149c3f14b73848a09446204409801e31b21dcc20b0aa6495a007c20d0812003c1dc8dd5196110262048099001e083466a8b731baa33825b9c4250b6a021c2a9839d006e164467d88b319da11cc41290f30f5a1ed43d783490f9a1cec3fa8479014e172c66c84fd2529293e27e89938a122fea3d5c3e519c119361a490f28b230e742458c5321162092204c20d0812003a04cc00f041a0264204cddd07be362204cc64d001e083404c84090b211d9e14284448b2332fc1d187670b6a156410387ab0eae16443098caa8f5710942da80350ab2) (ReplayFast.packedGroup 6 0x4da60ce8026a6cf09f457851738bc2189a35cc1a122e51ade35b86b90a9d4d96290851b17bd4d8e13e8d98a6c34d540d487c10fba14529afc3ef26bb4d3c289535b8e2219bc34b5359808218429abc5b52291329e15e8ca6a6ab148428e93548a27147428d86c50a250fbe290851d0b660fba9aac08907e14d4e0d48514a6a30fc49a7c7b70fb14d3607b8026811741c40458269031a1c5a882c473135101e603c910487eb16cc1fa4ccf8172333a9a5c6490c9e31529a4c3890ce21bd29a3c70926454cfe0319348a3634cfc15e82b31dd13ed67da8fb907c63822869d34721a646c29a4c58907a543766f98e451b92383c2b180351006437484653479be637b41ed8deea68b32d41ef8cbaa68719dc251534187ee0f8465d533f9d820ad479d533d826e05ea99dc5430a7616a2914c5632451188670c83d91c2d1876310861d0de94ce633986f50c4212927acc4751eb14cde2bf823c8c2b185c30a86f4a2a707cc8a950ef817243ba2edc5db0442208299ac66d0cd6153a8fac1f323e94cce19d85aaa6630ce48b0532f87e617241e1532d83e601bc8fad1f501b10a3e14782e4a657101421e53298e1a1b32796ce55056a39aa6eecddd1e594c9e2af91988937126c03083d4a64b19bc251437588460dd2991c5d701624382990c5390a7a479c8748467003e0f4a98fc3cf25324c762c286f4a63743e40d852b7a56e3ffa0cac12902460e2c06181e1032a460298cc20f04f14c5e00d802100fd4c5602e83d0a62707cc1ca5311a31e48ac916530d83e61c2462c8394999f176c8c98ccf04e541f60a681789b5b00e410d907d022d118630c84608c23016403f41b5957e165455e41b3836a06cc30841bb8f461e7c3c5879303760b922d0c1591a0642046cc8dac8b3f16842cf90bca2cb05341a34ccf8f3a1df204cc0990419048638491650721046e090800302352cbe59c8b17129a333c59752bb8afa169a639c207048601246398214a4c30e9c9864bb986460c2c4e546fd8e0e1bf45dc4a438a0613ac521519f958e2b3427e8a20943f140c50f45578aca155a873c1ed25751c0e3808702862b0c5487351758bb645d222ec67308b9329e0178ca6a2af1acc8ab506f8cf641ba6ccc5891b31163e20d858e96bb0b549304b4f8706467a546ca8d16ba2d3c5c44b5d86160c945ae4b4f86262d3a987c43719c127d6191832513e94c362c0854e97a33e4c1228f528adf15bc5e845798af215a42d3512784b63c563b587a2905f20bc893848708da3c52866d0cd18054b6e5cc8a4109e22e5a3edc05725b51ebe3ed87aea61713ec2838bfaa613024426d81a2a60f3b0476982451e0539fe73f8e6f048a3a82982c32514114bde97b8b6f86160c945b74d0f8172343a2c1c5830471433686689f32607129c4fe50cd897e4332980cb550622276a97dc4ad15854be697d92f921750b1e16382fea5ff37241248dbc951b2abc54c830f15194bf697f8f5125fa37d297fd2ff25fa090470152ff9c5a090c7c852fd849a091c79452fba5ca437c6fc52f98486094486f8e80a5c74b8c7d18f730486393a971d2e31bea091470152e384a24b8a928d25122814bde5d9831316a94bd65508a91061e2b2a979cdc507b63722978c3e907ba40aa977c59b0b323022928cb49258902360469250a5db12246ec52eb9cea090c7404a1f89d6287a974c24d04863e4a973c2471e55434602790d0a5cb36f41228dc89c9739d41258e66921b2034725486990d224342598916a5c73ca41258f728ee71fb43b952e18ab240d2700cf271bf637cc6f282491bd537ee6fd824f048238026fdcdfb1c553c9e9708253048e093479352e1a5be3c841258f4ea5bf09441218f8e8aaf15742ab8f72a5bb15642af8565203d4b6e2c1823a9bf709146fd4e1b8c16183470d46458c1a19126fcce0f048a37e296cc60b0c894b5e169817aa5ab166458f472f80921cba562cac5096a131c56152d3a5a6131c26489aca5a726ac2668acaa17742ec12582511e3942ee79a82431ef910ee21d90baa5a3240c47d84b111e54b3e23684851c994ae631292b8a59b00e46ec52cb8aca3d928ccc5b5010e4664051529b8aba060a3c7c78f25352c7e3848b1f22854b262788bc0a5434b245eb529ba5424a6a964c9e5098a2f0a231c0fb08c54b1e0fb81ef10c949666be925913e2130450452c58e1217da5b6cb6d061a281a961c3dd1d4d4b0692c8d7d13b54afe328869a8f372d248a0478fa54207bc0f489948db707440ec80932099101e2dc8433080d18463088cfa86ff0dfc3338309051a1b6c3c7879b223f33ec0ddc1bb06a5406e28889608827104c20d84250842406a859c79d223d1e2602782308ccb199485946118c221e2295ec0b301622bc295dc1ef03ca24ba95cc10108cd4ade71783dd1ff145461b29150a11f013c8475259899a496295ac3db1975463e01a918ea567402c74b84231fe94ac63848392a55f151c2a585eea55b04f417052ab882e3c12954cec9056a3d0a953c61b05451c0e381870517614a962788baca5470acc7774065817a0192950c1f703d607c44c6529f9a0627fa94cc581079d478629c929893ff27fc8f0517ba3be45ea94dc9db03ca291293ecba5096a49f294cc53b0bdd4a5628884fd179d4a4e07e8357053d4a2e02e83d2a50b0a348dd527f8a0e2aa2562cacb095e)))) (q (q (q (ReplayFast.packedGroup 6 0x4e3e74b83db1d214e360718e00a71738941ed8e2aa44f0f741f48ffaa2f30e048bc88209f7f0fa47df4edb8ce20bf275dc79323e60a2c16b491b83de4ac2485c7430701241675d8edb05663b9247fc31d06522cea47ac305244d21b62358f0090cf07440be43ab8dfe47d21d3c3a70755217e38485f88757219c47f43a7895e0eac1d3891b10da2414266885e90db130c1d3891b098221b21d5c90b097623d21d3c3a70756477a3d0c7a123e541b60eb86f49d5315947544643a0da190a17cc67105f1116628f851d08b1461e10380350112461a529c56514a54e26017855f11b208629c3c5b3082a171a9c2c6e70dba1a6a95fc70d257d1e262bb8788a5d70bc411e4e4b9c96094497551df829e127a48dc66f23bd219e1d584bb0986130425488671236350c48550438196410a8d3ceab214203f40994da58672469a69ecd3d1b4945a60fc9168a707143c5265381a6fe2b2c2608abaa6ff131c9a6c4bb157d467e6a190a12251287e50f919ea6631bd426c88aaa65f194c34e52dd88564cba96cc4c7166d4a5e2c2867b24294a066d48423192149ce276850709fe2962935c091075149962c2866f242922262138888a363141427f8ac0834f46c40d34a8b86320c1c545522b8a022ac2190c32114fd481e30c865ea3d728dc4cb811313854656386869e820332840809080a28312fc60b511f82a634b2868c61908cd42d637786e10d3d155e96e85571eba154c7ad4f678c92193c2a742998e260a620cac1f9032a05f2792c4811e0d39662a183a89b5b19c417f4d798112028a6bacf4f0cfe3d4a4ebcaa1061e2a421a1c34313ad35ae73a81a91d8d353e850909487af0f5c1db4d43829e34b633784a099bb33744054cfb86262c2a66ed34b0c9e4362657c14d1e49328633d8e58834f069c7af4c7fa4e601aa639c20120f91aee35d835e985f0a348e291eb23752d662188cec95a30f8c70b4a6788624cfa493c0e3089522ae30e84669143090c8c748918c0a16aa444d29708620ef400a801724220f4a439c60508951e462b5865e8e2f10448d446c38ce24cc2304d13d01a90a7614e91288a9314ec2a4865e8b8b1b041bc434f8a4a46520dbc189069d036e01f934c81ab03540db80da8a6b07340ed817a869702cc90143438686269c1a58281124e0db44c781e706de27dc1bdc6fb26450d361ff90d6869709ec4d84343850627ca196c5390a8a197a195c0cb0c3a3d9a17dc76b04b90b76328869c85330cdc338869e84d3165c12d422b8dfe1c145ed42238dde1f6c17e41a7a3623f741588f0682bb15942ac8ff4813f00d4846922b013d03b62a385410b49039e6818d9920dd014618d8635058101361c48151216a004633882fa80170e141c4837b016a30bc1048cdd04460aa41b883731a5a31fc6ba926b006a16d489b90df0eb21d8413790710efe09a40268d790022002c6a782cf195e03a43e782dd045608843928873112222840d3838f0d86481a005c5b5226e1d6483882690eba1fd43af87910ec21ce43bf90df04da09bc2af80350482002a008c04d1af2337463f8223055235d489b87590abe34b42da803524d602d410483870712350c92482c901ce35ac65783a30c1611f46398050801716d41a5834d0c1a0b6c14d8011001603b42ba829902ba07a40f2832a82bb027c0f98a38809b34b46ba85b518fe49ac66e8223055244dc3ac907104d21d743fa875f0f221dfc05a90df04da09bc2af803506e60824617837b07120e1416582d505a2350c6578d4f06960d34074824105b60a6c29a860f0e2e013414c81a702ba36b214cc1c50f4e1fac14c8b592282171214cc6ff0df20cb2111c223068633746968c7f1aea01ac8388759226e463c15882b3055632bc6bc8a671a9d088e1a18cdd070e0e1463f803504460ac415982ab195e35e46a78a671a5a35d42af918f0ec21d7439c87f505320de436084250be50a666ba8d2d19ba00d40d284252459088e14c80b519ba08246968c7f1aea49ac89b90df0eb2088c115822111121c5a111ccdd18fe35d489b87591a5a437c93580b504120e244558717044629f214cc38b071202d466e83430412004414b829915a234b463f8d7504c2157c89b87590eae089453e434399ba0e1c1c483851a864994924928123820a846b58035195e1824406847d057a056c1a1922881cf039c1c3838924920a7c1648d6b01d632ba411c4311a7d20562af88d9231d1e1e1c38389058a0a7a3c1c1ef03e624a22f9c5b50b95115e5248bc90a122f0a1bfd1972459082e10580870e2d0c5610490d085c7109c92342878ac6328496c41c181d611f40d9c60b08ad0636184828d0cce1a9c37c86350f0e1e0c40a882318be0afc34386c70906154c0d9879723e60d4c0c6859b007208643b0874d099a04620d9c6350d4e1be414683090f0e208c3638667102a1a1c3c18c5f057e04140dd81b310261cf43c582e3062a33ec12281bf027607041bf85f3098e26ac5648aa1040205ec143806701b225020d9c309051a06ca3c3c7870f26447a9bec66f09394dee6df8dcd056636ea9bcc2cb21294dde2be83cea6d3186487e419f833e4da29bac14f26e707e40bd482990521b1a9b8c10b166d47fe1418378a1db47fc01c80e921d920a641487a907294dbe2be921496db2db45d846578a82153432b536d8ad60ed29b5c33d0511) (ReplayFast.packedGroup 6 0x3e047bd8e7d1f2200d41de826d8e661ce4838876104d91a961078f21006a3dec2a0801b077b49742088423077a3e2a332c26f060a0c2c332820f24ee4e32332c84106d6211218ac07f1b7909be06782258042006c03f822484db01ac1469136844b083c9ec8e00827f1de485b407b827e4f6403d88a3044209ac1088021041e151c1b9837106d60a240718e0125c642ec9d882cf05a2021c81c826d117e328419993db044909b645190bb04de083c70082d1059e088413693db066600842a3820f0422228c11090bb04de09b4650822587aa42ec2da88a3044a084444e8861048601d47a08f751d8e3d8c419886f10d6183431880e9062909b643b92d5119104fe9ec807b11460884107854b1c024e4c85d830104de09b41b9837106ca0a1409f93db067622fc9d98842827f0c0445183830422083c4328ca1066620ec46d885b11ce23949e786a50a3e04fc87386f90cc920ee4518923071e1e9c3a1883b109e21449cf83809077228c41d80730701213e37f9319099a213a432c859117e233442186ff263121861088e1d1be639446ef8e3f0abe1834074839f0629212e108820f06660be22a5c02100360a1403f407b80f60e5c2a588e1041e08447938ca111b64efc36184b111c9152e03d8397114621a410782111e4e3284180854b0d86218442580b11c9a4e9448c484b909a213c258884a90c33c9c107821100f60e5c434854b029a0bfc37386df0cc61b0c65083010496219442681f710c121960f9890910c30e3c3d188170e16218445b890f0d0e18a431a86cd1221218625392d08a97083c1088ca1060215342a0854b0a8e4b1c1c787a70e864f9443084af10c94f9645193e500de0e029f2c84d0966212a434c20f04223c9c650828527ca21a403d8301072e4b1c9f0838ea7cf04cc1bc53e5841e08447938ca10d864f8e48484c7095e243a484c919096a24229f0c7a50ffa228c2cc91529e4f228c11085a506ee233446385011181169643b88c10a06231a03dc8a3044201ec45485a5062e22fc1b6836f10ee233428788c08b4b01ec45182210b4a083c9ec8f2727ba228c11088771152009400d81371182044c9efcef9048a3afa9eec8a3108602c41b68377117e0eac46653d98c0a4f162a093d88b4b01ec4518221050222fc4548317041e4e3414088bf050a232438483910f4a1ff445185d7278901ee108820f05f201ec076c28501da4e3203dc211041e449400d802100f638042a082f90b494f6e108820f066244929ecc5470b4d42ee1078df9a17637e46f353d7872e0cfa9eac2491e694f4e168935aa68f02d4677824919b54c2e7bd82451f614b7e73e82451d2d41b60ea906c9b5b08441078daca2a7175c42f428f83e64d1a0a0c141051d37ee05991528e831d046fd4c73866a31ca03cc14b00f11e0e0fb87828dfb1c2c37e478781ea1e1a061c3a704d6228c061458f88ee163a002c55f00091d0612692de8e7b143498546d183e61cf43a090c50f4a20843688392a7674ecc46540d380de034a9e8c26b05114f3e467818910f523762eb92508d4b1a8c35286a711b923164668877117a13f49cb88c48aeb0d4c2ba8354a58f4b1c47081f110b549de2a0854724ed4f3601b922c914f1e748ba457584c215d2451c8a304fa229a9e5c3eb0bf1215642a9125111516962a385a4a793165c2fc5393841e4e4a9e3c14f26493d0e76482ad1e854f162c685f8914f229c13f88a2914f228c45384489093140442453c38dfe4c4a9e0c1f3190d4efe470885b0966236a9dec0b323e924062818900a777140c42449138a02240247bcf91201609147a848819102244c9dd8882910323dc44084eb10fd23de278850311ed4eee27b88faa77316640f78323190d31660f9870918b1247e0f992b0913b22742cc891ea76f0c942cb8c86a76b006c2a09056a76701cc9d253b1841e392e72592e51b754ebe73e8e6d04863702996c1d904f14c66191932c914f032c2f693189147229c25d88a2a75b15342a0865ea75707b403781688b4b18142d2539783424e5a9d4d14310ed195e2a0854d0cae0cec32f53a78bce09e29d2c70523e94e8e0fb85d5190d4e8637786e10d2d4e66336858a99bb072c0e981b083bf337406480c1018a149c98b81dea72b13840bd51ab808201fa0efc1df0396074c9ca91ab03614e560ec81cb074e05ec8c088f391e6242425488fa91e712ec25788f2a62f076421c93249c9b1c2c8fa4cdd8bc2032406081d90396149c21f84350c0a337498b8e4d02f601fc02084129c9b05d438893950dce39329cac7110d2e44cc209531799ba10fc9cc8369262e4cf652484bb14994c5e98b939b17854c5e28184569c9b0ce40ef81d90396074c37a866b02f619841af4cdd8bc21c4419e833b03be149c66e86f50d161b341bc4cdd8672178430284390196032411b86e70b164e541d3833b0182077c0ec81cb0a4e337400d8025262e4cf270dce1b1c42184c726539f913e01cc4285229856648a29cec48108fe11ac80e539b89ee143c2818c20a73310d49cc939b06760cf435e8378a73710d40e984e683d707ac0f481e712b54e662f08711018203240ef81d90396074c29386b309d21bd430e866f220e442400c807f02f54e5e10886bd06bd4e5619e833b06f1321e3848c8698b331649585393872e38029c8c3e31fdd4ad60d392b51969)) (q (ReplayFast.packedGroup 6 0xe043ce883a8e570ddc47345db8bb62104419913b0f4e1e7c282850109de1e7486288ed1146464c8ba8a1d21de47943e2872b00361e22420c01b1135176e451884111c223bc37f93130f3e43142ed889a9083228c419913b0f4e14043a1879d070223b441dc3e122e920e641c8885122e0ddc48989209073240448b483787b23a9a419c01b111d20c62eb8c868f9f045c0bd47c983321b6a3bcc5670cbd1cb60308cd88e4b0c6c9e046db83f606c235bc21f221a15fc04c46a58192009a1adc35b06f1199e0218b088c8715fc2d343a78b024c720cac3a7032918ce1d38f6681b70e9c06d4631874e1ada0cfc3a7033d18ae1d3919c8b3f0e9c2cf45df874e4cd22eec3a722ed16961d3934a8a9f0e9c36d454b874e3152244c3a723ed0ef61d39180862b0e9c74f42e1874e46b2136c3a7106109861d385dc84bf0e9c86c4143874e42f208ec3a7209d045e1d3904c822b0e9c8284027874e009a076c3a70a9d02de7968e7880f71b1429540258a66209a010c0392461006e107807b00420c041cb80b705b203b416893d706821a2c34986911a1a045432b80b51146153410880250a82083c00d86c106d21b245ae86f51dae3ae47678e571d9a173c21285b504da00d48a5925d051a332c467411585a2045408b865706d222b408988d0822f195c1b4837710f1045610786931a1a1a4434582d1060202d44518211022e047432b86c106ee1b2443a887f0dea0a3408a85cf1cf63e1c78f84251ef2332c993411d90f60ddc32b4117869202d40d283790d921bd42e78117115e044c46b4117914607a41c787a30f3e1e2c8628273037e0b8414688b5097622e2076c0b705b200841cb807b0422083c0768341068a0aa4167815b023a3cac7c48e851f4e3b6401c913701d21d843a681a9022d047605b82d900420e5c076834502b60d041b2837106e60aa4180807b114608141078315077a235c481890711a220e443f87050722199c318862b0d4e1e8c3cf81bb0f1643143c980e905ce46140df814304be098413985d90e5a1d34392811d0066399a1dec489062b00841cb80b705b203b41a082cf055201ec107854b1dad03b6010807b0a82083c00d80ed062a04141de85a5116a415c2ef91308b4b0dcc19d85a510a621fc25f88828b4b169442e850f10dd169608689070a1223ea18ac0ed004201ec10783150c660b3c2d24633862a0094107801b026e169676b8ed90a973ae472b8ecd226e1d743fa8c52862b009400d82a9026e0c52076c0b7004201ec1bb83710a960ef4076454b85b24f5c0fc8397060202d4451854d004a22bc45d86ff07221e8c3cf878b218a47b487788b71162350c2338199262e1fc2076c021016e0ddc1b3839700f6084410785a50a9603b47948f8705663e9a2a5c211041e239c467854b11ad1696108820f11f6234c48e854b851a18ec7c440ed80f60c540d68021016e0b641b893d702da07e41bb81a5016a228c3e487a30f3e1e143c590c511ea43bc07686c514662444478931703c103b605b8021060201ec1078f2b1d0a317c7bf8213084a31fa05bc02100f6009400d80b701da0ce419d88a90a960ef418a88c1026e0ddc4668501118d152e05b802101da0cec19c88a900f6083c2a585a51d72230432b811306ee21da2d2c0b700421a4c076833b067222a403d8211041e16941588f8504a218cc1bb8877022623022d2c54b016e008434980ed067201ec1078ed504a218cc1bb85a48c6702dc010839701da0ce419d83010c664f741428599119118ce1bc83491189152e2a680250a82006c5ae42258c1a48a2076c0b7004201ec07693d70a9a1504112854b24be15342a0865f1b5a074410782111942153401286c9220e1394440454b80f6009400d83bd026a0c521dec211041e0ef479582b11f110ef6108820f057a35a218ac211041e3e8475c426f804a006c09a4225816e008403d80ed27ae083c1088ca1116e12dc42b40ed8cfa084410782a910960dc416782d110b221dc11280ed077a3c7c75c83151e5502de13780b711950c56074860d0ab6043432187ce84df00841cb807b041e02dc1a082a906e60b3c16888cd044a03b41de8f2b0c662302076c211041e399c73d8e5701da3a12112c211041e3ca47c38ed71f4e03b6074815f0c1a2c4a05bc20f042232849f14021841e00840768224804301ec1088021041e006c17c826f016e1de42a5824d10661a9418a48338042083c00d807f1c051de61428281119222fc18b88a906e24f849d4454b80f6228c135820f10861de4144854b00e637923bcc20f042201ec78f854d004a150400d836b11520ab41578eb916ba3caa352c07b0a9a08440128541041e006c1de82b9056e0aac7c48b5d1d9d0ef62af8035115244dc1b9837106d60d943b0875d119a21dc45f88bd0e721fd4412879f0f2646141de80cf050a49742e188c8877b228c13588430d4a0a2205bc26f041e084417c807b114609ac7908f7b1cfa3e442af80b7019e0ef4454913706e20dac3ae887705121fd4352c09d0ccb17c484c43bd80f6083c1088f811e421534012854100360ac41598ed116ba3e4a05bc20f1cfa3dec0438f21006a3e441088f81106e228c1028843050a0a0435288c9117e1ccc39c87350bae313483887610f3e01ac89b90c5052609cc05b871e84df01ec1088541041e006c13786651e42) (ReplayFast.packedGroup 6 0x28a334d1d71075075e07181d68c8b1814999463b8442333a2d6c3251745149e25f8b3e8a4b48f410e4523a26e00d491e44b18a8a14f42d344ab895e2fda235c5770ead11a61cb83448773182c1dc444f8a8a19721e0c015236d0dd601f8136828b1edc3e68144841b0d7c1bc41dd8d2616b20ebc175010106ce1fa800d0365073e2b182b30c8906ee49e893509de24da04cc60d1055003e0eb800f013208341ba82450f55051e13c8288818f0c945b3400f88d2051c06383c1001e194416a844e801f0f042348147001e07740e781ba88d31814293863c8377060404184690375113e292911913fd0f060a386930ace0f04168865c8783051c349928686eb051c0ee81cf0782113c0bd81bb03ae11a41068375013111a629289ff0d2611a46568167187111a60b08163189506ee0dd800f1ce1075e0dd800f0a46075a227d22f028d0f064fc814686eb087c5b9824b1879075e50d8abb09e22ae20ddc46b028e20b40dd847f1ad906ee0a3882d0ad6120c8208cbe828f1b8c37586cd018f003c0a380c71ab5051e291939b028e13ac27a8a70828f148c9cd8a6d0a0229a2063c00f0a46031c3ca8a5a818f148c5274051896a2fca007c05106e2003a028c1cf03ae06c2007c37711660414028814709ea031c2278b4b06da323c00781bb1aae149460d84ab0902309c3498da683772ed418b8acc828f031c02881cf03ae148c1b8836d06ee06c45a18ba9028e0c5c56341478a462d0c610863b116604140a3846b1aae323c6d38693001d051e29285232075031e028850109d6031c292852306ee3052063c4a700a31494291852700a22fec5ee8bf106ce0dc41b6837716fa2cd45cb8c0103ee051c5b08ab9062e12cc4f784b117fe1b0c19c884680a30144063837706ce0dc41b68b81167a2e7c0dd8317158106ee5cf852517f22cf438586ad03ee06ec5b490370f3e1e4c259819113ee0a2c89484b11819031e1bb8c0680a3069429281cf03ae13bc5f9836706e20db40d88b7f166e2e640828669185e2d8c02885250a4e031c10f88b3166e0f046c087e309a635fc6ea8abb08d234cc6b28d8904260dd21e0c52517e6149c1e08bde80a3077437882ff051606443cb87930f0a1e7c02891d1180a1b0c4f84847843e0f046284669862e2aea227c5250a46306c610844f180d06ee3348303051a06ec1c9484584fe2ba2421c4b71795210655884ef155520f641c883d179d20fe86589e3097e2efa41ecbd909ea2f0a41cc8390a0213ac5e9483b906a29442778a4a90732f242778bc0906b13c42848bd29067022c59647eb8fd6140c96447eb949613ac52447c7959a18d45654789867219c4361869f0afe457411d817f207e4272195c5ed0a4e0e2c195472b849e093484845e58dde1b842f485e507061a6a331ccab268d176e168937889ab12ec26189e4892f4aa415e92a28707194c32580ec841f366468141c5898a12fc5f6408ba4ae2ca427c8b428037006c045888706e221c41b987888277459417f408b89aa022c180801b050620cc1818319092d022e00d808b06ee227c44d85011129022e00d84d501160a0c419883f10e207cc1c787a70f3e1e4c09d888d272e0da444c84fd113d04ee0f988a30162006c43882a907060844107834903120de438785db1116328444b851f038a04ec54982fe8bef0af477345db83120a341a986a30d99173635986cc8aeb1bec2e1920889af1ccc91644d5914609ac144801b06de0db444f872b1081125e108820f10a909ce2129357231d022e139828300360aa42a685410cba022c139883f111e125c385889a892f1c44154888f0bc218a429393130f461e1424b889f0d920ddc1b4934910e2223444a888b02260c0c62f44978d824eb216fc7070bf109ce13988a304d620ea139c2a92759022e45185db107215d406b88430115035e0fa80b10e0e175c3e587c70e8a1ffc9e580d88117176c04585750b9a20e48968c4101ae135426b81f5114602c41df87070a36228c2eb83830422083c1ef85f920ee201c3ff8663092e345c862813b04e60b7c17f84a31185035e2ba85db01161734896883911461c1c2eb80d70efa201c87192090bf2154c20c820481af228c06b85cd91e20dbc46a40d783ea02c43a180d701b115d604588510aea0dbc42245758116214442388391146176c2eb913b03ee49443d3879f0f4a1e7486287fd232628748a984190aa60ddc41e84f1040b47943db9068811720e442488390bb6212c0fa87071146022c05885d70bee201c3a180d90f3a142442680d787c23102045c5091146175c28280b10e0e21342e69147114602c42eb81f50a0a17343be827321c616fc2e087070a3608143e5874501b2035c1258049106a022a102c3df1881022e3cc88a307060814015824b18fe48b435387330fd6022c2ba45cd8b7e07d43a1879d09de036406b802b225a02242e6484d90fa0db446a484b9146176c41c8843a2761e9c3d287430ffa0e041f591529073176c426883911de4c34470483990720db4420c01b10e120e645185db0be209ac41c883b86de0a2241cc01b0f13227c395c50f1129176e2ed872b107a4eec426472b90720a0c420883303ea228c058913b0f4e1d0c3ce80d9003620ec44945db86da176c4268377109221422edc5db0e561e241bb891c8f131e241bb88f08f13228c89d87a70e86))) (q (q (ReplayFast.packedGroup 6 0xc9c4d34b6996d20c8c1948bb29aaf2a84565832713551896312907f2141177690085dc9a9f0f847f74d47861a2d8a699c0fd03c10e961d289a687e70fcc8cb909a93c313544f04d31895e2ada68fc32306162722028c0511809343e523831314712a5e71184231c5928162868511180d06365488acd150e2b2c0c68a9688bb0a7c22e82a090271bfc50288128df31be431a868694cb265425b8a649a1b26542618a5a9a0f04542504a4f84c2293a269c41d09a52a162648a8499ff14045c54cfb899212ec1a14cd999b2371c20a8dca99b3108c20b8e4694a3475452844ab8976131c25540fb81f62152528c4570a02140c5284ccf8a0a13fc5cf4ccb8cde46521a7c34f0de932fe2cf87aa997732ec1ec81a699630d641504cad90ca08ea655c3590586214264ac615234504be18b83251675049e093812f004d04b693c9098824b04b40928026991f21dc6c2912498ff02d463f8247048230ea63fc0b51892090c66d4525806a149262fc4251d3531568fc846513b1314610f82390d6f02d435b4c3999da30e2625cd990afa46fc1ea4c3d874e248a61ccd9923de0f3a3f7c67126da1a5a107c20f19411b1e37f86c70fde4742457c1d5115d290e52192da98370744049811c974f12bc5d349ef93de27c427789f6982b26ac550830d1521303611090ee944b140c2808a2497ff1fac5e78bc309ee29323f5d2730fd52fde5fb8a1709fe286a5fbc50324fd214e429934301d92f7601e8e6c972b00ec72a48ff91fe2e5418b831f13b92e565ca8b3a97a719dc2c54bc99f163d1c1228ff4978f09241278f22975f09047d24b9586520c944dc4b81a5be39b222fc45f0265288e1c381e08e5b411c396430f9446284c1878a1494db13ac53644cb89962f1a08bc117004e03c40be4b73882249325b4d30513b52d7638886970de62d725b3c2d10d2d2d76388869726b61b9c4274b19a67e0f3c67691ee9627328499f8d02935b27fc94f933f1941267e4cf89a3063626b255cc239046e14e4929472d8e5a2cec1928cfa95574b6459d4a85898e277253fc3e707c232c253ec1a707ce0fda33ac67522e10bbe177817a949f16f40764a4b87f616f2524c5610aca4a6c7bb410385860b3c0814a378dde1b8434d49e38dce278a519c5df0d2d278e2de867493b31af46d1419b8336078407c835e926b28dc8f589f2924b353c8404923801e0f52490c865046d24767a98f39056a3afa48bc91725e60fa496148d59ea2235477d49198e1a212a11ec6b70479245e74e8ea107c6370a1a7c34f0cee03b2489cfdb05623c12488ccb507ca069a41bc8371d3a0f7c750483787ca20da487c90f1eaa0f7c7ad490f87ca0f647b144a7894e0d0c5ca84b31731129e25384bf095a2e8a484c4f51751241e2758501175d240e0f8892482c7059c0b18de08c633a6420c8e9288b718c422d49019e2e3c141f48de091f703ec88348f58cfe3a5a478d2ab1e2123b672e8e63082a397a473cc05181a142452f48e594e6140453748e1874e0f4a46dc8db1e06377c1ee8f0891b7236c1f483db1bb5236e6ec83e31df919d633c867501d9235e36486f48b7716ec37a48d585623f4a469c38305ad234634586910de9233e7a38f4f07b63d22466c3eb07be3712465c83b0cc123266e08e8f07ba3a42054cfc9015238e41ed8e40918f3ed44638fbf1c15231e1ed83dd1c1d231672783df1c81230e2c392ea91831b9c36e8698917f07e43f848bd82ee05bc0f0462b8c56078245dc56b240d22e6822925c8b1f3cd47b48e750b1e3dba45bc1fb032e06c20a1c70d02861b3245ac117212d22ce2d48760916307540e681b08b5300cc3a687391a6115ee9218214858f1a4c2d48347068a15ec16348af8dda139a456c1a91d291f962b180390fc922ae15482a280f7429403d48a98abe158c78d489f806a35e244ec6f30dca1a6a44dc66f23cd22662d988149107220c59d48978b663cfa44ac091011e05aa449c83b0545223e5718b911a1e2d52446c4df110d222e25b8c1a8bff17fc31348878b760ea226ec4dd20d9221689383928fcf1b446fd47d1950a12bc54345b7811206a401980a70b6e046a305c63109cd163e019858e8a6f1acc0d145238ab61b1403d92910c8d134e04485228367156c2d983a109a6182c3f385370f7e1f440d94883898e12d459f4881833e1004049487f867a1c4c34d487d9cda06a475f487b8d3619ac1514879895e2c62368c30b04421b4243bc389029a078243ac125025a030a438d2d7030121be8d4939490d715948634869818609e2432c05f00b60782430c0230269216e05985d521c121660f0862b10b11cb68238a7d16760c3c53f400f801e1cb21d3c00f074d21660078d4690af003c9984855801e22aa0cac00f03290136007804c88c7003c2314853801e4ce2428c00f19291876007861c8c2b003c30a484f801e4c7a426c00f2201212e00793489093003c683416b801e05aa423c00f19fd08b6007822c9077003c8c8482d801e473a07dc00f01f50b8600782e080ab003c02a46b1801e1ac23f1c00f1a3d1eae00790d484bf003c12f4139801e04e23cac00f20f503c600780f08deb003c37a41e1801e0782385c1f9039205f2253c9db094e2762204c4090e162aec2598ab68e1712fc97d46f1a492109c8a246eb8bbe1a6a371c00f0e5a0f4a356c00d0006) (ReplayFast.packedGroup 6 0x3dc659a84ed164513ae275850116892c9e7b88b2709d62ca28b2cbdf15ee0fe488f4bffa2ca4ac239ec7eb0e7a2ffa8d1cd4321020d028cecbff09e61434534519181162d2a67fc4ff19fd461e0cc84e2921324245da4d6d94e213d453444579ada115a8c0cf5f1c76090c7cc4f7189fe13cc5a146618cc20a8c0a4817a81ff03fc9844473891611cc7b85177813a03528b2cb490be9451e0718288a2830cec87a51318dce1bbc379834ea25f12ec58b40fd81fa0a8a028c4ab00a1447e7da9049208541166dd82531ce914de11c86b70d6a14da33ac5390a8615143a386748a6f087c05a8239046e248435b801d003e14da80bd045118d363e6c792f1202e0f8c8105119943647a455d5113811e0ef251ecaad24562aa2187ca3d061d343e2878a20947b343c192830b1479443634186851d69440652890fba7062f6225acbd7096a2f2a873c01f241d003e00781e10dc6031401350e381ea214286dd32d1db5436686c8dc907ca370a86cc3e707d63a8285dd0bb244e4e2a830d06121313efe3368fbe90531bfc41450478cda411a86ac5b511b1432e2188412a14b108c8524a97952e370285dcff52722388a852c0370e4141ee2da87209837076460d49e7a0f6108420f8e988997132c95084bf097a279a2d6d0a50c0a42ec13f90cb050616b2866cff51c4609447a350cb8e2242d487f884b18a1431e13f8d98a177181485d8e010c0a42f6388869f0cde414285dd0a5050609fc2d650a58c0a425a50bcaa9155a140c50b5097a12e3fd41f58e22a12f0f941f38e2aa0f73fdc2128e8e957f0be447848d98abe236484649f59c5e0af46eb4329957e27d41a183291739031e0639380a0ef3cec1578f5e9ef73dec15c82af1bd13dee71082ab1bed353e7e58f4705663fe24e2cf7b1a9e388a2d6d381018e039c255927d0b5a0c942548c0480f7157c03d821891e326dc47889c48b5b16b460c4fa5803e3e92834d0010cfe40127e4d33f1f9117ee0a7834f0bf61bbc9b49260a0b3010c4244a9195222b2c1848a8695072a3c54d8303150538c61f58e30a0a3414456184a91575414625784bb156d413e0e681db0301413616a8778a08f1b9c3358312a08b16d440a503b8396436a7f1c57d12452dbe51b85670c4d031e06384bb09822dbc5d94fd39fa637027edd38526513f4e74b82511cd93f2683783cf19da161417e4fb58bda3ed27dfc66f07a93ed606582788497092c97f8253048e3a027d2c01d0346219273ec24707c20f9c7ca4d65888203943714b0ba41a41d2552c69d24b1092e74b8dc1049639f24fdc2d50d39268603a8e2c8c8f27ec25489f08c83191c296864091eb23d474d48f191e226824dbcaa5161626e418589b696170c8c1888b0a9aaf355c6b289da9f433b441218dd69f234ba47a94f8b835a21927c3c4fd12f13dfe33783c69ef70f9c1ec8e24937b12bc26489bc9ef313245504f6f81ce08dc6cc823902ae4d0a7b3c6c51c593d662b492ba9eab3d544d584bb134d3d5626184c915753d0607c82a49e7f0a8c855911e9e734ac41c987031849377696d8a6d27362912536d39b0a0229b2482c9051bba0ac415e8fac90db11fc241886c8d7f1a4430a86be9e6f1d0c85449ef9e6e27ba238c47f08e13cde25984e89e5b4af48fa473d8e7a296a793cabb16c62bdc31d8bde8d7f1afc4684f2585d60d5c0f047739a0a1dcc6844f239eb23d7a78fc7070df6301a5fcce5d211913a65fc84ef17e1067e0cf84e89e1f0c0476d83a493c71bbc4f14d338a7244ba07cc0f91a6503c607881349dff19c434b49a193420c0c4d14e7b8de61b9434c4ddd9bba3cda551ce7b15452a2e77c8f4f05623f42478c31d151523b647688f1083a108c77f4e9f9d3e43324e1cb47138612cc5a048878d66221c2144ce589ba03ea511c32313750a86953861b01fb03f407c8a2305412a9618e8317060a271a4cfcb1713760c8c54145bb8cbe487430a45b98b7216ea47fc88719ca212a193c5b511710c8647f899f06420c9c909432186422a92782c919067d149e3648e92847b212c11e44ad895a149a77bc75127553b9e425833e9dc30c5c18e834290a70af490c45fb8bf6214a76bcc7d08463572766cecd1fea3b3e1ec8ffa9d9b0f7c1f28fee9cbb00f472e4e7b8b3639ec5db4aa39cf62a8a4f0c431242234da33cc67922b9210e2a1853b0b4d20fe41f884313c9135626a89e109922f0a75cc383146d3a7e74f9303140d3a7e2569140972b00dc5ca4e5d806a00e472e4e938dce1b7434b4d1f8a12263a1d2c3a51a3e2d4418883429d2315640524e8594b6295c259898e9cf716642ca8aa49ce3439435b4a0d8a12283272bd0812572083a6edc019222537567d582b11dc136b67b48fe305623c3a6d3c80320b24792502c5071409368e2af85f2906b141c41a4cb18e1243ea311c62319611ee630d87b88d6f087c35b4d898b0e1bd26c0c3a1230d168633d85a09aff07e498d4d798a1629c26b6ca51140a296a238c4831e4911b62368ef108e23fca527ced305623e0a189c2850036293a063c0c716a20c4c5ce446d88da121c77b4d69803221326b2c31d1639356e6ab89db163a0c745504d579aae0c6418b89aa9aaf27041918a8696d32ed45c3850b17312a665b48d5695032a0454c831b025e2aba54cca99063e2e22540ca81025e2c5255fcabf1536)) (q (ReplayFast.packedGroup 6 0x7fc43b83411d260d7c81344e9874e0f52202c3e707ca37ca1e2c0e3078a0b3c1e28285266613a21e2c285078a16ac0ff8405213a09f434a868d0d26210c8f3858d02da22e422080c110c6024450b827d11e5285e21b920f19ca350a479c44101820a1421e86e908264ca45288bd491730a142d5816d088637fc3d581ff01be07844468428878b07fc20280df109200a40b681e1050209f406788b908820f148ec88f2878b42741a0823725260f1450b9324878b0f1450bc431142d0f162ab90d920a20f142e248b981be07fc2028849005205b40f08281050a155c84e827d019e110c2088a4923b208dc2e29051264a350c337930f07a633942a2870d20fe0de22e2cdf91c964b8c2da88b923320d242e24a49868223ce6ca84aa91032cdc3e7c4af166510160ff817b22c60a040a68341008a47f413e82850602187c47987cf16b20fb4274858d09621a4c33088fb105e2204220840519762c9a440cd31236e3c9c9a08aee89d307fc0bd91fd008a23cc5ac87cf09d21104202873c89d30a142ab81ff02f647f402288f316b20fb43e7814d04fa43e44909163029640e406784430822220482884631bf2392c971886d23323c9c36084af09d1285e2ab91cb0d82104c5248a169b2b4204312820e99b3005c0d14b5982da2d6253fcd5514fe3652239ce35049a11ca5b4ccd916d12d462af8e3c881b093c1268e36812310cc048840d20d90f1621280a8860b0f1418b830516a130fe1e88c3f079d3e5e04483f49493392c97191991bf106d697781b4892f125c7f68f7705623c6a0c1ca49030539f66f082511d91385e14285aa9bff478431344df8122102a206c4df081934c66988aba889f14e42274c8f8d66435a5acc0450a9d129689884a48c3f052c5ac83d50a8e153a19ac335224a458430f8c8e9bfb053c0be4dbd801649bc1f391d69b2b355470b83d91681091e867824d048e3652112cd551cfa31dc1128241084636f2592cbd5138a39f42578f7b164918866aa89c51cfa09043108dff1bfa0aac8824d0f84823e5a467c9a9119d2f565268bd5170e343c5744fb99f72382279dcded07d63d6a112cf3b044a46028ebcc4718ca089461d51cb86f227643344fb987d63ee28cec6a104f23ed494c4ea1a3223a8420f8eb2a3231094210901ea21f47e49f347d38aaa1f4a813c33d1d263f2e99483789c7b38cc7b9855b1ee938ce2ac85550aa63dda6f7ce1f1bea0acc7294b41968237ba70cce191c7a0f847194e3da21e3942719cf6320560acc7ef4e1987be0fac6b68b419c320acc7214aef83ee2d0425793a315de321a6e2ca2114f62a846878ac89b132b6458e8b471a1e28d231dcb9116aa18ec5714d6d87d60f7c6f74b41968212bc5a3490d9b1235b41f08e511bbe24346f94d8987be0fac71e80091b8935b681590271e1220347b14d0f8bae2c7a67fd2a5148d29ae535856e92071e0c4814cab8f0632ac0f6895a999f16d48524cab8f06240c4ed4c219c9610949714b699c7238cc20e8dc2968b2da46678b8519fe2da2481c1f51205224e8fb889294e7301c27c8bfa826306b40984a69870a4672512cff905663f2a045c08b2321259628d851f0a422f9249eca251a1e2b32498d1cb14e62f6a41ac5090a0e2592049c093264920ce49b89310a0a24f22c5c6df0b15022e419808b09da2d12334c8350cd2293453884f914d1160e11c858321ca3622539d1cb14e6141c6134b2d965a2ee659b8b4b0a162ca2596cbb9164614045964bb989fe141459e4a1f8396076443a817c89c7138c50f44f597724c02275cc1909d62d2c27a8b4297a713b42828c0089e713fc279850b184106ce20c81b2906b20d48eb445f8dba32aa0cec19d08bd17a62f48bd2911b024444642c78ace0b1a139c55f04e506ce23a81b299571ba46554a6da5ee4bd2340c68114da35b2305c60b0a7a4422049c1d103b2024a588c087245a2c44133457b806a15ea7b8d0091ff12c9e5938f71166d44c636f913089f729bc27d8c1ea2b307d48ac4a6b8a0e13b4535521381860a22908c0f9053d475e94a91d6a41b123c2db4ef78e120e4c98c87a3037e3bda577c5d715dd46ae6dd8db9057a3732408c0572355016e824904300b516de20d85b68c1720440cc860a9ad34a4c6b4829ea4130d5c1bc478da53a15143c64055835e06b402a520783523272900c2ed06b21bd28fbc387053d47b602c930ea3d30de41c391e8943f287c88c48db857a236a8f5c3db1c3147a60f0835b0de930e66508c389c2f38ec1598e16a3cf0cf42d551d797b213ec6104c5598aa0de2512ca252231239e47388e591ca140c2878c26a33b0e2419f47eb806200ec6e7423f85d208fa39ec7eb233a1cf2305d1091022151430551d5859e020a7c5c21f046e02d47c5909c823b218409a811d01ea0bfa1aec2eb05da0d7483681e094cb09146fe499194ca1324257899080b7366411b858300b610f28e8c3cb1a05473e60d82fe8d4b031435251ad85020d1a2c5c6e10b1504ee09d8340983346b459b44ab80a212ac26084a918312f4e1e58bd2a37f002c1f383e518b904862eb81209f0744c42504861802e218279dce171f06090c79d51b795be2d4431d8b8c8127024c08a463f8ac618fc846435d83c20d747a04e719ce208ea239c4731e4538d69678e3508ea38ea88fd11f051146b659e84ef1669) (q (ReplayFast.packedGroup 6 0x111c1218e2116da3d1402f8f89088e09147f582431c4218141208fd501c6020462491e71046447c69f44479e8a30e47ee8b950ec21ecc223841108fe21aa223cf451fda157c22380cf1d1a10947b28fac888f3d1461c8fdd007a3fb42af8b950eba1fd43b087390eb21edc74684531fce325471084471fc20f6c7f58605124d111e5ca87590f6e3a347a28c391fba00f43b087390eba1fd47f6855f08a63f9c21284311f5a19942234c9587d20f747f58fe10c0a4a2261cce8d192a30e48d48e20992b3fb42128f450abe2e543ae87f50eb21edc2138fe7011241e452484fd07e930e67a28b950eb21edc01a87610e721d743fa8fed0abe114c7f388891fc20f8c9268fea972b3d14746918f1fd9017e7f68b951c42017c7464b95972a30e47f5827f04fa43ac624c5ab2252020202fcc391fd6109402f4c399e8a30e47108b951f5a09ac531875920e2200c7f383e907c63f744448fe098732e5413e881107ca3f725cacb951fd636641ef8fe0972b3a348af8e2100be10947f6405f8afe2e5411c915b1872017c0088890972b3d147f6802f172a3eb43ba9071010e1ce43ac80a300e6463a61ccc39072e488261cc27d1b320f847f04b9584d62e525eac57d20b52e566848fac96db3f841ef83d91fd648947ee4b59a31e20543ad852f24352cb65968e5107ca38ea596c3e707d64082541d0a11941117685091dd08b9247e43293368c13182448f4305860a2a0a593c7050d0d2c962b4864295df22741d84abf884e13823d7c7af076129ae46086cc949300d49278d1c942f48b48cb85f290ab128c24f86df0dce139c42a46839aea1a143418f748adf3bfc19f4149829215ba4e6c2cf0361270e03c833e93733ed4224435d86ba03f249ed0ab23f247221dcc3a3077124367ab8b6907c20f9c808841d1d3923ce142808091b70c8c1c948d78ae606ca45ccabf0641168e51b85a2913b39745ca47a18f422092443c79b22a521c68a98b492275218e03c828516d921260058c7d19b64b2c6944767927a44622fec5fd02723252301c6950c0616aa397c2c90f8519e63b3844280ff006400f807e819b014c06643cb8796128a330c3e707b238fa32bc2f1047117162e283df07d6390a1decd6d077a37ca31fc6c50c824a4483c462196d2094469e446984fa01e423482c3041e187e03c89fe8b8b40ac1f08e508b271664614458f9b3230e22c0d041085113ee27d89c103de2c722a0c3e107d64092296ca0309ee27c221dc581087513ee0f881f71371122646d8d8e878b0fac1f09028877b0f847b142378cde202a0ffc5c31385052653584fa817b15cc11840bb9b7e109470f407981c601e414281ff03b602f411b80bb13f246fa05ec079070e0e240a480bb025647041c28285017a05d444e85ab0e5a27346a08d5f16760acc66d40bd80f2413c03c80b5043e0e140a480bb02561bcc1c38389238204ec33e80bd2482091e123800a817b052405d812b00f20e241c2918d242e1cb46ac8d5f0aaa01e405a8c4902b6033c3978cda817701e40ed81ff01c605ea03cc0e3050a12242d584b1278a05240ff91d901760f140bf807921820ddc1b3837124821d1c907933711f61de49ce80bd0822188469840bd94fe2cb205dc149017602f41de91628913038c29685932082150424481490a5a04a42c990410a82138421381ff0a9e0602244c1490252048c244858e8b27187c0a4852d024604a409581ff0c7e171481f90f1218209f449085928c7f0a1405f80c1207612242a0854d255e195c32e852711a1187e0a4852d025207fc31f83c50302430430f43c582920f14296463f829214b409580df0b8a40fc34e82810e5a42ea2e2c1490b1f07fc1afc16d06bd14d62608b3a8a5b35fc0a443c582da07fc06f835f835a078217bc2f70cf245c2153c56d146508962af9149231d052607182250292076c0ff8285030214d43c39241001608dc2d5867d048f36f424283e718c908de0c088710d26113c85c422581c6052437681d50de614d411291bf00860edc82b8889088230fc2739320844b052429a86f3237a08944fc9217095508968df814981c607fc1e290c121e240ec142823709623f8c47d824702fe0a04142807903fe06040a69337248212c413e822503fe06048609051082205340a48365054e1882112c5ab0cfa49042c682d5059214b42c792fd0c4208944e24247878a07fc0bf903b0502212413e8029002e06040a48079050a08dc258814d0546430447d933721e23f8c9208247088237fc2d584b10b8a4e141af8fca8b8b1de44438138848f0a04142858d0b56163c97e867d0b8a4e141af83790d822c944e28247060a3dec70d92cf1c7618fc79145c58b5612c434485670d1e1de431388d68b273804828423783fe0f1403c8181029a09f411b8e01218241422c7cbf71b8914b616a939c878b0a141e2852d0b1a48942b484b120820ed482b85a70b564ccc8f38441003215f48ec869305460c040ff827d23fa0a149a08d8915de21e2296c0e3050214b42c782cf21f1163e29680df067607fc3f884aa8a5b0f140ff852d03a6416487c452d878a07fc0ad827d01be41643f881e110ee0524296866121564a9c2a2853d1246243482b452d83fe07840a58877046e05241e2905920721fc4067886326da328c208842720a24b8c2e2852d0abe164c2c78ec690c7) (ReplayFast.packedGroup 6 0x9cc61a82470fc909ce01a80b5048a1e1c6238d1b048f1d743fa8c6118a6310a0eec1dd18d106ce6378cf7001233bc2aa80b50ae605ec005820919ea10943628247084e339c1d085b3036633ac9258cd70c1a427a123c3b7001508be00485591a0108a600480b5048a090c62e417b8016010c020800903b607340bd921724b1002600580b5043e076c0e681d50de60e14911923b00f208a41178273058e29a425089cd1322102414d8043048e002214dd135001509ce1179223247601e40ed86f318fe128420442478486481a117d23b050a002c2b4822e845348ec142800b0ad208a4646822fa0ae363c00c88af0962119a114c44d244630c491d800b0ad2076c37984a107c2320c9bb920f0882494a004c00b0012316a0eec225196d04b6213800a80e31b0428089ee801701c40ee8c9100e204b40ee8c5d24b633bc0058229198249540eb8d4b0cc635641558ea90ec21d7439c87f5250236a44d4838b1a7108a600581dd00e233bc94084911b5e498c6a582b11cc226a20eec3e5001504b60058071025a0fa4648412d801601c492d83e9016a33bc1218d1d1a724a046d487610eba294c39c87f5071501c600581dd0aca00f40968605048e0ca463f82190eba1fd43b087b30e7208a492a858d209e207c1ce827300e20e2c62140718016159401e82190ec21ecc1ce84230eba1fd439c87590efe1d94038838b1a5101c605a804907120e1415582db239a08bc29785310bb2205414d800d0d5a15ec0388b1f138d207e00583e718610e2e21193cd0a1e17ca139c565007a08643b087b3073a108c39c8d2704e6143c9e6432987160e148a3424787120b3c9eb80791ac108a600583e718c10776911800b07ce30ea096c1dd2446002c44e822907120e2c1c2832918fe212409685f1051201e4123412d816a207c1218cd3025a33d240fcc43025a3182194c81f06512126067923a903f076c0e6817b07120e14123d3d7068a0b0c33e8246865307741c2838b0c0a0a2403c80cf0dca1bcc424869b103d07761c2838b0c0a0a2403c80cf2446002c05a821f03b6077463f8849065239841f38c349093002c76b88488aff15fc5854ead908e1a7a695d3df1da1046669581189d3b00cc74e463f8ab618fa74ec02d0076370a746c9f313d20d0c9d189f09cc3121c0054cab80fe119a235c39f08d520e627f883897a74a5c17f43118622088412d47018e024f22358c3890cf61ac2415ca931015124e00f80192125102e21283d79cea10441eb84e11cc10f5e46588891d4e10448d48dc900964db41eb83b7076a3ad47588017003214ec29e82bd0816441c215849302be1c663ac875f0e321fb41e48531105524261658eaa919710642128eac8cef1804225455d83aa24222a6c787119508962af8224870f15749c3419b870e066a19ac201066913fe27f8bd288b7153422d43cb8cee0f2a44ec3ad11390316062932a9207240c655445f8dda117a672c1f70f1e01e48ac426fa06e3ce208ec26f023924260e38ce486533c3c1944907920e242233ac5470ce9116e2a2845a8c6718cc9944e659f92340a728c04320a5390e99790568f2b1e540fc835e85bf036485782de9a1f343c7ad4e3fa202115a71ac2831519378e15e90209b7f04948904dbd8d8a285a454d0ff216a16f244bc00d023117262e48f0707ce0f946df487f886219e235bc4311a6d17267658897084e3c4c78d8e6510fe22a4112408d811a172435b4897a49a225a43fc89710fe378c2b48e350486190c76c48979cca36f46f188971e26365621391a8912f3b2c78d8897231e1d643db8f190ab2365244bcdbd1bc6038c71f4225883a02248c78225112d38fe6de8de31d963c6412288111db108962d9841d149213f41124dbd9e363c647328ecb0aa6094453187590f6e0f8c6de8f0c9c7b10441db43f3883a0fca096c4230aba04b271ace351e0e38fc6f1860507d23c6271acee51cca3c6c3028f190b6a38d47658f1b1c7e378c2f8938907c6107471e8f0c9c6b38d471f8de304a23b2a71fc87f1e3238fc02c83df1e1938fe7218f0d172a38fa721c87f1e320a149ac83e51e0d38fe783887f07b63c6271ec8891e2538d63028f189c4301e48d64dc585520d1a6dfcde31e3221fe43f92251e0d21fe6df8f1b10fe39926dfc3d91e1921fe071935901023c1c1f28f190c0a224469f882308563c4c1e192650f8a21fc3bb828904d634247724dbd91123c4c6cac41d0b66022452491d3044919ce155805e88b719cc22d4d8f884e4932252c6a11f6a4c548ce4115822a12926c4c5091f0d11d67b8900908ea3fca617c7110d352f9e93d8da897832d1c142895081f700dc5f340e181f6119c070807e96f32f045bc8b5b185e2efa6bac07926d52106196911089f317b499644ed89da2b3427c8aac89db13b44204d6d87ee0fac65a4d41883a426c044923290f71da443d4d3d865a44aa5e3cbc7179104c60cb81f9036103ce07981309a6301e41a3483b9c5e0acc70a435d90760d7235bc03524b9195e37386df0d6e195a64acfa704863dda46dc07503de1c242cc912711b5312610f906e847b43fc85a823c8397072c0ec817c9873015c5cac041212521ae071886a96db0f9c7db486b9c1a0a144358fc307ce0f847db8f591f7921ae1f58e0c8ccb1a4c2d546118b5a16aa223c0e30c21017e02f8f891e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367a1e4c3c910e636c21e4cc6707920f946bd43c9993600d42af92471b6225146cf88891b1a0f244088d22879315c4290851f048a013c10c846f079125169238db11936229629083c30f8a1d8c408918f048a348a435c51b170d217e47880110641198603c866105020dc44db4661850209f403c83711aae0c040738660903f0c5c4de4789810e022443546618976273425345b1899212bc4f64491888a09dc24843899e8e108c7a842e59aa63d7a148d13926e504b62a4812c84bb3bf41ef8f02844f089c1f28660844f089c1f083df1c6d089e71890128427207c42441bf9a7a32ba0a0c9b113ee27544a2878906020cf456f81f3071e27544a289f70f1229dc039833b15ae0ce456d833d15be0c0445287a70e8637ec576885f02822be438881df15ee12bc57a8389145245dc21f8ae682831e943fe87a30f161dac03985990e1217d48fa85f904ba096c2af81bf015a1b5c2d8821305ca0504148822690bf27544a289f70f120cf456f8a770f4e1d0c6fd8aed0f4a1ff42e785e115f2166442f47898f120db41b78a2915fa142457b478993aa48843c448bf896219ac61747798d121de42b3868f0c2e45cc226478995be1e2457e86ff13aa25140f98a7713ee22fc3388adb06160e4c14487a70e8637ec576843f15ee141457348bf93aa27dc1e382888f1327dc3c48ccb15ea12bc57b478993ee1c344ea894515be07cc53b88a306e62b5c3c4831715b60e3c3d187a70f161d0c6fd8aed117e1a6c2d281390b3e0a2245fc9f70cde2bd494288be93ef2bec2638af693df173c58f49d580f209f44d8c9b109922bda4e6c3171445271e4f8937114b5264e2ea916692471324601492183ee07bc4f8491f8ffa32c2312c62503c1247648e89c9060626ea48ec319061a2c3247dcb791645238668f89f691a3351c4f848bf86d22b7245ec6050cc922c615890ec915f1b242264895890612042e4486587d63c5a42cc3eb1d65215e1f58e748bef24742fb85c90562017a2fbc2b30bed21462af885090ab37840d48dca90a3156c7a9484f85d2188a426c839170121265e48bc71a1d211e4248241049e3e8a41cc8470482093c740481f9072207c423842310933dcc1248f28908f39d41248e66907323dc2118b80903f09041278e8108463e8a004c0091d59203600488bc81c3002407047f1801243ca078c00901e11e5600487948fb7002444a4055801201523e1c00910a908f6004823c8f57002448f44e9801213a21aec00906b91e1e0048f248bfb00242fe435f80120d7a3bfc00924211d5e00492008deb002465645838012160a379c0091ad11bb600490e2801f002400745fb801217ea35fc0090d7d1b960048f408dc700246b246ad80123f8a340c0091f4903e600480f88cc7002447d45b9801216e2323c009197d0d3e004834e8c57002461e41178012045a30ec0091245185600488e08bcf002446845d9801224822e5c009117d16ee00488648af7002442c457780121b8a1d3c009074d1596004885688c70024231455d80122142298c0090c3914be004861489db002442744d78012213225cc0090fe105ae004816a8943002442342e180120b82248c0090f55097e004825e8273002409c444d80121bd20f0c00903c10e7e13b87da8717191c26184b717e50e260048d430cde157445f438587f2410a166c2cd0f850ca63408d112736264c60042c7a20e002490e861c85370aac15b8eed1dd20f6c775427385560adc776419d8046469432e819d0751091e15c85c8845f07b48bf4229807e1f0a10dc5e71d71085e41c84ed158d08560f381e913aa01e44ab41dd801207e431541db829a06520eac20b09ad073600485ba83670104223417b890a121c2e4412d80121afc32d411f8c0a2c9205ac0431821002e0fc81fd067d002608f88b1001202d437286f30d3e04b408f80b50016076c0e6922f02f2496208fc11f001627e4096c6e50dda1b3400480b50cc61d9a08fc00b09c210448208551016a00244fc8e7b07120e140d283710e5a336c63e8d5f1aba34a401a8dbc816b002c0bd9283023e335c9178cf518de002c4fc8c3b247e3274936800919de15ac05a82090dda07542a983e319c6222482b8ce709ce00641d080890b6643448d9861319d5047e08f817b2506002c4fc8009245e4db41148c5d24e230d46238c3108221564158821b0ec21ce4621800b13f230d40d4922c823f05ec941800b26da02d412189f9023e04b40ee8cc6823f002c9b681b314c61d8439c8411005e047c63c81a9245a349a08fca630eb21f34005936d023e109c005856b20ae006437681d51912139c8688c8d08ee12e208fc0e90562298c3b0874d0ab2002c2b5905700324db401780b500921bb40ea8d81025a139c0d490d1023e11dc6c841b3882200bc05a8243001627e40048cc11a96324415882150ec21ce40d4922d1a7105ee0bd81b3042e00246d7822f18ca111c1ef8d8a845f36d464c822f001236bc05a8245044908be0048daf0016367444483e31b15085e0d9822f02f6002410b8247045231740178da917ce0864117800b076e1d743fa84110d8a172a123c009016a082487a81d702b63304223880d02be360c6d08759073e15dc5f3924b0eae18346a54217836608bc00480b50ae6091412390f500f246346b082a90be219fc10b4247816a06cc12283eb1862) (ReplayFast.packedGroup 6 0x70c290843f0a3604cc52a8429018a009426c936503fa2fbc387837306d22cc485085fd16f6044c654827f19860a341f78b5f0b1e32ca0fec5210a3604cc2878a54838704cc16d851b03fa070c52683af14b5070e0e1807903fa031401d851b07e227940d480e3186e01d455641fd838601e4290851b088227ac2619364838b11241fc84288387070c22541b9818a06e401d41c3838a0fe422441b983523322099c13303fa110421f82db075a1b6428e81b903861b4c28d842907f215c20fec133018a14740dc81c30da6146c0e483f1179e06648b487f1036227944b081fd10d60e543d38743045d04ce28d852105b611fc5ef40c585b600ec0628133082e108c6cd413385a600941d88619221204cc06285210a362ef447583d3223a455c21086190a96195404180790ced10860e985210a362ef4012843d09321b2c26e43d38a362f0c5ec9383004a0ec430c910901ee148428d8bbd11d604cc0cc84d50b9604a435243b18266031428d82d31786146c3c0918721f50b4e06281c585b60eb421441338a3a146c5fd81330986280a099c51d0a362fec28d851d0a3e303c01291171a86130460f40c587e20094290851d0a3610840628bdf17d2116416989eb038a19bc1d8921f01060f4c6708199065a04cc38680f70ac90b4e22c851d0a3614840628be907e22ef420088ef05b60eb40128079089211bc169812500b216b2237c0c500f2112422c851d0a3614845f48bdf07e2108416d83ad004a11bc5f7865b065a143c44d928b14aa136c2e5446f8e1e1acc1d3861525161adc00a801f213a16b40cc879488b3146c062852107e22f7c21085210a36130c4f593c709822fb20e2c52103890316218843508660fc421082db075a009428d8459222e136426d80c508060fe4475846f099619bc09c917b007e089a237c51b11d6108401291bd02d644c42b3822688b310c41f884210a3a146c24e937d093e477c37381d109ca2fec60f84c51405108628e851f0a3625945e583f9181d0fc616d842100750b3623c8367059906be0d781e087df0f6c16dc03b05b611642378411004a109c242922f004a27e41f88cb919920fbc64f43f1890621cc24583f119d1122e28e851b14c61d840d487df0a2912166cb8dab07de33c2237c02526da0b6a22cc02505b615ac22c84270769116616d9225004a15ac4fc803b207211bc302864308b232e462b8ce91a2a10940d48243231e1d8439c922d1a69116620e83ef08b2327a237c02513f233246cd845989060fc216dc03b05b635c46bb8605004a159c2d38605004a159c3218d0b0b5615f46b188a10f761d8c01286931aa2337c120918e85b700ec1f583df189e358c16d8d77004a337c8f6845908621adc29f854505a2197432f84158d92179a16dc3eb189e0f7c6b18025082a1adc16d86c90d960e9a20ac03b082a35da16dcd51004a148428d843114ce1adc7e48d0b065a2d7c16582db1a8911666b3848507dd10566b3848519be0fbe29083c30f6e1fcc3e287630e761b640dc81c30da6157c8c7889f21c2426a1e4c56717a900ee012803b18d60f244fc8c8087930f64642847f07ca0f9c6498c330ac20f22077c61301de11621d8c2d5004900ee1f78c8100760f94649403b87de320401d848307620f2423743b187de0ec464043c990460f221f7c483004a147c28d922f0ad630cc1f08161190a22241da90571916104400a8c9707d60fbc64987c10afa440c3eb843f24d2133a1e4cc8b082a325a012c0250a2e31ac64b848b0792148428f848f0a26322c21388891b1e46a46428c93186631c40258ca7057a1c6228bc0250f5e30cc28b8c708f5f25142458025192e0f248d484270a26322a28bc025091649046498043192e0f2428e851b0f5e10442138c8b07de1b143e287c10ec61f74622851718f6069439747af89c2122e012848b1901144e20c935e89170f24012848b0a26158601e8c708a270f242b08025192e107c3d7851288df0f646424415882a1ef484343b187ce30ca171c15f057a22ca012c3c905c6156c4a28025006e108c1d887b10fba2292012c94505c60f244bc89b1136e109c012810508dd00961e482e3128a25e44d889b7084e22943ef880f0fba1fdc3628cb92482365c01287d2936f2514171851b084a2f0a237cce919722294237815e9363251417183c9084a144c3ee87f718a634ba4bcc94507920b8c20e852126ba0f0a450c5210a3e423a2b8c979183a43845634485883a108c6b343f18112148428e841b26a22282171c4851aee25142b88d871362318c1ef8dab05c615a41f88d9a936325142b883e11b0d251624083c88ae312146bb88891b3615c40d98c6287e302242428d770a421474922841107e115c604484851aee148428e83eb1b5615a42b883f187e21f043ee9041114233222b8c3eb16e636aa242c3c90ac212141f285711b56366c1ec8d8710460f9c63148a5884a144a450c51d0a36106c9a948738a3a146c62b841b26c115c620b93550f7a30aa237c7630fc10f261e48db6870f0f0c8318386879333e41e4846f07ce35ea20ac41507dd11be64d846f1b6215a42b88d8f1b3d15c61e4852107861f1430286430ec62284691446f8792148453187590f6e0f8c1e18d8d1112367a1e4cc6701c6319c1e4846f1b6248946bd842910460f646c6446f99360f946bd8427114a)) (q (ReplayFast.packedGroup 6 0x109c8328df083f74904018407d82da05cc0f04031806231dc6f6802b1cdd00a6249807d01c6006c33b80290d4a04d40b581ad026d01f6071801b0cee07ec03e869300ae36fa0fdc1fb01c6006c2f2802907f91a4e0fd869301c6006c21a85e504f21a741b592208d270b5433b41fb83ae19da078c079010607ec0784677913a19dc81c92250d26227433b842120711a4e81c80e30da61a4c22446d3913a19dc81c922500521b4c00d807f0d4a06cc36c8d9508791b6691793a08da7038c81c4693a072227433b8693244a00a48c193a08d9700cc7644693a072227433b91a92072227433b8711244a0a1401490f502ee424c0299359278e4504251807f1126109c34990568d732544257894e8d3307cc1c787a70e8642a41c08ad48d2714f42b586631d262254853840f268a306233bce5d1cde00cc76045cb8562172c70a43a5874a12ec27a43db9ffa0f6c80546738d4e470a32ec99d22ea269232ac1892385187e21386788c33157c5ac4615a16a4e62309c52f0f2117f689a869c89470ce487a43fda1260fbe02c83ee822f01e408b844908960ff421e40db829e036c25145cb8596186c011865e8543080426581cb054116a676d88f08af3020c63a80ee8ae333940f58a448acb01fc1ba4561a13a1c9a1c2c449070a112a29fc83b1bd506be0d681ae8a7700f43f544a1a1ca128229ac1c9221514ce07781a9275d14ae50084af1415148638286ff1851142e5958b15110e2b4a016c2bd048e00b2093c127036112663c386e486b311341ac855c88fb28f423bd1b1159a142c55d446785923522232cf05068d0dfe15c8672854b0a9442f42df8d72126485641198e721d340d484250231073e0fa82de83830dfc84c4013802639b40e780ef0026038c4089225109a3a5423b81c1245e00b20e7c0ef0026038c408922f005a3a640af875f0fda123c36281cf1d124ae423291a920de1bc2009d22f005a004c8d4841101de0af40af876105c6123c2d442e3835203ba009cf512352109c0098717245e00b4071922501de3d3c43e8f4b091e1b1404483bb0a7a0b8c6ed846709a20fd49a7851885c70eec29e8013245e038c91282e314c22a4c4058a5f0b36286a171d1691955004e0208e3d245e004a0a2d2a709b9004e0a280e31022489401691a9084e03bc009848f05c5004e07780eb08fa148415e81a9002514867a78f211e96082446b42e3915a0b8c7a64145808203bc917802d076e401c23e8033084e3a64801900701d605121f1c033028b06a40a2402d805a38bc077922501c620442898f530072403c74d8c5f1f6606a4988402d9ea603bc01683e3201a15a474d81a91b1e401420d8c2d0e761fec8078851044a426c2998f9087c703bc2ac825107c622248028e9b0352106c52443e387c63ffa077c0ef0a563bcc29d85350a42375c4118429124d148607785208a6b03bc29a8ef08a7703bc77886050a6b0f9477c452b81de0f6477840ef9cb63afc77d80ef044a3bd42138efb1d7e396c07782251dea2224779924d1df214ac1f18dd681df03bc302853481df3be429580ee8a6b15a432192251f4114ce2f886428a573bec8d484271dea038c4088d2b044a3afa290c3e71de1147e0dc8d328a3b088441086d705cd00c601b8031007a36ea28dc51b048e27d228dcdeb19e6373a27ac4f51829145e0e388668a272f4480644dd9f0209147e8424984923caa267c0570e4d132e100814d0e9113161618892896b2b3c54a83091511036e03c801b029e430487e817d00b2422406d449f8cc620ba21bc0cf0f12028a219c281050a1ba437086ef01c601e424f93c5112215e40ce8433088210dc34d84b5121a20fa25acd030126270c1678044893f0a1413e8dfe89171a6446084858ce23142237c601089911661f283eb14c9114622883e707ca393a228d01f07d638e2202c4051e75110e373866f09d11086917869c882f233475383e11b910fc67b78e0087df014c21e43d3896a12bc2638bcc876314d4555407d802e00743ed807c862b1d7c2998722850f00bc96641c1807207020a2c1450e6630b20ddc1bb1b1225f4278898283831f943b0874d0eb21f3415e8287038213f484242ef906620d480d898285a710d40664247856e091a130c64f0c920c5448c4211a116368a011c61b05961b2c364821105a6193c1e9884b04c2152c1b482a50046006482b842908850b4e16583b107de0b2c30d83f10cba0bbc16586cb0d92159c1b4861b054a007c03f82d287e3187c1f7c2cb21020da485043d385960ec61b4923680470b2c365861b054a469c01143af8836109472342ef8c360b2c1b482a50032460a0cec5670942169a011c023075223fc29d819c85b70a1400d826085a713a411341fda0ba006465141dd84d6228c18a4025804a1ca20e1c0250fd106e636588ae826704a40ee4113a1d60bba077c2511bad03161748c508077159c29780ec804b031428e851b17f604cc28d81c3004a03bc01d83f1149903be142851b07e2258201dc51b007602740128bc3018b11fc16d4025838617c409980c505b600ec290851d0a3e146c21f8a55037207f4012839d214a1eb429987cd08a206a465e402583fa148428d8133038610fc52a81b9082217c406280250a1e2fba012d1f90a42146c01286c106e614ac59891a70fe6044c65487cd01de32f20fec2db075a) (ReplayFast.packedGroup 6 0x302a0abc0730b75049e6018079099227ca069c0b101a5024e007910a802f01e44ea89e901720a144f9858d22a6201c3ce911513da19bc2eb842f077e10b41f6885d01ca3a344f88d03264a024c180891d03a2055c00b92bf024e23820f6c1ed0d9f256419bc0790e3107b63028337019e11240f68343051217b406586cf0dda0e1496d46ed9eb205c2367c605051216ac0fc800f0a261b3c19c811304f11b3e00781f920fa446c3d58278866f19745cc8b4506ee141c52041ed83da2a6a188c6cf0daa17e20f6c15b019e1bb430285ab03da01bc2c68289028202c406c873f0e861dac40383110e4e096c10f8729216e1c1c5b184b7066e41bc5f9472996ca12dc19b906f17e91c9e03781ed016203643a188071dc21c9c1b58b388e4f3b842c690b70e0e3c7c1b98b368ddb181413d872706461bb2393c719124611242c680cb0bda07b40378709110a1c8e10f82788e330d0c376c4c9173115363ab854c858b0b143764717894e204c295c52b0992222a385c00f0e5d199e333800f1ca11a063408e708de3016427441219542048453d46d188e2275232ec65d09a91a962cc88308cbb19745c2807912be2f0c352827f08951a965548073028202c41c084af1c9a1b445df830101ce2d6a33ac627110919765548281050609ec4af8bc5028201cc2cc80b10bae073c5e1460b801e35fa01dc03b0d1e448a2fbd21521e2187208dc74f090e046a1f4c3e923d638721f4c3dd07d23f7a2eec0b30baa073a2ecc00f06e916ee56484bb157916a6007870a846730141928aba803b005400e82330bb916060b982028acb003c9b94559801e01e42b2455185ee482a02ac03f246a01541e0454f8a9e489481a83df036640b22a7d0230a260f9481a45138c0a1bba248c55f25c111de03c899d1346175c96288070f3a1974220812b09a90f5e822824f049a3722010c55900410d7e1eb8eb2855b25ac3a5893284db0ba43118490841317dc15682b90a25051e52881471c7d06b690582f505ed04ae095837708ed052e0079168825704ac0a5850d1575052e510812b88222fda094c00f03f237f2091cb99001e0ddc8b48906822f16a419040c380e20e2a031cf6d04a23922007c36d03f204ac094812306ce003c0d6806303a6030c13686750bb1018e031800f04fe04ac0fc81af029a3e2a031c00f00c606b4091812903f201e400d9213051209dc0d7814b022d06b60078123025206b482b853904da0d7a0d6c16d001e07e403c801b035a10a410485bb222601f2104c1d3035d06b61af8123025201e400d8718801f04a409187230be201e40fc81ad09ae0ddc1b3812b034a006c2a781d90d4a003c3028df91c964b8c30386010cf216d421286ed0e4e27e482b84270aa21c5c2e3802b006a1fcc6f285810f861bc430584eb1c3608245a047278aae00c438b400f8e46153c0ec86050252048c3918377035a04ac0fc807900364e0482893c726b60cb4007454f80f207e409481ad09ae006c0d7835f0a9e2afc2d6472380f226e414447198d4a19e238bcdf91c96070497146f18c16461a377c02f0b551b864fc85ac8d43471c8b045818036003c33c85390b0114860fb81f512b904ce0158a1680c71a840a78123025201e400d8063267e1a94099446b8bc621a2169c3230dc1037606e82d2801319b40044209841211aa143c32311b508563848520807b00f414341e583ca0852375c56b22dd116e29e845a8dd30a0476140e18a620382373c3ad15dd1b860f78ef684df0e3413746d986fe2892369c84711ed1a5618088b88d271c3453540918b72024217bc14d05ed0d7e0b9835e85eb224c17a83588a270abc15d8ebc8493144c349824f04910ab62e4805f055a17da349cbaf1ee90a6e14d890e8c7b4d34565463386d22492149d16b01aa06f405780ad00da0d548f88267052646ba313c21f1f6917962eb81ef1236321c3d383df114d162e0b080ee897b162c2218aaf155a12f4554458ba49a46a42218e0107a609fc7b745558352070222bc17f244a1a72221d24d07fb4db434e436188861a5a0c0c48701dd051e5028d7908ad04de53382268103020c84e80f5045220643c68180805f038c04081470d2a18142258449005e1c2c28b870d0dba4534194402f826e181407181470892112c386808106c204ac01783f906510d860718605028e112c22486950e1a1b8404081cb06c2350c9b7843d07f21c2c194436181c602043028449089612c403f9225220e07ee9e38171886210a20a3c0e3010207ec19d860502e2194c313864306c2072c1b5814686c307ec16a817181c602040fd833b0c0a422403f801b270a28dc42590eb06c205c4170836b03a6051a1b0c0e3010207ec19d8a37270a212c8758605096201fc0e5836104f248820fdc60501c611240fd819d0d921de20fdc60501c61124040813703f6128c0bb81131f6a4daa0fdc1370c0a038c224844b1086020400d81cb0dd64e1451b869b0a72499421e83f90e1618cc194413781c601fc01f909300aa04da017c1d7007e424c31e8b6f07dd00a62a185390b1628ca003c677005200c44fc802907fa001c73c802f1b99001e003802f07fa19dc01481fb10ad001e1fe8677085600a40188dbb0ac6138455f8dcb0822371c00386c50f6e1fcc83c43fd805600a401a8df70cee10ac0fd8df30aaa00c46fa86c509c2))) (q (q (ReplayFast.packedGroup 6 0xa0415a833f249a0a5c74993a108ca039415f8159105a09f42d042b5852e4934749932905690afe41f852b0a0a0e2a15ac371028d0a762738668852f0a4c0f4c28103d10a4e071924d00f2110c96989ff04fa0fc2146c5950b3218f2143d24d0129099e0c180d10aad0986068869e84bf188412ac8cb1f8108be239847483d301e4234834683ab010c16641cf85920716385845483872c745e088dd15b102562088095119221fc85140958822025481e41bd9e863d420dbc2b705563bba0d5c3d71fa506764cf8ee1134e0c6454d4191844a41a20c7c3730ab1062603f84d72112068a092d2e71f2104460888a2f13120c34516411182222634181898a82230c641838a3881a3224430280d0821f1bfc1ca87a50ffa221c82f85d5135d04362eb80b1039d041e25d838a81a7499c086811114690346068856706de0dac19685a681a3034c14485670bfe169c34481b901c6041c83a80d1117a0cb416a83710ece333408484f50a663432084c5010a1213244c741078d1222f42b3864305fa054417c868f0bfe0d6445e85670c860b2c17c40d38d1e159c2d3819d04fa15f436480d3070a1282069c6c906ca0cb2068c51301a2181425888bd209a05fa068c56701a21a242ff81b881a322f4289817f13f21842059c64903ba097a057cb27103a4a3a056c1f303d224e2053c5d5217e455204bce9d1d81021e043924d014e025c32e40a7810e38b4926841f1c45025e23f8e22810f025c2138e2713f2493407784111b8238b424180330352022461680870e6638a43db83f5226a134400c90d0812f0f244e2409590fe2712043c0eb07c501b684e933680d30a1400d859f027100960348377004901a60348371004901a60fa8b9912d60a1c5bf8c0727861e7c3c987a70e8600940f98b3700d207e4007806d16c619cc0c281b080db44a40a683390516024c8f8806723f501a64f8806903ea2e644b58157020a0252034cb3703ea2e644b5828716fe301c9e1879f0f261e9c3a18025034a07cc47c88fd02ae01b404a810f020e021c15a91f106a206f490180d900d20752043c095021e23f447c806d06324f0c3cf87930f4e1d0c3d187850ed61a9c0d281f30d8e17042df81c9010e47c41a88191057e063c28a87d90fc241c439d876304ce029c0698218810f0a2c14682b116c619c417f8abb043e01bc12a406da7861e943fe879f0f261e9c3a186a70e1207cc2e185751052494431c862f0ba2174c1498755012e1ddc1338355037a08ba012c28703ea00941bc8157003625ac0fa8b99050e2dfc52d91430f461e143c587a70e861e7c3c987a50ffa009459b808716c601b4145912913e2042c04ac2d3157501b652d896b02ae07d41438b7f004a01b404e870d00362e648a187a30f0a1e2c3d387430f3e1e4c3d287fd166e021c5b180950f3a062447c88fd06a6064435186d50d521aac5fd884b0b9a16941308bdf257a459c18885532315021e0c4870903e60c0c339828d238a301c5fd870d0b9a02b43148abb17be453c15f406d966e2e648a1879f0f261e9c3a987a30f1606244b581f300360d2c0d58bdf021627c40438c0700da02b45b1406da2861e7c3c98b370f4e1d4c0c481f30356042c4f881090e8623e447e912905160d4c0db86ab00d902b638683030caa4a143518bf30d9a19bc04dc5a50371021e0c491f30ce60a2c14e402583ea2e644b5828716fe296c0ab91430f3e1e4c1b98c07230a1e9c3a985110cba47cc35382a90f3a1d0c0c481f311f223f406880250166026c31484fd10522fec2e085bf010e0fe409281ab01d201b638492031a42035405680af04ce01b48d7412583524f446d390df1d89021e0ab870906fa25ac47c88fd010d02ce16a88c1065249040e24025804a055c4b581f517320a1c5bf837301a2296c8a1879f0f26301c8c291f305161e9c288865d0d4e1e7438481f306fa23e447e801b013618a427e882917f617042df8125010f2f7c2ea834b01662c7c0e1808702d3183c8c541258c96194c1fc854b09ce435c2de81d10796234a068ca5b2286301c288865d03e610bc194409ba2863aec3cf402594b60dcc603832909fa296c4b581f51732055c1438b7f22861e9c3a9818903e604140d5809b0f3e1e4c1b98c07230a021c288865d085e46e48f9828b0f3a1e8c3a888f911fa006c01289f1225204945b18047052e1c7c3df91e5225a2f7c1fc911e804b041452d879323e60a2c0c4815b004a42541c5402582b607cc1be8b6311a204f401280d102d110be3cf90c50f4e1d0c3d1878b06020ccc19d8abb16c627c409e806f0a3a42a48b2429da2522d8a143c15703ea2e64384896b03e62aec147859910b601cc0a08bdf1f6a087c143888513e20c5c1858b37053a2d8a1bdd323028107d60ab837b06de09ec1b68a1b0282298449986fb14b607d4991437b82ae0dec1b7827b12e205040f38ac11e3e4c8a216ca930d350dee1bd850915750dee13d814102ae10b40f3837a885b14244b54157885a0dbc0ab842d8dda302a0abc12712da2e6c2dd842d14ba079c2178b39062e0e3c3d387431bf62f840ab871917fa1acc60184c7095e30245fa83810e1a19bc0a085ed08991c662168a5d09e2300a0abc12702ae25b2217c42d14ba0dcc2178c0a8ddb10b452e842f8a12300a216c92313e60ddc601800f085a45a45fe442d89de) (ReplayFast.packedGroup 6 0x2b34050807914160dc43c783230d4a2c12015c02b013f0dc43b3402b81420dc403c878f0056027c19189950a220292015c0a106e201e43c785c3014a0c8c01584410d4a09f4574402b81420dc42e180a500560282052c079132a135441284410f4a247c4f5408981420dc403c878f1532029405f89ab13b628249db859717fe17542e1808913d502fe05f8079258102fe1b880a100f22a643c780bf051a321a05fc5d7099a09f458140a580f2282c2668c2681430a1403c8a070986055a04fc59917fd022622084d480e3101405290d8809b428c41f402b85264ee200bc079050a005c140802b0b1a490445e81510f1e22544ea8127110e07b2015c017050201e4026833f00560b4400b404d8056005c168802b018201341d9801708820a14038865b0d2209f40e640718056030400b82810602110403c828500460ddc589878f020e3a7c25389d50d4a1022015c0c1002e07a4749932900f2333414080e300e2270c015844101be03940448c3f0d8a1712044d081162605643124071802e013402181e91d264ca41b8889500e1013602580172306415c0268089059e2252044c539050201e44e18671112a487c08e80f1017e08ea026c0c120ae14f429c801701c6460c213844100f22754135804d267e08ec11c86571a06007c174804b1d26331440590d7026a36cc60c404d80f249648c18e93265201c41b8804c80e30a1400b8281024e275418080790f1e446466681090d4a2e62026c0170502270c33880c1002e0a044e190570a7a4ed421380df01ca12648e74017850201e406080170882013473284a707161324044404d802e0304220807900e2027c02689da813f01e4142809f13d6281c4d58c4d169232c204fc1ef071e1e7c862809f09862d8c5ef8c0d1575027e26189d480e313240388017011307dc03c82850976275409386a5134d01c603c8cfa809f12dc5f28aff0bca305a026c4c31731005e03c801705020e9200bc0c1088201e4732804f050201340688071008622540f684090646005a038d135009b0304027869d13f201e433884411cca465487f8281084e037c072804d1946103c03881c9065101c6026869d0022078430d8357054a390c1b88cd8809f030403c84411f924a7a015c02b009701e492c402b809600ac18080c10882038c03c869d050227e402780710db607243e48193199a434469680c280e301c4071802b06020a0403c80c100961a744fc8441009e0424666407181c600ac180827d00961a744fc8163050201e44ca807113b5013e18090b521fe0ddc38682dd19962464276804f022101c60608281009600ac180844101c6013c7e488631a4a264c578404fa02a21540d48f60809700ac1808079050a0a04592804b20de0e92025c04b00f21022025c02b0602038c142804b164a4bf2025c02b01c6012c727824d1ee5012e071802b049e094c6fa402b818211040718079050a00ac33e804b0b560584140834525c60ba44d6404b805619f403c92d28057012c1f5804b050a00ac2dd828100f217d402788090f5231340b289a2809f0a142dd807917fe3de44d1404b80560304025841101c6033c7298dcb1bea158c7b28e108057058406082810096109c20880e3019e013c971802b1c9e372c6fa8e47011214941548def05d2270a015c0e30182013c22092e3267e00ac38d8f72805703040b0804f00ca00ac07192e30096109c20880cf04a240d48178563011201c40d280a10e6641c47e3809f100643dc15482b304d60d2411f8fe880e30304213804f04a240bc025903502c201942088079019e227c39c876102be475478b40659cee0944759404f81c60a14592804f1cee372c1218e82809f012c0b0815101820a149e28f59164a385c2b486030866109c071807900e2394c6fa8e471c82380c240820720960e84044804f01be0394032904110aa37844c882bd1a76340c0a980e9098a387a032c0e300f24c94032899110aa010c167857a80e3058403881518ad20a142d38603208222dc3e48377094101c60258285164a32540608161050201e43c7858d20aa15a414285a7278a3d6459286030866012c21384410822033c14b89c31a06037c072827d06ba47bc0e88151086e306c39b80430fda0b1c24b8895221e070c0388640852f058406083730502163482a8569050a169c3018427082209f41678365094210dc26887330e6e1edc3ee829703523c448f28ee2852f134403c878f0882104414b807500f20a144c6810f132d0a5e53884bb0a310586071828502c2402c59292fd0182058480580e31d32109c801804b0822033c716802b24820a5a0b0c0e307d638b2025c0e3009638b4068900b02c209447a84161809603448058f5101823a640718e2d0056104406789f901de06a421390030112028439c8761137d012e07182850cca012c42c8dca80970304142866501c6110402592e3267e2314060844101c64b8c99f83c480ef39f478b404b81820a1433289f901c640e42138441082201dc025886480ef0304142866513f2104407180cf1c9e37d442a8e90809722f4025808907d640ba025c8bd019e058402587310e6a06a4050404b80ee012402583eb1f464cfc81442978112403c07781a901421ce43b087e51ea10a4e2ea85d726cd03069b6829700f20a4c14082b5249a3a4c9d08465028e01e433c80c10526)) (q (ReplayFast.packedGroup 6 0x44f4854407985463cfc873407180c205cc050406180c20cf4038912900f202562258095089102864fc80430bf901c6038800f00861cba04ac427223d01c603c801b012a36940388457067603f43bf893d0a8a14f41b38143065101c66d280f90f7201c2016c02d01dd025603c84490192032c0ec8d75172a05e2044c5630921021603c81d322c6010426b406180c21a744fc80718ad60eec0bf40618ad241040bf92250841013e00b8288809b005c910404b82f64bb471d402b84823812014cbdb223a052200bc0e501be0a04015801701c601e401480d1009e01340cc81e100c20cfc17581590096110458c8226809700a4068801701c6012c05b80a104bd018603880610097012c23e407180c2013c01480d104fa005c07180790cc20fc40d5883f07124acc1288a9680c300a4068801701c610a403081371c010136026808500c3104402781a50052034400b80e3019e099c038404d811209f4026802901a2038c1f8404d811200a4068801701c6089c9b1802900960a04015801700f20cb41ea83cf00c2110421881170099022604484410056013c014827d00960a141b3832d0a9217bc09640898112012c41e408980f20a04015834700521a2c348804f0096022420385b906ce1afa042c04b042d013e140804b00560de41a480e3002e00c401480d1019e089c86c9363010a37e4971804f064d021600b80e30052034420290d9044e02540e8803104ce0a04025802b06f2039406f80791a3a1d8439c80850d7a27640cd92a702b21022042c0e5002e033c0278437014610c40428e590aed0256140804b00560de401480d101ca037c071807903c20d5c05280950ecd029601480d1021102567008347067e1a2c17f404f8822432c33c402980f20a0401580c1067e02940718d310ce2043c079815903a203c4027809504fa0a1497185bb018604842a38029077e11dc25981f1153a237453c410f809e0426071801726c6089a061c04f01ca005c07180c281e7039406f804b050200ac07940f181c60a0401580c100f20cfc027827d01ca037c025801701e214ac3628b2c81e707840d7920905fd03c610781590b420d5c0f040c180f2013c552409586021a74190404f84fa0a040158079050a16ac060804f060223c434a86710afd013e060802b014a09f4140801701c6013c10789c3012a034e6a783e70a7d0256015828100f213ec00b80e3138a15f404a858d04fa0a1428584410dc6440c00a80f2809f0304015858d04fa0a0400b80e300f20a1425380d301e211049bb804f14fe2702078c079009614ac06082850b5600ac13e8281002e038c41f8287067e1a346258a7f03fe3d5a069c079009614ac14084a704fa0a140fb8505099212bc41f89fd0882043a060c285096200ac05280e501be005c0718d490dca0d5c0f0815905d61ab44e280e50056029414284b101be1b941ab8d4903c2056414080791ab6129c40f8408814b005c2388281005601e4142815713aa06742eb80c11242321c1428157009602941b3859922310296140802b00960de42c680a504fa039406f82810056005c0718079050a06d434e833f0b42198c23185450332030e30e8226814b005c41780a5050a055c4ea85d700f20a04015819d00963c7c2fc88090f523134060c281066d02fe2648342814b005c41780a5050a055c0e481b51a5a166482840a5850200ac025837923f20ca2025c02b0096388413e8079002e0294209842909a90296052804b0d1606e445e801701c60a1421d82268097012c052807906ee0a04015801701c6037c072827d01a2465404186490e1a19c433788f10a6e198c077846d08123a140d4824a814b01e4052802b05020c8438680a5060210b2052c281005601e405280bf08820ddc0608d3126521acc39e40bf8cf20ddc20880a5050200ac03c8083018631d40698a9b017e0d0a069c377005601e4041801708e1030e03c802b0106005c81b8cd10f4e10a485986d081833f6c6be40b780f21352052c02b00f20ddc05c8281005634c4386837700f21734052852d13290296140802b06ee34c403c80a501061c342e680b7017e2aec51084f7158d02fe2e480e30d82005c06780751b7237846ec80370ab646646e940b786ee0a040158079017234c438680a501060a040158d31138619c42e48411002e037c07288ed0b7202fc0f082eb02b2030424b81a70846364c05b40c1805601e44e084ad166d02fe04884de8173020c07780a581a6271a050c87f044d00ae1b9802a813f1e6c2fa4089802e104a015c09f04fa00ac1b88079014a02841918089136a029e284898681130284044802b0b3221c2050c37100f20a0401580a70a120282053c0790992277a052c37100f20a043c780890056029425d86a513a9029605085090a062e7a050c4c9131902260158371099201e41428a0d132d00ae1408371005602242208bb5148a14445c3408980562e440508bb50df601e44ed8aa1011209f457180a5060213d42cc90b70ffe431425b90ef18922e8a052cb9115c601e44ed82a901c602944d080b90df601e44ed80e3019e166403a90b7014e370440084d305f502965c88ae30172175437d88e300f2276c46f8371148a1e3c00b833304ce2d54447863b027a2d3c110877b0efa43142d98d170b861e2c3ce87ff030e062c95682e702d217e2015c27d0056) (ReplayFast.packedGroup 6 0xb6c0ab8025036207740a0823f06ee1b3c5218b8d01ae44b462083ed077e323c9e380be83a319bc1a68266812b194459b81b1012a2c5a0dad239139106c614181f4821327440858a3e816704240598b6109e228ea084ca3f09e22df2059c655238a296204ac65106ee0e343868a3103e206c427884af09922cd459989bb0d664f1c337919f074e32941828095016604220d8c6510c92193c38686b5036212bc2648b331376350c15a907f1086350c665833921561aea0d8c6510c92193c16d822d0cde1f3a0ccc14d0d41065e2a682c481bb003c14240db867a036a043c8bd010d023e04780dc8327153c729418581ea21ea0bcc2c3093104b67bd853e824f22fc94341218abe44dc18a914a82270c040fc800f01160dc4090858d117a16ac19c80611aea061425881130dde458c2b2937514fa13e424f82cc8243022c0278371024e07e4007837702420ce4096908302f104b625282e109d5049e1b8808b03f2003c093806106ee35d40c2891102c2052c1b3812c830b0d9c19c837103f2003c3bf829f0926458a0b0c5ed0405049e1bb812186e202bc04583010242048c10a83910f461e9440b87fd02c2166c0c281ed0326026c0934185824601cc0f98885043e013c0bccfb50405058610a83910f4a1ff461281b7051a0a3c658807303e62c0c33a8bec82430dc41a080af01160c0437e84c705de04842c98c29177605641478c8700e647d458381318b9e2214092c0ab0e45048617781f902422edc09b932310b62b945c980cb10ee06642778bac82430bbc59d81f9001e40dc3d3879f09de1d0c3c982910362052c0338185032e308c0908915070246d45c1828d190e2ffc304835306aa174c2e0829516ad02be1b8808b060204941bb81310c7a16ec263863d024605840bd8a870e4a07cc0574131851a16ea092c08b01c6022c10181f900c207ec828411d8c0e11ba084c0730d31022e00781f9036206140a5837706e204c41cb8301060e182c19c827f00ce022c0d991a9087e4f1c084811d10f22c7208ec69905d504269e3843f021204740b49037095e1e9c580890b024905a6566812716e22fbc3f38b04823b1bfc1c887a70f3e1d0c3c9811d095e3cb40e8867302f1047608e84ef03ee2f8c8548168823b2dac0da8be515861f9c57f410982462e9c25784ef1741022e0988605001e07e40d883070e2209fc305814b06720ddc2c1837105a60c040ad8601061a19e4215808b02121afc153410982121524238408b8296022a084c5af0aae19dc38885f1021219bc2dc8413042e047437387210f5a1edc1f28dad1ade3aca08ec5571cfe4c1c08e81198b8e04643fc4109821223ea186c711087e10a4935888d0a8616e42f38d370cde11c49a28880860f0dc41cb8341026209fc2d084aa8263003c09842e787d62da204bc1eb19ca025c173430387360d6217fc39b05eb09dc17a40d386fe034a11ac235009d0bf630a828084c3443447a418f831e43d200dc5eb0035092e38982608167193c059421b8cde092a0f0c617118105863e38a86814316ec05081e11442286450a86fd227d028610d8aa702c22ad405091428437086c2848aa08437450c28487a715663cdc0bd4149a6163cba04dc31f0b2e1c0436b86f8812f07cc0a4403d8a7600f404b401b8036086a04ac01b0135005e00b80948167006c05940ad802e02b20c4c01703110bee00b858083eb005c0fa4025802e009201dc01b00750be600b8c1285df005c29042ad802e0ab2175c0170d710a9e00d82a685cf005c2b842e1802e0e120ddc0170375076e00d81da822b006c08a40cd802e03320a1c01b02850b7600b890285ab005c177419f8036067a169c0170de50b3600b8b2e858f006c7c142bf803644c215ac01b0bf50a9600d8646852f006c6834293802e4222144c01b069d0a1e00d89e2850b006c45a428180360e0a0f5c01703d5065600d819484fb005c3c142678036177a12ec01b0b49092e00d917a847f006c2a54239802e3352108c01718d9083e00d82e08407005c22441ff802e080a0f8c017129907be00b894a83db005c4a840278036009a0f4c017127d078600b892a83a3005c4aa40ed803603b20e6c0171259070e00b8948837b005c4a341b7802e26020dac01712e9069e00b8966833b005c499419b802e25ba0c9c01712fd062e00b8960830f005c4b1417b802e25020bcc01712a505a600b897282cb005c4b54163802e24a20b0c0171285056600b898482a7005c4974151802e24ea0a4c017126d04f600b895a826f005c4ae4135802e255a093c0171305049600b89768243005c4bd401b802e006a08ec9131eb9045e7a382bd1ff100ae70080d1022e38bc0158df6822f4ba40924111884a18c2087c8d5036e06f2084c4f309fe29ca062c2c3109e0312083c9f9002503f612e83d907ca3c22006c7b5001a419a07bc0f7007e176458440f98e220f1c87f827f090903ce06085ac81e30c5c18d863c81cb0fa47ec8ad11fad036e100866f01b502be36b80ae81c7005c225406580ca372a06fc423006e30b42878d18813f07cc04f40cf84222012064c5a911e5030e38785cc818349941e340b78716041c2d8407f8c0a46a405b88f3050a01fc4fd85d8816f02dc1e3866b1efe0a1403f865d220e21b205bc711078e43fc33887e3042604aa052d0611a11028e00785348143)))) (q (q (q (ReplayFast.packedGroup 6 0x242417b81150242279c23688ce822b2a345368507061d0146023807f088e0edc149856d022a12aa023c679088e424c02981fb076e43d44068175008e4504168836501fe11c48ef8050808f424c33c81fb0bc2111c029860721ea2034048817702ea0edc02b804706ba07fc345847b106e243c07e82d91a06220c2ab85f1056207f47ec8fab1fd2121c66741ff8cf2424c029860721ea07ec40680911526051a0fec1fd048a15cc1188b4d1e6107f61f28a4e83f717841f740c9a1ea022c06441f7950642020f8c07303750136097804c836b0fac0da41ef9b7610746f84111822218c420d90028247276c0918a44830f131c0c341c58116024a0c8c9f902fd0606281865c82370f84444902880230044757869c81f743d404340dd84d609ec67e8264801b057409083ad010e06440ae800d02420eb42ab80ef03021b9c3da80fb10fa037452940fb81de021c87a815b0926048401b815d02360aa407d86b701823f242a282a3089e082207dc73b0e9e4e3c24688972311003609083ad0aae021c87a815b006e015c99f9093007e03bc9c781a9091a1b9c00680fa832300fc2238ecc806f00dc5ee415f830204820aec513010d048604385130026048474782e30026021c01f8ff5088e0f7c7f7412180263a3c009808713ce3d1c01a8ff702ba3ebc2da922d142e2c4439c86c10d8a09ac3b08ff9231e44dc42482a9065a4572083c6c5057a07c206ec1a91099004e043815f244a041c34e801309c2109c06e863d0d06064413040dda44a004c61c810721ea1384213841100820a4c06e8493049221343628481038a0dd415481210d0618fa0e2cf8d1e960914800415f810e004c4fc922518721a748f186d30c79021e71680339bd6381c0af81ef1c4600cc4fc80ee8067057c0438e2b03de388c6e080331c4e109c0e2821d0ec21d7439c87f5040900ce0af80871c56370401981c583de388c2b585ca8067107410e87610e7200ca0afcdc11c5e0714077815f0eba1fd46298e06838b07bc71180431c5e37040fb855f040e49040e28e2b0e8208743ac81cf1c2a381c30685b521be09ac6cc832f1c4907de6e0855f03de388c01a918f03fa1d643b0875d0f6e1ce43fa81ff20ba07ec0fb42058b6a07bc7118425104e00cc717913301dd07fe8c787610e72381c0f78e23008603bc212803283fb07bc7118427044a389a0fdce2f03de388c55f8f6701de146c21281f083ef114c71341f5883a3e5a0f8c48f024100ce0d480332459071615481c5025907be71683ad03de38bc711808707ca38aa0f7ce071c4616446e041dd85521d1c09641d18ab618b484f41b5875e371c20c8dca8363232c1af841b205d039615580e4834f0b9c12a419d8bee15f42c2869e828712f42d6413581c604d40a180b317162e1c0ce8509267906760a184d50116110c06485ac82872e1c2638b88809b050c5178b1d009a1424590404d963a07bc02684c71675050e58e8113001e07e46fe8878821744bc58e4109889e4574084828302161cb483784aa82174e04109884903021972084c0830ab21b82059c373009b0ddc00b8083021201a438685cd016602e4734882f0c0a0ddc0ff870d04060cac02640b980d220aa059c70d00d21734415801702161a342b480b700d21c3436681430d5e15f48744017802e02cc1bb8a4506ee12ec52040b380d202e4059410d89762a6a059c017033a02cc2788a9e8167067400b810b067201cc0d38b5316360c04034870d15261b344b486970d461ad4152858d16ea2eac32a810d0bba1e5c5708b8f0ed602ca0d3c4f1033b005c1bb810b06720c040348ba915422d54039819d0b1a20aa0cecb1d012e0da45bb91c50f2e1e643b5874304b642a410f822117223ed457140b38c4e096a00bc10b00d2005c302882a802f0ddc04b8301071e1e7c3c9833900d21c3400b80250d9a1a8c35a86b3016628c42788b34802f0ddc034870d0406173400b82fb00e235d4195939c802f0ce400b847082733ed4027413380d21a4a085c0691fb5042608484c909860092084c15b06e61814034870d0ade1a7206bc06901731c342e640958406038c213904280d30344034820304ba01a4327870d0d92179c226826711520fec07140698c92193c16d80b900d21c3429380950bce002421383128173193c1da80958c92193c16d8069012a149c2f385ac812b025405c80950c92193c16d81dd1aea43d205fc17700c1025606884150ca202541bb8ccb245e15842498ca310d902e606890b4812b1b2438680bf0ca206c4425830506ee194404a909d0d921c3405f85e7089a19bc09c84e913f23b3204ac3770ca206c404a86c90e1a02fc42585e7089a19bc01180b90cda04e40bf80ef01ae118408482b11f9e042c24a92151f99042e5f98bf109e2295a084c17f021200540208fbf1d9904260bf8a8b07be111c7a440d786ee19440d880950d921c3405f884b0bce113433780b90a2e192432781d109ca19740fe89e68173020c2bc80b91d0a03bc81b810b036a1e8c4f6878b250a0da408440bf8c9e192411f81b103ba0b6c0ab81410b9e0ddc3608097004a1c1c05f80d7072a2374443819d0f4e1e7c2a980b124061d0c86280d904e2109409940d789e2141c8a18b1f1a4a1e9c3cf85530f3a431406b81a72326081450e40d7a2861e9c3a18b1f07d60e0205fc6490c9e) (ReplayFast.packedGroup 6 0x224c87a81750c0a4f1c6b980fd0fa20ac448983e51fd1021602880a5019202dc02984930e221804251889321ea05bc0bb8175052601040d98085043647a43e8868b092d02de0528493019243d402886050c021c4406093c7016e30e436187d111260dd408740b78c0a02940608ea30aae35cc68e875b0e3a014413f849321ea1804388867d0be202dc814859d035a15cc7ce40b7814a18140608ea30aae35cc68e875b0e3a19f42f8906b07b2407a052c0a50c0a1a747bf8409032216b2052c05300a2181401484510c3e018c4fc88bb014a0cfc8408408814b022c87c84e280c718149ad905080a71c4403483770b9a02cc0bd84bb05590146302803ba17a0cec9e98408805310fc003c00706e60142003c053016e014401d8397000e04d4045933d03ca0c0419d822b07261e9c3a1802900e60e0407f827f098e2baa014c1870315001e003802900a618146104007800e02dc028803b0662016c33c4053816e014401d833b0c7a131c0958aac8077014405b925922821354302800700a6097c9b6803a80a7181402880b724b2450426a800708124d6c9b681a680a302dc1cb80b700a20cfc1a387110c0a3bfc034806300a6178c309406380a2181487a8007034e1352029c063016e01441a38711067e001c0298d031cae180416f405380a2029487a8052814b02dc028833f068e1c4430287ee80c702dc0288605067e43d400385a1107e014c0da81b080a7014430280070812097c41f405180a24db402986050aae001c2f8802900624364202845100c6029471b8e45070e10ac33c40a58c0a00a411390c708b1018e1f383eb00e60fcc80c4053816e0e5c3028301000e17c4031802921b210142288815113209fc2da8b6d00a5018e01480f080a302dc01480a508f60384302800701f2181c3008051212204ac08480bb00c610740c940bb800e01443029091048a02dc33f885316760acc13f80bb018a065c6e84109a5ca3734174867f26f62cea07cc02901c2181400380f902120fac46590c725c5042607c80b7014a11ec07080290c0a001c68183eb119640d47b992e305d23fa4159888281f304ac07040a581c200a405b86050e220ce4749860504fe314405240f18c0a001c0d340e18cf2180401480b7000e022c070916321f210f4078847b07a619ec3008147045a431c0fb40f1816e022c3038605000e3a4c366829c81c302dc04586010c0e00a41cb860502e605b4070856d01e211ec1e982272346474433d843923d214c435880ec81e318142b68007208e1a5a070c0b702da05cc437406380c640c205bc0290286001c08880b7005216b205bc0e1249a03c412980b681e3493400381b081c3001c0148b69249a01443959091016f1a141fe863c80a307bc6fa40078c0a001c33c8029050616b425e8109010e0144700843107fa2b1431e8d03098e275a028c27f000e03e47b784aa800f0144003833b01c219bc05b40e180a21814003871116cd001e00380e10cf2178402887111096181408a400781c2001c302827f00522ae4052cc210255001e3028679086200a4113828304fe03c419f8ab90116014433c8605050604d41808097071e1e9c3a185e10862001c13f80290be204542f39329014a0ef42e283eb07c2046c7cd824300f5029609a80290be2014c72592e31bf22d44052838105a904569b68e9281e3014419c84d480a3045423d80f10116014208ac679086218140708029082e340c1e98109084a2312084c3eb0816046a078c67908620a0c94f834481c319e421880290c0a089a047c08f101901fe2c3915c808f3b9c1a3403ba6b602da014c067052603240238041005200ec03f8121214605744f0938f08460f6a03fc283007600a403f80c9008e01040708109154209fc30280f0821309fc302937f01e3084c6cc8ea1049e243a070c0c9005201fc07080f1098e2cec1b9893081c300a403f80c900760244537850d04650246192812a807700ec014807f07a500ee01d80c9267a00a4023803f00ce024409080ef02ba06a49c74091807600a403f8d031c6900ee01d80c9008e010401f84710cb900ee014807f0cf2178401d80910b1217a41e94091a1ea0324023803f0052072c28b92150972080403f80670cba057c54085db151900ee2be933b007500a687a82930192011c01f80410cf203840148091072e0422048c1770e22077c40689e101224f1c335868b093e1972014c6790bc243d41cb80c9008e005401481150e22077c302914106c24994226880d00d20d6a08ac39701c204261808067021203fe09a818b01fe02c4422410981c203240c0933c805343d41cb80e1026a032499e86790bc20c04033843d0156074c0ef80ff0a12131c01440ff97ae4e940c540e18192011c02084130c0a19e42f090f50192011c00a84350c0e203404888c301fe136c07040ffa1ea032402380410526278448791df106e46441f2905107be09147ca4053826a07a453a80b1274a0eac31e80b31561011e3028283008e01461b98146808f424c02990f500a205ac02b804700fe111c1db80ff1502243c07e8213056e329207fc047088e0edc766405180a20da40d0866880a3424c33c81fb0c0e024402b849308d6011c03f83b700a247fc0848a9280a3424c33c81fb09260a4c0d1840301fe015c235804700fe111c1db90f500ce0aa41b98051251a)) (q (ReplayFast.packedGroup 6 0x3aac17991a1014a132c1bc40bf9a120dac05440bb9e3a4f540a440b99f1e0adc76a40b79bc63c0a058d2b705663f32056c27704ea444433691e8815309ac00640a583f2003c0be40a184f20032000c00102c102660008138812b000405f409380020282047c0010469022e000809480e30004038406180020182042c001015901ee0008156804b00040124077800224d2032c00105c1018e0008d7480bb00047ac40538002168a027c00115450136000826e808f0004258403b80021c0a01cc001040500d60008714806300045f5402980022eda013c001168d00860008bb0803f0004612400d8002013a004c00105f1001e00080e28007450434e40018c0a000400180090506031a000c001000609fc006801f000e011a00fc0010b59001e93a8e00800709fc01d80e70003007c16782c305a2001c0048029072e0d140ad8027055210442f88053244a00042138021000622540188f691eda19fc2914031806a00e472f4021806238cc026854f1fca3c440108f6a809b001c20885f100c601348398ec509060462026c007082217c486a8fc5020e3b7a000c3ed001200a41cb834500a605dc045801f06ca009c020818909a22e5402c922506e60b3c16182d102b60aa4000854f000600c402e804d1d1639dc010c0e9091e0082026c00900520e5c1a2808b02b6007c154804c80bb0f7c78540038006225402e80350d9501767598e63004239da000c007082217c45a8909b0fe61edc0fa83f500020172029c01f06e609fc16782c305a2001c0048029072e0d14045815b004e0aa420885f1207210fc2138605006238cc029806300ca350484d87f30f6e07d426884fd09e205a46ee40659c6640e400384110be2019479985551d89019600384110be243547068fc504a201ea031c007082217c402e8e7321aa3a1a02ec007082217c484d85b30fee23643f68e6b1cf2026472a4053803e0aa40048029072e0d140ad82d1059e40e40038027084e00c4161808b00a6017402680651d163adc73b848f1161017672390331fca3dac128848f1a25014e00f82cf001201dc9c0404d8b6e2394022c59b270100c60189035205e3acc9068f168063001c20885f116a200c479a8d6b038239d2018c007082217c486a88d90b663f0a013c02900120a0c1a2808b004e0ca41b9801e804f001c214800708020ffc0048029068a007c16782c3087e00c413f86050c0e18042b6803b029e116c14482bf01da223426c849d079a023c0818045004d00c6168801e8053001c21f801f0662002416189ac803f181413f8031072e007c6cc8007001211ec17882e9060210fc30386010052013461c88e922ba147c95a404d9b32386429781b90cb215ac113403184fe007c7b7803a803f007c01880090c0a38049c040318062011e0049380801b019c09083ad000e104421f800d085100c687a8067003e011c0ae8030808f0a0c00f8009009a04bc18f872d176641bc2578ba480631b4c0338007082217c40908037029211fc83d401f8c0a011c018822704fe007a023c27f008e007e004847b000e10fc2c782ed0c02181c08e83590202007a023c007084e09fc023800908f6001c21f86010c0e1d5c22e84aa808f0e5c004847b00620c04003813b087e0a1c2b58e19005100c6004847b000e43d414980c9092605bc21f827f019a00c45e9800908f6340c01dc009095500c61cb817702f21e1c406861b06f2030c0d1402980122cec0858705098e2a1c0f680731e590026141800906e2002406481a5007618143888601005209fc1b3805300c6011c19f80311c964b8c6fc805d03ee007c1de405d800e10442f880350abe0702018c71100a61804302827f00c6011c351833f060200240648377034a00a400384110be24cfc018861f077a3a4c20b8d03006a18a402e855f038235042a08e0c80bb0b7438b4031800e10442f88557006202a402e891680c700240648377034a00ec300860500521c4400384110be2380424581ab267e14bc3c88557006202a402ec1c1118d014e00480c906ee00ec30287110116024c0df8e0080a3350c8ed400980a218143888007085202e400482a707fe0ca2004c05d21ea014400384290c0a02e403193c7052600ec3888601005217c402990ff109600243f186d3109a212423f90a50b5e0ea41408c5480a7181405c805280c7181401480c11a6e2d748a0832c80bb181405c8051005201745ae85ad00a718043458301007600a438882d106f242b413f805280bb181411380518c0a1c44014861f00a23a4c34b935b0d9a19ac86b832880a3014418080290c3e00ec03482d106f209fc8a28053812e37740dd81f1071e1e9c3a18053070242a457940538dfe0eac9de8f2d0a1202c451340518c0a1804014861f0e221a7487f852f0ad60024189403b80a600ec02880630c021c44309403b8c0a00ec042805d21ea4f1c828408580ba02143028007082217c48699017122d0176388860100524cfc02e90f50b5a0cfc023801f1942040422f401f87a22c6400f845e80bb00a499f80850c0a1c4430086c3014a1f5407987d107a233b41e781c5003e01743368053112602dc0b991e8816f19f400384110be243642028619102a16d46ea40a58c0a3dfc045935b00d21d9a042c605005201440528053010a34dc1968b5c810b021405284930e22014430080b70946) (ReplayFast.packedGroup 6 0x444204dc27b00fd022e87a827b0aa1017e249829300aa0aa487a820100be00fc10784cf088e074c19a92930a26026c120808a8137019c767812080bf0154154809b01de0af415880a71fa2034402f40a78926144c80683631d55026e2498055055243d412082ab056e091c068839b1daa3bb41cf82ff0359022e155837f01a23e1203dc07b00aa01ec0338c3900320eb41cb8121049e090415c82ab017209240ea8f8480f700641d690f500ce008461c800d04d601ec0908085812a007a03dc301062e20e442390df015501ce12d8f1500df0e3c6268084809b0db4026836b04f601bc1cc871321ea036c04d406fa41601fc87a404d86c60dbc389827b07323804340814705320132018c073006200341b7806f160a01ec4da406f80de00344d9836d014d01be006808b00de02c418e808d001d02c61cb80fa811700340de836f03860db428481cc806300341cb800d06d6022c289800d00fe003c04580d1003208040bf90c321e2007c389801d030a18ac018408b8116007c006820100e61c4c06d90ff18a2026a055c1490176093c1208f7c8137018442483d907ca06747cd8ffb04823d8a046c36b0019022e006836b00ff05340458c7305ee088c249808d00fe0c0a046c3630331022e85882f706da08a203dc4bf028101ce53d800d02820db42818a1080bb27744cc8a0f0f42274a00cc0d12482017403988910ad201ec82b8019024e454203dca37023e01ea039c89100ba28dc9208059244a05fc08f8569001e146c039807b9db641bc0ec8155241e00e46c7843c80e724f444a905700320a7c03983671cd1017602e807581160022039c1670b15016e4e789cb0a12262a026c0391c020fe402d40458122003201dc439251500c609680c907ba00c41bf80b0806f030c85d403185ca35341578f3c803f496400f84c7003e00dc026800d270200c426081648063008404b8325251e1e9c3a1803b008a01cc6fd93a5110a02ac10f8fb504f200c44f78a54806f01ec03a801f008a131c1b7836b06c600dc858818c80f701ec03a801f008a00de1cb8067024200dc448800708223d3c805836f06d6003c7d8865b201a18dc31a80ce80f701d400f804511220e5c0038e2b082201cc13d8fb11c0200e47a78e971b3210ac04690bb084e400203ac01f00f601d4180820121822b1203ac201009a007c149849300ea063c10784cf03a601ec1b5800f066a0c2454884b50a12284a03dc31f00a901d600f804511220dbc1b5800f0cb60302026c36d0099013e0398075002d007e04d801f009b496408981290955007e026828d003d013604d807b009e0134007837311cd0136010863d062e01343d187a70ed61d0c0668001016503360a881b70a06066a059c07301b2049412d409b84f601ee006836d0c7a026c00fc07b003d026e04d8707097614a40598151264628aa059c7070a120dec1b781588137084458181b714de175c0f390e10df60dbc613404f84f6008417781f3036d00b60c98de1057a37d2014c2470059009620690cc804300940108029009e13bc5cf407b897601ea014c0250052013c5cb814b19f5013e25d8024805300940108029004a14242808a40805312ec5cf4021804a0ddc01081530a061b3a010c0b30041009609e8029004202cc5da850f004900a6010812309860092010d2c1009e03340ad80d701c2003c014803b063e038c01088df11c6048c0f580732646216c5718b911f6a087c134876f0eda1dac3a1881b100245dc04d85f481c7131c014409b863e17e404d86d70ba2174c0e8868680532ecc0718029175a0ddc2778bba81c30dc40708bb301c700a467f40e1898e45b206bc137098e04f206ac371001d03360868aa08183091c06040458cfa0112064cd4f0db241da063c03902e2001a04fd26505363b32048cfb50071016616b8209001d01561b5800e80670dcc00740278822001a00bc23902c5003e1d88017001e009c518837709d6052c26489ba804f005c007850909e22cf406b8b34803b43fc0689384802f12ec007c03303da042c00b8b29001e00740598091167500765dc8017801e00cc6ad8027150e1664019810b03da07cc0138709072a1e943fe85f9006607b4013810b013e003c019810b150e04bc0f6802706162c3c361821f00aa1754598801d146a01cc00b8b4b104a1e8c3d3876b0e86096406a913721be1d643db83c309fa2d0c1fc8e0d0a263f0a00ec1ed004e003c019810b025e0c2c58786c3043e015456c8671060200740ed40558e12175c8bc882104a604fa019c033004e07b4543836f16961bec13d932315b100ce0f681e706da28d2007c027150e16640f68033001e042c006870903e647d40988c86801f0e5c0074033818e07b2007c1ed019a2cdc1d8806702420eb401980ef001e0152019c067020a057a007c00f03da03840858017019207b4013810b18b22cc45a58a351d9a43fc21884fd16860164019845080b300fc02c80f7033d038606d8b3f09520092066c0c7010d03260f680270b1a003c51a81e717fe00bc019c1ed0066031e0398a86818b3ed400440c381ca434a014cbb300522eec0618509148d030e5d9814b150900a65d982ef026e00a406180c5148e45f48ab8b9307da44b43e587452152019c30592c0818b2ecc2818b9c81872ecc09a83770a0e291a060cec705763dd2052c023246e))) (q (q (ReplayFast.packedGroup 6 0x16400680032252024482493c7221208ba005c0030356004c01280868013002400780050046034400540238006003c00080c7006d00260028019001e000c00f80091eaa009c026808700230c5c01040098032003c000800300c201c409980a3038e0e64104820d03c2008a002c005003222f40c1800318ee0024135841100220aa41678645211a3d5402787590ec211c483887b30dce019a008c891117a006400483970002000c0078a7d002215f4252803b00a2126c0d7803523a90046000800314fd00160028011055200241358003003e089c22890d906760ccc82490df1bf23d52008c00505a20b3c001903905520224846875f0fda0024135801f06760ccc7aa804f002200ac82492f88057000c20b85c521be109c86e83df1c150016004802b094a104400f8005018d00d600091290051001601a93d72102199c002403580e2350c002c045000900b603482368057000c03a8226805341240484027809e3d52002c00f04d60e5c000800307ee32d40448905092e094453180050be616d47aa80af0eb21b0483880dc8023000400181931c9e37846828e1e8017000400180d28003000430d8011004d00060058011001e00041cb802906da09ec1b180b500fe4702005c0110016186c013c00100471e44034919a8017009c0088023000242ac1a0833f2526188c03084e500164ca419440278022003c00080290086073a009c003049e093470790df1c9d004600082c905860aa400c800306d6003413580110026017c012c0030356094480590df1f610046000836b00420dc41b9836505960b2416180190516000c34e817f1eaa0c8c192805c800300041648011072e0034012929327ae022c03e40258022008e1cb800d05d20242008c001059203d4001801107360d8c13d836d08f21d1c8e0855d00fe151429e80531eaa0f0411d87408023000416480110ed2119c0938026802300341358021000600041648c77001e03d4145802d043e09d413b82f505e61bdc36e81af0102078c1ca87a30f4e1dac3c28743006a004448c858d0ece0c5c44280b3138a00ac1f3933f1fe23a3c96e8ff68023000c0108c77001e04142ab869d02660044314834905820c5c10c87590ec21d7488c90710e721fd4228822721b2009406f8a6704c6008a01ac0350c6612aa016c00d1f6a00b40688891146e436a016cfc90006089a015ca671389009e0078003165a0ae484b402387ce3832000c023072e009c1658001088a031401c400180460e5c0068027059600ac31180010bcd00ae0118397001a09ac01388bd00060ba419c8f551c964b8c6fc8d090eea1ecc015839d090e013c22c8dde8057000c02784591c6d009622890d900d63ee2011c02701a2000c0bf82cb0c3636140118629004a0e647aa804d04f600ac69986f4804b009c068800302fe0b2c00780211eaa0c5c01283e7010d009e0138397007a0b0c007800d04d611c41f38003005a46ac1ce87ad20e234246e982bd1c2500f6013803d072e0b0c007804b04a2090c00680b704da012201ec027007a0e5c161830111223d540108339022601bc902804080933e6415e8ed2807b009c161800f016e000c01e818304321d643b2804b00e6432403282bd1d4a3e6402480bd05b242ac80e83a301d6082c7dd40658586003c03990c9016e000c01e818304321d6402589010b920194769407380061222032c765058601242b980bd05b242ac78083b91db9012e0018dd9057a38ea013c003004e146c12380ef07ce045a013c003001e05fc0c1806506d62fe4006875904d641c4039804f0006012c01389a880e7000c0bf804f00cf370c71c8d091c110196001805f82fe3d5202bc057049a3a3c7fb80bf1f5d015e0018dc31c7202fc704402580060092022c6eb00d222ea020cf55051642ac6a1882f151e46ec55b40038006010402b8045001e019c02f89f902ea004c0e7837e80bf000c02b8085000601140078067002648bc1234003808a015c2ac801f00ca015c00186e900e61a4403480af0dd2015c03180450946000c0b7817700ce02b4062805e80e701942898045001e015c00189110dd2128c85591a320a1019600f80270006011402b851301261a74099807300f6025c022800f056e0aac03283e51dd1025e05283670ecd024e34e800f0542027c125407b80ae072c28990b5014101ce00180670242057c529406584e62a2a02fc0970125015e0018f54808b000c1b883730ecd000e28980450006019c090807b00ae0aa402f815f13520f94959405f80ae011402f800d21ea02c400f405780be003402b84cf0121015e0078045000603bc158806702be048402f800d04d6015c0878fa90ee23a2202bc0450926000c033812102be003c07782bd0562017c0328057043e003401090f5103206541f2807280cb2134369824909ba02ac3268eaa800743d4022805f001a008418b800f003e0dcc50f8003216a09e402b823d0dbe0dc416591712092019419440b1807e21d4267844700064e9c17e4045808a029e87a809b8676007a022c04500be43d400f800d09464a4c406808b819600e2022c04521ea05dc0ba8da5003d0116007804521ea05d403d85131221011602f834100d22104022805f872e124c02a82a921ea017c2c68245049e156407782bd0562026c04581451f25022e87a80550552026c249808b1f3e) (ReplayFast.packedGroup 4 0x9a00ac00301a2011c44883970032005419c80230926075c87588ab013234fc65d4023800603444488339072e044c00a80a9008e008c01280268047006419c801514fa008c009401180223d52013c09100610096154806c8037436c018400f8062006c0074023855201e2000c001121d005e140800e802b1914007401380023552006c2790061002e00082568013000412c4007800236ea001c003000e000400f84a321ea025448790490dd2018c0ba82a90132129469b8d43005a14e42a290ab0cbe2442003c3970016001c004800300020aa420283bd001a218490f90410086199c7df8539052e0f52006c001077a10141bb82a919ba072400686910ad6460c1968549008a005416383d4801b00041de93a11ada432405040078012001a005c00900060aa4041800900060aa40008f55004e37cc6e7859900ed0026000801f0672018c01483bc800f37140014005802e135404e899b0a0a2652001c00f014e003c16182cf05a2023413580050006009a002c0011b7637dc6fa8df31bd2373c3b98de68007026c0074001800e002415480050822000c1b8836b06e600341358767001600640688c77030642343ac907100ae26a400082a9001a09ac00580d100b2011c00c801f0042000c0098027010e0c8c18592cf2212425402d40138002)) (q (ReplayFast.packedGroup 2 0x87c0478039072a292c3d180170ed61a742c680088003000400f800302fe01c406380128003007c001801d001a002c01f80710a26111c000400d81b6080438986f100c200bc000400b8a2602a400181cb003e42d40068c39018e0002001c01500060e5c7aa80a900421634180827d071e1e8c3b5800b043e) (q (ReplayFast.packedGroup 1 0x1e0008f5500060014008804f01f5001600f805501aa02a4010803300023d5487a8003009e03ec1858323001e0074003878f00b6212c00d80050dee) (ReplayFast.packedGroup 0 0x1f000e000c00280011eaa43d4026836301a2011c02781dd0a35)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28870 : (runProg 6 (evenMask 217) (s28870,get4 s28870 0) p28870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h84 h86 h88 h94 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28870 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,Z7664,(R u1 Z4 1)⟩,⟨(R u79 Z790 79),Z5046,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1906,(R Z5846 u106 106),Z1906,Z1906⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6776,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4170,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5226 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u46 (R u44 Z2148 44) 46),(R Z6063 u70 70),(R u46 (R u44 Z2148 44) 46),(R u46 (R u44 Z2148 44) 46)⟩,⟨Z3086,(R Z6929 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R Z4662 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z5498,Z1394,Z1394⟩,⟨(R u46 Z2360 46),Z6242,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u63 Z3269 63),Z7131,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4899 u112 112),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,Z7320,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,Z7767,(R u65 Z26 65)⟩,⟨Z922,(R (R Z5069 u84 84) u112 112),Z922,Z922⟩,⟨(R u46 Z1942 46),(R Z5865 u112 112),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u113 Z2955 113),Z6817,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z269,(R Z4251 u84 84),Z269,Z269⟩,⟨Z1283,(R (R Z5264 u84 84) u112 112),Z1283,Z1283⟩,⟨(R Z2238 u108 108),(R Z6104 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3123 u108 108),(R Z6998 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z485,Z4726,Z485,Z485⟩,⟨Z1410,Z5541,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6290,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R Z7176 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),(R Z4924 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5738,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6662,Z2684,Z2684⟩,⟨Z3615,Z7376,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3994,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z972,(R Z5141 u106 106),Z972,Z972⟩,⟨(R u104 Z2060 104),Z5968,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2988,(R Z6854 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z335 79),(R Z4442 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1311 u30 30),(R (R Z5297 u84 84) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6158,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3177,(R Z7043 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4780 u84 84) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1442 u84 84),Z5574,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2529 113),Z6402,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z7224 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),(R Z4975 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1770 36),(R Z5797 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2764,(R Z6719 u70 70),Z2764,Z2764⟩,⟨Z3666,(R Z7460 u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1038,(R Z5177 u106 106),Z1038,Z1038⟩,⟨(R Z2130 u106 106),(R Z6022 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3017 u106 106),(R Z6898 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4538 u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1362,Z5459,Z1362,Z1362⟩,⟨(R Z2342 u110 110),(R Z6196 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3250 127),(R Z7079 u85 85),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4872 u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u94 Z1527 94),(R Z5633 u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2549 49),Z6534,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,(R Z7257 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z757 79),(R Z5022 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5820 u106 106),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u127 Z2840 127),(R Z6746 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3749,Z7604,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3832,Z7677,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5052 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1919,(R Z5850 u106 106),Z1919,Z1919⟩,⟨Z2912,(R Z6783 u85 85),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),(R Z4199 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5234 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u44 Z2152 44),(R Z6070 u70 70),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3099,(R Z6959 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z465,(R Z4678 u112 112),Z465,Z465⟩,⟨Z1398,Z5509,Z1398,Z1398⟩,⟨(R u46 Z2364 46),Z6254,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3273 63),Z7142,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4907,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5723,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6596 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3574,Z7331,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7794 u118 118),Z35⟩,⟨Z926,(R Z5095 u106 106),Z926,Z926⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),Z5872,(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨Z2965,Z6823,Z2965,Z2965⟩⟩,⟨⟨(R Z273 u22 22),Z4370,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1288,(R (R Z5278 u84 84) u106 106),Z1288,Z1288⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6119,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3137 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z496,(R Z4747 u112 112),Z496,Z496⟩,⟨Z1414,(R Z5555 u112 112),Z1414,Z1414⟩,⟨(R u46 (R u44 Z2467 44) 46),(R Z6302 u85 85),(R u46 (R u44 Z2467 44) 46),(R u46 (R u44 Z2467 44) 46)⟩,⟨Z3327,(R (R Z7186 u82 82) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u46 Z689 46),(R Z4931 u84 84),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6702 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3619,(R Z7411 u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4022 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z5158 u106 106),Z979,Z979⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5982,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z2992,Z6862,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),Z4458,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1320 94),(R (R Z5307 u84 84) u112 112),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6163 u118 118),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u94 Z3210 94),(R (R Z7051 u82 82) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z539 79),Z4812,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,(R Z5582 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6416,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,(R Z7229 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z743 79),(R Z4984 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,(R Z5801 u106 106),Z1791,Z1791⟩,⟨(R Z2777 u22 22),(R Z6728 u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3686,(R (R Z7488 u85 85) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z146,Z4110,Z146,Z146⟩,⟨(R Z1048 u22 22),(R Z5183 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,(R Z6030 u70 70),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4593 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,(R Z5477 u112 112),Z1369,Z1369⟩,⟨Z2347,(R Z6203 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7097,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z586,(R Z4884 u106 106),Z586,Z586⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5637 u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2570 113),Z6540,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3506,(R Z7269 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z761 15),(R Z5029 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),(R Z5828 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2849 127),(R Z6751 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3769,(R Z7630 u118 118),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3849,Z7733,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5058 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1924,Z5854,Z1924,Z1924⟩,⟨(R u49 Z2929 49),(R (R Z6791 u85 85) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4211 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1239,(R (R Z5243 u84 84) u112 112),Z1239,Z1239⟩,⟨Z2156,(R Z6090 u70 70),Z2156,Z2156⟩,⟨Z3110,(R Z6973 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z475,Z4690,Z475,Z475⟩,⟨Z1402,Z5519,Z1402,Z1402⟩,⟨(R u46 Z2368 46),Z6260,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u127 Z3295 127),(R Z7150 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4915,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5728 u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u36 Z2657 36),Z6606,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3585,(R Z7341 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,Z7816,(R u1 Z39 1)⟩,⟨Z941,(R Z5108 u106 106),Z941,Z941⟩,⟨(R u104 Z2004 104),(R Z5954 u70 70),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2976,Z6839,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z308 15),Z4390,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1296,(R Z5284 u84 84),Z1296,Z1296⟩,⟨(R u44 Z2248 44),Z6132,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3152 127),(R Z7024 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z506,Z4759,Z506,Z506⟩,⟨Z1423,(R Z5562 u112 112),Z1423,Z1423⟩,⟨(R u49 Z2515 49),(R Z6312 u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R (R Z7193 u82 82) u85 85),Z3353,Z3353⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4959 u106 106),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1737,(R Z5747 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2701 49),Z6707,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3637,(R Z7431 u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z113,Z4046,Z113,Z113⟩,⟨Z986,Z5164,Z986,Z986⟩,⟨Z2104,Z5992,Z2104,Z2104⟩,⟨Z3004,Z6882,Z3004,Z3004⟩⟩,⟨⟨Z354,(R Z4486 u106 106),Z354,Z354⟩,⟨(R u94 Z1327 94),Z5418,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2295,(R Z6172 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3234 63),Z7056,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4822 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1469 u30 30),(R Z5601 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2541,Z6455,Z2541,Z2541⟩,⟨Z3434,(R (R Z7236 u82 82) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z747 79),(R Z4995 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z5809,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2808 63),Z6732,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3703,Z7575,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4122 u84 84),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1153 u24 24),(R Z5189 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2140 44),(R (R Z6035 u70 70) u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3051 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4646,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,(R Z5484 u112 112),Z1376,Z1376⟩,⟨(R u46 Z2352 46),(R Z6223 u82 82),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3258 127),Z7108,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z602,(R Z4888 u106 106),Z602,Z602⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5649 u112 112),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2597 49),Z6559,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R Z7282 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5038 u106 106) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1893,(R Z5838 u106 106),Z1893,Z1893⟩,⟨Z2859,(R Z6756 u82 82),Z2859,Z2859⟩,⟨Z3794,Z7644,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7745,(R u65 Z21 65)⟩,⟨(R Z887 u22 22),(R Z5065 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u46 Z1932 46),(R Z5858 u112 112),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R u113 Z2946 113),Z6809,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z256,(R Z4234 u84 84),Z256,Z256⟩,⟨Z1254,(R Z5259 u84 84),Z1254,Z1254⟩,⟨Z2229,(R Z6098 u70 70),Z2229,Z2229⟩,⟨Z3119,(R (R Z6980 u70 70) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z481,(R Z4714 u112 112),Z481,Z481⟩,⟨Z1406,Z5536,Z1406,Z1406⟩,⟨(R u46 Z2373 46),Z6272,(R u46 Z2373 46),(R u46 Z2373 46)⟩,⟨Z3318,Z7171,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),Z4919,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5734 u106 106) u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u36 Z2666 36),Z6620,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3595,Z7361,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3947 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z965 u84 84),Z5116,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2010 104),Z5960,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2983,(R Z6846 u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z320 15),(R Z4406 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1303,(R (R Z5293 u84 84) u106 106),Z1303,Z1303⟩,⟨(R u44 Z2252 44),Z6139,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3164 127),(R Z7037 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z511 u106 106),Z4765,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1430,(R Z5569 u106 106),Z1430,Z1430⟩,⟨(R u113 Z2525 113),(R Z6338 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R Z7215 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z730 15),Z4968,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1761 u100 100),Z5751,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6713 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,(R Z7450 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z993 u24 24),(R Z5173 u106 106),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2109,Z6000,Z2109,Z2109⟩,⟨Z3013,(R Z6888 u70 70),Z3013,Z3013⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4527 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,(R Z5427 u112 112),Z1341,Z1341⟩,⟨Z2338,(R Z6184 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3244 63),Z7067,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4852 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1480 94),Z5607,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2545 49),Z6482,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z7251 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),Z5006,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5813 u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u63 Z2824 63),Z6738,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3742,Z7594,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z172,Z4142,Z172,Z172⟩,⟨(R Z1181 u85 85),(R Z5216 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2144,(R Z6050 u70 70),Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4657 u106 106) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R Z5491 u106 106),Z1389,Z1389⟩,⟨(R u46 Z2356 46),(R Z6231 u82 82),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u63 Z3265 63),Z7115,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z612,(R Z4894 u112 112),Z612,Z612⟩,⟨(R u94 Z1549 94),(R Z5673 u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2621 113),Z6566,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,(R Z7294 u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z785 79),Z5042,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1899,(R Z5842 u106 106),Z1899,Z1899⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6764 u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3816,Z7651,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R Z7665 u118 118),(R u1 Z5 1)⟩,⟨(R Z810 u112 112),(R Z5047 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1911,(R (R Z5847 u106 106) u112 112),Z1911,Z1911⟩,⟨(R u104 Z2902 104),(R Z6777 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4174 u112 112),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5228 u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u46 (R u44 Z2149 44) 46),(R Z6066 u70 70),(R u46 (R u44 Z2149 44) 46),(R u46 (R u44 Z2149 44) 46)⟩,⟨(R u44 Z3087 44),(R (R Z6930 u70 70) u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z455,(R Z4666 u106 106),Z455,Z455⟩,⟨Z1395,(R Z5504 u112 112),Z1395,Z1395⟩,⟨(R u46 Z2361 46),Z6244,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u63 Z3270 63),Z7134,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4900 u112 112),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5700,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6590,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3563,Z7322,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7768 u118 118),(R u65 Z28 65)⟩,⟨Z923,(R Z5071 u84 84),Z923,Z923⟩,⟨Z1943,Z5866,Z1943,Z1943⟩,⟨(R u113 Z2956 113),Z6819,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4342 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1285,(R Z5265 u84 84),Z1285,Z1285⟩,⟨(R Z2240 u108 108),Z6106,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R (R Z6999 u70 70) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z486,Z4733,Z486,Z486⟩,⟨Z1411,(R Z5552 u106 106),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6291,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R Z7178 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z4926 u84 84),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5739 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),Z6664,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3616,(R Z7395 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3998,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,Z5143,Z973,Z973⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z5970 u85 85),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z2989,Z6855,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z340 79),Z4446,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1315 94),(R (R Z5299 u84 84) u112 112),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6159,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3188,(R Z7044 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z529 15),(R Z4783 u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1443,(R Z5577 u112 112),Z1443,Z1443⟩,⟨(R u113 Z2530 113),Z6410,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z7225 u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z739 15),Z4976,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1774 36),(R (R Z5798 u106 106) u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2767,(R Z6721 u70 70),Z2767,Z2767⟩,⟨Z3668,(R Z7465 u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),Z5178,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2131 u106 106),(R Z6023 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R (R Z6899 u70 70) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4539 u112 112),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1363,(R Z5460 u112 112),Z1363,Z1363⟩,⟨(R Z2343 u110 110),(R Z6198 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3251 127),(R (R Z7080 u85 85) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4874,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5634 u106 106) u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2550 49),Z6535,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R Z7262 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z758,Z5023,Z758,Z758⟩,⟨(R u36 Z1828 36),Z5823,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2841 127),Z6747,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3756,Z7609,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R Z7685 u118 118),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5053 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1920,(R Z5851 u106 106),Z1920,Z1920⟩,⟨(R u49 Z2920 49),(R Z6784 u85 85),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4202 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,(R Z5236 u84 84),Z1235,Z1235⟩,⟨(R u46 Z2153 46),(R Z6071 u70 70),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3101,(R (R Z6969 u70 70) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z471,(R Z4680 u112 112),Z471,Z471⟩,⟨Z1399,Z5510,Z1399,Z1399⟩,⟨(R u46 Z2365 46),Z6255,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u63 Z3274 63),(R Z7143 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4908,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5724,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z6598,Z2645,Z2645⟩,⟨Z3575,Z7333,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7795,(R u1 Z36 1)⟩,⟨Z934,Z5100,Z934,Z934⟩,⟨Z1977,(R Z5879 u70 70),Z1977,Z1977⟩,⟨Z2966,Z6826,Z2966,Z2966⟩⟩,⟨⟨Z300,Z4371,Z300,Z300⟩,⟨Z1290,(R Z5280 u84 84),Z1290,Z1290⟩,⟨(R u44 Z2245 44),Z6120,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3139 63),(R Z7008 u70 70),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z497,(R Z4751 u84 84),Z497,Z497⟩,⟨Z1415,Z5556,Z1415,Z1415⟩,⟨(R u49 Z2510 49),(R Z6304 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z7187 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4933 u84 84) u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5744,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6703 u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3620,(R Z7420 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z5160,Z980,Z980⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z5984,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨Z2995,Z6871,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z346 79),Z4462,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1321 94),(R (R Z5308 u84 84) u112 112),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u44 Z2261 44),(R Z6164 u118 118),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u94 Z3216 94),(R Z7052 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z543 79),Z4815,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1464,(R Z5583 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2536 113),Z6438,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z7230 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),(R Z4987 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z5803 u112 112),Z1808,Z1808⟩,⟨(R Z2778 u22 22),(R (R Z6729 u70 70) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3688,Z7568,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4114,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1129,Z5185,Z1129,Z1129⟩,⟨(R u46 (R u44 Z2137 44) 46),(R Z6031 u70 70),(R u46 (R u44 Z2137 44) 46),(R u46 (R u44 Z2137 44) 46)⟩,⟨(R u127 Z3045 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4606 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,Z5479,Z1370,Z1370⟩,⟨(R u46 Z2349 46),(R Z6210 u82 82),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u127 Z3255 127),Z7098,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z593,(R (R Z4885 u106 106) u112 112),Z593,Z593⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5639 u112 112),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2575 113),Z6546,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,(R (R Z7270 u82 82) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z762 15),(R Z5032 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5832 u112 112),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u127 Z2850 127),(R Z6752 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3771,Z7631,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7738,(R u1 Z18 1)⟩,⟨Z878,(R Z5060 u84 84),Z878,Z878⟩,⟨(R u46 Z1929 46),Z5855,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u49 Z2932 49),(R Z6792 u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4222 u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1241,(R Z5245 u84 84),Z1241,Z1241⟩,⟨Z2189,(R Z6091 u70 70),Z2189,Z2189⟩,⟨Z3112,(R Z6974 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z478,(R Z4694 u112 112),Z478,Z478⟩,⟨Z1403,(R Z5525 u106 106),Z1403,Z1403⟩,⟨(R u46 Z2369 46),Z6262,(R u46 Z2369 46),(R u46 Z2369 46)⟩,⟨(R u127 Z3297 127),Z7151,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4916,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1629 u30 30),Z5730,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u36 Z2663 36),Z6608,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3589,Z7342,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3899,(R Z7817 u118 118),(R u1 Z40 1)⟩,⟨Z960,Z5109,Z960,Z960⟩,⟨(R u104 Z2006 104),(R Z5955 u70 70),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2977,Z6840,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z309 15),(R Z4393 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1297,(R (R Z5288 u84 84) u112 112),Z1297,Z1297⟩,⟨(R u44 Z2249 44),Z6135,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3153 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4761 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1424,(R Z5566 u106 106),Z1424,Z1424⟩,⟨(R u49 Z2518 49),(R Z6316 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R (R Z7194 u82 82) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z726 15),(R Z4962 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1757,(R Z5748 u112 112),Z1757,Z1757⟩,⟨(R u49 Z2706 49),Z6708,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7433 u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4050,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,Z5166,Z990,Z990⟩,⟨Z2105,Z5994,Z2105,Z2105⟩,⟨Z3006,(R Z6883 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R Z374 u24 24),(R Z4498 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1330,Z5422,Z1330,Z1330⟩,⟨(R u46 Z2300 46),(R (R Z6174 u82 82) u85 85),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u63 Z3235 63),Z7058,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4834 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),Z5603,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2542 49),Z6456,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7237 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),Z5000,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z5810,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2811 63),(R Z6733 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3704,(R Z7576 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4123 u84 84),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1154 u24 24),Z5192,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u46 Z2141 46),(R Z6038 u70 70),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u127 Z3056 127),(R (R Z6909 u70 70) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4650 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z5487,Z1381,Z1381⟩,⟨(R u46 Z2353 46),(R Z6224 u82 82),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u127 Z3259 127),Z7109,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z603,Z4889,Z603,Z603⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5656 u106 106),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2598 49),Z6560,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3522,(R (R Z7290 u82 82) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z766 15),(R Z5039 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,(R (R Z5839 u106 106) u112 112),Z1894,Z1894⟩,⟨Z2860,(R Z6761 u82 82),Z2860,Z2860⟩,⟨Z3810,Z7646,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R Z7746 u118 118),(R u65 Z22 65)⟩,⟨Z888,(R (R Z5066 u84 84) u106 106),Z888,Z888⟩,⟨(R u46 Z1933 46),(R Z5859 u112 112),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u113 Z2947 113),Z6812,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z258,(R (R Z4238 u84 84) u112 112),Z258,Z258⟩,⟨Z1259,(R (R Z5261 u84 84) u106 106),Z1259,Z1259⟩,⟨Z2230,(R Z6099 u70 70),Z2230,Z2230⟩,⟨(R Z3120 u108 108),(R Z6981 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z482,(R Z4716 u112 112),Z482,Z482⟩,⟨Z1407,Z5537,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6282,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R Z7172 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z656 79),Z4920,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5735 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u36 Z2667 36),(R Z6623 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3596,Z7367,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z5120 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,(R Z5962 u82 82),Z2015,Z2015⟩,⟨Z2984,Z6847,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z328 79),Z4418,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1304,Z1304⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6140,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3165 127),(R (R Z7038 u82 82) u85 85),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,Z4766,Z512,Z512⟩,⟨Z1436,(R Z5570 u106 106),Z1436,Z1436⟩,⟨(R u113 Z2526 113),(R Z6340 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R Z7217 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z731 15),(R Z4972 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5752,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2743 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,(R Z7452 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z995 u24 24),(R (R Z5174 u106 106) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2121,Z6006,Z2121,Z2121⟩,⟨(R Z3014 u106 106),(R Z6889 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4530,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1343,(R Z5436 u106 106),Z1343,Z1343⟩,⟨Z2339,(R Z6186 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R Z7069 u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z565,(R Z4855 u112 112),Z565,Z565⟩,⟨(R u94 Z1483 94),(R Z5618 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2546 49),Z6484,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R Z7254 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z752 79),(R Z5008 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1821 36),Z5816,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2826 63),Z6739,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3745,(R Z7595 u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4146,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5218 u84 84) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2145,(R Z6051 u70 70),Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z6919 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4658 u106 106) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R Z5492 u106 106),Z1390,Z1390⟩,⟨(R u46 Z2357 46),(R Z6232 u82 82),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u63 Z3266 63),(R Z7116 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4896,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1553,(R Z5683 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6567,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3539,(R Z7295 u85 85),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z786 79),(R Z5043 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1900,(R (R Z5843 u106 106) u112 112),Z1900,Z1900⟩,⟨(R (R Z2885 u24 24) u40 40),Z6767,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3817,Z7657,Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7666,(R u1 Z6 1)⟩,⟨Z811,Z5050,Z811,Z811⟩,⟨Z1912,(R (R Z5848 u106 106) u112 112),Z1912,Z1912⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6778,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z194,Z4178,Z194,Z194⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5229 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u44 Z2150 44),(R Z6067 u70 70),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3091 44),(R Z6931 u70 70),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z459,(R Z4668 u106 106),Z459,Z459⟩,⟨Z1396,(R Z5505 u112 112),Z1396,Z1396⟩,⟨(R u46 Z2362 46),Z6246,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u63 Z3271 63),(R Z7135 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,Z4903,Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5718 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6592,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z7329,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,Z7773,(R u65 Z31 65)⟩,⟨Z924,(R Z5072 u84 84),Z924,Z924⟩,⟨(R u46 Z1944 46),(R Z5869 u112 112),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u113 Z2958 113),Z6820,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4343 u106 106),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1286,(R Z5266 u84 84),Z1286,Z1286⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z7000 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z488,Z4740,Z488,Z488⟩,⟨Z1412,Z5553,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6292,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z7179 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z4929 u84 84),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2695 u84 84),(R Z6668 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3617,Z7396,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4006,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z974,(R Z5144 u112 112),Z974,Z974⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z5972 u85 85),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z2990,Z6860,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z341 79),Z4450,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1317,(R Z5301 u84 84),Z1317,Z1317⟩,⟨(R u44 Z2258 44),Z6160,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u46 Z3194 46),(R Z7045 u82 82),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4806 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1445 u84 84),Z5580,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2531 113),Z6411,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R Z7226 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z741 15),Z4977,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,(R Z5799 u106 106),Z1782,Z1782⟩,⟨(R Z2775 u22 22),(R Z6722 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3670,(R Z7467 u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z139,(R Z4106 u112 112),Z139,Z139⟩,⟨(R Z1045 u22 22),(R Z5179 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2133 u106 106),Z6026,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6900 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4546,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1364,Z5462,Z1364,Z1364⟩,⟨(R Z2344 u110 110),(R Z6200 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3252 127),(R Z7081 u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4875,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5635 u106 106),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2551 49),Z6536,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R (R Z7263 u82 82) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z759 15),(R Z5025 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5824 u112 112),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u127 Z2846 127),(R Z6748 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R Z7610 u118 118),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,Z7686,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5055,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1922,(R Z5852 u106 106),Z1922,Z1922⟩,⟨(R u49 Z2921 49),(R Z6785 u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4206 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R Z5238 u84 84),Z1236,Z1236⟩,⟨(R u46 Z2154 46),(R Z6078 u70 70),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3106,(R Z6970 u70 70),Z3106,Z3106⟩⟩,⟨⟨Z472,Z4682,Z472,Z472⟩,⟨Z1400,(R Z5514 u106 106),Z1400,Z1400⟩,⟨(R u46 Z2366 46),Z6256,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u127 Z3291 127),Z7144,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4910,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,(R Z5725 u106 106),Z1606,Z1606⟩,⟨Z2647,Z6599,Z2647,Z2647⟩,⟨Z3578,Z7335,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7796 u118 118),(R u1 Z37 1)⟩,⟨Z936,Z5102,Z936,Z936⟩,⟨(R Z2001 u40 40),Z5891,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2969,(R Z6827 u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z302 15),Z4374,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1291,(R (R Z5281 u84 84) u112 112),Z1291,Z1291⟩,⟨(R u44 Z2246 44),Z6124,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3140 63),(R Z7013 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z499,Z4753,Z499,Z499⟩,⟨Z1416,Z5558,Z1416,Z1416⟩,⟨(R u49 Z2511 49),(R Z6310 u85 85),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3342,(R (R Z7189 u82 82) u85 85),Z3342,Z3342⟩⟩,⟨⟨(R u94 Z703 94),(R Z4935 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6704 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3632,(R Z7422 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4034 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z984,(R Z5161 u112 112),Z984,Z984⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨Z2998,Z6873,Z2998,Z2998⟩⟩,⟨⟨Z349,Z4466,Z349,Z349⟩,⟨Z1324,(R (R Z5309 u84 84) u112 112),Z1324,Z1324⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6168,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7053 u85 85),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4819 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,(R Z5591 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2538 113),Z6440,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z7232 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),Z4989,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1811,Z5805,Z1811,Z1811⟩,⟨(R Z2779 u22 22),(R Z6730 u70 70),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3697,Z7569,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4116,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1141,Z5186,Z1141,Z1141⟩,⟨(R u44 Z2138 44),(R Z6032 u70 70),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3049 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4622 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1371,(R Z5481 u106 106),Z1371,Z1371⟩,⟨(R u46 Z2350 46),(R Z6212 u82 82),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u127 Z3256 127),Z7104,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z594,(R Z4886 u106 106),Z594,Z594⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5647 u112 112),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6548,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3512,(R Z7271 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z763 15),(R Z5036 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R Z5833 u112 112),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6754 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3773,(R Z7632 u118 118),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R Z7739 u118 118),(R u65 Z19 65)⟩,⟨(R Z885 u22 22),(R Z5062 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1930,Z5856,Z1930,Z1930⟩,⟨(R u113 Z2940 113),Z6806,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,(R (R Z4226 u84 84) u106 106),Z249,Z249⟩,⟨Z1242,(R Z5246 u84 84),Z1242,Z1242⟩,⟨(R u44 Z2191 44),(R Z6092 u70 70),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3115,(R Z6976 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z479,Z4703,Z479,Z479⟩,⟨Z1404,Z5533,Z1404,Z1404⟩,⟨(R u46 Z2370 46),Z6263,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R Z3316 u112 112),Z7162,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4917 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5732 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u36 Z2664 36),Z6618,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3591,Z7353,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3907 u84 84),(R Z7852 u118 118),(R u1 Z41 1)⟩,⟨Z961,(R Z5111 u112 112),Z961,Z961⟩,⟨(R u104 Z2007 104),Z5958,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2978,Z6842,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z314 15),(R Z4394 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1298,(R Z5291 u84 84),Z1298,Z1298⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6136,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3154 127),(R Z7035 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z509 u106 106),Z4763,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1426,(R Z5567 u106 106),Z1426,Z1426⟩,⟨(R u49 Z2521 49),(R Z6319 u85 85),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3375,(R (R Z7199 u82 82) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),Z4965,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5749 u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2707 49),(R Z6710 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7444 u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4054 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z991 u24 24),(R Z5168 u112 112),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2107,Z5996,Z2107,Z2107⟩,⟨Z3009,(R (R Z6884 u70 70) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4522,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1333 94),Z5423,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u46 Z2303 46),(R (R Z6176 u82 82) u85 85),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u63 Z3238 63),Z7065,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4845 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),(R Z5604 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2543 49),Z6460,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7248 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),Z5003,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z5811 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),Z6735,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3706,Z7577,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4134,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u88 Z1161 88),(R Z5213 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u46 Z2142 46),(R Z6040 u70 70),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u127 Z3057 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4652 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5488 u106 106),Z1382,Z1382⟩,⟨(R u46 Z2354 46),(R (R Z6226 u82 82) u118 118),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u127 Z3263 127),Z7110,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z605,(R Z4890 u112 112),Z605,Z605⟩,⟨(R u94 Z1545 94),Z5658,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2609 49),(R Z6562 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3524,(R Z7291 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z767 15),(R Z5040 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,(R Z5840 u106 106),Z1896,Z1896⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6762 u82 82) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3813,Z7649,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,Z7758,(R u65 Z24 65)⟩,⟨(R Z889 u22 22),(R Z5067 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1934,(R Z5863 u112 112),Z1934,Z1934⟩,⟨(R u113 Z2952 113),Z6815,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z262,(R Z4242 u84 84),Z262,Z262⟩,⟨Z1262,(R Z5262 u84 84),Z1262,Z1262⟩,⟨(R Z2236 u108 108),(R Z6102 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3121 u108 108),(R Z6992 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z483,(R Z4718 u112 112),Z483,Z483⟩,⟨Z1408,(R Z5538 u112 112),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6284,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R (R Z7173 u82 82) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),(R Z4922 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,Z6626,Z2669,Z2669⟩,⟨Z3613,(R Z7368 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3978,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z5125,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z5964 u82 82),Z2029,Z2029⟩,⟨Z2986,Z6850,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),Z4422,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1308,(R (R Z5295 u84 84) u106 106),Z1308,Z1308⟩,⟨(R u44 Z2254 44),Z6147,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3166 127),(R Z7040 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4767,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1439,(R Z5571 u106 106),Z1439,Z1439⟩,⟨(R u113 Z2527 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R Z7218 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),Z4973,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1763 u106 106),(R Z5792 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6715 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3661,(R Z7453 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4094 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z996 u24 24),(R Z5175 u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2125,Z6018,Z2125,Z2125⟩,⟨(R Z3015 u106 106),(R Z6891 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u104 Z386 104),Z4534,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1356,(R Z5447 u106 106),Z1356,Z1356⟩,⟨Z2340,(R Z6194 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R Z7072 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z577,Z4857,Z577,Z577⟩,⟨Z1492,Z5623,Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z6486 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,(R (R Z7255 u82 82) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z753 79),Z5010,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1822 36),(R Z5818 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2834 127),Z6740,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3746,Z7596,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4158,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5222 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2146,(R Z6054 u70 70),Z2146,Z2146⟩,⟨Z3071,(R Z6920 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4659 u106 106) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R Z5493 u106 106),Z1392,Z1392⟩,⟨(R u46 Z2358 46),(R Z6234 u85 85),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3267 63),Z7128,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4897,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5688 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6568,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3542,(R Z7304 u85 85),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z787 79),Z5044,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1901,(R Z5844 u106 106),Z1901,Z1901⟩,⟨(R u104 Z2891 104),Z6769,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3823,(R Z7658 u118 118),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R Z7676 u118 118),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5051 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1918,(R (R Z5849 u106 106) u112 112),Z1918,Z1918⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6781 u85 85),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4198 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1228 88),(R (R Z5231 u84 84) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2151 44),(R Z6068 u70 70),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3093,(R (R Z6938 u70 70) u85 85),Z3093,Z3093⟩⟩,⟨⟨Z462,(R Z4670 u106 106),Z462,Z462⟩,⟨Z1397,Z5508,Z1397,Z1397⟩,⟨(R u46 Z2363 46),Z6248,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u63 Z3272 63),Z7136,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4906,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5721 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6595 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R Z7330 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7784,(R u65 Z34 65)⟩,⟨Z925,Z5094,Z925,Z925⟩,⟨(R u104 Z1951 104),(R Z5871 u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2961,Z6821,Z2961,Z2961⟩⟩,⟨⟨(R Z272 u22 22),(R Z4354 u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1287,(R Z5267 u84 84),Z1287,Z1287⟩,⟨(R u44 Z2243 44),(R Z6112 u85 85),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3128 63),(R Z7006 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z491,(R Z4744 u106 106),Z491,Z491⟩,⟨Z1413,Z5554,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6298 u85 85),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R Z7185 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z682,(R (R Z4930 u84 84) u106 106),Z682,Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5742,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6672,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3618,(R Z7397 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,⟨Z978,Z5146,Z978,Z978⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5978,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2991,(R Z6861 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z343 79),(R Z4454 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1318,(R (R Z5303 u84 84) u112 112),Z1318,Z1318⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6162 u118 118),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R Z3199 u30 30),(R Z7050 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4809 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1446 u84 84),(R Z5581 u112 112),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2533 113),Z6412,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,(R Z7228 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),Z4980,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,(R Z5800 u106 106),Z1785,Z1785⟩,⟨(R Z2776 u22 22),(R Z6723 u70 70),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3680,(R (R Z7486 u85 85) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u112 112),Z141,Z141⟩,⟨(R Z1046 u22 22),Z5182,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2134 u106 106),Z6027,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4550,Z406,Z406⟩,⟨Z1366,(R Z5474 u106 106),Z1366,Z1366⟩,⟨(R Z2345 u110 110),(R Z6202 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3253 127),Z7095,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4876 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5636 u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2569 113),Z6539,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3500,(R Z7264 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z760 15),Z5027,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5827,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u127 Z2847 127),(R (R Z6749 u82 82) u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,Z7611,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3848,(R Z7687 u118 118),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5056,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R Z5853 u112 112),Z1923,Z1923⟩,⟨(R u49 Z2927 49),(R Z6790 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4210 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1238,(R (R Z5240 u84 84) u106 106),Z1238,Z1238⟩,⟨(R u46 Z2155 46),(R Z6080 u70 70),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z3108,(R Z6972 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z473,Z4686,Z473,Z473⟩,⟨Z1401,(R Z5517 u112 112),Z1401,Z1401⟩,⟨(R u46 Z2367 46),Z6258,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3292 127),Z7149,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4914 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5727,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2656,Z6600,Z2656,Z2656⟩,⟨Z3579,Z7340,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R Z7815 u118 118),(R u1 Z38 1)⟩,⟨Z938,Z5104,Z938,Z938⟩,⟨(R Z2002 u40 40),Z5915,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2972,Z6828,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z305 15),Z4378,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1292,(R Z5283 u84 84),Z1292,Z1292⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6130,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3151 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z502,Z4757,Z502,Z502⟩,⟨Z1420,(R Z5559 u106 106),Z1420,Z1420⟩,⟨(R u49 Z2514 49),(R Z6311 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R (R Z7190 u82 82) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z709 94),Z4958,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u36 Z1723 36),Z5746,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2700,Z6706,Z2700,Z2700⟩,⟨Z3635,(R Z7424 u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z5163,Z985,Z985⟩,⟨Z2084,Z5991,Z2084,Z2084⟩,⟨Z3002,(R Z6881 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨(R u94 Z1326 94),(R Z5312 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u44 Z2265 44),(R Z6170 u82 82),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u63 Z3232 63),Z7055,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4820,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1468 u30 30),Z5599,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2540 113),Z6454,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z7235 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),Z4990,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R Z5807 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,(R Z6731 u82 82),Z2806,Z2806⟩,⟨Z3701,Z7572,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,Z4118,Z158,Z158⟩,⟨Z1142,(R Z5188 u112 112),Z1142,Z1142⟩,⟨(R u44 Z2139 44),(R (R Z6034 u70 70) u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3050 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4634 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨(R u46 Z2351 46),(R Z6222 u82 82),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3257 127),(R Z7105 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z599,(R Z4887 u106 106),Z599,Z599⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5648 u112 112),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2594,Z6558,Z2594,Z2594⟩,⟨Z3514,(R Z7280 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z764 15),(R Z5037 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1892,(R Z5834 u112 112),Z1892,Z1892⟩,⟨Z2855,(R Z6755 u82 82),Z2855,Z2855⟩,⟨Z3774,Z7643,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7740,(R u65 Z20 65)⟩,⟨(R Z886 u22 22),(R Z5064 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1931,(R Z5857 u112 112),Z1931,Z1931⟩,⟨(R u113 Z2943 113),Z6808,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z251,(R Z4230 u84 84),Z251,Z251⟩,⟨Z1247,(R (R Z5254 u84 84) u112 112),Z1247,Z1247⟩,⟨(R u44 Z2197 44),(R (R Z6095 u70 70) u118 118),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3118 u108 108),(R Z6979 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z480,(R Z4710 u112 112),Z480,Z480⟩,⟨Z1405,(R Z5535 u106 106),Z1405,Z1405⟩,⟨(R u46 Z2372 46),Z6270,(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨Z3317,(R Z7170 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),Z4918,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5733 u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2665,Z6619,Z2665,Z2665⟩,⟨Z3593,Z7359,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3923,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z5112,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2009 104),Z5959,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2981,Z6845,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z317 15),Z4398,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1302,(R (R Z5292 u84 84) u106 106),Z1302,Z1302⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6138,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3162 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4764 u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1427,(R (R Z5568 u106 106) u112 112),Z1427,Z1427⟩,⟨(R u49 Z2524 49),(R Z6328 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,(R (R Z7201 u82 82) u85 85),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z728 15),Z4966,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5750,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2719 49),(R Z6711 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R Z7445 u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z992 u24 24),(R Z5172 u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2108,Z5999,Z2108,Z2108⟩,⟨(R Z3012 u106 106),(R Z6885 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4526 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1338 u82 82),(R Z5424 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u46 Z2304 46),(R Z6182 u82 82),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u63 Z3241 63),(R Z7066 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4850,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1479 94),Z5606,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2544 49),Z6472,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z7249 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R Z5005 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5812 u112 112),Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6736,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3729,Z7588,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z162,Z4138,Z162,Z162⟩,⟨(R u88 Z1162 88),(R (R Z5215 u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u46 Z2143 46),(R (R Z6042 u70 70) u85 85),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u127 Z3061 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4654 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R (R Z5490 u106 106) u112 112),Z1388,Z1388⟩,⟨(R u46 Z2355 46),(R Z6230 u82 82),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3264,Z7112,Z3264,Z3264⟩⟩,⟨⟨Z608,Z4893,Z608,Z608⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5659 u112 112),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2610 49),(R Z6563 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,(R (R Z7292 u82 82) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z768 15),(R Z5041 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R Z5841 u106 106),Z1897,Z1897⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6763 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3814,(R Z7650 u118 118),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7766 u118 118),(R u65 Z25 65)⟩,⟨Z917,(R Z5068 u84 84),Z917,Z917⟩,⟨(R u46 Z1941 46),(R Z5864 u112 112),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u113 Z2953 113),(R Z6816 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4250 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1282,(R Z5263 u84 84),Z1282,Z1282⟩,⟨(R Z2237 u108 108),(R Z6103 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),(R Z6993 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z484,Z4722,Z484,Z484⟩,⟨Z1409,Z5540,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7175 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z659 79),(R Z4923 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6627,Z2678,Z2678⟩,⟨Z3614,Z7369,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3982 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5131 u106 106),Z969,Z969⟩,⟨(R u104 Z2059 104),Z5966,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2987,Z6853,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z334 79),Z4426,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1310 u30 30),(R (R Z5296 u84 84) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u44 Z2255 44),Z6148,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3175,(R Z7041 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),(R Z4775 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1441 u84 84),(R Z5573 u112 112),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2528 113),(R Z6348 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,(R Z7219 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z735 15),Z4974,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5796 u106 106),Z1765,Z1765⟩,⟨Z2755,(R Z6718 u70 70),Z2755,Z2755⟩,⟨Z3665,(R Z7458 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4096 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1037,(R Z5176 u106 106),Z1037,Z1037⟩,⟨Z2128,Z6020,Z2128,Z2128⟩,⟨(R Z3016 u106 106),(R Z6893 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4537 u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1361,(R Z5457 u106 106),Z1361,Z1361⟩,⟨Z2341,(R Z6195 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R Z7074 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z579,(R Z4869 u106 106),Z579,Z579⟩,⟨(R Z1499 u85 85),(R Z5628 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2548 49),Z6490,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,(R Z7256 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z754 79),Z5011,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5819 u106 106) u112 112),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u127 Z2837 127),Z6745,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3747,Z7602,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4162 u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5224 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u46 (R u44 Z2147 44) 46),(R Z6062 u70 70),(R u46 (R u44 Z2147 44) 46),(R u46 (R u44 Z2147 44) 46)⟩,⟨(R u44 Z3085 44),(R Z6922 u70 70),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4660 u106 106) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R Z5495 u112 112),Z1393,Z1393⟩,⟨(R u46 Z2359 46),(R Z6236 u85 85),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u63 Z3268 63),Z7129,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4898 u112 112),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5689 u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6572,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,(R Z7306 u85 85),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z789 79),Z5045,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1905,(R Z5845 u106 106),Z1905,Z1905⟩,⟨(R u88 Z2892 88),Z6773,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3826,Z7659,Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28870 ok28870)
