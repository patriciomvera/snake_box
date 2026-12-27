import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s25395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981891931620196380) (lf 57349) (lf 57349)) (node (lf 31339638579237) (lf 9298239962830412316700) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900407449987498068) (lf 108858027065356) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599019) (lf 846766893925957644) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836931262867980292) (lf 1080963977066709046) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 8855274920576303972398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441489) (lf 1004413778584485924) (lf 141302345441489) (lf 141302345441489)) (node (lf 17249018049) (lf 7674674278363839266836) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 138546787287075) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 123157785346106) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 1004411580500721714) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326269) (lf 9002947946860493013028) (lf 3326269) (lf 3326269))) (node (node (lf 90068884532266470469812234) (lf 14362001424) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271053890756686) (lf 8043744299713359953998) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880243) (lf 1098986069003329604) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 9002956965054864048184) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 107213927120940) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299813) (lf 1080958476085526572) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139091) (lf 127556167467020) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 1098971775351734284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311925) (lf 837769590141796404) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 860280998456541222) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 8117504222524730900500) (lf 3293453) (lf 3293453))) (node (node (lf 6510092321) (lf 1135026963804553306) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865442498) (lf 131954281152576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980517099) (lf 882806688410271800) (lf 16980517099) (lf 16980517099)) (node (lf 3227975) (lf 9002812842170206535722) (lf 3227975) (lf 3227975))) (node (node (lf 33538124898341) (lf 1135026961187029008) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020456222074355730) (lf 1080987063388209236) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 990902975072010314) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3359103) (lf 8560262131081817030716) (lf 3359103) (lf 3359103)))) (node (node (node (lf 24740957921293) (lf 927848737299611694) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925158) (lf 9150449846254446313516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 1004411578487455764) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 990907372917112844) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 14362894422) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472877) (lf 16107044916) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852564517) (lf 1004418176765280294) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 9002776810074652622884) (lf 3195173) (lf 3195173))) (node (node (lf 10773132750418740527108) (lf 783720896249823248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478159274122) (lf 13825114190) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1004411581171810364) (lf 1957999) (lf 1957999)) (node (lf 3293521) (lf 9002857882564526833714) (lf 3293521) (lf 3293521))) (node (node (lf 855780147877691534) (lf 85767544537116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 9298276029010826690656) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 1044949469739343952) (lf 16577781975) (lf 16577781975)) (node (lf 1335312) (lf 8117513256112264724548) (lf 1335312) (lf 1335312)))) (node (node (node (lf 3422724115) (lf 119859854393396) (lf 3422724115) (lf 3422724115)) (node (lf 1581241) (lf 8043744281021662281772) (lf 1581241) (lf 1581241)) (node (lf 778331) (lf 860280998322323492) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 6789167512429386874900) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730837) (lf 1008919579315667022) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 113261912113206) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 1004410480452206634) (lf 16040927463) (lf 16040927463)) (node (lf 3309873) (lf 9002839860469435924516) (lf 3309873) (lf 3309873))) (node (node (lf 1035927981531652258) (lf 1080959575597105168) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405666967751) (lf 136353804124246) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192074449) (lf 1004413780731969604) (lf 132507192074449) (lf 132507192074449)) (node (lf 3178845) (lf 8117414170323392626744) (lf 3178845) (lf 3178845))) (node (node (lf 1369155863667130384) (lf 8043708243428550230044) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 103367511432038939215052822) (lf 122606686879756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 1099000919121363032) (lf 136905641238745) (lf 136905641238745)) (node (lf 138551552344080) (lf 8560262138778398425162) (lf 138551552344080) (lf 138551552344080))))) (node (node (node (node (lf 90119) (lf 1080971123422527516) (lf 90119) (lf 90119)) (node (lf 33538661834773) (lf 95669054717996) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101272279) (lf 114362027737100) (lf 15101272279) (lf 15101272279)) (node (lf 16846315707) (lf 972867685371379724) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 864793393975787578) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 8855301942174068244526) (lf 35738222026805) (lf 35738222026805)) (node (lf 9445746397716005126304) (lf 945846088077295652) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162371) (lf 8560117993903508357140) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 981902379597906006) (lf 1826971) (lf 1826971)) (node (lf 1459212463387459588) (lf 7896134307331279798330) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925227) (lf 945860937054306354) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 9002983975657512042532) (lf 3440961) (lf 3440961))) (node (node (lf 102815948431499) (lf 16643981328) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101206735) (lf 9298140911126400680014) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056519836713138) (lf 1004418178912763974) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3252619) (lf 9003002001051137835064) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764917767) (lf 1008900885470511148) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 819749695819005996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029609626) (lf 134148203995148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050813) (lf 972878680487821324) (lf 17249050813) (lf 17249050813))) (node (node (lf 1515669) (lf 1135014320964337722) (lf 1515669) (lf 1515669)) (node (lf 33538661785629) (lf 864793387331960884) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 860288695038050342) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 9002956945263654748180) (lf 3293461) (lf 3293461))) (node (node (lf 1581217) (lf 1117015865977405536) (lf 1581217) (lf 1581217)) (node (lf 1035945575865442498) (lf 981890277923520576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980467885) (lf 1004413779926663224) (lf 16980467885) (lf 16980467885)) (node (lf 3162443) (lf 7674728333653995716650) (lf 3162443) (lf 3162443))) (node (node (lf 3020201997) (lf 1135043453861691408) (lf 3020201997) (lf 3020201997)) (node (lf 981902380672499858) (lf 1135039055815114836) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908754148) (lf 1044957722653294666) (lf 138554908754148) (lf 138554908754148)) (node (lf 3539327) (lf 7969885260326791331908) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 936830092729516052) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 6567779561946705330196) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 15033983072) (lf 14698111115) (lf 14698111115)) (node (lf 1135012671898730668) (lf 1008919572671742004) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15638241477) (lf 1004423674323501094) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 7305712384087305895972) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044026257412) (lf 864785690750451728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712325) (lf 131955220676686) (lf 1712325) (lf 1712325)) (node (lf 16175194347) (lf 936852082962071612) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 7969903264829696196658) (lf 3277139) (lf 3277139))) (node (node (lf 8781505959233624260750) (lf 7084387479601361141788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 122606687084582) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393833) (lf 1099000918584492112) (lf 66528440393833) (lf 66528440393833)) (node (lf 10939432976) (lf 9002983993249698086980) (lf 10939432976) (lf 10939432976)))) (node (node (node (lf 5570453523) (lf 138549404860468) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 860288694903832612) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 6936777493816350752788) (lf 8658034801) (lf 8658034801))) (node (node (lf 990895282853224602) (lf 1135020366734786638) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 869299194305118368) (lf 136351656640566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 1004418177033715754) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 7674692301558441803812) (lf 3424565) (lf 3424565))) (node (node (lf 15637880999) (lf 5637570576) (lf 15637880999) (lf 15637880999)) (node (lf 131405532717199) (lf 138553095848026) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419314385) (lf 945863680263340100) (lf 141303419314385) (lf 141303419314385)) (node (lf 3318163) (lf 7748515317645549535288) (lf 3318163) (lf 3318163))) (node (node (lf 92484965266054652776169490) (lf 1080949679992766492) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061571270) (lf 105015306240012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 1098999263142838335) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 878301993364799516) (lf 9002956978249003581520) (lf 878301993364799516) (lf 878301993364799516))))) (node (node (node (node (lf 1204363) (lf 878297596391964716) (lf 1204363) (lf 1204363)) (node (lf 64324987412501) (lf 9297942734051098345516) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 115455096930316) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 846767993437601804) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 927848738104918074) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 131953073193006) (lf 33539064504365) (lf 33539064504365)) (node (lf 876647) (lf 990882084351082532) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 7969840197942238478356) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 1080981571400237142) (lf 1564815) (lf 1564815)) (node (lf 15302435010) (lf 8265123232001670463546) (lf 15302435010) (lf 15302435010)) (node (lf 1958123) (lf 1004423675128807474) (lf 1958123) (lf 1958123)) (node (lf 3178821) (lf 9002812839971183280166) (lf 3178821) (lf 3178821))) (node (node (lf 8633913991695816810658) (lf 123151745450000) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 981902372551442516) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 1098987168514752575) (lf 66528305913909) (lf 66528305913909)) (node (lf 3187075) (lf 7969876248729490063420) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033271307) (lf 1116987276527599660) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 102266124582956) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 1004393986301149204) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980353213) (lf 936852081955274764) (lf 16980353213) (lf 16980353213))) (node (node (lf 972878685320429716) (lf 1080969474624847936) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 95509714830349899516968988) (lf 12885426228) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1990851) (lf 882810541465698342) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 9003056024455457079316) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 1117024662070427760) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 8265105220901695832128) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2072817) (lf 1004421476508172344) (lf 2072817) (lf 2072817)) (node (lf 3293515) (lf 9003001993354556440618) (lf 3293515) (lf 3293515))) (node (node (lf 11611234469) (lf 8043555121041219354652) (lf 11611234469) (lf 11611234469)) (node (lf 51133264076883) (lf 9298140915524447191126) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 945870277333106768) (lf 8121147447) (lf 8121147447)) (node (lf 107214061027344) (lf 8117477227315245695044) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 5301723143) (lf 107214597963828) (lf 5301723143) (lf 5301723143)) (node (lf 66524816023605) (lf 136350985551916) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766813) (lf 1004421474092253204) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 7674584206371291693076) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 16913031292) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898615964) (lf 138546787287092) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1876133) (lf 1099000915765919782) (lf 1876133) (lf 1876133)) (node (lf 3260711) (lf 8117369123332002562084) (lf 3260711) (lf 3260711))) (node (node (lf 30239724199943) (lf 1008900880973791248) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 14630469716) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1044940129527726140) (lf 16040943791) (lf 16040943791)) (node (lf 3178841) (lf 9002947954557074407474) (lf 3178841) (lf 3178841))) (node (node (lf 4362461201) (lf 864776895999770652) (lf 4362461201) (lf 4362461201)) (node (lf 51132995510293) (lf 127556167467103) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305946681) (lf 1044950569250971730) (lf 66528305946681) (lf 66528305946681)) (node (lf 119857706909712) (lf 8117513257211776352326) (lf 119857706909712) (lf 119857706909712)))) (node (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 94902964506261946789871642) (lf 9298239971626505338924) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555800657) (lf 882810541331480612) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657969217) (lf 7748434233061047418900) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 119852807913507) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 8265105215404137693238) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 1004403883919212594) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 7674728330355460833316) (lf 3522871) (lf 3522871))) (node (node (lf 1908901) (lf 12482723856) (lf 1908901) (lf 1908901)) (node (lf 8781650092566125297806) (lf 136355548954736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 1004421477313478724) (lf 7852679219) (lf 7852679219)) (node (lf 3490145) (lf 7969903268128231079992) (lf 3490145) (lf 3490145))) (node (node (lf 133603213631667) (lf 8265105201110486532124) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 122607894986764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302006923448) (lf 1099005867393450088) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 10940022812) (lf 9003056057440805912656) (lf 10940022812) (lf 10940022812))))) (node (node (node (node (lf 1597587) (lf 878304193461829676) (lf 1597587) (lf 1597587)) (node (lf 31339638464533) (lf 11543150636) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626072694859) (lf 122610042732556) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 846770192460890124) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1499287) (lf 963877535123947578) (lf 1499287) (lf 1499287)) (node (lf 68723570860077) (lf 8265123225404600696878) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 1044957720103157796) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 7969876226739257507860) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 1008926174237950042) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 12885590080) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 1099000916571226162) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 7674728331454972461094) (lf 3293509) (lf 3293509))) (node (node (lf 1417261) (lf 1080981565829988368) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222141603906) (lf 1008926169741606996) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676543674628493180980) (lf 936859779543466058) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3416479) (lf 9002920938456868274236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11476885643) (lf 878304193596047406) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730988573316399126) (lf 864785692092792876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605853) (lf 1004406080929234964) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 936856480001851404) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 13826023502) (lf 6107389979) (lf 6107389979)) (node (lf 103916399599773) (lf 688180) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 6936741473815424745508) (lf 3440927) (lf 3440927))) (node (node (lf 1368227) (lf 774704900767711248) (lf 1368227) (lf 1368227)) (node (lf 14698537163) (lf 9298140903429819285568) (lf 14698537163) (lf 14698537163)) (node (lf 16980418733) (lf 1099000916973879352) (lf 16980418733) (lf 16980418733)) (node (lf 3539279) (lf 7969822200036403380274) (lf 3539279) (lf 3539279))) (node (node (lf 1433647) (lf 819740897712701468) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 9150593986731289870426) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 990906280049344592) (lf 16712130775) (lf 16712130775)) (node (lf 102265520603152) (lf 8117504248913009967172) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 113261375774858) (lf 113262784528436) (lf 113261375774858) (lf 113261375774858)) (node (lf 12953526455) (lf 981879282807242796) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 1044957719029415956) (lf 16980353181) (lf 16980353181)) (node (lf 1958111) (lf 7231871355800711905300) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 963883583041880142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 1135030259721961524) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1004403883382341674) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 7674674287159932289060) (lf 3309867) (lf 3309867))) (node (node (lf 10847144912192639614982) (lf 864786790262095888) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556295) (lf 16912449620) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 9003001997752602951730) (lf 3359067) (lf 3359067))) (node (node (lf 7583834157) (lf 131951865233436) (lf 7583834157) (lf 7583834157)) (node (lf 48934106587159) (lf 105014366601228) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554793) (lf 990910671653404760) (lf 136905775554793) (lf 136905775554793)) (node (lf 131952334995472) (lf 9002947967751213940810) (lf 131952334995472) (lf 131952334995472)))) (node (node (node (lf 14161436819) (lf 107214598209590) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 11677368366) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095537184) (lf 891802892548751396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 6936804515414115024916) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 123158389325908) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 105565599039546) (lf 614467) (lf 614467)) (node (lf 1621361844068098150) (lf 882810542271004722) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3440955) (lf 7969903257133114802212) (lf 3440955) (lf 3440955))) (node (node (lf 32438747504683) (lf 1080969471201902608) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 981897974504915022) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 1044942878508122180) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 8560226100085774745656) (lf 3342691) (lf 3342691))) (node (node (lf 1089971177395601554) (lf 8855446047466539712540) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769431) (lf 107764957872140) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615675) (lf 1098959680723648524) (lf 8389615675) (lf 8389615675)) (node (lf 107212853379100) (lf 9003002018643323879512) (lf 107212853379100) (lf 107212853379100)))))) (node (node (node (node (node (lf 90117) (lf 1008895937198424092) (lf 90117) (lf 90117)) (node (lf 31339638579221) (lf 9298275991627431346204) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248486510676) (lf 122608834625548) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16980599003) (lf 882795691481792524) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046450943836164) (lf 1080971125167358006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 105564793733166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005191888) (lf 936853736860024868) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17248952545) (lf 7748461254658811691028) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 138549404860500) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 131953878499386) (lf 1728707) (lf 1728707)) (node (lf 16712016101) (lf 1004413779524010034) (lf 16712016101) (lf 16712016101)) (node (lf 3350935) (lf 7969939285930133831716) (lf 3350935) (lf 3350935))) (node (node (lf 102816082665643) (lf 14630469648) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513262256791076880) (lf 8265105228598277226574) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846315731) (lf 1099000917779185732) (lf 16846315731) (lf 16846315731)) (node (lf 3178869) (lf 8117540271112959230008) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2483200005) (lf 963864889196724268) (lf 2483200005) (lf 2483200005)) (node (lf 64325524299797) (lf 1135001672419278892) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675210) (lf 127550328922124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598973) (lf 846774590507466764) (lf 16980598973) (lf 16980598973))) (node (node (lf 1237141) (lf 1080971125435793466) (lf 1237141) (lf 1237141)) (node (lf 35738221912093) (lf 864791188308672564) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 1004396186532397094) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 9002947938064399990804) (lf 3326221) (lf 3326221))) (node (node (lf 1319069) (lf 1135026965952036954) (lf 1319069) (lf 1319069)) (node (lf 117661570228418) (lf 136352327729216) (lf 117661570228418) (lf 117661570228418)) (node (lf 1974507) (lf 1004410481391730744) (lf 1974507) (lf 1974507)) (node (lf 3260743) (lf 7969822195638356869162) (lf 3260743) (lf 3260743))) (node (node (lf 24741897609229) (lf 1080987063388209168) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361377491) (lf 1117015860944044116) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 1004423676739420234) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3383707) (lf 9002983988851651575868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9887580933094851559428) (lf 107214061338670) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 9298023798844391161900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861204) (lf 909808494965243924) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105591) (lf 1098993765584617484) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 14631067738) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472861) (lf 16643981364) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 972882534013272102) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 6789203550022498926628) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927599370608674) (lf 94561490010128) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1712331) (lf 117661569302606) (lf 1712331) (lf 1712331)) (node (lf 7584211023) (lf 909830485197799484) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 7674728338052042227762) (lf 3162451) (lf 3162451))) (node (node (lf 1071961176664260774) (lf 1080949679992504348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 9298276037806919712880) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 1044957723055947856) (lf 16577781943) (lf 16577781943)) (node (lf 1597456) (lf 9002956971651933814852) (lf 1597456) (lf 1597456)))) (node (node (node (lf 5570207763) (lf 123158389325876) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 8265105209906579554348) (lf 16711688377) (lf 16711688377)) (node (lf 778327) (lf 1004396186398179364) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 7969759133148945661972) (lf 8658067569) (lf 8658067569))) (node (node (lf 846764701413228692) (lf 1080977171206242382) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581121) (lf 12214501430) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1004413778987139114) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 7231970443788607258660) (lf 3162419) (lf 3162419))) (node (node (lf 1368229) (lf 1116988373152940048) (lf 1368229) (lf 1368229)) (node (lf 114912858267791) (lf 123159932829786) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248952553) (lf 936856487451033668) (lf 17248952553) (lf 17248952553)) (node (lf 3244381) (lf 8560136028093227171896) (lf 3244381) (lf 3244381))) (node (node (lf 1466419) (lf 8265069172313467502620) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 105014769303564) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238713) (lf 1044956072647655516) (lf 136905641238713) (lf 136905641238713)) (node (lf 878296495806578716) (lf 9002983996548232970314) (lf 878296495806578716) (lf 878296495806578716))))) (node (node (node (node (lf 155655) (lf 1116999920441557020) (lf 155655) (lf 155655)) (node (lf 64325524299827) (lf 783720898799976492) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711885015) (lf 114355585286156) (lf 16711885015) (lf 16711885015)) (node (lf 16846250203) (lf 990882084149297164) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645553156100) (lf 12483584058) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35738222026797) (lf 9150449847353957941294) (lf 35738222026797) (lf 35738222026797)) (node (lf 9445746397715736690848) (lf 1004418176631062564) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3187075) (lf 9002839851673342902292) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 1008923975214694486) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 1008908577555513402) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 1004418177570586674) (lf 7449960523) (lf 7449960523)) (node (lf 3506497) (lf 9003001990056021557284) (lf 3506497) (lf 3506497))) (node (node (lf 129205167038635) (lf 16912449552) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174948559) (lf 9150593980134220103758) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 1004421477447696454) (lf 2007157) (lf 2007157)) (node (lf 3424633) (lf 7305793462074738245692) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4765048839) (lf 1008913530458210348) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 8264961094718503436332) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 134155384815628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549853) (lf 990893079265738764) (lf 16980549853) (lf 16980549853))) (node (node (lf 1777813) (lf 12886237248) (lf 1777813) (lf 1777813)) (node (lf 68723570810925) (lf 12482723892) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 1004403883113906214) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 8117540251321749930004) (lf 3326229) (lf 3326229))) (node (node (lf 1843361) (lf 1135030262339436640) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 1008911876090396736) (lf 1663051) (lf 1663051)) (node (lf 1925293) (lf 936849883938816056) (lf 1925293) (lf 1925293)) (node (lf 3195211) (lf 7969885246033140170794) (lf 3195211) (lf 3195211))) (node (node (lf 4094009357) (lf 774704901304713244) (lf 4094009357) (lf 4094009357)) (node (lf 1089988771729391762) (lf 1135043453861691476) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105316) (lf 1098989367538212938) (lf 138555110105316) (lf 138555110105316)) (node (lf 89620666875920) (lf 8117459212916736180292) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 3154255887) (lf 1080971124630487086) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558581) (lf 119858310889516) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218715) (lf 1004417076045676564) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 6789140490831622602772) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 16107462768) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 119852807913524) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638241445) (lf 1044940128051331110) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 7674647265562168016932) (lf 3162407) (lf 3162407))) (node (node (lf 15369347237) (lf 11543085072) (lf 15369347237) (lf 15369347237)) (node (lf 1810641) (lf 136353267253326) (lf 1810641) (lf 1810641)) (node (lf 16175194319) (lf 1004417078730031164) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 9002920932959310135346) (lf 3342675) (lf 3342675))) (node (node (lf 4362461229) (lf 102265050841116) (lf 4362461229) (lf 4362461229)) (node (lf 48933972254741) (lf 122607492390962) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926621122665) (lf 972892974609006674) (lf 70926621122665) (lf 70926621122665)) (node (lf 13086916624) (lf 9003002007648207601732) (lf 13086916624) (lf 13086916624)))) (node (node (node (lf 10134659219) (lf 138551552344116) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 9150593961442522431532) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 1004403882979688484) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 7231925398996240449556) (lf 8658034785) (lf 8658034785))) (node (node (lf 990895282651873428) (lf 1135020368882270286) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 138550679928886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 1004423674591936554) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 7969840206738331500580) (lf 3359031) (lf 3359031))) (node (node (lf 1908903) (lf 138546787024912) (lf 1908903) (lf 1908903)) (node (lf 131405532684431) (lf 131956428636256) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731804368) (lf 1004418178778546244) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3375457) (lf 7969876246530466807864) (lf 3375457) (lf 3375457))) (node (node (lf 92487031319406406334308386) (lf 1116978477548601372) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8191327264458147414166) (lf 97862910623756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360888) (lf 1098999263142862940) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 837759151358033948) (lf 8560262142076933308496) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 1335435) (lf 94568939159596) (lf 1335435) (lf 1335435)) (node (lf 33538930286629) (lf 819749693805723692) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278219) (lf 122609640030220) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 972868784883023884) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175943) (lf 102265520816186) (lf 3691175943) (lf 3691175943)) (node (lf 33539064504349) (lf 138550143057966) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 1004423674189283364) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 9002857866071852417044) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 1117010368419266646) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 9298140900131284402234) (lf 47834057990151) (lf 47834057990151)) (node (lf 2056427) (lf 1044940128856637490) (lf 2056427) (lf 2056427)) (node (lf 3195205) (lf 7969822193439333613606) (lf 3195205) (lf 3195205))) (node (node (lf 8633859947400709554314) (lf 131948912214032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 1008923970718318676) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 1098987173548294214) (lf 68727329169461) (lf 68727329169461)) (node (lf 3219847) (lf 9002893916859104002108) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033517067) (lf 1116999921515298860) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855654) (lf 837764094328520748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 1004400583371014164) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 972880879511109644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 106115557187757) (lf 1080969471201902644) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990819) (lf 882796792805621798) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 6936723459416915230756) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 1135039058432458864) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 8855401031261475225664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517037) (lf 1044940129259290680) (lf 16980517037) (lf 16980517037)) (node (lf 3342667) (lf 6936804531906789441586) (lf 3342667) (lf 3342667))) (node (node (lf 12684992683) (lf 9297933718055750565916) (lf 12684992683) (lf 12684992683)) (node (lf 48933972369477) (lf 9150593984532266614870) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 1004418179583852624) (lf 7986667575) (lf 7986667575)) (node (lf 10939170832) (lf 9002920942854914785348) (lf 10939170832) (lf 10939170832)))) (node (node (node (lf 11745222795) (lf 107214866432052) (lf 11745222795) (lf 11745222795)) (node (lf 11511308769138242404404) (lf 138550008840236) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16980386013) (lf 990873288258060308) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 7969732111551181389844) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 113260637093966) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 1008923970718318644) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 860285396771553322) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 8560090981101837107236) (lf 3309863) (lf 3309863))) (node (node (lf 56628540203047) (lf 1080958476085461008) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523139655) (lf 15033172052) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 1044957721713770556) (lf 16040911055) (lf 16040911055)) (node (lf 3211609) (lf 7969939293626715226162) (lf 3211609) (lf 3211609))) (node (node (lf 7583834159) (lf 9298023790048298139676) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045589) (lf 105013292728332) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621024345) (lf 1044957723190165586) (lf 70926621024345) (lf 70926621024345)) (node (lf 119859854393360) (lf 9002956972751445442630) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 9298276000423524368428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800609) (lf 882795693293994020) (lf 53332555800609) (lf 53332555800609)) (node (lf 8657838145) (lf 7969795161945964691476) (lf 8657838145) (lf 8657838145))) (node (node (lf 221207) (lf 119857706909780) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 8265123229802647207990) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 860290894866645042) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277113) (lf 7969876235535350530084) (lf 3277113) (lf 3277113))) (node (node (lf 1908921) (lf 12885426192) (lf 1908921) (lf 1908921)) (node (lf 8781650092566125265038) (lf 138554572243056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896979) (lf 990899682979577924) (lf 7986896979) (lf 7986896979)) (node (lf 3514795) (lf 9002920936257845018680) (lf 3514795) (lf 3514795))) (node (node (lf 133603213598867) (lf 8265123215508996046876) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 105015977410572) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 738671705165299724) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 13087506460) (lf 8117540285406610391122) (lf 13087506460) (lf 13087506460))))) (node (node (node (node (lf 106663500726410) (lf 864785697394393132) (lf 106663500726410) (lf 106663500726410)) (node (lf 64325255864357) (lf 94563637559340) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357961242) (lf 120959097602060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227422780) (lf 936842186350477324) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1761431) (lf 981886984287633466) (lf 1761431) (lf 1761431)) (node (lf 68723570860061) (lf 9298140893534214635566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1098983323445657636) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 8117450179329202356244) (lf 3195149) (lf 3195149))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 117660629778496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 860290895269298232) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 7748515307749944885286) (lf 3342661) (lf 3342661))) (node (node (lf 3020251173) (lf 1008926169741606928) (lf 3020251173) (lf 3020251173)) (node (lf 102157552558725185994768402) (lf 1080983764853276756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187076642734132) (lf 1004418179181199434) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3441021) (lf 7969939299124273365052) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13624369291) (lf 878307492130979886) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 8043645201829859950636) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 882810540257738772) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007711) (lf 990899676335603724) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 1335380) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021037) (lf 14362001460) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258181) (lf 909832139229970470) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 7674611236765148987428) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 10469212176) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 8855446067257749012544) (lf 13893197963) (lf 13893197963)) (node (lf 1876141) (lf 882810542942093372) (lf 1876141) (lf 1876141)) (node (lf 3178833) (lf 8117396152626348228658) (lf 3178833) (lf 3178833))) (node (node (lf 3154468903) (lf 837755296490618908) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045651) (lf 9298167939321234718810) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 990906273606893648) (lf 16712130743) (lf 16712130743)) (node (lf 107214866432016) (lf 8560226106682844512324) (lf 107214866432016) (lf 107214866432016)))) (node (node (node (lf 1140973581) (lf 13086916660) (lf 1140973581) (lf 1140973581)) (node (lf 1515703) (lf 1008900880974118956) (lf 1515703) (lf 1515703)) (node (lf 1135030266232520860) (lf 1099000914557960212) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958079) (lf 7748380189865518874644) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 981897979403911246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 1135039055815114804) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 1004406082405629994) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 7969822192339821985828) (lf 3326251) (lf 3326251))) (node (node (lf 12282355879) (lf 11677319184) (lf 12282355879) (lf 12282355879)) (node (lf 100948774286038799349235726) (lf 119861129461846) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584161873) (lf 1004411581708681284) (lf 7584161873) (lf 7584161873)) (node (lf 3391835) (lf 9003056040948131495986) (lf 3391835) (lf 3391835))) (node (node (lf 7583670289) (lf 136349911810076) (lf 7583670289) (lf 7583670289)) (node (lf 65426780905495) (lf 90166329114636) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456473) (lf 1004423677678944344) (lf 136905775456473) (lf 136905775456473)) (node (lf 131954482479120) (lf 7969939306820854759498) (lf 131954482479120) (lf 131954482479120)))) (node (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 95663149187118) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 1004411579561197604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050817) (lf 7231952420594004721684) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319063) (lf 131952334995540) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 8855301948771138011194) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 882803389875388466) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 7969930278730879074340) (lf 3506491) (lf 3506491))) (node (node (lf 32438747488267) (lf 1116998268757737488) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750412305) (lf 1008919572671791182) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 1044942872669577284) (lf 16443662547) (lf 16443662547)) (node (lf 3178857) (lf 9002947957855609290808) (lf 3178857) (lf 3178857))) (node (node (lf 1089973376418857106) (lf 9150593952646429409308) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769429) (lf 107758515421196) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255332443) (lf 747687700647411724) (lf 8255332443) (lf 8255332443)) (node (lf 963859940924637212) (lf 9003056061838852423768) (lf 963859940924637212) (lf 963859940924637212)))))) (node (node (node (node (node (lf 155653) (lf 1008913529384468508) (lf 155653) (lf 155653)) (node (lf 64325255864371) (lf 783720896652492844) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248956297302) (lf 111063492804620) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980598971) (lf 891802890870751244) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981059645553156114) (lf 1116999922186387510) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9224227823600260169882) (lf 864786791604420654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8302034753247350751392) (lf 936838888822538276) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17248952513) (lf 7969822183543728963604) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 138551552344148) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 136351925076026) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 936853737799548978) (lf 16712081641) (lf 16712081641)) (node (lf 3375425) (lf 9002956954059747770404) (lf 3375425) (lf 3375425))) (node (node (lf 96218878664843) (lf 15033171984) (lf 96218878664843) (lf 96218878664843)) (node (lf 1513271052884099088) (lf 9150548944137946316878) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315699) (lf 936857586962661446) (lf 16846315699) (lf 16846315699)) (node (lf 3277173) (lf 8560262128882793775160) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630683653) (lf 963877534184423468) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 7084369473998944649260) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 127558314950668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050869) (lf 1098976173398310924) (lf 17249050869) (lf 17249050869))) (node (node (lf 1515671) (lf 1116999922454822970) (lf 1515671) (lf 1515671)) (node (lf 68723839311917) (lf 12214255668) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 860285396503117862) (lf 1990887) (lf 1990887)) (node (lf 3227925) (lf 7969939277134040809492) (lf 3227925) (lf 3227925))) (node (node (lf 12953329821) (lf 1080987066810892384) (lf 12953329821) (lf 12953329821)) (node (lf 126457663250626) (lf 138551351017536) (lf 126457663250626) (lf 126457663250626)) (node (lf 16175161517) (lf 1004411580903374904) (lf 16175161517) (lf 16175161517)) (node (lf 3293511) (lf 7674692304856976687146) (lf 3293511) (lf 3293511))) (node (node (lf 33538124898317) (lf 1117015860944044048) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092909203) (lf 1135030259721961556) (lf 133605092909203) (lf 133605092909203)) (node (lf 138555110105330) (lf 1044946177043005514) (lf 138555110105330) (lf 138555110105330)) (node (lf 3408255) (lf 9003056046445689634876) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9887652990688889487364) (lf 963877534318641198) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651826838) (lf 113261241024556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406669852) (lf 1004413777510744084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105583) (lf 990910671452045324) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 14631329882) (lf 14698111123) (lf 14698111123)) (node (lf 139100905906333) (lf 16912449588) (lf 139100905906333) (lf 139100905906333)) (node (lf 1908965) (lf 1004421475300212774) (lf 1908965) (lf 1908965)) (node (lf 3260709) (lf 6936777502612443775012) (lf 3260709) (lf 3260709))) (node (node (lf 10773348923200854310916) (lf 819749693805658128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663173) (lf 119860592590926) (lf 1663173) (lf 1663173)) (node (lf 7584210991) (lf 1004413780195098684) (lf 7584210991) (lf 7584210991)) (node (lf 3195219) (lf 9002893911361545863218) (lf 3195219) (lf 3195219))) (node (node (lf 1071961176664260750) (lf 1134992876326256668) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076869) (lf 122605479125012) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 1098992666072973375) (lf 16577650871) (lf 16577650871)) (node (lf 113260637044752) (lf 8117540277710028996676) (lf 113260637044752) (lf 113260637044752)))) (node (node (node (lf 5570224147) (lf 131952334995508) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 8265123224305089069100) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 860285396368900132) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 9002776801278559600660) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084564) (lf 1080977173353726030) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362575929) (lf 123157516910646) (lf 4362575929) (lf 4362575929)) (node (lf 15638257863) (lf 936853737262678058) (lf 15638257863) (lf 15638257863)) (node (lf 3277107) (lf 7305757420083579682852) (lf 3277107) (lf 3277107))) (node (node (lf 15637733541) (lf 102258474123280) (lf 15637733541) (lf 15637733541)) (node (lf 131405532717255) (lf 131956025983066) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175145169) (lf 936856481008582724) (lf 16175145169) (lf 16175145169)) (node (lf 3277149) (lf 9002857885863061717048) (lf 3277149) (lf 3277149))) (node (node (lf 32439284441139) (lf 981870486714220572) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 93464864047116) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 1044956066809110620) (lf 136905641107641) (lf 136905641107641)) (node (lf 107212853116956) (lf 9003002010946742485066) (lf 107212853116956) (lf 107212853116956))))) (node (node (node (node (lf 286739) (lf 1134996726765027356) (lf 286739) (lf 286739)) (node (lf 29140480991253) (lf 8855220876281263800364) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950553) (lf 122609505796108) (lf 16711950553) (lf 16711950553)) (node (lf 16846250171) (lf 1044925280483049484) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 13087752250) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026781) (lf 11677630510) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 972867685841567780) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 7231970434992514236436) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 1008923977362178134) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 1135009369000935482) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255266891) (lf 1004421476105519154) (lf 8255266891) (lf 8255266891)) (node (lf 3522881) (lf 9003056033251550101540) (lf 3522881) (lf 3522881))) (node (node (lf 102816082649227) (lf 1080977167783411728) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079633) (lf 9298239990318203011150) (lf 16175079633) (lf 16175079633)) (node (lf 68727597867093) (lf 1004423676470984774) (lf 68727597867093) (lf 68727597867093)) (node (lf 3449251) (lf 7674728343549600366652) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 1080958479508570156) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1004392886789505044) (lf 1810525) (lf 1810525)) (node (lf 16980549821) (lf 1098979471933243404) (lf 16980549821) (lf 16980549821))) (node (node (lf 14564139157) (lf 13087801408) (lf 14564139157) (lf 14564139157)) (node (lf 68723570810909) (lf 102260219002932) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 860290894061338662) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 9002983966861419020308) (lf 3375389) (lf 3375389))) (node (node (lf 15101075617) (lf 1135030264486920288) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 1080969471202066496) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517093) (lf 1004418177973239864) (lf 16980517093) (lf 16980517093)) (node (lf 3244363) (lf 8560262121186212380714) (lf 3244363) (lf 3244363))) (node (node (lf 33538124849165) (lf 94568469331996) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970752647314) (lf 8265123247394833252438) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 1099000918181838922) (lf 2023543) (lf 2023543)) (node (lf 107212852920336) (lf 9002902928456405270596) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 5301739535) (lf 1116999921649516590) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136309) (lf 123156845821996) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 1004418175557320724) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 6936714443421567451156) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401632412) (lf 123151745450036) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2007269) (lf 1044957720237375526) (lf 2007269) (lf 2007269)) (node (lf 3211559) (lf 7748434241857140441124) (lf 3211559) (lf 3211559))) (node (node (lf 125355869642914) (lf 94563637493776) (lf 125355869642914) (lf 125355869642914)) (node (lf 1810629) (lf 138552290541646) (lf 1810629) (lf 1810629)) (node (lf 16175194287) (lf 1004418178241675324) (lf 16175194287) (lf 16175194287)) (node (lf 3408215) (lf 8117504239017405317170) (lf 3408215) (lf 3408215))) (node (node (lf 3154485265) (lf 9297996768450533867548) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610133) (lf 105015977697340) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 1004421478253002834) (lf 66528306077785) (lf 66528306077785)) (node (lf 117658683621392) (lf 9002947965552190685254) (lf 117658683621392) (lf 117658683621392)))) (node (node (node (lf 10403094675) (lf 837769597188259894) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 9298167914032467279916) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 860290893927120932) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 7305712375291212873748) (lf 8658034753) (lf 8658034753))) (node (node (lf 990895282853224596) (lf 117658683621460) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 9445602264933595545760) (lf 1008906378532257846) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15503777959) (lf 1044940128319766570) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 8560136017098110894116) (lf 3424567) (lf 3424567))) (node (node (lf 1515685) (lf 12214255632) (lf 1515685) (lf 1515685)) (node (lf 8781650092566125297862) (lf 136354475212896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 972885284470063172) (lf 1990771) (lf 1990771)) (node (lf 3408225) (lf 8117450199120411656248) (lf 3408225) (lf 3408225))) (node (node (lf 92487031301390908245950482) (lf 1134992876326518812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571222) (lf 122607492284428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 1099000919389798492) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 878304192388087836) (lf 9002983999846767853648) (lf 878304192388087836) (lf 878304192388087836))))) (node (node (node (node (lf 1597579) (lf 107213926858796) (lf 1597579) (lf 1597579)) (node (lf 33538930286613) (lf 837764092583641132) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278171) (lf 118760074313740) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227619420) (lf 1098969576328445964) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838921751) (lf 107214866645050) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 8855364992568851546158) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 1044940127917113380) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 1135024764781297750) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 9298167921729048674362) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925323) (lf 1044957721042681906) (lf 1925323) (lf 1925323)) (node (lf 3227973) (lf 7674692302657953431590) (lf 3227973) (lf 3227973))) (node (node (lf 8633913990596238000266) (lf 136347495596048) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63228026200147) (lf 1080981565829988436) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389332) (lf 1099000917913403462) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3375485) (lf 7969885255928744820796) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11476787339) (lf 1135014320024813612) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 9297996777246626889772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 1004403881905946644) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 1044938474622779404) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 1116999922857476160) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 1135012667535654964) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 1004410480183771174) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 7969741127546529169444) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 1135039060579942512) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 8265123235300205346880) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974445) (lf 1044957721445335096) (lf 1974445) (lf 1974445)) (node (lf 3359055) (lf 7305739413381651562546) (lf 3359055) (lf 3359055))) (node (node (lf 12684992677) (lf 783712100559470620) (lf 12684992677) (lf 12684992677)) (node (lf 64327403610195) (lf 9298167937122211463254) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 972891875097378896) (lf 16712130803) (lf 16712130803)) (node (lf 100066497314832) (lf 7748569367438147846212) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 13892706443) (lf 105564055535668) (lf 13892706443) (lf 13892706443)) (node (lf 1405189058732695604) (lf 7896134299634698403884) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 15101304989) (lf 1004423673115541524) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 8560027921910960783380) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 113262784577614) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 1008926169741606964) (lf 516155) (lf 516155)) (node (lf 16443547813) (lf 1004400584847409194) (lf 16443547813) (lf 16443547813)) (node (lf 3162411) (lf 9002812838871671652388) (lf 3162411) (lf 3162411))) (node (node (lf 10847144912193109418018) (lf 1116987273641295888) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 61028331806795) (lf 16107044948) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 1098981670956818492) (lf 16040911023) (lf 16040911023)) (node (lf 3227993) (lf 8117540267814424346674) (lf 3227993) (lf 3227993))) (node (node (lf 7583686673) (lf 119857237147676) (lf 7583686673) (lf 7583686673)) (node (lf 64327135043605) (lf 81370235961356) (lf 64327135043605) (lf 64327135043605)) (node (lf 66527500640313) (lf 1098993765584617535) (lf 66527500640313) (lf 66527500640313)) (node (lf 123156241842192) (lf 9002983994349209714758) (lf 123156241842192) (lf 123156241842192)))) (node (node (node (lf 14161207443) (lf 927841589735833654) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 837765192095268910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537232) (lf 1004410480049553444) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050873) (lf 8560090972305744085012) (lf 17249050873) (lf 17249050873))) (node (node (lf 778267) (lf 119859854393428) (lf 778267) (lf 778267)) (node (lf 565315) (lf 9298140897932261146678) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 846774592856358962) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359035) (lf 9002893903664964468772) (lf 3359035) (lf 3359035))) (node (node (lf 127555698213028) (lf 105558753935376) (lf 127555698213028) (lf 127555698213028)) (node (lf 8781650092016033906830) (lf 138555109113976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 990899676537126980) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 7969930289725995352120) (lf 3539297) (lf 3539297))) (node (node (lf 837769598262853778) (lf 9150566931048665137180) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 103360468844556) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 828743699054886924) (lf 2056315) (lf 2056315)) (node (lf 927848736091652124) (lf 9002984000946279481426) (lf 927848736091652124) (lf 927848736091652124))))) (node (node (node (node (lf 1409392645) (lf 11544059948) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864341) (lf 981879282806980652) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 120952655151116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025498824769596) (lf 972870983906312204) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12282159251) (lf 981891933633462330) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977645) (lf 8855446057362144362542) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 1098968476817285156) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 9002893894868871446548) (lf 3244301) (lf 3244301))) (node (node (lf 4362346513) (lf 1080983768276009050) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 119859653066816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 1004406083345154104) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 9002893904764476096550) (lf 3162439) (lf 3162439))) (node (node (lf 4094009387) (lf 1080983764853276688) (lf 4094009387) (lf 4094009387)) (node (lf 102158438002440724053245970) (lf 1117012562409111636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 972888576562495562) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506557) (lf 9002956967253887303740) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13624500363) (lf 11678277678) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 8265006130714777223212) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767837) (lf 882786897200971796) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007679) (lf 945870276460675084) (lf 1007679) (lf 1007679))) (node (node (lf 10537361547) (lf 1597524) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 14630469684) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 1004413778718703654) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 7969759141945038684196) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 1080949679992307728) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 9298167925027583557696) (lf 15772246155) (lf 15772246155)) (node (lf 2072749) (lf 882808887433527356) (lf 2072749) (lf 2072749)) (node (lf 3211601) (lf 9002839868166017318962) (lf 3211601) (lf 3211601))) (node (node (lf 96218744414351) (lf 864776894657495068) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 9298276025712291807322) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 1004423677142073424) (lf 16577880279) (lf 16577880279)) (node (lf 105564055535632) (lf 9002947964452679057476) (lf 105564055535632) (lf 105564055535632)))) (node (node (node (lf 5435957261) (lf 117658683621428) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 1080958476085788716) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 860278799299035172) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 7969741118750436147220) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 981897981551394894) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 102266795671606) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 882810541734133802) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 8117396144929766834212) (lf 3211569) (lf 3211569))) (node (node (lf 15503581351) (lf 95663149137936) (lf 15503581351) (lf 15503581351)) (node (lf 100949364644900102929432590) (lf 123159664394326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194345) (lf 909834889686761540) (lf 16175194345) (lf 16175194345)) (node (lf 3490139) (lf 7674692312553558081592) (lf 3490139) (lf 3490139))) (node (node (lf 7583834129) (lf 138548935098396) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215151174) (lf 122606552645644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283625) (lf 1044957723592818776) (lf 141303956283625) (lf 141303956283625)) (node (lf 136352529055760) (lf 8117513259410799607882) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 1220629) (lf 981891933365026870) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 7084387489496965791790) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471083827036192) (lf 909832139095752740) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249018097) (lf 7305739396888977145876) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 131954482479188) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 9298023806540972556346) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 1004410480989077554) (lf 16175145191) (lf 16175145191)) (node (lf 3522875) (lf 8117504231320823922724) (lf 3522875) (lf 3522875))) (node (node (lf 90067113590792198824411146) (lf 13825064976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434513) (lf 1117005965339295822) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 1044957722250641476) (lf 16443662515) (lf 16443662515)) (node (lf 3211625) (lf 7969939296925250109496) (lf 3211625) (lf 3211625))) (node (node (lf 8929061901273685835922) (lf 9298167905236374257692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987498068) (lf 122608700391436) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8255135803) (lf 765702099425329164) (lf 8255135803) (lf 8255135803)) (lf 963877533110681628))))) (node (node (node (node (node (lf 286725) (lf 1080953531236483100) (lf 286725) (lf 286725)) (node (lf 33538661834789) (lf 7084333445201925619756) (lf 33538661834789) (lf 33538661834789)) (node (lf 136904298930391) (lf 111057050353676) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315739) (lf 936838887815544844) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645083369476) (lf 1135014320695902262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005191840) (lf 1004417077119418404) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 8117396136133673811988) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 981902377450422358) (lf 1564827) (lf 1564827)) (node (lf 1459221260487139394) (lf 138550948364346) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117024664621465828) (lf 936846585403932722) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408193) (lf 8117540260117842952228) (lf 3408193) (lf 3408193))) (node (node (lf 129204361732267) (lf 16107044880) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396716473473078771728) (lf 9298122896727891165262) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16309182643) (lf 1004417079401119814) (lf 16309182643) (lf 16309182643)) (node (lf 3309941) (lf 9002983986652628320312) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4630814725) (lf 981891932693938220) (lf 4630814725) (lf 4630814725)) (node (lf 93089501971846011145191444) (lf 100067101294636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9224371956933029675162) (lf 134153237331980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 846777889042399244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319061) (lf 1135009371618508858) (lf 1319061) (lf 1319061)) (node (lf 68723839311901) (lf 100061195714612) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 1004400584578973734) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 8117513229723985657876) (lf 3277077) (lf 3277077))) (node (node (lf 15100813469) (lf 1080987068958376032) (lf 15100813469) (lf 15100813469)) (node (lf 126458200121538) (lf 8855365002464456196160) (lf 126458200121538) (lf 126458200121538)) (node (lf 2072811) (lf 909828286174543928) (lf 2072811) (lf 2072811)) (node (lf 3342663) (lf 7969840210036866383914) (lf 3342663) (lf 3342663))) (node (node (lf 4094009381) (lf 1117024657037197328) (lf 4094009381) (lf 4094009381)) (node (lf 1089990970954113218) (lf 1117024657037197396) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136355885498596) (lf 1044946171204460618) (lf 136355885498596) (lf 136355885498596)) (node (lf 3506559) (lf 7674737355146901635140) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9887652997285959254020) (lf 981891932828155950) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653868811560468630) (lf 11543412780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 936853735786283028) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105567) (lf 1098999263142838284) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 15033720928) (lf 12550627467) (lf 12550627467)) (node (lf 864795044787617948) (lf 963883575726948404) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443580645) (lf 990896932522786854) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 7231925407792333471780) (lf 3309861) (lf 3309861))) (node (node (lf 10773348927598900822020) (lf 837764092583575568) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1810635) (lf 123159127523406) (lf 1810635) (lf 1810635)) (node (lf 7449731119) (lf 936853738470637628) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 9002902918560800620594) (lf 3227987) (lf 3227987))) (node (node (lf 1071961176664227982) (lf 100066027552796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672078421) (lf 105013293342740) (lf 64327672078421) (lf 64327672078421)) (node (lf 2039929) (lf 1098992666073096272) (lf 2039929) (lf 2039929)) (node (lf 113262784528400) (lf 8560262135479863541828) (lf 113262784528400) (lf 113262784528400)))) (node (node (node (lf 5570256915) (lf 131954482479156) (lf 5570256915) (lf 5570256915)) (node (lf 2039993) (lf 9150566939844758159404) (lf 2039993) (lf 2039993)) (node (lf 1843423) (lf 1004400584444756004) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 6789203541226405904404) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939732) (lf 1117005970372755534) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 131953610063926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 936842187357421610) (lf 15638257831) (lf 15638257831)) (node (lf 3326259) (lf 7453331372673524531236) (lf 3326259) (lf 3326259))) (node (node (lf 1515687) (lf 426000) (lf 1515687) (lf 1515687)) (node (lf 113813078204559) (lf 136354072559706) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952529) (lf 1004417079266902084) (lf 17248952529) (lf 17248952529)) (node (lf 3342685) (lf 7674728341350577111096) (lf 3342685) (lf 3342685))) (node (node (lf 63225878470707) (lf 1008892084881096732) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 122606955347980) (lf 135804116164807) (lf 135804116164807)) (node (lf 136904835801273) (lf 1044957723861254236) (lf 136904835801273) (lf 136904835801273)) (node (lf 819744752848519196) (lf 7969939310119389642832) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318951071772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412517) (lf 9150368781461153497132) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354476007638) (lf 115461539381260) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846119099) (lf 1098968476816801804) (lf 16846119099) (lf 16846119099))) (node (node (lf 10470203538) (lf 927843788759089210) (lf 10470203538) (lf 10470203538)) (node (lf 68723839311931) (lf 123156980039726) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 1004421475165995044) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 7748479269057321205780) (lf 3260675) (lf 3260675))) (node (node (lf 1826967) (lf 1080981569252753494) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 8265105217603160948794) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 990896933328093234) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 7674647266661679644710) (lf 3547567) (lf 3547567))) (node (node (lf 129205167022219) (lf 119852807913488) (lf 129205167022219) (lf 129205167022219)) (node (lf 131956429430990) (lf 9298276019115222040654) (lf 131956429430990) (lf 131956429430990)) (node (lf 68727597867061) (lf 1044957722384859206) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539321) (lf 7748515319844572790844) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2885787659) (lf 1080971124496269356) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 7084387488397454164012) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817045) (lf 860278798225293332) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 882808885621522444) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1777849) (lf 1008911880586788928) (lf 1777849) (lf 1777849)) (node (lf 68723570745373) (lf 1135009369000722484) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 1004406082137194534) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 9003001981259928535060) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 1117024659922944112) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 1135012667535818816) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974501) (lf 972882535221231672) (lf 1974501) (lf 1974501)) (node (lf 3260747) (lf 9002983978956046925866) (lf 3260747) (lf 3260747))) (node (node (lf 103915460059301) (lf 774704903452196892) (lf 103915460059301) (lf 103915460059301)) (node (lf 8929206034056095482002) (lf 9150566962934502342742) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 945870283775557712) (lf 8121147479) (lf 8121147479)) (node (lf 94568939094032) (lf 7969903274725300846660) (lf 94568939094032) (lf 94568939094032)))) (node (node (node (lf 5301723147) (lf 1135014320159031342) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023607) (lf 131952938975276) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 972858889748545556) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 7231862348601457147924) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 16644595832) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429847708) (lf 131948912214068) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876165) (lf 1098983323579875366) (lf 1876165) (lf 1876165)) (node (lf 3227943) (lf 7969795170742057713700) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 981879282806915088) (lf 1368103) (lf 1368103)) (node (lf 120960239354052) (lf 14362001492) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943823) (lf 1004423675799896124) (lf 16040943823) (lf 16040943823)) (node (lf 3490135) (lf 8560226096787239862322) (lf 3490135) (lf 3490135))) (node (node (lf 7583686701) (lf 105563585773596) (lf 7583686701) (lf 7583686701)) (node (lf 64327672045637) (lf 122609103093823) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 1004423677276291154) (lf 66528306077753) (lf 66528306077753)) (node (lf 117660831105040) (lf 7969939304621831503942) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 12013707411) (lf 878304194132918326) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 9150666019036560490540) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 1004406082002976804) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 7674647256766074994708) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 117660831105108) (lf 270359) (lf 270359)) (node (lf 1153027620231151776) (lf 1135007169977679926) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 1044957720505810986) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506487) (lf 9002857874867945439268) (lf 3506487) (lf 3506487))) (node (node (lf 15637880997) (lf 1080963973643681808) (lf 15637880997) (lf 15637880997)) (node (lf 8191291231262545068174) (lf 138553498501216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679251) (lf 972885278027612228) (lf 7852679251) (lf 7852679251)) (node (lf 3440993) (lf 9002893914660080746552) (lf 3440993) (lf 3440993))) (node (node (lf 92487031319405306755432466) (lf 8043744272225569259548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061472918) (lf 105015708942348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9187586568371679461560) (lf 1099005860212703327) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 864780749122306076) (lf 9003002014245277368400) (lf 864780749122306076) (lf 864780749122306076))))) (node (node (node (node (lf 1335443) (lf 878301994438541356) (lf 1335443) (lf 1335443)) (node (lf 64325524332597) (lf 864785690750517292) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626206978123) (lf 118753631862796) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619388) (lf 828755793682972684) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1237139) (lf 963872585778118714) (lf 1237139) (lf 1237139)) (node (lf 33539064438813) (lf 1080959575597416494) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 1044925280483532836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 7748515297854340235284) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 113262583201856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925291) (lf 1098983324385181746) (lf 1925291) (lf 1925291)) (node (lf 3260741) (lf 7969840207837843128358) (lf 3260741) (lf 3260741))) (node (node (lf 8633913991695749628042) (lf 138546787287056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 1135024762163740756) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434528969722038816768052) (lf 936859785985917002) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3391869) (lf 7969903270327254335548) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13624270987) (lf 878301994572759086) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 105564659515436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 846758100181942292) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 1098981670956531724) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 1135012670153392192) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 13825065012) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 891817740720455718) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 8855419045659984740416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2072805) (lf 1098983324787834936) (lf 2072805) (lf 2072805)) (node (lf 3490127) (lf 7674674294856513683506) (lf 3490127) (lf 3490127))) (node (node (lf 103365704237220) (lf 95667980976156) (lf 103365704237220) (lf 103365704237220)) (node (lf 48933972369429) (lf 8855446081551400173658) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 1004421478118785104) (lf 16712130791) (lf 16712130791)) (node (lf 107214597963792) (lf 7969930296323065118788) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 13892968591) (lf 1597492) (lf 13892968591) (lf 13892968591)) (node (lf 12953526455) (lf 963864884029325356) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218653) (lf 1044916484390510612) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 9002749779680795328532) (lf 2023615) (lf 2023615))) (node (node (lf 85835946946058649289785356) (lf 963883580894396494) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 1135026961187029044) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 860288695306485802) (lf 15369543845) (lf 15369543845)) (node (lf 3195179) (lf 6936804524210208047140) (lf 3195179) (lf 3195179))) (node (node (lf 10847144907794593103878) (lf 1135001672419213328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028331806791) (lf 16643981396) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 1099000917242314812) (lf 16040714415) (lf 16040714415)) (node (lf 3277145) (lf 9002983983354093436978) (lf 3277145) (lf 3277145))) (node (node (lf 4362444817) (lf 123155772080156) (lf 4362444817) (lf 4362444817)) (node (lf 48934106587207) (lf 122605478772748) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 1099000918718709842) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 123158389325840) (lf 9003002008747719229510) (lf 123158389325840) (lf 123158389325840)))) (node (node (node (lf 12013756563) (lf 927848737836482614) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 864786790262145070) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106389051217826615441096736) (lf 891817740586237988) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050865) (lf 9002812830075578630164) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 123156241842260) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 9298167919530025418806) (lf 581699) (lf 581699)) (node (lf 1621361843598311524) (lf 1004406082942500914) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391803) (lf 7969885242734605287460) (lf 3391803) (lf 3391803))) (node (node (lf 1400875) (lf 1008911876090232848) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 963883575726997582) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1004423676336767044) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 8117504242315940200504) (lf 3162467) (lf 3162467))) (node (node (lf 1089973376620322978) (lf 9298140883638609985564) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882133) (lf 122608163454988) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 972858889278226444) (lf 8389615707) (lf 8389615707)) (node (lf 89620667334684) (lf 9003002015344788996178) (lf 89620667334684) (lf 89620667334684))))) (node (node (node (node (lf 2483134469) (lf 13087637548) (lf 2483134469) (lf 2483134469)) (node (lf 33538661720085) (lf 1008900880973856812) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439179) (lf 122610311200780) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599029) (lf 1044928579017981964) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 9150666020136072118318) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 1099000915631702052) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 9002920916466635718676) (lf 3260685) (lf 3260685))) (node (node (lf 6509830161) (lf 1080983770423492698) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 123158187999296) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 882810542673657912) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 9002956955159259398182) (lf 3211591) (lf 3211591))) (node (node (lf 3020251149) (lf 1117012562409111568) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020455122562727954) (lf 1135026961187029076) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 1004421477716131914) (lf 139104933028069) (lf 139104933028069)) (node (lf 3539325) (lf 8117540273311982485564) (lf 3539325) (lf 3539325)))) (node (node (node (lf 909820593553129611) (lf 13087653934) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7010591510958326464662) (lf 8855301941074556616748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1004410478975811604) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 1098992666072973324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 14362001443) (lf 12550643867) (lf 12550643867)) (node (lf 106115557073053) (lf 15033172020) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564549) (lf 945860936248999974) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 8560054952304818077732) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 1116978477548142608) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 9150666030031676768320) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063198040236) (lf 1004410481660166204) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3244369) (lf 7674692309255023198258) (lf 3244369) (lf 3244369))) (node (node (lf 131403384971431) (lf 10469408796) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 9298240000213807661152) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 1044949475577888848) (lf 16577880247) (lf 16577880247)) (node (lf 107215269134352) (lf 7969939303522319876164) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 1204243) (lf 117660831105076) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1135001672419541036) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 1004393987374891044) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 9002758786880050085908) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 1008919577168183374) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 105565330604086) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 882798991828877354) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 8560118002699601379364) (lf 3244337) (lf 3244337))) (node (node (lf 15503646887) (lf 1008901980485435408) (lf 15503646887) (lf 15503646887)) (node (lf 114912858300615) (lf 131955757547606) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 909834883244310596) (lf 16175194321) (lf 16175194321)) (node (lf 3539291) (lf 7969840217733447778360) (lf 3539291) (lf 3539291))) (node (node (lf 1369129474180087824) (lf 7896134290838605381660) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 103367511432038939215151126) (lf 105014500835340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283609) (lf 1098997064119550015) (lf 141303956283609) (lf 141303956283609)) (node (lf 138549404860432) (lf 9002956974950468698186) (lf 138549404860432) (lf 138549404860432)))) (node (node (node (lf 46732801187861) (lf 1008913531129298998) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 102266258800686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890961617) (lf 909817291058266148) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249018081) (lf 7453313349478921994260) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 136352529055828) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 12482936890) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 891817741525762098) (lf 16712016103) (lf 16712016103)) (node (lf 3277117) (lf 8560226089090658467876) (lf 3277117) (lf 3277117))) (node (node (lf 90068884478223274941366282) (lf 688144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 1135020364117213262) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 1098986074036666436) (lf 16577880275) (lf 16577880275)) (node (lf 3309929) (lf 8117513249515194957880) (lf 3309929) (lf 3309929))) (node (node (lf 33538930286643) (lf 9150666010240467468316) (lf 33538930286643) (lf 33538930286643)) (node (lf 1549291054346977364) (lf 108864469516300) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16980599027) (lf 828752495148040204) (lf 16980599027) (lf 16980599027)) (lf 981874339434151964))))))
set_option maxRecDepth 524288 in
private def p25395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4f42d5436f88da0dba1b6c46d06d90dce236837284830b7c120424585be0912123c2df048d0e9e18183a6850b0b74142427f85ba09fa13ec2dd04f9058609c8160832b04ec0ca41f5827a07d20fcc13d03f10ebe18183ae87530c0c1d4432785fe0c9a1f8c46b07e10fbe23583ee87db11ac1f6424385be090a0fec13d03f907de09e81f683f704f40fd41978276065a192c2ff06490c8617f832086470bfc19143ad86060eb21f4c46b07d10fae23583ea85d70b6c17542ed85b60bb2174c2db05d1121e2338486885711a4215442788d2109a212c469084910a62348428890b119c242448388ce120a244c46709110ca617f83289e37097c78d50a186064282846c13b211941a60929068a06711ac819504b827a412a822c2df20894326012830ca0e741cc18650c780c63c7a862c4a50b451d3e3b9874e8ddb1e3437650c3817e038a78ec597061a1e1e38c87869cb3396478e50c1824a0bba85fc12905dd42f6290852d09690ca62768328a177014c00d430d85ea0c3278dc2df0b7602641214ea588be19cc23c4e5b9cb60ed41e683c91d2d396e72d83c3077e3a6272dcea507aa3efa1d5c3030755396672c8e5b07aa3c6a72cc3c3077e396285cc0b501b142de3358463216a0e4c3ac875b0f461e643b5874d20de03bc1ef46b58e1e1ad285ac0b90bfa0e4c20d50b38c0a09fa23ec45f08f942c62358467081d397672e8f17019e384a11fc2df013208fa857c76f0f171e343c54b3788be046c21e847896672cb45998393166d42b674e8fc9076e3f0a855ceaf1f960f047fb4f1f85ea0094043907306190eae2c383aa9e3b397c78f83c11e3942a662d8dd70782360a853ce931f3a0f047c943ab80f20eaa140c2dd05011b6e38186daa14b01c41d650a39926322c1d88c8ea14311a423583a6a13f060c13f41ed826a07b2545c1d51515427618180710755426e30282808a9319dc2a450998cf60bb284bc3030755425604c8244a1270bfc27283249f5b3eb47d983531f790a0e16e8282a1230b743028282a11f02fc074508d8a3e00f40ca508b8cc2163c30c41c785c2071a844c2db024a0ba20a6c13709aa0532843c4bb09ed05f6099802f02f942160e185518aaa154425a440387ae100a184c2f506110bc634382f0a1071b5434c50818c9619042f8507f81360fb283ec2dd0af215f41424181826600cc0c047198ed21c6283dc4d50b4541e681780868d531da43545077899a18b42d150758c5e1692821c2f501a240f482190738e361aae38186aaa0e301fc06c506f87f611e2836c2db0d0e04b4176506b8d0e04b41775069858619ec17750678cce0b9a832c45f0cde0dfc23d50638bfe19d432e506185fe11b4235832889171a1c245505f806605fa371c7910dc5122e233812d0915417603c83ae846b0b5c11a505b8eda41663cc86ae8bff18042ff84b4a0af0b6c178437188da015c1b850558e161dc63b98770a0a717f405c8274a0a30b7430685498a921972827c46905ba183c32e504b8b0e01e40fc40ed8aee12d42db85a681d703ac07c80eca08708441ea806101111a5625e81468be7137c015831a8bdf17cc32185ee828b0514714430f833622ca0a2c4b7099a3e1c18784cf1ed6413c38c86950d8e134476d812f20960044250849d028a3c8c4598147035a083c7af90431e71051638c86950d8e134476d84cf028a3daa827c2f506160084714430f861e133c7b5430f89a23b6c013812f099a3e1c25b84a1093e006c18787190d2a1b1c0a38225041e3a140378f38861f0bd481e830f1d0a0efc0388f7ca09b04a4058504b89a2133c76d80271ed541260dd8f22a08f1c6434a86c7116541162e280a10485410e13c81fa8e531ca43c88710a08303440234145804204cc0d184c3028940fe05380a3022940f625f802507aa0c3a81dc5630aba197281cc5850c1e07ea81bc3c300c6022281ac4c1044a0522819c5c501420fb2818c089205f1b14353c7810d4d40b62ec85dd0cb940ae07e80fb038e194c12250298a9a071a3bec603084d01b6233848a80d701b403581148d97137400384f70efa1b2a1b8c55706e1071617081c4a04f11b42ab8374a01f04f4807502588da0dc2392c7690e491c763c887288d171a2c38e4007800e000426e81568efb1e443bd46d58f221b523a4c09b02291a4634887488d1b1a343be46e58d221b9238fc68d0e3d408e26b901e8e631b5c36c41c185c2070236bc6950e611b3636687930dad40863c886ca86230bf4188501f826e053280ec4dd09ed406e04f801aa033027400d5017812e006a177c2db05dd405630180c1084d404e37a87a30f2916ae03781f88b4b16ac24e85a4a02340441d883c51ed140467b583b91ef9403e037857d03f1403607d810301d1402e09c84a702c1401607e810501d122ce09781448f7f22cc3df90049ebb3d7480581ff04263b2a805cf3f04023ba2803ce231c02083c71b47bf8f7e3bbc1008f409167401c10b81ff04263b5241dc6490c8202fc14047bf840a086c76247b18f6222cc3df81d510751ec63d8884b03a21f6a802d00720094026037801b096207ea803d0070416088476150079dc2081c79e50059dae3ccc1078f649ebb3cdc76c82071eb91ec60e981dd0f61400e0e981dd12c5400680083fb07ee2eb2800cbb907ea2eba7ffc2f507960c227fec12105cd) (q (ReplayFast.packedGroup 6 0x434e33c90d2a33b02d48cdc5f904e9466615d9090a32f049c2435195857e0bba11bc5b3012a08da8c7c263231d1be637686f8a327130c1865191a0be18728c7c68120ad416e21c8437174937de08d80b70866416c23c49b381a603546fb49b1936229a421989b2936310c421f89b0a31b0b542fc85430d79462e05083f0a31317dc83351878b5e175a847c0e9211e02f40ca518585ba02fc08a5183817e0a0a8c0c55700ae0dca8bfc98922fe2dc28acc09522b145fe1bf8b6ca2fb45a43df517b8dee1c1a899d1330615446615e9118969726241bd8b4aa13702fc84d51798afa169a8bbc0b7086e41c288ec0bf223945d604a85b301ee1bbc11a5173899a168a8afc55722bd45c60e0916f8216091a8a5d14b01b140e63259039048545b615c908ea2d70794829516980de07d28b3c0a107dd459604d83eea2c711e4378d05f0c3118fe378863ea0cf1994833516186060c04212515f80ae071a8aec1d5141d456e2be9076a2b316cc11a508d86e2423484f51538672454a8abc59300fe3aba8aac0950b6640228a9c6410c8a10a48a8c1052049453e12b9057229b190c322914081b71ad406d514b8d661bea8a4c4bb06151abe21f86aea28f06140e25145820a10a28a1c25b227f056c0e181c10ca644fa8a0c15b038e44fe0858244a27b13b419351018566440289dc183213f015c84f513980420c2c89bc045226b1a8c38d513389ee44c63468712a25f131c188512d8c1a44ae0c58282a22b0b7488a5129a0be11e2866c6032199449e04c80b0a24b134480f51238eb61db2890c25920d9447e359870aa1cb439418650d98c9a436288ec18321211a3e372868ea1f302d487c511b817602f400d50f9853643e288cc0bf2121445e2de865ca22b182414091138b021972888c125221f1a14177510d824a423a885c4f722131a3436051078e161dc423e50fd817e43f2882c18321b204148485103887e199423d50bf8cf642fa880d0bf21ff060c32086450506041486c50fd8306436487dc64d050543e62fc8276a1ef145c0c850f589a60c4270dc1a91c351d262358748a1e71a0c82150f18d0a15aa877c61b21db1e1438350eb811a006a0bcc17904ed43a606090cca1cf130c0138307028e4396364871aa1c704ac24350e1a032091286fc68521ad4376307842aa1af04a486b50db8d0e04b486b41f38c12030c0f98284a1b3060c0e247598eb21ab286bc26120ad1ad635a879ea0cf419c23d50d582561222869c4530911410e0939042a1a3030421450cf8bee1072866c3390851432e19c8370a16f032c3078428a0b7416c06d4787a0aa11ea2cdc7870b3542d601586890e21106e05b85f70726106a856c54d0389427e2ab81c4a12b17e430d50858d221c5a837c2b303f5419e30d905f8f0a1db2178c2db05e1410e22a84888db71b6c35d50358d7a1daa815c12920ad402607b87769fff12fc78e4ffd8a9a070a37ec6fd0ee91ea603c858703f51e9e2d790b68f4b0b7c84a47a385c242123d0ce5b21591e66335906e8f2f04f4804460188c242d22a4c6010a911e4e170909e8f230b4c833478d804a410a3c4c50f20bd1dce07f902a8ed3008c81a4695825e1a52187c4bd061d07a609a81e8828304bc0a0417f826605fa19bc2f9066d11ee22f847a862b0bdc18a431b85ee0c6a11bc2d7046d0566098815882ab04c40aa41578262055a199c2f9066508e616b823884670b5c119427385aa09ca0a3c12f028d050e0978142829304bc0a441ef826a07ba0f5c13503d51d761698ffc85cf0b4c173430b85ea0c2a387c0251ffd0c1e17a8306873b0bec1ce431785ee0c5a18cc2f706310c7617b831c87330bec1cc43a185f60e821cdc2fb07351076230841c8d731c3c35c470d8e1e1c3237ec70f0df91bc638786f081ef1dcc07b46b38ee61aca39bc7730e6d1c0e3b9875c801f1c0c00747018e061c02364c7030d911a8e38186a28dcf1c0c37346938ed21a4a3a0c7690e811a863b486a08dd31e3437447858f321e5a3adc7990eb51bde3cc86f68d7b1e8c35e46978f461a5a3acc7a30eb11cd63d187348deb1e8c37a46eb8f461baa3c0c7810f091d963c087648eaf1e043ab46ff8f021bfa379c7810de51d8e3c487628e7f1e2439f472d8f121cb236fc7890dbd1a763c4869c8ea71e4c3a9473d8f261cf236ec7930db9125e3c884968d131e4434447438f221d0a31fc7a90c7d1de63d2863e8eef1e9c31f46bd8f4218fa24bc777092d1aee3bc849681ef1aec07b46b98d7a03da35bc6b901ed1a5e35b80f6801f1a5c00746938d26003a347c68f001d1a26344800e8d5f046c22f847b0eda1e6435780b501b21e5c2fc86190ed61e8c37a821104e909c616a827084eb0b5413a427785aa09da20dc46108350f7623183dc87bf118c1ef43e188c60f821adc46506b50d76232835c86630be4198433585f20cd2197c2f9065d0e7e17d839e88f3117c23c447588be11d223bc45f08ed3a960908ea4a1670b74859477d88d21df284cc2db21310bc609682f0a0ff11ac83f509b85ba426a852c3032149419608f90648303143c0c0505d8b0e417281ec2f5207940e609e9038a0a70b5482945f385ee17ca814c2e1205113262648310a02b114480a41c385c2070a0e4c2e103910dd62368374832704ec0c9419182760642211c46908450d0618083408b57) (ReplayFast.packedGroup 6 0x31c6634817d05be0b840b084a323ba059c6998a8905ba32840d981971aa200b46108213003e050436386a1008a011c02e80d51b7e0d2c6f14c69a3ba05f45448199033632846764a8998d2320c0be8cad18ee477464a865b022219245ec802118fa31c24b7c1cd03ae2a2227cc2df05b613e44bc824f12dd326e26d84f49907058c0be4c6982fa058c63491dd02fa32b432d81110c92325463b8c7117b231f61a4834506e6320c63e8353131b15ac2ad805d131931a618291dd02fa32b40b3816318d234ec64a8c7706161c4c34691d70b8e173c68b8c9aa3cf07540ee8a82a3cb05f40cc8ca10352478e0cd8be2a3c3018c04351dd82d605f26aec2dd05c2477266ec02f006233748e68d5ca3bb06dc28b8196a38b471445951cf8a1e1b6c0c051c7928628140e88a169b27173c8eb4d13a3be344a650c2dd05be0b8465081909aff06c412a4d3b9a7612f425d8c709a7735e42618c94950b07740ea8a849a37133431585a09a2f133416f82e123ba169a687c02723c2051a684d1cf156133ce2e78ac298cb12ac2d14c61a3be31846388cf923c6081c1008d7f1a76347c3168d1a98c3477c6798c6518c2059c6344c6d8af64272630c2dd05b608140ff8c9b18da18b416582c9019a06640d98bd918c200841859135140133ce16e82db004e479467982070402342468b8d0f059206640d988b30d8e1a8416e82db0592066416580cd1a36335c5008bee9a37099c2d24d178c5a343e0b38d1a9a13059c69b4cf3a3be32b468b8d931a2633cc0138d09116533ce16e82db0332095466981a1238e33ca684c4cd0d8e1b0438c868d061a475c2e385a70b4a15ec3158d090772343a8f2c02723be32b41078cff1a260c3c36386c10e321a34186859123ad0c3e459830f0332095466951e398e2083c67c51e18d821a348eb51df85ba0b7c17081f723bb12940b051db85ba0b7c6bf89b519f1364e16e82df19fe26d46c951d9805e01128eac2df05c213640b051cd85ba0b8428f803d032d472e88484f4a1ef1a2435f81469b5f0d4c6dc84131b5d333e6dc80d1188d270e25c82111385331e3488722998706a44594cbb80c2083466149c38ae2270a658c65b0c920ddc2b5811106e630845ff8c0506a6156c4c64cad85be0b84652c4ed02c132862518160937b00c44de4c5d89b60c52617c3e3064d2f7e019850f0669270e2e683cd0b2d26f636386a1008d26ee2bd85a08a670b7416f80790b0e07f226bc4d70621095616e82e121ed05f612a8c5d02fa14cc0a58bdf00420c44658453384aa449462e417d82fa095462e82dd05b614cc4dd81b5059126ee2998bdf185e0b7407f810705b632b407180cf138a0b7416f89ba8a6730bc12a8c5d05ba0b7c1638cad0a6626ee1118209199e32944dac57d03ed14ce12a8c5d17be30bc1638cad019e03fc08380e305b614cc4de42c785ba03fc08382db036a18c41634533985e0b7407f810705c232b465080e3136a26ec14589ab0a66074c4e14ca1819e2f7a4b2c28d155d05f612a8c5d224a05f466782df05ba45a4652825518ba0b8416d8cbb194206d4656820b04d62aa453a81d112c932ee12a81b118b92806017804682fb095462e84d5203e2f7c0d88ca1005e06d4656817d0332192432b804701aa331c315816d02e2169405585f082fb095462e84d5203e066416f82dd22d2329407f810705b61a6436a91cb195a06c46508bdf04d606040be8cbb068e331c07480d5137627240e982a10a6a14f450051cb84aa3174654c4d50d2b06d480f4255a39a329412a82011952099c34a51c98d3a1b0a34ad1cd194a09541078ccf040e472212ac25502e61a528e4ccad0c5a1692665d1c5028d32de26385a68d2b332c25e8cb71962009c34a91c58d8e1c64185502f8c561692163c0e5058d27164de89bb051e2712661c087205e1a5265bcccb04aa099c56180af0622330c26985cd199d09566548255196232dc56184c91996173c8e44cbf8046472a65bc4c90c92195c87a85ea84ab043407f84c3004e051c36386c10d521a3412a8c2f0162471404383d507a20f046678cc7197e15ec8ea85c7081617841d38ccb23ae32dc1938499089a16a28ebc4db210d475612a8c2f004e130c0a386c70d52471404383d5199e0f0465f857b027e169c263817484ab009c26181470d8a1bcc3638719015609528e9c3e32139095665486490cae330c12a8ccf0bda17445614255998632a412a8ac30baa332c26385a70af632fc1d9830ca3a315d4034839c84ab32a4324865705c2171c2f882550a0a473e53c81d31581473616e82df03ee07d482591690afa017c65f8c2f199e0f0c11280230982472e83c8146a39343d466751c78c5a0b228e2c2dd05be017c03081f5194942962bd90a4a38717ac05685e8a3830a843c851bf85aa17e435e51bd81fa041407151bba3762ac41478aaaa3770a541508af8a3730a3c04a85b303ca092c11a8791236f1bac38251b5a36a46dc5a3837d130946de1bf837912f946d64c38b4906f62daa8d9c9bf158a0a6c5555047804e411c18351af894a0c948d751b1827604e40e151af874a0fc2889c585222546b62d881e5049a08ca8d5ce811ef6089476c5147803642ec8a351a9804605028d3c1030855469621885f70cca046c88182ad0de1468e09482e8a343032c3078426a2c719948b1519f8256))) (q (ReplayFast.packedGroup 6 0x1e042ca4ac788d611a46304a5588d611b46ee83d70642363a4f7c46708d611a466e8a551bce27bc5d68ac718e2374c20983b91b520d146be4ac798b20f4c1e88ac693df11ac6f3842f08d210f44f78101021203946388dd307720eec563cd7d21ea37c252ac34b19ba0d346be8cb118b2119c235846908da370c63e85350a620d1c22d8da919da29545c380e11aa60aac5634ced88d611b41a98ce58646363a66ec46b169d335e2358469086210ec5c84cd388d611a45cb842f1761333e3a9871299630f541e08df118ee374a641cc991842354a63ec46708d62d746e1846b08da31f42358b5e98fb0de45a14727984a31f460c8c830e4e17540548bf0983706ec0ab472798fa30646418c95184a12ec3938c1a992b0ecc6388c12990731f460c8c2509762f5c01283cb061a1c4c3468c831856173460d4c8397ae309463e8c190796320c2e3802509760c34389868d1835320e5eb8025097630641e5830d0e261a3460d8bd7004a12ec60c83cb061a1c6c3558c190baa2fc45eb8c95010e320c5fb90770afa2fb4106816d17b9320e6418bd698fb309425d80ab17ae009463e830d0e261a3460d8ca18b8e42c264ac46b08d2017c031806118262fb42c383ae990713342d285a70c5615ec2be8c1f18262fb4069806304120222638c46b08d231c263ec3d5078230ac6098c778af64282638c07107513186181905c987718c4613c0e108b5300e601832917c130860da9124983712ec235846d23ae300c194901d17c11876332861c88af19e422b9196982b10c44f24c0f8c1e032c1414c09871a43ca602c12904ca415a5ffc139026e05d23ccc45f087616343cc8bf9a15e175a5f9c25b04892fbe89884f497d300ac0ab4be380ba01125ecc495073d29de0d68a7697a70e74005831a962b143c01781a3066a1ccc36488b2955b17341fe4aa78446033c81b4a7b8c06108a53bc21f019e40c40a44a75a21222ca4d5c03100891aee060842a858f17148c5417b8dbe1b3a0a9c027232505460b980b082830a6c2cc410d97f2054c5ec82c70282043407f802709862fa45e9820d00c205445f1817b17de08b40a386bf20421b8c0f684930ada15d40ac8c0f00562ffc05882dd05c20f8c1939097094600440cb417b82f60f441e583d5183630540f48c2682f70b1c5f4820d21cd0546030820d02f6050416e82df05c22a9c556815114f505ee030820d0986009c1e083d107960f546078c1b182a309c2bd817b17de07a62f2907482f7050411681470d7e4084371871d03da07a424a849302aa05640bd802b17fe0f8c19183a706a2104420f8337180905460bd84c3004e0bd4098815121ed14ce0348575073d054e0a98bf283cf06ec3c4415397b20b1c07f810717f22fa45e980e3004e130c1038b1502921afc36386c90d52018417a8533135630240f3826b02a62f8a0f3c2f5028204c416e82e114ea0544344802d1ab9054e0a0813105ba0b8416d81e7051a29dc0a981510d761a24284802d032d3026030808093570b7416d8a15142e0a344d54b158332068412a8be2962718ac551c4cd0b512a861478a16952b1c343c749b996262c5421989cc8e4f1dfc38c83068a670b7416f82db15422a8c14689b8858f14cc5ec8a95184e1c9c163816d17dd2c9e8108156858f0b7416d8b27036a0b1c1644b2797a608746bf8be302820b8416d8bf303760b9453b4a898d4e1c5c81e453383c614cc26184c123b514ce5938bf90e4e2f4c2998c0f004e2a22593ca95184d2a261128a89028d2a5616e82df13692a261e1806320f11c9e16e82df22d1165e0dd82e503bd13e62e7859682fb0f04186414182fa477c0a0430f8062104c19a414189f22a240a084bd152a1c9c67c830b0e361b24187472786921c9a54ac4f91512007c5f4472782fa1c9c0cc8ca109f22c9c393819b15111c9e27c817d0e4e13e4544817d152a007c8ef8be8952b050454a8a89097a22cc360868d0c912a5627c817d195a2a52593d1df19a52a568ef8cfe8e4f477c682464989b631a227ccc3b028247740be8cad0cb6044432482e105b60d241a283730ad613e45ff8c09180a32c42ad8353164e074454a44f9822230ec1a48345069a30843938a89028212f40be8cad05be0b848058139020e059c8ea81611166128c35f86c70d821c74350868d18c200fc00d84f9005e4764500805d1b0a365c667850f00e20cd46d7833289f3196c8ee86490ad605046728cd700ba156c27c4c6198760d241a68c210e4e05f416e82e1194206cc0cb802d008a011c02e8db901aa351a61dca8902fa30ec0cc8ca123c606a45444c3b8e4e31843938a89028212f4363871906161b0434686c70d4205f40a091d5151212f45fc8cdd02ce01140238d1f00ba358c1a58d7301a230ec0558d6d0baa13da634c55b09e931865448141097a04fc8ee817d18c20522393c72718434794544472798d22a240a084bd18421c9c364814298432a2400f802717f205f454491d5003e00046568349068a2ffc6048c21180931a654480270402083c0be81671a3e43d469b4c2186a60c620a0cc6918420502634d1dd02fa059c6998a890402344a610ca8923ba007c610414198d247745448141184247746388ced005e2a2400f8c69027e1afc363871d0d421c64022804700ba36fc1a48343069634ec6bc8da51bc60c3428784370669) (q (ReplayFast.packedGroup 6 0x11b426e84db196a0ca46ad444786b6003c00686470caa17a42238d611b0635c41e385cd08e611a45ce4473882631c46b544478caa003c32385e906b6003424984470b9e17340548d30888f008425d8473061a1c4c3468447210d1436235846d198a0ca46c54493801a124c26e84db0829124e0068de1004212ec239830d0e261a3484385d5015234e2239c3cf078a3782223c0210976119c234849309ba136c20a83cf061a2e745d18717086231f220ac46b08da33441948d9486b7003c1ad8021003e35dc26b8c9286b737b41ad800c872b191c32a8a8886b70d6c3c68d7686b70d6c6388dcf0ade143425c8da300620be423483bf061a1c4438d86a30d92125c287839519d6019464984150352296220ac469033214f40d98047184a2e7c1568d4e872b31c46e7846b08da10541968b7686b704bc0998c9319d6019626881b1203d003e0068c7718b243d41ad82f90062003c6e78d7709760084032844706161c4438d87130e3a1b243468473066a0e5424b850d89b60ebc6c64473899a1244284850f19d626e464988b309ea06640d685590a7e18b46a74447801a316487a800f18ee373c66e8415875e36341eb80ab1bb501960978133192626e4675400f86b600c4007841500ca0ee41d8839f815635c2032cc771ad6019425d802119060e7a20ac03118ee104c21b8d6b00ca12ec1ecc021073f011c189c6a30e360c2a007c35b006231dc00784131ad612ec010830d0e361a8c0328047019a035421c8d4d0c5a344a032c199029a0192033c5170a7d003e1ad803118ee003c6b584bb00420c34388871b0e3a1a8c19a850f07b233a402389b900cb06a4645400f86b60404084846900ca003c0748d3f01aa2792007c46908d62e44478846d16f2133401882f9184218b463a85a9003e12942be8cfd154e01a43a5800f062641846ad406588da11a45bc8467173213341ad80310b160404084845d0976008418687110e361c5c38e87430d461d941878aa7092a14341cf806500ce0f644f28447008603a43088665009a047c14386170b521e742be8bcb01ed0f6623384691732033406a8c99087e344c0cc862d029a06a4637435b98ee366c6d18d61097600841dc830d0e221d0c266834f06b614cc681857d0b5218b465880d51a890d6e1bb8da318ee366c1dc802109760c34388835b072f119c5a9435b98ee366c6d18415099a0bec5e7846b0202042422e846d086210cc65889ed172e24045bf80e9072e013c6108c8115a216a42d2857d1a06080469485e51b3e0f641eb84730d721ce41ad4cb18202042429e862d029a03a46a28c81035a26ba64cc46708d2320c5cc8a59087e14f45cf4c8388ce11a421e844114ca14f45dd4c5998ee0404084846918aa31140728c4d0826320c62c89e49907311462a8c77189a104c233846901aa30e46418b99087e18b45cf4c8398ee313462cc3b921ea30fa613c01f1165309625e801f02912a9e209853294ab15f44f7c06f03f526e60d8814c8d4b00ac26f83188d3f0de45b9469da142127418843af88d611b4191400d984a33e46d4800d075e379c87a8d7d18ee374c20983b913710ebe1d7869d18b218ac4f7869f0b4a2c4c252857b0afa374c68a8a550406179469a469f8d3a3164315801d08ce11a422d8cb1019a33b4045469d93de31c46e98b13094a02ac52a400d9be200346f3869d18e2374c55386a51a6a02b434f8ddc954f31c46e9834d1afa0efc5538c990982007c186801f098231c46e9856f08ce11a438d87170d921e040a48599035a18446138d52954f31c46e9856f19f236a4018846708d213441a68d7d004212fc1df830d0e361c5c35187810b32184422d80cd203e06640234a89815a1b0e2f590b08d4b086c10b8c828d3f11b423589ef07ae339234ecdf118b200743528dd30d3e1a9c38b869c8d3f018c34f801d08ce11a40418aa7019a354c318845a8d4b1a7c2358469060641741d48d1500be08441a68087151235f234fc3d5075d1a7681e83af869a35f2006cdf119f236a4018869d19de1a941d786c318b203441e980470d3e1a8c35086a70e361b1c041800d1a2d1b0e35283af19f236a46f8803108d21e346be84bf079e0c3438d86a3008e03546a981b318e2374c2098a588d4b00843c68d7c875f06646f8846b08d21a943c68d1f1ba601c41d7849d0d85347e67c8da9082637c46be8b15879e26e62348b508f1b133c18846a5833231643528d7d099e1b0e80f81a919311a961e980d10f1a40f468a871b158e1aac6e9806301051a7667c8da91be226e40cf813319f236a434e87150d4a1b0c68b8c5918422c5400f8c98937305dc2168df10c9e191c2338101021211a46a9828301d218cc06a8613137227dc13584131a2a2b1c6e94b1598e230846e98c990826130458a4d17803a034481e83d301161da46be82231932133c34a8d528d3b143c018869d0e5a0c3c6e98c7118b200748204cf999f2374c68b8c7118b1345e612846b08d20c0467c8dd320ba34542368515068a0d1c1a08d7d1bce00443c683af0af637c267cccf91849344e233846913da2e7c2198ba48a3f11a4236803d0a3e0d02682c62f08b533fe2be81fa99f311a423683430a2a0d141a38dc3068235f46f3802d007a00841dc8cef06121c6c3518be3034a068c6414ced8d4e014638b8308809f013c028868898fb) (ReplayFast.packedGroup 6 0x1ce404383288293052420ac6c70d520202194c4bd131a44240a3408789e2136426e84db20c22d144ce8087065214340548b32810f13c426c84dd09b641845a281eb082e021c3538b3308e6084c20a8d410afa2a9a5a2c4dd09b6021c65c8b8d0e7308640b38b328a1b021c278820104061ce2194c46b08da0ca2239c08709e2086c10e8738810f136c26e808708e602bc286473983d6105a353c3af02ce32e2239cab909b613742398739082911ce26d84dd09e20ed41e686a708e51ce626d84dd09e231dc23983b70d85021e26d84dd09e2021c361c14116251a9e638899c865334041948ca6810f043c080808700fa02c2239c46b08da33041948d88810f2d1456384db075e3624055873908e62e74031848d09e2021c353871716f2191c32a90f50d8511ce26d84dd07820f0c23990f508292e765ce8023082d2e7626e84db17130ebc0b18cb8968b137426d80ab0e722e2465c8b4500462e360b18416971313648304b4581562d125bcc30d08e52d1639c865509b6137432384f1075e32e46808163082e32ec85885eb18ee43d46c483c108e52cce235846d1a4a0ca46554b1598e23302589c46b08da300a57dc1eb02822f7220bc46b08da105a0f3c133033a079a553c4cd0c5a16a234fc1410d3e307a544c14121ea1c9a540c10f0caa403c054824494fb29f4100821319ed29f668e820719e127b65bc843b171127ae0138cca8e4f1c9c5fe499d82822f5a4c6c4bd18d124f6013830a927331346308c3283d707ac0a0869f8e4e0d345fe439583f20a120f5c14103d61c9c5fe8349181907ae0a08bd706ee134432c864f0c8e30840f58517036226e4319856b0a7d07ae6108377001a196432781130c8e11ac080810908d20a0c6388c1f17ce2fdc60981c50ad60bbc2ad81eb14aa2fb41ca8b3304d6074454041eb97ee193c323846708da18cc6158613177e1a7c5c64141801a11a4236800f0a3e05041a3851506860d141a0802d127a24e46318ceb19c230848a48cdb0e36035435181eb008d24f600686590c8e119c080810908d2008463a8d771ace15ac610805d0ab626744d180e9086624f249cc46908da14541a0802d068a0d0c1a3800d1272321c6de8d67184245246a5871b0d46279249cc345068e003449c898d229124e6080810918ea35dc6108d3f01d2069406a805d001a24e429a855b127927960d2899981aa011a4c6c71b0d4624060cf805d23b1111e2c88ba8865b14c41684141803e003425e800f08d211b40d485c90d8e1a8438c851506860d141a0830b005a2f8c6b3400f801e0cb4223814091e30334023453388ce11a461d4447869a007c00684bd18e217243638719088e0c2c2998d6a8f2f0c3438d86c90b93007c25e8cc28b33442c4594141801e0cb40a08021088e31c41a68d6b001a14ce1a58d670ab601741cac46b08d214ca0a0c00f065a119c234814105f206ac61d8c6e85f3066489241eb8356067c66d4141801e0cb41a6800d03d612e4638864f0226042447881411ac235ac63a847305f215bc6108d3f224a06c401f828319c204cc8e7826b0f2e33f20a0c395028244921cac00d097231c46458c81077e00c41a5830d0b92321a0a0c00d0972196432781130c8e04040848c2103620bbc0e282830b320e5418681410e361a8c1a5804500ba352a1cac58b18e20efc1e483951b991a961a986a48283003425c8c71061a1c6c38b86a30f0201140a0805d0ade0d2c6d94599806200bc6714141808a011c0a08599054e2bec0ea8a7c8b3305042cc829f0a7a2bf20a0c293028123c600784478c8e19641a5856a86270c3489a804683d7003c19688f1001a07ac22383131b5923c60cc81ab11e2142c0a68c6e91e3327c2e5cc211aad111e2e581eb869a31d46c18c2113720d6c2238d3f1626058c0b68ce119fa1a642b68cb51a4607fc135822d0dc607aa2e5c031001a12ec189834b1b920c2c2e4c05d226d0c4e25d8313088d16561d78c7a8a67264c4ce83931331142e070846708d23412238c5170329111e23384690c56116c0668047140200c467189b91901105e26e84db07bb317c1948c7a86b715f4589432d801e3114238834b18960d4c625800d0cb2191c236898c801f00340808109001e0d6c62a8c4501ca111c2998c5b18aa30fc080810901ca0fcc1968c5b18aa2c5461f432d8e720f3c25c8021061a1c5c3c0871b0d461c44345803105f22f14235845d08d2104c20b8c4d0606417461981350ae216542e485cb092e142c19687770e9e23c41ee83df00520c62478c46708d611b45c1843313bd1ce6235846d09ba136c6188329188116562b88467020216543088613086210e461c89fb008e06648c782d08a67316c62a8c3f079e003432384670caa11a462885e90b9a12565ce8ba3086627aa223c69d189a104c1a48c4b088e11c61d78c40888f11a4236835316890d6e007835b088e1254299839518e2191c32a84690bd21ce4238841307622e72238c4671bae0f1c5d18471069236ca39cc4691b9a104c5b3453386b6003c223849518e2003465085330b9a3734209846908da2d1439c83af1b151ce61a983491b6d14ce23384691bc2375c2098b6308d611a41fc8b5a892b00346d68533092a173c2e68d29015a367a299c6470caa470a24acdad18e2366c1dd8b56892712542488bd2888f02ac223447388d6)))) (q (q (ReplayFast.packedGroup 6 0x22ca660c0231165185e3ca86168d5f19943574b3383b2076c4ba496183b2076c4bd4959953e07344d341e192c207640ed81cf12b105ee599817b03c125be4b781d903b625ca65ec0bd018e0b3a5fcc0cb050928b632290d692f3163c5fc847c888f163c223496f930e075c59046b18dd21ac24b0c96f12f2072c4b04a2583ca2e7a392c6610b1e175a366ca25145a092c52041578d9a055a369c6d30e4a17ca65dc0af014a0fba5f9c12117e52d165a2894a86371c44345831a997309ec0ca4a25849a09445124cb59d4a41543ae4bf38ce6441c3ae4a0783ba2552502c5fd2069250e50281d5128525064a081d503a625224a0ca0703ba2502521c15b17e528360e88a0c946b163c1288f64945f28bc1508289146928be5178295148532c626e800789ea1dec3bf90210e32001c18545718ae201840f74caf97de0c2a655c36116f1329e08d8c82994712ec8994ca1a362451a64cc46322e913e625c84f888ef10bc23b49e5805e27920bec02502f9321e010830a8f3319843cc4c838862462263ec4c3208d2e2622091568f4f0fe43d346af852a1aba270c4e1171129de08d8a7698c712ec8644c5980420c3262accd719a530ee219905a984b0ae487e441b886e106a49ec4c312793036342905697e702645f94c0585364672601c2bb22392f9e08d910297c711348664be1889e43a23c4c1330f111da609787688ebb19cc3ae46c387121b0a5ecc07d03d52f4e2349014801f003c6664bcf85920b4405f8284979703840474bc980d6023a5e2c4bb004e051a5dfc5c522cd2ece27084e30cb92ea609291948f330fec3cc4b9f8b6208d25cec0c1084d03ee08180fb01c92e3604f91ae8a3314641a04b898a22131425a4b7989d20c925a2c1db03ba28da599c4dd02ad2c5658a820d044a3d4258acea3041e39ba589cb131eb6089473a4b13841e08347584a89a22607ea540c13905fe13b42ff4a77886611e2249c3f90925270e22f8463176508a60f28228917f3a8477e82251fdd1e5e2a784b48d87112419c86a9a2a6122407c80fd08521a9e326902486bb01341be854306b917ee0968687090d174e3408c048ae7049417643cd876e0f341e58d8318ee35aa23bc3f50c02448c23b44938cd6461a201c57103d90d5e112821118cd020e2788a89010601f4007810f0202059c058408984b202c2041c4f1151243d404184cd092631d425e8c771ad611cc031802317fa29dc69f862d01120d5c10c820d1a4633f42f2839d8afa168a1abc0232062051a044c46708d20334068845b1aed020e00781630106100c1ce8573097611cc0128063061a1c6c35586c906ae31bc5ee8215011115ce2788572810713c42b9849308060e7425d8473004a018c186871b0d561b241ab80828ae702ac4ce449382c6003a041c08308ce11a40668d0517ba03446494403897613c4201802709262fc40a084730f2d124e0b3800e8807003c057816318d502260678088873b12ec63b800f09e2304c0a0801d08e60c3438d86c90b92058c64543578432051a027c66b1bed00a60148c67043e33da014c20d041231ba007c4f1005211cc0078cb509e2270c25d830d16261c6c355846708d2020c066804f06ae116c664435786ae3344027862b1991013e1ab804f19a10d5e239800f196a12ec5898f1f044a088c62f8c21195d013e239800f196a13c44e184bb061a1c6c35187110e861c740278cc116262f8406884cd06ae32f428f8ca3140206640d1901f18bd0d5e2098bd9061d003e87a800f198a191c233846b0caa13c420782670bd5013e239800f198a13c434e8cb50976270c34e8cb508d611a4181905d194e119c2078c772142171c668856d04223c72007c4f1001e32d4353802982822f82007c00f010e13c425d89c3005207ac4ce8c5f025e2c5417b83d707660c34388868b0e86124c24b856f0aea33445408ca6805313c44e184bb001e2f2417b808708ce11ac22e846d08e60c34388871b0e2e1a2c3a186ab0f021d5c3548b130d8633041eb839d073622fc5a18b5d063615cc2fd804f0052020c20185d3016e046c07b86970eee1dac1ab847a8d8711ac234830320ba31dc3614b1388d611a403180611982318465346a989e2270c00784bb08e60c3438d86ab0e221a2c043846708d611a43548b5b16ba0c6c219800b01051aa627889c3001e12ec239830d0e2e1e041eb86a91981270e012802703d6317a39cc00106191aa6235846909e20c0c82e8c7118ee329c354899c8d87329c354c9c319a11a9e23983f30c8e195427890f50bd22d5c66885cd198914360c1919888e71e3423986a718ee143410f82190d5235ac69183b7015e35c2354cc7707960f441e08dcd1b9e35340f48d2c8a1b11cc01184bd19961a9c63b8473004612f43c6846708d635ac1db8d71028e1434360868d097a021c27b46a788e61e343538cb51b0608940b38d830c8e195427885eb19e6348a353c473097a1e3403e800f08ce11ac23483d5079642a46f0830320ba34641068d0f0a1b171c20744738f1a14342398c7507aa327a239c47307aa058c668450d8a1a31dc6458163198114363c683c118ea11ce0b18cb487bb11ac23683dc882f0af4319432980de023a007c3af171231ec25e83291b0e13c41a5834906862c4c6c68d5b001e00742e483d121c90ca627886c3075e32e40b18c7b0046) (q (ReplayFast.packedGroup 6 0x256a45ac78d069d1f7689e81c70aae363a20ac67f081a121a11bc08d05c242ec08a80bd21d5049e1c4918081770b8409384670176028c11b80bd00a6045211bc12708aa02ec05584850712121c33f86450c86197c22b85fb011a30242338aa1134e45b45218773046e36bc0a790050366070a11bc415046e22f220ac931116a07743ee4237882a215c46888ad118240c411b4daf8b4a02a4170903f038e03740b1917d10ad2a868d8801a8177115409380eb01ca030405e80bb1b5e410c243840d0812411c1628105069206cc0e081390b4a0ea400d88bd119e234455088c4a08f02f405f810508e220940e24daf824e11540728105017a02fc0758645038a06cc2384c658272072220acb7116aa2d7c1fb8414967f2c941448b06966710d41c98ff6882b2c845af8987158236bc5b94147804610540a3423792fa25c44b689891302262c23285430bf2093c11b4b2d899a319429f49a7895a127c29f4975894a141a4a6c94d165a07740eb8a5c929b25344ba4993934e075c537494d932607644a64b2d94722ccc5964a419482258459f5041a06e286451b82a114a540de81b8ab1054a2b1281bc29d05562c9240ec81d103e006a818c3f71b5d40562528324a01725fc5aa81dd1631128e24c84a30a7d2a8621a858d215528565178a151542288a7bccf79032903ce38487050dda1bd40798234a0070b0485f4083810600327f5c12b081a19fc036408b8a0a021633e856a800b022c00280849f0309942d34f79807203a23d3c42f0f4d2e362de8b8c9a07180c6814ea7857a426a5a7cb4f1d4e2db41fa8b609d4f2d3c1fd8ea6969f2d4c5ab83f9169d3da6488891f072623f2594c7a11cb60f2c1d98ea893a32cac4e8843316513c7e2218f1d8ec61c524f5c4c313d5166e25f802507aa166a36dc50f0db61e22786ce331dd6068c793459b8b360c2a769c4bf218d3b3e73d8e8b077e3a0a760cec107aa0f047c04ec19ede0f0c7b44eb78e520cca753c3f716b93a6e2078e7581360fc272cc02507aa3ffa03cc58700f139565b8824f15cd385e75383bf1d35384e2d882329bef0b9445640d78d66035a6f8c33906dd379e0c180bf05720a0a37ecbe70dfa43e26f1c0af090d3776266839c92f319ac4bc4ddb8206042c01f9016973f2e7c079c0f304e9374e2c683fb0876458a6e1c37b162d2a5654a87249b7f04ec09b81b68def1bdc6024159805605624e9c293052a274a06cc2ad01b136be2c78661023a09448e08a95230d2a5e20480b0950b2a1459681d1152d25764ae89749b533de42e68f7a99af3dd47f685cf1fd525764c981d312b914e629c84b4967705840ba407980f20eb254fd19f0b492a762618ccc952300ac66b4a8b8b1e16444cb4a87907e074445649a38fb2074c3de4977825601b24afc95f150e07744bb495f92be268a4adc95b23ce2a42543cb3b03a22a724adc98712e6074c4ad497b92f62a1c59f81d1153d2a1e8018a8a92f725ec4d3497783aa2a1a4afc95f03a625da4bdd00312f5369670981bb1c39367e14a89ca95232a440e88b209b370a4c57c4d05887e3412338c67105cd19b633682e69b2f15f40fc451b8a36065a6c7c4e906412736144829f05422732574c25115d1362e336867116e1362658d8b2307ee2c626c3c1bb1cb128d61508a349b0b046414f8d73223e035a6bfc8ad0fe60a7c42b4cef83ca456265dc325197520964128cee9a6b14c416448258c8a435c4128d7f0a9a34d26bfc64521ae20940e681cb12e535f615482af156929de37c8270940b117c5028a7681b317dc21c80b701b11ac618191a1124508a605a859100fe08a435880d6941b046c05a8a0d0dfa09c25a2c13b027204f48b84825904a2d1469b4d79871a01b26b9c119053e0b9a69bcd37146d2d1686f8b45149d336e1288cda9adb04641538791152a34fa6b1ca39141607444a640d981b21ad635a908a9abb2de41f84a0f941e2902671cce312ad345e2208d169aa702d414990709aa304e409e82409a9f118c20d85f71a971d6c3bc4d458882301414d80b5229535067bd8f8708fe3e223cbc5530f2d34fe330858d0bad20965a2854d149d04b6096918e902f0c0c17f8825058e205a5a2ca2d168920c619283e88ee70c0c17f83e884af095c8a7815b0ee520ae4188833096920a6414882b096934ee1088ece95072a0c0e58d3495072a0c0e68972941f25540e88a0e9a6f28240e8894a9a4b163c3358d249a6b2a0c0eb895a9a4b349423a4d3386ee11d2692c76f0eda1e2c3c285d70c6e422a68fcb7516b216445624d178c321ad406c4d158b262b0a687c5f904e5341689490949a0711448684cf98cd611f2050c0a1048d33ce335858f19d933be5168ce087bf02541ef4ced887e2f9c15691909627056c0ba49639d82067c7074941962625044b18f0c962b2c547808e5104223b2a30ec7850c3933ae6758dff0336385a675c1a9033e3ada4b1c211044a3b4a369c1cf03b6258a31fc6d317d108de16b85b30c7e08da674c449090533864b78ce099cb069c0d58e0899c333845274ce3887e0a9c65a4ce192de2d1251fc4290846031484b47878ce61e1c3ae4a0d8cde11f24a0cb131ca907860f0894112a6283451f4cdb853e32d266bc4df0639334e06580c307592c9e59386be999b009c8e24be989be2fa2665c119198b0a9c3c84cc3a392) (ReplayFast.packedGroup 6 0x117c1bb88f711f22e9438a86030f2e0e8c35dc44d08451aa607f846108be2e622c4c0ff08c2117c5cc80ff08ca117c5bd83770702101c07f838308be16241b682ff11ee1c522c4c64d0ca60e0420380ff070618ec31a845f11ee23e43cb83a308461aec2158589085a279c06581e31616301414d86f50f2a186a25bc3a30f2d0e0e231845f16ba03fe3b48409199a03fc224846108c62ebc2298b910b1a2ec207fc40916b6101c1bb86a906ee10241c18381199a11942318b7708ca118c5c2845d096e163407f8b868e2b0db481283e3063e041421586078c0e182c25a4407868e0e0c1c08ccd08ca118c38a8339080e2ab425b8b76955b119423184070e2a0ce45568b8506ee117c5c18381199a117407f8b870b1a2dda556c46308be11945c1876986ee3faa203c71506720e04666846508ba0ddc3b48aad1592101c07f8b7d1a2a2e3a564c46508be1c5419c8b46955b1da438a8339068e0e0c1c08ccd155a119420384b716f92ab6232845f096e2dea3b4c71508be119419c8409199a2dec39dc591159103fe86986790c0603fc2988d8e8e2b2d6c278c40909d3118422f8b62896f37941e783111af510165a88b690b1a2d9a1c3c4e30b7a12d21c1c4050e7e33341c184b7199a1c541c38ccc896f2fec6af8c970e661cac364871f18ba3564274873a8707101439f8ccd0972119422f8383096e442c18344b7999a1cfc202838317f613c46ac83471aea118422f84b71ad244c43a587470d921d8c22280d51a7a308439dc5c918e512de230846307c60c8c19c8b9087070d1c25b8d75077635a41e98c3d17f6119422f805d07061cec3458c5d1ab2474c2528c2e896f0f3c1ea80ab18a5101639f8ccd080a0d1c25b87691ade1e0e1e78dd88ed312e484d83c71ae9101625c846308be1da42e6909b17f6357c64b872f0eae101225bc73f199a12e425b8d6f182e017489447699ade305c2798d9c8eab034439787418eca111239fc381062112de666846508be1d0425b47158972119422f911d08ca118422f80030662441c39544f38042325c394830a870f12e46038021070e1c5418544f198ba1c8439f838788ca117c2ad805d070d0cde23284610066143c19b44e989720ddc2ad80af1a42173c27484f109e61dec37187551ad230bc1f184a509da0eac84e9097196633ec61e805f04222f423aac3c3223d13c626c8327185e2e8a274c0af1a4213c42748d690ade44c43a1878309f2085c6108d3c89d3118c22f8c2f07c613a45c9903117291c8e2ac84f28703133c1c044b788c6117c55643818e4612dc1c083471abd0e062688c73098a0e046bd4723896e1c8c2628d7a8e4712dc6668d7508ca118c22f87231ade17341e383fd0e831d5439f90f68e4735d4232846108c6117c3918d690ade0eec1cc91070e891c8e6ba87690e821c8c62e8b431ab11c8e5fd846108be1c8c3b2844501a231e461e474189a231cc6af838188ca118422f855b07021cec3a0871d0efe0cbc248898c8ed312746ba84d118e60f4c61e91d31ab2136c3b44c79893a474c6ac84db09a231cc3b4cc5d0d161dec4c644b7999a1da463c84d1096e119422f910b19112d6e230846316b5322649e8307079e32425a1c46108c60f8c5a1833916b52d0e2328463168531e63b48ccd093a12dc6e88def0042426c842830b0e221a2c38e8c5d192e13446448c7918fe323420f83e3074d37be6e88deea137118c22f83c90b9a0c1c66783fc9bdf13445ed4dd18ed2156c84d4c9788ca118488147698ed233325e8c22d08051da664b8def2136131464b893d0e361b243b48c57096e009c8428dd100e22f4449e87110e3a128424f846508c2117400d802d0662369c01d8037207d1da60ed8768a10b0efc8424c97898a134464b5085861a4214898c46108c615bc1cc512988ca117c1c18715060d2e8e6b4845f015602bc2058409187a34841e185cf1745447e0558c3c98bb11942318c5ca23b0c2c885c713220f1cf487b510380620cc287ec0d1088943ce230846300c60e6a3b0c71d0ec133366668dab21e61cec232845f0706017461450f78ab60e02879c46508c21c741988031185143a6038801a999b33341a28d809bdf119422f893d0e2a0e0a666cdef193a130c232845f127a426c389873d0706076c666509b88ca117c84d4def98520084232845f00ba0e0c39e81710e2645246f750e58aea07b2866c67b05d539ae26188b2950b102c54246db82661b6a3c3c1210f0d38862ce859f0f2d13ee28084fb0969258e4b181a903363882727ce4f044a083c73550c989da0c92863ca531432163c5284ec78b820fba727ce4f04223b1a850c54d205242840e14d1fa22607da5abcd1f1a2a2ae42c78b56a15f42bc48289370b2221aa857cd1511fe163c42d4d158b1a34522bfc5830afe1972854c5bd0cba160c1f850a180a6065284dc93d0e2a0e02809c6610bf243e480986188e2b1cfc38a508b871a15aa83cc5790aee197283bc5e320e9417626a85a89a6317dc21a861484e745ec13946f18cca10ec2c985f90de211d2697cd311a5e045282dc4c50a0d14e62db85b5096914a62948538a0ab097c3d2504784ce05d2821c5bb148540c6341856a9b5f19bc08f837f08f92a162dc83ee92bb2a144ae4d8f9766141a59fc515068102ee86d80ba8d0f1a1c5d449a7a3762cfa05dc0bb1812))) (q (q (ReplayFast.packedGroup 6 0x1714050448389063bd2463c1870f451be614a81e522d61be48ac477d894a12742834769841e08841128e688eb71d6c106821f1e811d6e74982071ced1d660ad81c68e9b16ec82a473f84c2468a203c681080d1c564e289cd13a62722375c03113311b1e1e78c588d8723c404746a785820bba349c46b222d1a263578ac28c4f0a6c84a4271816a09c223dd00d200a048c8c28f78883b11ec891841c84eb18dc13a46178d0a0baa305c37b17cd162616090cc8aa7126425285a88a9f0a541c045499d823b3a278c06921c912de27f8503096912a659f834e890b12a42508506890704fc7278f45041a3a72239c4bb097e3fea228cf6b1efa0f04742444d9f6e3fb41df8fe6883f107c7d4435f8276319217bc35f2125007600e80cf008d037e5e480df207d04be09782f70cb2191c1bb856b08ce11b48da412f9b7a307c1a48d7705ee003425d812f192607ac012830b0e220d0c6d18031089a058c664444d869235dc0978c9305ee07ac012844d05ea04c434483af0056363217bc12f02e2324a097c4851aee04bc1a28da2825f12146bb812f098243d46f6412f983e00c42428d77075e363417b801f08a204bc45986c709e21134349802b08e6120c25b8dec88e711cc264800c89e313240a044b7889a089465f44838d8e0ebc6c682f7096e1134349802b0906020a25bd12f028112162288a9c890705ac664445d9d6e24f2228c1a9183d113603180611a222b1c6e7441f9faa0efc7e74157805e107c247848d02ae05fa20fc8b3083e1afc24886d502fd107e59388b2870309340f285f90cc2163c1c0861687df098482643818dd61bd45cf436b887e046c8b14369886a180207fc43722ee1d6430040ed8eb61d32064c37701da03fc7f58a9e818b032406240ed88be11940768b4686cb3c74222431f8d160c5206dc0db0c3103b607f84cd06ee03b41b2831f01fe454c31385a886cb118422f8b6301fe1334076867906ca171c18f85a101fd0d96230837709d23fac5b3431f81da0c7c33c867f07010ce630c90ed0cd90c7e22f831f01fe15ec07686450c820ddc19c836486cf06d4639436586da0d9c812431f88c22d8a076c31f01da117c5a9431f81da11843618b5081db0ddc18f90d501da114c18f433f849e35b2076c0ff01da171c2d2431f81da171c07f85a508c2117c231831f175a03fc1bb844d08c2117c2318bad0c060ce451f857b0e2903b618f80ff0b1618ec230845d01ea03c431a846308be0d945d6890d1216270c1b589f115a601fc1b482871a2e2ed43018e210b3a167c31783ef147e31b419f8bc701d90fbe3018e210b3a167c317877d147e041c19f80ed81da19721b4c36508c60c7c22f836b13e22b4c03f89c308c22eb407f845d07de2f3461b8c6d083e029c1b4441f88c2117c2318bad15e2403c67a81e5161e032c307828086d316ec78d80990afa27bc06586a9209e0da408a440784ca0baa1f7c2ad053e2ed4598859d0b3e3e04175436b863e0d9422f846301fe11845d6812306d6107c2d4857908be118c1b2831f08c22f845d643838af62a8a1b5c0c117a61144636862d01cd0d96361831f08c2118c1bb8406863f0c7c230845f16c60d9407e8377081201b218fc3650222117407f836b20f2041422f837706721b0c5f1836d05fe0c7c1c085b90cba182c26688c709690e062d280fe86d70d94085865306d60fbc205865306ca042c1b583f101fe15ec1bb83691a361cea1b2c38306ee12dc1c0838309060f8c07f8377090a0d9438a844d0b491216205838089070ddc6f8438389e20e061c0846108be0ddc4bb8b6287030ddc25b841f01fe0ddc1c1857b0ca61dcc2a78553070212d220fc4cd01fd0e0e329848307da0d94353438188be1b0c46340ff86ee03fc1c1838119d20e0c1c084490e7e0ddc07f8383070215243208ccd08ca121407c8429083e2d022a4c3810d860e0a062c0c50035107e2a483c9078e0ed46ba841f1ad115266b783bf079e372c20f8dd88703119422f8b47070603fc1c08ccd08ba117c1bb858906061da41d188c716a61e5c49583e7063e181c25a833f06e2409454781110cba26142a481d516d5152622e845f0a9219f45b7858d16d924ae3cb836d06e60cfc0858ec709691da6231845f16b916261c1833908c6117c2c48383199a2ab45c9859315a51a9e081810b0d4e10aa2c4c38301fe0ddc24185890ca619341b291a707d916261bb83830b12042c25b458986ee03fc241838307da192c1b384b7867240921b3c10506ce10aa241c3eb07d2042c3298372880f3fac5d74405a1de0b9a1c1c4e901fe333423083770706120c33f867908090e0e27480ff06ee25dc2748453199a118433f840481ff118422f80ff080e118c5d68383199a2b542c8840b17710dbe1b6836f0ca6042c1f844078b1203fc203838108c6117c3b48ac906062d0c5ad8bb5125612da5adc589080e0ddc5ad844d0e752d6e07f8ac908c6117c1f18b5c9687118c22f8377204a0db408283e317c62ed2564c589080e03fc3b483770e2a117c2268b6e955b0ddc38a846308be11345da4769870603fc666846308be164c5698ccd0706163407f845f08162db239dc36d06de19348a247158846109432691508d53032c86e458981fe0e0c666845f08ca118c5c1840b0e762e2a1c1c0ff08ca117c5bd83830d52162407f84070702) (ReplayFast.packedGroup 6 0x22b40538201196a10bc41041818962127c2d480bb030221ac42d8863106a10ec6028bcc8303060405488e68daf12c400c849f011e1b5c2d488e68daf006404788e70c5a0c3a0c0c4b100320bf41808181043608047ab8fe31f9207ec49e826904f21c444988f2e830312c400c82fd06021b5c7b581fb127a09a413c87110daa060236bcf39041e3e1a0c0cf7103023c8a187c03305fa0c3c54e8f908d3314f4413430f8066215c109821f153a0bf47b580a91d31029e18083031eaa3d4c2098f48806700cc0538eeb05fe3bdc1818f0306023be417e8ef31c120c3c36b8edb091f0b948d188ac861f1a64351871d0e360c2c247803106660c3c60146d786023be4018801d0152394a053ceeb05fa3bcc0128e530152029c76d82e91bed00ce0198ebd0366207a019c3011df212c400c80330a1e1b5c36c817f030209a40fd8a86980b00645e54a878372129c0dd8eb502c21a5c54387c28daf0c0477c850f00660bfc77b83031e061b5c19a83330826300e1a98f0706963bea5c5c82f03ba0754059881082af007c0ab4b2983ae1f0a593c0b3107d223642b88ad150e35fc150828911a2300c4464a25850e0b9445689378d020baa498c6d50301239e41a88bc914b19fc871489984960944439874d119d225631785a8910b3dc41728f9690b30bf418083031f5e0efc7ed483b8c9619042f6415989be056241ac2fd0606396c7e4880b9d5a0f047fa47fd849e092c56147f5910e0b1c48b44a98d76005417e845909511fb61f98b288fc70e2c3b4c2ff06022eba392c09b19c91ab63f6880f0a9e1fa2343c2590d2e09e4174412d983e319440740b3915a04b405986ad21be1c943e1876910ce04942169069231e21ac56185b10d0e076c40a46878cc62f4442c854308ca4404343885310c646fc3b590648ed3322409284b1045600640fc876920d2463c41a88330a9e20643cfc2b510751da622c8455024a1f0c22781db126a249c48f88fd0556463c08f85f71ba624c23adc7690eb51c9613087c321be20245e887f506fa1f942168725101e18c4866472585e22014181812920ae463c174864310160a1c1268d2507e60fe483f87fc8d5b02cc45687c30d5a1c941308cb08e4b12c400c87e902520964606872522021e3e0fd86968e4b20240ed87e28d5b19ec83487e902522e2a305c125231d02ce456812d185e323488087c317a2182c02688eb1122174c05988590a9e239a305cc8d22021f0c216860b0167045c25880190ba607ec0598697110a221c428886f0cc217e414d8be110f11a5e094825901322c9c12140b380320c0418180b3016e02d444e886f0856096404c90388c172f4434b910106020c0c30580b3016e02d444e842b0c82435a34bc2ff0606117c231846511c223642048be28c17440408b8bd118f21dd43c785d30d2e024404a86ad19d2174c67a829b0e4a0e0442c860b10c51c96494860b11cd1ab617f83031152214c4528899049a16c439283f307d51a5e16b869701ee1ab437786fb0f3e22a442982ad20e222523cfc79f10d624dc1268a248f3f1e7c60281e5158619843134c7985ae440408b8bd10d72024404a8c7899eb174c04a809120d60a1c672885f11320e044894ce585fe0c0c20483ea98f333a463c82ff0606436c86b8ce5121933a617f8303122e339486b4c7985fe0c0c86f90d718f2190c1f8885f0d5e2262672c64307e133361808303111a1aa44624c2f985e22b2664c67b2055331680188ac992321fc163890c8f6f1edc16387ce825b22b4648812c997f32fc494866f126132fe334866b124d32c609282e9024a303424f84ad057e14fa649c12505864262648cc8920d2323624f84ad21be14fa644c2bf0e7d04b609688ac98cb31944964c7986f60dfc4724c6d8fd20b1c3fe42ef8c820bba632c433124530de7858ed1040a3b72096c12d21be127c2568c36825b319412b82fd0602440429e834f0a6a0ddc4418809114624d4433854f0d5e24c4096892698cb2f442ac82fd06020d3c86d838e986f14fc617c67b21ad307e60f8439087e246a60fc805086220025f3cbe7088210fc47c4be78ff210ec4024be381360faa3b9c5b90ee52f8603f85931a2d2f4e09584148d770c0418186030d752f462ab82ff0602015c1ba4bcd85fa0c0c5e3cff31f8a0efc7fc4baf8a960db25d6c0c122c12e8e47e81db10412e7e02b9026907720ec8604b9590f20b1c4774b9184be449a5c7cce51dd5273609191848e2b0a9c38a49658e2a27344b24b8b84b2415a5c2c28f1ba52e0e89e915f064509ce2fc827296fb2df4110875a96fb2df472b820b1c912df610482231da91546266855096f70ae48614b6784b208fa5aed03f01c92d6e204848a96870a3c84a440d881a19fc0b685f0967f10fc08d90668907393c241461d887e3314153861d0e0d144628885130cb926662a6899896633ab4729820f1ce52c9e32190568aa3154425a851703892c3e33a85f095e303f432281c495a716742cf84b495930afc8444a4186fe1aba503c45505a1264e091823701612586520899312c2281a556c64d03852a7e317905c947f44242e4492b8a2e24aa463c4ab118d274e012830a9393412478949c5897632c24e1c4bb09ba32ba4ccc6770ad524ae2388191006a071a485c7a9208923c604d85b908160fb22e2c11f19f1001683980048143)) (q (ReplayFast.packedGroup 6 0x13c85382cb059e0b8c0598261102a0bc40b08d871091013e066883680971aec025804f071a11cc3e588fd1746077466244738096013c4628473119e11dc1c684370e4a17f423082d5119a230433485430b5e352c3004477809602ec3f944739172013c1c4804a809f013c0254091919e0bfc181809087bf38e44158e3c809f0bf41808453069d012e29888cf05fe0c041818cbf009623f4493891f0f4e10bc48882c711060f7c2a08473016622b4425867b0a8e23941ba87db01fa09843538c93105e219c027880888e706941278cb5051614f441743df85fe0c0c3d38911058e220c2d885fd08be10bc16a81a50602281435e88090ed611d41bb836f0951012e65f804b11ea246c0d283df1002046c21e8b370eda41646a9886087bf11cc0ec86988097012c46441e787260f7a025ccbf00961f0a048c5af0b622e52025c0b90bfa118416a88cf034a047c1bf8daf0ed6012c2d784770121012e02588ce81231af42a185450db62352025c46103ce06946d787750ed6047c17f8303109a214435e85ad07e2024435c804b009a1b62428c5430a8a1b6636c8bd109f121360d28daf0ed616c435e8545107e077405948458a86151c42548378032023a419c12301c520ae1df8e3e8553076c404404f834a010466d82a9039a02cc0278846905314f42988b8a904320840e6883e9043075c059481f84b2205240bc2a104a21d7240ac4b100322052228c30106061af48df85f708a1205634b906f2345204618083030bf217dc42986a910c104c617f83030b5e16c409847f586020c0c35e91bf0bee20e4354884685b312c424f84ad094e20ac16c882e8f6f0bfc18185af0b6232423c0c46308c224223b9c2fd06020d3a38ac29b21711b6617f830310ee0b1c46c46d585fe0c0c3db42d990220b642a287770b5e16c440b46c38d5222a2249c66b034a0bfc18185d7092616c43fa44f985fe0c0c41b82c7108906b617f83030b5e16c463641a587e606b40d24473a0d222b20d2c47307e6069427c88a5119113e646086d5119d123e09180e30207040c05841a5834a0fcc24786c3035a13e2361c3f507f223fa27cc8ef07f6244a247c1a507e61dcc239c48f1181069646488bd0e2a1b0c1fb88cf019a069436c845311a211cc27c46d98962006417e830317962a7c3f641a5834a1b644644473850e0a9c239475f85a60b6405988488db31b0c247c3f51179114648d86a9113d106e2a1854511c22f44424424183ba075405988ad0ba621320d2c6c3034a078c231845308aa112446888bd0fe6231420d83f7016e1d7c4678f1b1fd621cc1c482d7012a1f0c45c8117009a1ae20f3c1dd03aa09020d2c4511182079c0d287150962127c1818781102a1b6424788bd07920ecc2d48f9c8f031e041fa84590ff11e0622c88048db31b643c083f507ee24a23c0c6d90f0223fa40ac92d07ea241236cc407115a0a8443183f50db11e061fc88f88e2b11543f946d9880e22b4150885a83cf079c36186d587ee22f2361c45111810906059884483cf11440d286c303ce244c47780cd09f2090423944f980320bf427c86d5011e3a32120c2a708a6245a0f3c6c3034a1b640f3824111591b6e5e8884284830a9c22988d083cf0334258801920da1b6c04781e704b207e20f3c1e7043e090236dc40715851b660d280cd091e22f436ac01906061b52361c0cd08a2069400c830311821b0c24788bd0dab13e41d9808f1d1d1b0e36188ff080e22b414f885a8d870fd44948407115a0a7c43144f985fa0c0c1db83cb1f1d123e17e82ff06063e3c1eb8f8a88e7101c456445187e606b2187c54511c906960d288bc85e717dc333861884830bfc1818ecd07ae3b220f3c2ff060639c41eb8e6c835b0bfc1818be2834b006417e8303034a2f2c3f641a58962127c44a41a1803a06940d681a11c390696019801d1c12069475e417d82121972098c851058e217a023c5bb048100ce00e8199093e407a00ec2fd006600740b8816d1f8e3dac0238fc90bde173c4198ac3042e06d47c84047806632a417e801d006605b47b584b11f220c3c1728130803b007418080471f2e00cc258849f095a129c0b8816d1fc23dc40da8ca91fc617bc2e7882a808f007401984b106020a1c0238fe302da3dc44428a25026322b4866907a808f0074247802110b212fc186801d10b20c0c1808fdb0ade00cc38b878102da3dc410b84f902e23f8200ec01d08e600cc247849f05fe407c0b8816d02c606d40d88047190e1c4438986d50d1a04c43c48457139104c67958f2d1e46364c797404785e60bfc1818fa31f363e547d08f171e4e15bc26d81bb0db5007600e8473091e00c40108019190e1c6c35186c2803b00cc24f901f0362058c0b68ca908e6123c01084b105fa0c0c098801d18b2114451285a6803b00c4388871b0daa1a8c023801d1cba079c73141318062008417982ff06063e6c7ca8e911e2e05f40318131216911ce01984b1097605c40b684731f0a32a47d08a2505ca22b486691728daf02fc13e430f85fa0c3a247c03302c605b440f87c310ae1b5c8d1888d091d1b5e42b816302da06bc7148da511322c9a247cf5f234622644564457850e123a187ca251f21060638a8964814f174c4564033861e0a1c01984b10032127c25684a706021b5c0c08457057a0b141618d0308b207ec40a8829104e) (ReplayFast.packedGroup 6 0xa1c15582ed0d0a207c16c4081a15e11bc45e800b0962127c2d0804b119e069417f8301060622a43548923085e05e43b7878b092621ac1268251110e22b4163873f122e0ad41c9845b1fed010e45e88cf008616340fd88ea8087010c0408bd103fa21243f187d703aa249a0fec081117a002c02588cf034a19ac0fd843b02f21db43c28d31199907ee5e8884f0fc61f840ea8934825b012c451883903aa1eea040c043117a002c02588cf034a0c0418188eb1122238433086a9087605e446e876d0f0a34c2021c043071222e2021c725117a002c258849f0b42012c467830311a20a3c2c68fe8801722f4040830f0086002c02581fb08b5020618c8043001607f41bb84b1093e168402582ff06020c0c7e983530102116c354889f11221da41ef4081919e234433082ff063212c424f85a106063f4c0fe83531baa002c1bb804b06021c9466688b90fe623041b685af0a82353a021d0af001612c424f85a106aa020418180431fed02060258301060604b45f386c280870ddc1c081fd0962127c2d0808106a60d540d283b9179a0bfc18083030086103a1aac4b1093e168402583030e4a0c644688ccd1666230218cc369119d020617f830301020f3c1df8fd081030bfc1818fd307723f5a021c36f1171002e1f090af070207f4258849f0b420d54208802500fa0bfc1818fd306a606947fa80cd093e12b417e80af0a92390c018800b1e0a017422b80431f3a1a6c0da873d0a7e15641c2400b804a0d4c49e845d04321c4438d84910d161aac18c800b01011046258849f0b420c0c1aa81a51fea02ac7544355889e11540fe84b1093e1684467835508260e4c208435588aa0bfc1a98d9106aa246c1bd87d286ab0d5420c839311a203243308d310f2a1af42d887b706f61b521c0c38107c2113c85784b1093e168417e83031f860e041f0830106ee0bfc7d6841307261154208c4110fc622e2208c8b906ee0bfc180830306de1f3c208890c88270ddc17f83010606237422a87e306de246c3e9841186fe3da21f0c3770ee50e060fe83770962127c2d088cf05fa0bfc180830307020f8420884130b1a203c35884371f823eac1c98353122e0dbc475441385fa0c0c7e58fc30826200422086b0882312c424f85a10096233c17e88a9113a163421a8fca87c312c424f85a10096233c17e82ff06020c0c354873b115222442c68fac870312c424f85a1119e0bf4181838106d23f0a1c0c3770962127c2d0804b05fa0bfc180830307023eb4187845b0d52224444f87e307bf1eec1bf88a2861f012c18743818096233c18083030b1a22a4354892308b60e4c1c041fd8962127c2d082fd060207f48578fb283fb12c424f85a1060242bc0fe83031fbe0ee40cb83c11d3e03847cc81a51fc602b422b8f7283fb233c0fe83698b1a23420fec1fd0962127c2d0804b06020c0c7ef83b9032e116c187c725051f23041c98ccc83fb012c0fdc4111999065e17e830106063ec47ee83bf1fc905e6335847481df06941808fd91fca11fc7f140b9896200640fc8ea681230bf418183de809f2d0c82f8ea48097012c05d8090809711cc467804f0ff21634258849f00961684134801905fa0c0c04781fb0fca0a5435690a70d2e0b2a048c473009e012c13488cf0962006404888050ff20a3c45681fb0fca1a5c356409188e602445d680b911f2246c21a80ee817302445d68473119e02e447a843102f221e42a7885a81732eb446784730cc217e4258849f0096168413481a50032005425682fd0602163421d828f02f202cc0fe81971eb23cc413586190f3a0d3c3b88d32812322f4216844f0122233c23982ff060603bc05c85ad1ce902e614780b3089e10b418780b9108e151c2a288dd0fc6247a187c45f0b1a19842fc82d50d7a1e5430a40b9851e22b4059858d085a19842fc81a505fe0c04181854101720c3c1b7837506ee042c23a83f10ede1db4321878b0f0a34fc30c8249050e15ca187c845061e210205cc0b9051e22b4092842d0bf21f8c1b48287221d0da62c68661034a374c30c811f0f3a1dc43818475219e0d543e3428f8bf204845c240ef88e6233c0bc887f0a9e218a048c17908e6233c0d2809101de24343db891b10fe09de0f380ed06d103be23988cf02f20244253887b0a9e217a048c781119e11cc33085f905aa069404888f911ea23bc43c841b01722354077870b0eee151c42180b3051e11da0bcc8cf08e619842fc82d5034a0bfc18182c70f0205e404888f911ea23bc05c841b11aa03bc37d870b0eee151c42180b3051e1d7413b824902ee44fa077c7710e9e1c0c23c8475219e03bc1a983e0883706945e887e310861f2c47e8daf0a8a40d20bcc2ff06060b1c3c088cf08e619842fc84b1093e012c2d082d5060216340bc890d0f6e246c1b483930e063f7c7e9877706b2106c47087e3124d05e623988cf0b1a0bfc18182c7045619842fc84a7121202e425482991ba61864090879501661bd40bc84f889530694207801c894f11cc46787a7094e0a5443044a78f4e17e46e9811f0fa511de127875c88e7012c46843818e4a245a027c04b11a2013c22088bc809f0a6c46786610bf2012c13481a5096200640278091215e07ec42d861907021e6c43c878b0bae094434b88ac809f12c424f804b0b4217e4467829b0b1a404c0d2836b019a09a417e84a70606))))) (q (q (q (ReplayFast.packedGroup 6 0x222213bc26f2222072a137c1cb01ee41a4137427581ee41a40e5426f845e004c0dc826f05123422137c22f027a04ec07b90b3002607443dc422f827a04ec07b90b311122154148822e8463074400941cb81ee42fc0e580131b7e09bc40d41cb839604f409d80f72166004c0e687b88397004c0e587ab03aa201c29880f683970a5c11a40f781ee08d411840f7839608c40cc873f027a04ec15282af01ee1b5c3f741cb8462004c39f81cb116d08c66df8231002609be0e887ae808f0974023426d81923522118c73f045f36fc40d41e7816a2f82076c13d02722d9a024c09b1509004e41e80ed0026012413a838e809320f4118804903ce09b41bd82750fb10126118883d04de04f409c813b23623ff40e086530a82191432687d9009204145a2828521ae19bc3de822f03b21eba117c7bd02421ee43da845f04ee08bc14787df0f66092c3c3843b0f910a3e16287b30f56092c3c3843d0f9108be16b813d027204ec79f8f25045e3c5213bc2871b7d09be41e826f115628b48d8426f907a077413a88ca84db03b409c813b1ffa238a118c013107a09d449291b10faa19140ee90d7115d08be136826f045e08c48044275827204ec7fe41e7802620f4076827503ce1f5213ac013107a03b41bf837d11bd09067658ed9040639420f3c3790f8903fe07f8919100610dc47b40ff81fe1ffc21787f681ff10cc21e88f281ef206c45b8299111103b602b855706bd004e05d883d236204ec09c81c101fa0414326864522be12cc00b8013095e03b41a08449084e121c204909681db1f0441e91b10c8a04ec09c81c101fa03fc3268105090e0fcc2148653168a04f414280f70fe221c42d988c31176222c0f3843701da180207bc83d236204e48af813b1ffa070402480fd0ca62d1432280ff0c9a041408584870966005c21483ad04ea0fcc09e82850a82235c47687fb121e241c21b80f70a7a076c41140ff907a46c409c915f02763ff40e0804901fa194c5a2813d020a1934142810b0c8a15042598017085a09041f9847f21a611241d6827501fe03dc3ef87b50f721f443e482770f9903fe474887511a6235c447827711b503de14780f70fce1fac3ff87f704ee203207bc0f7113621b444988a1114e0b5c2d986631a9d03de09b84a1095e04ec29f81b7050e03dc440891d126609dc47d40f7822e03dc481892101fe21a207bc0b505aa045c23285f90cc6189c3ce87950e6e03dc35e83db06b909de2d98276851f23b448a88970ff6243c48385f70536198c05a811717c2217213ac6531ab909061a5806c846b04dc09d81fb03fb38040cf8eb883f7066c0d48e18839f10e417941ad84ea08d20d2c27d01f20bbc13f41a1817e0b2407541978abe159c83c419396de275c21c8b6282f3137425e84f6826316dc277412d9cb61e843f6880a81df002c304860d09f502e61e483b51f8102ce1e383c507623f0a053c437088210f45dd40918016042c02a90e9016102061ba838e809704ac2298414808707945064019887a354a00ac0830bd5002e00585c7003200543e180430482075c46685351039010e053800a806719f428285ea803b16ec122400b8086069417f83030066020400e840f058e002c025853d01722062040c8210f8500ce01987ad001620a43d6800b0a620aa2019c043001602042078531034a00740198b29016500ce00a81a5003a0664019800b095a04b40c981a11e1a0adc3d8408181020d2c0778081008612c417f830106060dbc8da81311a36006400a88bd0f8620740208090826314f400540ef8a62002a040c00b0ee614c4021838f17a21f0c46681d5107d010e392804300960a3c45e40438016012c00c80150606114c45e8ccd0f8602ec29e87f3103a10dc0208e40801723440fd88cf0086119433085f7034a12c424f85a1001622f42c68081086a06b4698879503fa03bc1ac86bd0b6204c40bc8ff9039e21ca0bcc8cf0086119433085f7034a12c424f85a1001622f42c68081086a06b4698879503fa03bc1ac86bd0b6216bc098834b1fda073c392887a810322f4467858d0cc202040218465001612c424f85a100960bfc1808303113e1d7c3db86a9123610d469881790f2a11441ac819706963f62098c1fb0bee04c20fdc04b199904c60fd81a50962127c2d0800b117a233c2c681ad01de010c0fe83590cc2119430c879502621af20d6cddf1bd211fc6e24131917a002c258849f0b42233c0d2801905fa0c0c05d8131011e06b441a90ab00fe11fc75141fd834a0bf417f8303083e3f5c23f8fcc83f722f4467858d0cc202040218465009606941808303113e1d7c3db86a9123617dc30c879b0f2a1e2c2288d3f0a8e2124059825110c5073e0e7828703f6448445641fb85420a9c05d87e4839f0bfc18182c7081d05e67eb834b1f9902060e781a5119e002c45e8081087605e43b68785215e19ac4088614839f0694467800b117a020421d81790eea1c343b7878b215e012c258801906020c0c40b88ad039e07e40fd886f0d5221f48d2879f0fd107ee2d8824d1a7d073e0d288cf001622f4040843b02f21dd43868817115a12c400c83010606073c354878e839f0694467800b117a020421d81790eea1c3440b88ad01661db43c287710ed642bc335804308ca07ec31b86390c7a17dc3fa825921be205448f81cf104d07ee12c81290c32) (q (ReplayFast.packedGroup 6 0xb0c0198531033225320e9cc190352323a00ac01508ce2b3423380150bfe091c59582b51616074c5d2846b08ce2e4c2348b990c8e040482b82490df20964576424788ce005401981d71321074e23380150bfe00cc1618b2b0a6207645d0401598e217fc03e801503a2050460983bb0c5a30aa0e8c5ff03a20ec41dd83b903a613246c1823b8bc242c20e9c62d1bc1074663885ff03a237341e3862d1bad074663881d321610056638807d0066066423380150b6e2b6460981410ae634b40e88c71029a14a4645857d0402342a0e9c5e103a313246eb83cf1ad5005663885ff00fa00cc0cc846708d210d456a8593002a0ad40e9823b04c607420e9cc7103a6091c6eb83b90992360a123cc71085a05342d28a550bc2428c1008d0b076234320e9c07d17b205045ee8c2b040229545f6401588d2119c21a8ad5123217fc01981990226043c32381090caa0b2459a81d30492092c1288af31772090c122827903e2053c20f803f067a127c00a41d388d2119c21a8ad50b2631c403e823b03a2074c1d8854683a701f40568c1904be37820e8c113021e04040848d2d17e234e41d881410bc234ba019c033085a040408480e48067074c01985ff021e119c32a807d18e2074416282c30bae287c51e8c130282091c696824b14560afe0b58244848f119c2358a63048e29ac2f185e71bae0f1c6e6424787ee16ba0e8cc710bfe01f401981d1086a074c2338a6d0b6e2b6415f8c130282091c69685738ae616be0568dcc8ae711ac2338bb507ee0f1c5e085e31bad091e2338b3d0caa092c1288af71782290c282895e83a3074c01985ff085a119c08081090caa11a4532916d057e0b140728ad5166a091c1258af314862a640e8899a848f11a42338ad51776164c638807d0476091c1d88d2d0a8f304c6eb825f8bc60502123c07d0226043c0808109048e2fc46978d390bc20502123c46908ce2b54588825f015a45a457981e51a1908ee233846b08d240042d28d39015a37820e9c0330bfe11a421d842f0476091c0e9854714d20afc59c4547858a0b0c51d424788d611a45d882c514c108ee56b82c51439074e019842f0bfe074c16284691495074e01983f5085e10ec2ff828708d2165c5f982490ae6074c1258af483a711a432c86552282074454d403388d200cc5a840f382420fe42d784b0806717fc143842d021e119c2358101021219542a3860103a6297c5cb916d057e03945868ad1165e17f4090867301e62bbc11d824904a2090c5d58a55148600cc4ae423b965e11ac5cb8ad10ce617f409080f315de043c32a875d0e0a1bd482981e30486091c78d823b07f22eaa0e9c5ff058a0a1c1618a3908d6295c50d84670a8e180433982bd146617f409080f31452196432a86070a6229740e991411415181e2358a57143619cc2fe812101e6096c514460194b60b145d2454788620e5a11dc07d029e08ec2a3808317b205045ee8c2b041e2fb22a3c16f015a323c2a385e30b4917fe2168101021203a22ebc46708d611a45318a650726296a2dbc46708d611a45da8bbb07262e922cbc46d0b2e10bc2188b7f06f6265a2cbc46908da15cc1bd89ec8ae7263c21d89a081e716cc12581e501e60b9a265d01f09962f622a3c5471bc1154661a899d0bce31422a4c10102120394393807d0281151e1078d0c8a8b34341068c8e8a83375c1128c8a86af0d5c62d8c2d041e30ca1abc3571a32083464f44b78a4614bc1ed409f896e027c1f54539898e178c1ce40ed802614e40e881d501da219486f88548a731ecc076c7c101da437c00981d1115508c609e813904b608fa0e6c2251ccd03b63e081cd002608c40ea80ed1101073629c80f7002608c40ea81cd125e20b416082b31266153c45045398ba608c2294c4c70b51147655d8abf07ea2ae227dc4c50a7d13e677782111d89138608f8dd283cf17e40f3441d816e046c20e44b787d22efc2de81f8896b139c09c84c70bba40b483c851d07b512c61288a952381002e0058992895f002c2a844ad80162b4a254c00b118d129e00590e8893f002c25b4493801614a223cc00b0c0d0e1e0058386818b002c062447780162a8223ac00b223511ce0058538846f002c11b445d8016438222bc00b1bb51156005879688a3002c270444f8016328220fc00b21d5106e00590bc8833002c3d144158016418a209c00b0bfd1046005901887c3002c80b43df8016406a00dc00b00350f6e00584b4835b1c2438286ed0dea06b21d6c6d312b10e061c0819b1c350e0675d819f1c0d0dbe2c9843b0c310db6321806c86d319342b5417d820e05f2027c667009d09be08d826e839f0a9c0e740198236006205cc3c701710606171818086bf0aec8824359850e2df21aac1290d0d0c660108308861f009c73543038a9a1d62180c4bf0d8d03260648c4885ff03246b242fd81923702179c0c91b750bbe0648d0685db032469542d98192339a163c0c919090ade0648c0a855303246cc4297819236c2147c0c91b8d09de0648db484eb002c0dc8013217508a6126822884df199468242358cca33b2117c19d0b2d072e16b8c9881ef03dc2988dbf045e072c416422f845e08d2118c013046207440ea88b08463268c00941cb839603dc009906903a6206a117c26f046208bc14582890a6a204a117c275045d08c609e813b01ee42cc3dc82770462) (ReplayFast.packedGroup 6 0x540978131001a12f4043862f073a171c51f84f6831700a40078015025e07a4098800d010612f4043862f0a1631dc07f907509a60ebc2e385a909ee15f43bd8d0b1a1a076434581d082f304fc0568029002a04bc00781e918ee05e46e683c103a631f20bcc3050262020c00684bd010e02b40118029002a04bc31783cd061a31f4389868d02f213d42e385591bba00a407f8bed03463354089c4cd022502b60148015025e18bc285800f01fe267429c8c328053062c0568065002a04bc31581eb076200a20f5c0150d3d06be1ce85c709ed062e0568131801e178c00a902f025d02b60328015025e04c40c58c9f1aae087c0568de1034e06bc1a68d82835f0ecc63e40ad98b602b4007418b831601946378225026630e20c5c0650442088c61681338152003a098c065021e322c6eb82211a99043e1c88c7718e2029a032c16d001f03fc007864f021e042432a8cf1031634e40988d1d0442088c6358c3503d60594122916900ca0a0a098c00f002a04bc0c58d39026231ac1128533186904c60b8800f08d211ac07f8cf118c234b40c58d390ade0bec00a812f001a021c25c8131040e31ac0f583c317e206bc66c8133068e06d469490230a1e348c24b871118b106be3238101035e09e482b82c8840f003c0c58d39044a05045f8418b801e03fc6788015025e043c32a818b0106053c122900f040e0b0c31783b0840f003c07f8cf10afa1954087818b0106053c12281f7027a135480f8ca90cb211ac32a846d040e0f6c19184ee8317043c080818b047602c2103c64f021244aa0c5c00f01fe33c40878655057e403a07fc00f01fe082c10482070316091c635835782e207aa0c5cc5b193e062c5ec424795f6178c8588afb02de2bec2f18033191d03fe0f1800f01fe091c68e816d0051091e07f8247001e084469c820d195231aa123c0ff041a01f40f18015025e05cc0b6835703d231dc041854519160edc1238594867b033422d40ff83c6003c07f83bd186a0cf41ab8015025e41dc4ce433d82de26720c5cd3902de327a098c0150c6204ba07fc00f1a3a04c407f8c6f02de07aa098c00f1a3a005409781310bc640ba098c14117ed003e19e8171067a04c40b1800e82630cf40f5821d026208542e54131867a07ac101821509aa053c124837902621a5467b4131802a04bc26a8655021e091409b86590c9e04242be905d03ee18bc141901f031612b41d7813086f3005409790750b4e15f467b433d86f20e7c0558379073e0fd464f839707ba31c464582490c8e11ac32a833d0bda0f5c2e88b6087eb0de41cf821b0426355c1dec0150a6604ba1bcc397010608ec1248655021e0de4122839702d6020a1bcc249021e04041bc80b0872f092400a812f072e0b0c1cf862f077a0864100899d1866131c2be85a8877b0e5c616839f002a04bc12482c30c5e0ef41018c670afa191c32a85a50a5217c21dec24905860054097839f0c5e41d42f0899d0432080c63383b18afa2a8a1cfc39f193e0874616439f8432086c62d439784921954087814f048a00540978379072e086c10985331aad0e5e1bc8015025e327c10b853318dd0de61248015025e403c2858a7d18ce07fc637433d9bc2086c64742c582e230b2161c2c3058a30d41098c38858b086410f8d1c858731ac616821518dd098e64591e11859097e116820109e1091e1eb81d1198e474207fc0ff1aae081c68c41d99882083468041d187ae17ca089c5170c5a06cc29f40ff841e088467b40a788d211ac1ab8c610a82313200ac1d1048e020c0a786550226029c2338469002a03fc32c846b075e13bc20785270959044e131803303a2076412382c30106053c32a810f048a097c0898101021235c469780b1201e2f646868c8f0402439a161c16d04c607640198d71191e074c54e4263848e191c32a82670be1091e0e8823b08d2119c12f80150c8e0404131905713a2091c12f82630a0a191c08090570cb2044c0b581c712b9091e1238cb703a1091e131825f03a2029c089810f020204242ce8247058609440198d2e8587097c00a846708d21252131c1d1098e178c2d384a5014e14c482d425f83a243d412f83b907620ef41cf8c3e84bf074463b81d91ad60f441e28c4d015637320ecd0f503a1029e00a80a704be344a053c46708d2029c0ec842f086a27f20ecc46908ce029c4fb843b13e5074600a846708d207640e882630586029c21e8531176d0b0e23489d484c710bc21a843713fa14c44fc41d183b2119c23481d1086e10f45b141d183b2074400a846704c60de44eb426388ce11a423689e3085e27820e8c2c504c631c416183d303a10b0e62d8dc907a20b0a162c3bb07723724161c3491b05098e6eb8db3079e0d246b541d9802a191c233846904be344c29e853104c627a40ec89ae84c7191c00a825f1a2614c429e846708d20e5c2198a59173607660ec90d713a1097e00a846708d2097c60a89e684bf119c234843f08722e62123c01508ce11a45668acb0866270200ac42d0202042400a80e483a3316c1dd83cf189a1a7461f403388ce11ac5a74015802a1e342168548802b005412381d118aa0fd40198199099602ac0e94247806606642658015098a091c161853f04be159428f82628587145c291826308ce11b41c742638b2e0e0212fc033033210b429f82598aca13241a742478bfe))) (q (ReplayFast.packedGroup 6 0x15641fa40a7820a029a112cb1903ae25fa0fdcf65044a39e20d3c3cd082a15340fd851703320c0c8509029020a029c0d381a91c6a069c0d483031c220f3420a8559037214bc4e283111c5d0c0e1e684150a9a07ec28b81a9034e0b8407b8303098a158c27383db021e036c80381a7035227ac2648e2e8607069c0d483cd082a15341708303069238bc0ae856701ee12dc4f5819701b6401a181c3cd082a15342b590f10cfa1a0c1e681a7035210540ae81fb037a0c0c0b38e271c6203dc25b843d072227ac7174391868a0dc41c8443d8436080471b857d1c4510ee29f82e1037e139c283843588e6021a217c3e102f10fd61fa838e882b1cfc4b744038a7e2a041ed867b0d250fe6312810e83f7069c0fd43f7a36a0fd68358ce086a73b9c1a98ee483fb12ec657419d83fa06740d58dfc87cf12ec5f78c8687bf0e2c19043dd86923b8a1ebc21d1ddd0f3639f8a82814f03dc27e84c50ac6029c1ed43c3898a133470685cf1c1d0efe23a8028813b01bc00d401d99fe07dc04e801c873b1b345098a17049e2b0a1bdc37b12950d5e8b2835684ab041c0888255007d0e4e27e84b687230e745a58393049e0e421dec47908450ede10c91a8876b025c03d43b18afa127c6ee424584320874780401d803a09142718506862b25ac18a8ab486f70dec52243af8ca210a21bdc37b14990e7e0d4805d003e330c1cf43a787be0faa1cfc01f135500ee3ab83fc806f00ec01b8100873b2c7c3fe8ae4872f036c0fc439392da0dec57043919b8625ca077c2dd01de00aa1bccb31044a08347ab436b86d608641008e6e86d73a041068f3686af294452483f914990d0621f843113a90cf606380c300350c6e16f809900510c560ee81d715b614d4511430984ba44fa17dc055071d0bd63ad84f91c990b160c680c721f60712161c3c507fd0afe33c844b090d09961f38421195600aa131c67908a6121a123c12b01362a5a11dc4b9203908de2dc840b0bd9082e10582371d520f3c74b423787720eec74e420b9c2e3aba104cca504ba4112103c039005107b62fc829b06d507ae09280bf056a038a0f4c1bf0a3507662d081d30aee15e42b085690055074e4ba85a0800b001425a4197800a065a0e8c0051a3d06be0028b5c831700142884179800a2732005c00500150506002847a81bf001406f4135800a42a2099c005151104c60028d8e825f001411b4115800a15fa087c00520f104260028bc88203001481f40ff800a2eca06dc005222502b60029184814f001488a4087800a1052041c005205901ae002903a80cb00148284033800a01aa015c0050cb900a60028114802b02d42fc80da801f048c07d80b0801b11cc2f64005806602ac015846d001a003c0a09093021e00140108015025e0d1c032802918f6323c0538c8106120f5c01883530e221a2c38e831509220cca032c00d06ad00ce015800d001e0b140a0400f801a043c0078bd7192a02ac60c4029801a043c05383b3191d003e0068bd700ca2f740b88bd8801b043c012800f005245240064029801e00ac087802506121c3c81e83c1005205c411d8c9e8053378463b8dcc801f00a40198171001d00ce389868d000a043c0068087097631a2007c71b0d5600ac087802500fa003c64f8c7719160f041314029806605c401983af00521c44015868b000a0054097834719021a940b58c5e80671c4c34683af0052043c25f80050c920032014c10f097e1c4c346802b000a31ec0b8800d010e31a2002c08308ce11ac0028029081e36da015c0ff021d0016041800f002a119c0808109000a092405780a904ca154455f8ab1196a306414380cf01c626fa002c5c7021e0c1400a812f0c8e195409985ed015600141c8802b07820d2c019402b821e003c62d83bf0261001632a8647026617b405585eb0b8e11b423583230106043c17a800f08d2001456383a9074e017c008856d095605ac1a0818b18b6154462080ad1862311409a822d00562f5c201802102f1062e236846b0646043c17a800f004a39646ca8d391a3233446d68135045a00ac61581ed02f300c43474005821e003c00a812f08ce11a46eb8c4d097e166c01283d50c220cf400241338b8e020c08786470caa04cc00685f1010e12ec055899d004a44ca099cc77001e11ac23485e11b9a2aec55e8393157104c62b78bd700423ffa032c065021f0054097834d075e356c0078015025e11b455b80291ace0d4c1a38d6081ff003c4f540ad88d611a449c40a7991631c46164083801e119c235851c80cb003c8734033801e312c6e48db31da6359a007c065001d00a600a834b025d003e01480af001d00a60078033005202a46284029810600cc014800f08da04cc0538c5b185a26741da909302d23104618802b09be02b461f80270636464a056c015069a04ba041c00f015200cc628802908da029c4ce83d721263102019c10f005211b42a080830066424c05683d71b2a089463d40ad8052043c2a083b719b900ce01480830c8e19542f48032810700a46f08225191d00a6014800f002a04bc63b81e90c5e02b4098818b01fe14e40068083010e01946458c8f18ea0f0401284bb061a1c44389868b0d1a074463d9061093206ba07fc0ff026205e4007418b826200a400a812f0c5e003c07f84d30b5215f40bcc16d18cd04c6266817901fe062c67e8bfd0052) (q (ReplayFast.packedGroup 6 0x198419c445d9aa21172151c2a304962ba2244c11507d906260c48284805301dc01443958022031c1ca447b937e11ec4ed44058232199c20243f587ea2dba241cb2307f62c621dec115077911ee4e589dd0a9e271a23bcb7513b61a24582446d946e29441288a18883716e458744138a5a19dc20d84130d2511ae54e8eda885f44940ba4315862a00aa053c2df0cee029a137c29b04dd0f36239819b0c3e00aa1d7ca47149a0fec52842a794a60a9c4d6435787e60d5a1d5d1a1075606a21a0ca3717e629320c9c193068227742198b688667041c1d7412d875604b2196c1f9179d091623980ee82d30b74014403387c2006c01980b0814f14842968413085d004e053824504363a8a003c007002613140cc816921ae174c33d817100ce0cca112cbd306963faa0b4c00712dd002e418810b2049001e86f8013000e0894541855d01da0664005816908d640a407e812f0659002e11280ab150606640768007044a028c005832c844b2a0c009822502d63ff2112c0130992066400980ed150613f4262851707b60f342b182e10aba045400385050aca0894236840f070e3a6a112c0130ac62a0c170855d022a043c0968224879b0b842ae85630aca13148498057211a0f343ee446d825612243188a0680f7036c03d446b821605a40e34039807232e2234c1251819119e341812b1af1114e263810f0b45112e32986450bd91056304860d093d0de62728ec680cb0b74015806506f10f3620a8692875b3d9c2e78fbc833711cc2f440138336004c86f8a828337004c0cc819b0ba607821aac18b0a7d06a63078bf88337004c003819903c20f340cc91250332004c0f0826109460eb459d8b2d0336145c1aa8190833f13340cb85a88337258c0cd85cf19d5066e0cf819b0352387a223c33b204910f65928ab10b1e2c8a1facb0115ca0fd455f43698c820da221dc90b20650cfe2d8833e828f12f40a3442f86a600aa214cee11d860844725409f89160d2c2fd4025a096027a009c02521be004c0128007033234d2105c3d1041506f610583d52155004e01281bd1ffa057485680530a9a06e4009847703e612da20ac51306f318241ed41bd804a14c401290df03790c5634985c107b506f60cc9125037909ee2d8824d12f106f60cc800705920b440de904702ea457c0c681b90026107c012854d000e06641688123059209ec072827907ba169412485590f1a0d2c2b5864306f2136418a894109060f9c4e28b571c290c5618a8ac3000e0a1c112896708062afa1bcc5a5015e32ec5ab8b4f1e123f244f58b3106f234ec7844403823e138431b879887ef2e3420743f58a9e2db21eec68321150f0e0f982850c1a0f6a1c8c129021101ee08a807a87030e041e883d31edd0e067b683d51f110be61e78e86804b0be401243538b8616fc1ed43518372004c170818d04f60f8401442af818a10a20d7c123035d06f60dc8013037a063421741419256070a012c199004a174c67040258372004c0038199104a33841a882af04ae0f0c126835302ea0bc40ae83810a2e06f401283910b1e05041e6c62921ad0d4e0cc835287872b9c0ed896c8703427c8da838f07010e4671681a91dc1067e75f819f1c190e1631882d086a7098467043519312076c5b8433383322cb44b1833306a226540ed8ba686a30d440ed8447159d0d4654589688667345419989a903b62f0a199c5911a2a2b6c0ed896a860706e400982e10c52149c29b811507b50abe56081db12cd0a8e56f824d1645001e17c800680b300d402c41fd83fa0a8c7d285d11f410a8e2e785d51f4507f67b28f630b9a3d7a0d5c4d100cd069e21a853e833b06746be89ce833b0a9415189dc814f09147284007834e06741e680f70332001c053856506a6457c1fa40a7834e0c0c0d58e07000e067428b83cd033207f42a6816b038e029c49541fd81ee0d4c8af83f68283262c0ed8b72804b0b8419940078282069c18181ab1c1a0f340dc81990692380c25d802522be37ec1fa84dd0ab2001a012c199034e05040ce83cd037a06fc1c283510ab20c0c0d58e0d0692380c25d8e0519361dfc38c84db055e07f45c78025015637ca1a8c35107e90e160a090c907161052157c34b060e0f147054141834e0c0c0d58e07079a06640a0918107ee15341574141834e0c0c0d58e07079a06640a0915f16f20fdc157c99921e240da0a0c3cd0332069c0ce830303562e0c7068e070ab6145c0de81bf2192059c8128dff05ca0e144cc90f1164a0abc4e7834702810e1618181ab034e37fc276819d079a06fc28b82e101ee066467090cd05d6100c8448b730d020f0c15789da8667133425783f90a7d0c0e1818333079a457c0cc83850aca0fd21c2c303079a0ccc8af81a7033a145c0cc8ee907ee153481480a721410c0e0d383331d663bb426e83cd22be38040cc838506060f721c2ce011d663bb426e8ee90ab60f9c3c68ee286a7131428b843a866705ac0d38e01079a0ccc77183491dd201741a2837112fa43241a94333834e3bb40ce83cd037e06f470082e103320e1477483331dca136c181835186860dd2181c02106050cce01084bb0a2e03dc1a184ed219244f4773816706a200c41858ed70e221c4c38e868d066612440fe84f70ab2173c6708eef099a100a1c2c4bb0ab6017464387130d1a1cf41c2835119364324772430383fa) (ReplayFast.packedGroup 6 0x106020826101d10106297804105e20784020812b05e2133426285ef017a134424e834b0a6e121c168819d0c8607f45218178808302f429784d1099a131424e849906ee0d2c1c78537068605d40c8804102c2015c5cf83270722026c1f74041893a131426684d103222c4c02083290d2d01062f7800705560f5c4d683af07f22e2429f80408323064458981e0832317bc168819d03fa01040bcc591158501065618287059e42dc2198179008226b449f81db13fd010602089a51352329c4cf4041822e01045338a6b190629ca0bcce2b1c8e086c70540bd817a03a62978ce0817b09841a580bb017a14bc250812308ea03a407285e90a6e028c17d8179059102f629784a109360bc41a583430b2a137c0c885e905f602f226fc4a109be003a2f4c41f001d137e051812e87f303ac26f89ac81ff19dc263861f0a4215741fc80fe84a71bcc12945e78366019a2ebcf6b18fa3b6a2e7c6670c35172e8088f6d1efe0ecc7c14075a12e427403a80b088cf14145a783f308cd169e28285a68ae317840ec4211842215c2202c19d135a294c2028a368b83293c4a5837f149916f65a0837d12fd0b5e16b82d315bd16be4ec893b03ba273a26fc5af1366137a2d7ce911c6603447cf41df983606ec0ef86ce8b5328645298a270a9e28c22b4c5ef161e16a2294c5290c42020a2a2c5690b5e0a7c2a245b7800e291a299cc3b136229921f8c53307e101de2be80768b5f366c4e7436b800e2862120c36b048104ce03281328b4f14c42d24025977e00922d1c007141d16860ad915e8b0b16144aa430789760c1a2c2c00722ba29ba1cbc585072d013e4ab894912a2013c4a3459d800e471a2cdc0071ac51666009821b040a27bc7654597953a39ea280c53500d909161a384568417140412241fba2fa07ea0dec20b0379030e00b80c2841710b41054291852228ba2cac2b5221912a607684a8813b04f404e401d8afa0072122c67d04890ec609e83b083b3131c0ec44b585ae12d21c8c2db072106f618281bc84170c141054433886627ec501843113e916460fd85ab0f7d12261758af105d10aae0038a1112ae0754538429d847603540698df482ff00bc500908302fd0a4614e829105562bf2219c489087e10cc5de453f99e6296a1ebc0071286288211dce791ec20344713407783f207dc03b90908447173c11d421f9dc22a747b741fb83f614fc10f83d71c99087e10b82151cad07ee0fd821f1dc2088c72545338c8614ca2aaccd71b5217442ea8ff08a7f0864109821b1d250ef61d68fba8223044432d9024817b02f401f4333894a0ccc1de451f8a3e2b021d3c78d00d906de2de907e825b01c41d3406d82e601b4133853e80db098403640b992ce2b040ea8a7880db256c13081b702ce02e40d981c1015203f408281c30aaa1914329828722be05b429e859105720394823842d02da09242a380af04b632ec03691b507ea2c543c3812d163116460b380b90366070c32681c1020a14f4165828501521554329915f015e32ec096900a836f059c05c81b3038203f40e1864522be0e3c1a58de28173059c0b6853d033206dc0c185950b2219145d49047017116460548590817305b41ac80b88b2b059c0b6904702da09840c080b98172151c21e85950b1e26240ee8b708b2b262c59281dd16e516468de81c68a27144c192458585ba07d2223c1850add038e00d851d088d037e06f80e28b0711948c64551a13e15422bfc41903e615ba2a8c55109320c922bbc38722c915ce2f181d3898a074a098c61f0c4a04c22b7c275038112262448bc0827704ec0ae81bf086915a65558ab1051a26fa2b0d13d206632922a8d09f2192405420c454984ea0712149d1b30526367c4ee4293855a0a4c583454792ce2ac40ee8ac08a8b0a244e5451f92ce0dfc55f44d3a2d216ac2c2918281733bbc54e8f92816702e405984d3079e147a269c0b309a63f22212c6430a8901e66078079084902e65e380b91f960ecc7fb442584fe09f42c18cd2818303042124081868602022a2c64b0ca60c522a0ca9d1e8914fe29e85a48a73008470345338c96194c32b83148a3f0eec7df4135813604d228ec05500350a9e0038d3685470d4c3d2424f8546093a103c035040d093e5618aa5049e2ac2099c06f026506760ce82a6870319f407680ef02650be61c08e7b05f23a2a244c43917710de61bc83db070e122228dc46b1ed5132e272832681ff03fc1ed40878bba1764043810f0a5107ee0fd8ed68857194c8b743c38956132a1acd1bb134e2b1217ac35905e90316062842a8187030c1e1451389324312014c01b00e600a20efc6df03bd14465628aab0dfa26fa285c4bd0b3105a66cb857d00ee01cc0b481f689f3001c54e44f58cea17aa278cfbd153a3c02277c4bd14e913863158b2c854f0a9c51b44df9c8a033c75544d387723fd21e6c6750799132e24e853e86e711541b944b786a6117220ec7890e622f7a077c67d01dd0a56219841c83cf0a540f3436f8cca0dba048c0fd0121055e0d18156825f048c097439381da0e4a254c49b09511066076841883bf001c0ef41ab836206aa162c053058912d62319154895f0ab45f04229852608a224bc11b0c39088614a86f0843f087c1108e8a892b38ec02e8fb88027004c8d544118d0625da0c0c1810929090e1218d51082112568dd8b248673)))) (q (q (ReplayFast.packedGroup 6 0xa7411d8e2b019e3a1a057c3ed07d613ac19240a7963e0dfc590407b80f63bfc25d8ef080f712f42618fba80d706d439f406584c200be1d38ce0800300bc6fc8e9d0692019475880011cae12f4751839f068a3a7a017c06b000344940178e9d069206c40da8ea31cca3a4c6fc805d00ca3ac42ad816d02c63a2c72f82e5037608bc0bd86e100021a84480402f814e3a8c0328eb10976001c0d881b51cca3a4c6fc802f07b2035403d40a780ca3ac425d8007036239946fc802f00ba44e2032c065099213e474e407b86963aba035c4f91cad01960b88e56809f0804074403d801602ac1c9803d068e15742b2856301da013c8128111020a042c03d851c809f14c429a803d02e2002c1a683f30a0a15940278c0900ca001c2ae83930ac6302401e85310a6a05c41a6850500d6436c1c2406b81b6043c08a906b05ea2b0c0ce8161214e286a032c2db05c20b7c16e810d000e0b344d680650b36168c02e8957128a0cfc4a44065988e033c6a3404f872614d401e800b0a0a15742b180ed009e0fdc00d404fa1260d1c2078255026900f6005804f01da1594008855d01c6424c1c980a70a0a158c01e811500ca192c74d4065814e013c01e85230a0a13142ae8563001603b418a840e807b03b42b280110aba038c29885350aca0b7416d803d0592059c6a3404f8a4614d4076804f00ca107c0754065809e03b427e84c5014e14142ae85630016103c86b8123083e0e1c0728065020e104c164404f81da13f426283db014e14142ae85630016013c23c840f070e0e8c0be8426809f03b427e84c507b6029c00585050aba158c207838700ca06542988563014e141400590d7081e0fcc262856501da001c4d6853300d6013c1bd909f01560c4400d85a7092a0e940de859a814f15942b190d480d7002c0578535024a36e42ae856301da13f4053813300d6057c11f80db0725057e0ad859c824b158c86b816e80d736e40af806b0bea001c2b182eb05e2415c1438623024a04cc29a89ad143e2cfc511416f9eee001c29a85050739057e7bb80070ac6002c2ed90d702be14d41ce415f8ac6435c27184c50aba03b41a980a70a2e1494099913f0b3904ce6dc84c50aba158c00580ed02be3fbc27e816f02e23bf4107821b1e9a3ddc03781db026505be7f78ea1117e08740b78f7682bf1784229413d836a06c42444131899a13b419383e5064a32b409c85df03160f6c2bc857d0d26155c10440ff8c9a2e7428c40ef850603bc30485aa81df09f489681f101bf0f6c0af82a28163295426a8329016245e2056c0210625029626680ff0261025e13381710bdd00f6148803d156a288c1458aae807b184450a8299054a2aa2014c123007a00a406f8151007a037c01480ef012e042c0588123172202940b5883b089604f415a82bd031e072419685b50159063e01e80290162029409e80ef056a112c06f810b024603b41f08351031e082c0f0413d814a123a058c0df0052048c01e85e3016203bc5c8810b098e0b7407681691d4e154c412808681bf00a406f80ef82462dea06fc123007a00a45c882670bde4204058810b01be123c15e814d0aa60d4459d40df817e077a014c267007a00a43a68f1b0b7607c40b58569099a17ba014c2dd017e0404014803d011a016480282b90b2a03b406f911901de105416e80ed072a2f3c25284ab093a15f42c0844b0702069a077c5ef210241f41ca40df85ba02fc0468059005200d40d7405981da006a014c08d007a02fc09180ed01c203bc09e81eb0502412c80781f9036e17bc22580df00b21474265802906e9037e070808d017e0b74091827501bd0166070813d017e0b74091805901bd07ae16e864d210220ec3048528827b02fc269827c81df023401e80bf024603b43a6831b04ea147402c816b2102460a056c0ed104a03bc0f0403d8156048c09e80ad01f62dec0f5803c83bf05a4142413d8156077c09e80ed03fa2094291820b010907f609180ab017e07f407382b503be33820fec1fd056a02ac0ef803d827a03b44128ce1010a176c01e41fd815602fc41941df857246f209ec0ab069602fc09180e4807b03bc1a58084805304f48e6803d0051076e321823d072d064686c879282c3286c2c68a22801714d42b28411032205842b285630aba131407683930a4604540ed842500160fa20edc55d0ac605841c9810f022a064427e8565064e2ebc0ed834d08ce001c1bd844d148d076e12c8191898a05842ae856301da13f428a83db022a043c1a28347016616da0bcc0fd021602c20b9c0070809059e003837a82c30b8416d81558a6a0a9a005c4e5064e002c1bc40e982aa3b54074801f1c4903a60b38f1102c23d6c26e81551daa03a47a8800709de26320b0c16109923d12074c15501d23b520b3c1551daa05ac7ad84bd02c23d141a48f511c4a0d141cf8f4a82c3055427c8ed482ab30848928e2502ce058c788805d1ea205c47ad815506923d120aac4dd02c23cf401084bb0616270c388871303aa40843468be902aa421c0d88f47049a154453c416782e23d6c7a081611e7a05cc0b18f1105ca13740ef816682e706647a080090002011434d86dd02c23cf40b18f11045e059e0d88f2082c305b476a80a91cee05cc7ad8007097a05848848cc082c305840b38f1082c31374074898d1ea103a600383490a8102f600f89bd184d) (q (ReplayFast.packedGroup 6 0x1c526838914890026001800921ea3562004c00905fe132417e8c5d0e421cb40164009837a077c00481a30329077e0de8d7b001231720e6c3431abd06f687a80028377000c0ef81bb08ca118c22f81f1183a0f140e68c01037a0b0c246831f0ea107360dd81f1183a0f14231845f05861d5c38b81cd060e308a0e6c1bb078a07320ddcc17037602ac5ea41eb83b2178405241bb83e2307400181bb07a2077e87a8bfa837706ec15b41cd8006131c15b82f702e2301c5ed81530e361594364824103320c3a0dec46508c6117c1ff87510eae1a2c38b82088377119422f8b5307122d020d1c46508c62a42016c345192e0aa2004c7210e5a0d0c64b8d5e80071e3400182ff037a07340f581fd03462fec0168c3d069635d464b872f0e561a4438f80091ad20eec898400985fe00246ac846318ba17cc6bd819582d632ca004c07123a60f8c0ca84a509561274259832107520d8419981bb0902103a001c1fd037a12fc27981a303fa00b40e681bd056e2f5400183cf06963072001c2b708be000c60e847f000e296a001c2b708ca1184231845f00061c4438b868b0e3a1d0c3b28331065e44c4221800909223044308831d032a3002001c4bf08ca11840a9830d17b6000c610833117ea1cbc309876503bd068e0fe878d039a06f410380410416068c25f820d03f2305c60e821118461594120815304010846231845f0b9a0ff46678306841b0f243c141a3840e0104230845f17f635bc6ba83c7192e1ccc39786c90eca111422180d50c2234f46108c730982068c2e48d7a834715940338cdf0346309a105c1bd0f1a07f41a5820684131ce418b4207856e0bfc13b84bf079207e20fec02d0f1a07ac0de8c070552357c62181fd069636820fec3cf015202ac1044195a3a60f8c25283df078500b63c681eb039a06f4230845f040e00b40ca8d5f07aa082a0cac1bd039a07ac3c6802d045e12e410381fd047608bc25c802d03fa083410340d388c2117c87e402d840e1194230845f17f6301c1ea834b207a307438887170dc61c743b2833706620cbc2228be5005a1424069819517ea09a413c821117d508be103823d045e2fec6038c23098a15941a5903d183a090638887170e3a1d9419b81df17ca1844033422f847a118422f822f1abe082e1a5903d1b42082c38b423d87aa08ee1e9834b1ae908be10684bf03f10836230845f0696325c3aa8d74841703443a04207856e0aa417f84bf03fb0f540fc41eb839a06f41a182b703d60d1417f41eb840e0bf40fe830103d61c6c30986c904da30842e482c6840f1454103803d09f5081e30881eb03fb0d1c17941eb88c2117c18083cf1e3d07363c681eb039a0adc17f81bd097e07e41548021097e0664230845f061a31f41a38717058e0bcc3b281b50886184c13641f9992e1ca462c41eb83fa14040de82071a4206641a583431aea357c64b87330d9207e40f583671a79081e0fe81cd033206f4230845f040d07e630980d503f10826231845f097e008418687110e2e1c743ab8c971a4e36742e883fc840f12fc010834b06860c3438887170e3a1d9464b8da1040e11140da80d51a85081e01084bf06860c34388871b0e3a1b2464b81eb18fd08060b88bda83fb06f40cc81cd17f631f45ed81b1036a2f945fa834b068630746038613066e1d840ef41cd837a073417f834b037a07346ba83c707a6447c6b741f983321b2438081eb18e606d469e82e5042e0ac20f5c4c1184d07361e483cf03d607340558dd883e30d2c15b41eb87aa0f241a580c9015609da0efc46108be110a0e6c3cf07aa314a0dec28f069236040de8c9d000e0a3c1a583431bd630a46d58021192e1ccc35186eb184235520dec28f069236041a18c291b56130c2794149881241fc8b2867f17a606f47f54023804605220a6c0ed029906fe2968521037d029631680f7014905862148161000208340744161841e0732052c161014900de0b0803683b7058410341d982c215c2043c161010d07460b08354833f05840cf41c982c20c520dfc161079906f60b082648377058421a41b782c207620cbc161032d06be0b081d0831705840c5410f82c2043a084c1610211069e0b0874882030584080408382c2020a015c16100550696341838d08924352002c161037e00120c8c21b0001063e0038a091296075452741898572059a0bdc685024905b60ad913f030a11720a6c16102460efa09bc011088d00ce0b080328027004c4da824081df058426285dd0bb213fc0c584ad06a902c60b689b901de02c409b40ef81de04de6548f8c81df3ca47b3814d050e0b940778f4304d607fc09b848902ce2aa209bc559026e1cfc5544137834a3422077c57d13de053426a8137067a03ba058c14d02da02c47a182871ece0b940ff817b02e2185c1b481b104fe3ca41358aa882f71cfc559416f830615fa093c377024e05bc0bd859b0a6a049a0bdd0df024f0ddc8058b5b02f62d5409385bc82fb10e42fb87070f0a173a0bdc97f151a07545aa416f8d06153409241279706049a0b3c18304fa04140c8416185c20b6c08a415f927a0c2c25d8ede819f38e40678f8c82ab14d44a5413b8496079411340c58c82031209ac2e30229031e0638188810f131c043401d898e0072099c2e10275049601e856a822b05544ad4111849625b2086c2670bdd041e28883f481b7) (ReplayFast.packedGroup 6 0x292c0d28497149902f62fc86b50e29021626d850a805b131c01640218a7a0082028c98916e2077459140218c6214c48668ce0801709240278c36801301441a48009000e058c28d400981da01441a58f8300a20d247b58085004205d400388250016175c1e78f8701de00240db40858042051480f405180a23dd402e8e2880a301447b580eb1f0a3dd40108007104a156c4a990f1024a0da4341867712a20d140428957135a0d340108f8321a210c44a74051804201448928eda80a338a409f80eb004e057c38d86c90b923e12010c0211db6066406a834906860d2c7b585d71c523dc47c185cb0986014405e40218042035629a80f4804305c429a8199069214f41a583431ed638a47c18f71004203ec06a80db03563c8c4e4850f02fd03567c28f6b09763e0c76d85d7017a172c028c3cf01aa3e1c0288f5e81f73dac0cc816308d503d67ba80eb1f0a156c714805d130d03ae07584c91ed503ae0b8800708d5036e06a8c211ebd02b601e905a808b0d8c022404f8436013a042cce3129101e6005854d0a4603b40df80850cfa14bc0cf819a806300c400380f51cf62a748928e4a806300c40cc817101b500c674480791cfa136c07a8e7b060a00c4740855b07ce37d203cc00701ea39ec03c8a9d1c9501e6056832502c606d48af8078815b129424c8007015a036e72580f50b2d02b60b181b1036a106403cd1a3022900c61a583431cfe00c4725800701f500c673d8079006205c47444031800e13446fa83431cfe00c41a584bb015a1a5406d4079800e13441a58e871cf60ee417c8e83195239e407580db135a14f40d889bb00f224dc0c040fb9bea00c47438e7b09860c3c63e80bd0d7e1b041e283b905f2036c21b871d0d1a3a1474184cd0c5a2f7c19a81d9137639842488e890b8e06cc391806681eb0d242648e891d02156c0038df500ba05544c3409981f2040a044c12901320222078c4a9096d039e5ab8ae315722bfc0f280e881a708640c840d180c6008a017c02f0c5618b480690050299000e00186b68193000c3bc40bf80061af2017c53d005d00e604e8242805f00bc834853103c100be29e802f0246116407680bf22320af40c6841f01cd00be01c88250282057401740af8246039407d8105029900be017812308b203b40e28105021604bc07386290a9206bc18183b48073048c22c8517015e423c01c810101c900be0918459005e03b404c913f148645342df85c303b6032424984708193181420b402f8a6241a401740af806a11c2041cf891dba083c79d406980d2261458f81d7149901a6034843f14a6262c0eb8b2480d3001c4d64045815e0c8a01dc4c7021e0f6a016c03d0a0d0026052861f0105000e022803b00120324001802d07960f14629402d837600b464b871d0e220c64004402d80060fcc064803b001206ec230845f1b42310c03480d1088a1d9438b870e8007032401d802d03760024001846108be034c6d08c431b3a03441e884450eca1c5c63181eb1b4d034e064802d0376000c64b872f0eca03c407a81eb001206ec0fc84bb007637940698c5681eb06ec64b871d0e2200ec00480f50226315c25d84f2822700b40f5800281eb0324016800900060f4407a81eb1bc903d600484bb13a503c601d80090376376462783d101a501a601d800918860f2c6ce403b8076000c1c180f08077000c078857b213a01a401d846508be180c26680510c4a149c07b81c908aa2d1a078c04500d2000c0648a7b084615e455140c9869600b2034c4e90077000c232846108c604ac064803b214a2e04478840904c6169201dc003025600ec2bd909d081201a415f85a480770114064807d08921aa405d8a7b084600ec325840920fd03261c4802c80d316e40a4403b8006162c31d846501ea03c431a846316ee277c5c3803b161101161a1802c80770a6c68b402d800601148178463005a0a5c2308197000600ec022835b05de01a41cd87450ea61d2c36486e70aea054c136800908be171c0ca840104ed00b601d804502a603dc001862b099a03242bd90a5022626ec210802d05f9065e01d804502a609b4001835b05de0024230846300d215d41d983a104ee1d2c37386c9205e065600185e10bca0bf417681ff03de2f14135819482a7000c31580c90b1618ec07a80f10c6a118c22f828700a241d407088f11fd62ed44f88d1717250116004800308c2118c022819704da18b46108051058e0a5c0a987110e860e642b68aa2832f0114179800903760084001846108be035422287670eca1a8c38b89e502a6065616c89b9058d01462bd8aa6808b0bcc00483c504ee00ec05580c88077000c02282970af600240dd846308be065417e8051068e346c15485c70bc2325c13b872f079600ea028c1bb00120084230845f05e60f4406884450eca01420cac0090376118422f84bb02260bcc1e880d106ca3162089c009097606ec1a384f3055101160dd8009078243cc3a3872d0ec6118422f8c9705520d1c87e82f2805b114404140098006002487a82fe80130d2c0dd8003001243d40168c73137230842a8873f022900b60168003099a43d400f80450ab215940cb852501da35ec1ed84bd09b2472c2e44045805a000c00490f51aea073403681990006118422f8031192e1ccc35186eb008a34f40898cdf0aa2107408a81d505e22daa016c46508be))) (q (q (ReplayFast.packedGroup 6 0x60c10982e5052601b4558401f801600447b3801f036a3e340118d09042e08547de80b11d29008e035800a803f00447b3800b1f76003c7788175194a44f41159045003e0b8c39f82b3004e10ec71c80ab0b923a54362821904a5007e008800f02ea329489e90451de2008c013801f12f5009e00885c722b60ef2011c0111de23d9c7c682131a11007e0088f67001e342410d8fbd0c5a0e0c0988560801f002c29a800f003e0452007c00f04c23d9a007c24905e2002c5648589000e468c86b85d30566190c0118ef1006605ac016877d001e3c643d2802703ee050c7a186bf045a408407d4033849200ec2d283bc804706d4005401f8022007c0b88fa70372007c0118e951f76002c0a58f67000e058c78c816f17d21b4481086ff0ef6088c7de8ca9027a3e3406782e52376085415840239f76136c05883bd1f7a12e427b877b20422fa40b18f18803f004401a8ef11ece007c7d3800700663eec0118b13075a17547db80ab099a3a541278f67043217541d6800b2202162417889bb1f6a018c0a38ac5155609bc1fa40359f4e001c778801f0b8e008c778801f006706e4003800f11661afc8108be902d63c62007c4c1001d008e7d380851f75002e01981630046010401f803500223d9c7dd80ab1f6e17540054023806a008c41290f10ad619dc0ce82d11f19002e0058960808300fc01a8033000e01042e38ef11f763e9c26d801f0a15010609c882509da44f419280e300e223c201fc0111ece3bc474a821906d5008e01a80111ece00cc00380cd006e3a540b18ef100f600fc10c80d100463ed403085871e8500fe01a80111ece010401b81231d2a2094045803f005e03340198139000e3bc403d821901a2008c23a8fb500be006c8b99097077a069c02985a28083338401fc02f006a00447b384692112182c1e18b2d056a0ef47de8ac3224a1662007c00f1f7900d60b58033904a00fc0b880410386071c07e810b006a00448af81b901da3bc478c8f6721263e9c5f486d120421b9435f81031d2a00cc2538f4304be3ed2020c03f007a063a01fc011085d00ee23b8b6c8073060c0d4403380de02740ed856e805b1a0433d81d280572c841be8972804f013c0694001835e0002006c4090136043c0468071001a0db483f4011805600b4013802f04c200dc0918010805b14d4032402b80ca14d40328027005e0162013c0650a6a01942988261004e01942af803d07ba0194013855f0ace00b401585f5049201a40b9402d805a0194076852f08e60352016c52300c9009e02c8064804319d4133840b009223c411b841b0af6167c016845516f1005e15d879280230d2c0d080e4801b042404780710089002e1308cc9002e0044005838b0a9605ea005c12920ae190c17480170022002c0068067213e0f0c2e980ad17fe027c013802100660c9c65e81a6804f05e402a8039203e2cea010c45501020dca00bc00b21be128a008c5d3015a004400590df16590046005809f0ba6437c1c7803a801b174c00584cf099a0104262852f0a6e005c04f803b000e293c2e08555010629cc535837121964234331832b14ce16542fb82951359002e295853b001603b4006400ba34606cc01383430042005c0da801117fe2b2429e809f2056115c32083ef055e16940478193065201c400580b31571009e0108017234606d40088bff05662b2429e85350332027c1a78027067640ac09483e10c8600cc2d283ef01220ca401c80b301cd009e8da8086804314ec18840118992468c0d9853b0a6a1df40b5841901d2121400781b505662b24295853d013e005c815812901be15dc32081f7002201d40594011804200440198a8d00ea041401384270326002a010c08f151a0004013400d814a003c00640178ba600fc01080170696122c1a390df09461384056882502f2409401d403f802e0d1c076809902f2468c09481b3007e00ca052c68101510036340800c807746d4003855514a1005e1a5848b068e005c130802100760384844403b88b6468c16786a900e2023a00bc3470a7a1404564845b011e40ac00b80710189003e08884c7007a02940e985d90bba17840c581d1076200ec076849f0af2003c81580ed007a179c27f82cb018e030c00d400f81da00f42f380370246003c1228150807705c401e80a503a6177427f85d9031603dc01d8111080e0ec407781130aae0452089c38f236a3d742a340ef807a029411281d2814b00f4052853d0c5a03dc0774111807a178c0528572821f00dc04740c98bf21e9411f85ad03c61bdc06440f1a27e06140784101838210ac0e140e989ca02b206ec0210c6500060b08001043603a2054c4730be1028e05d8b1e811b00440964059904a022c06a40378152028c8d1808d01ba016407080a321be02ec080803705f622d2051c0ed014604bc08a40df8462037a081c007076d037e12d80de81d3081410e8e4880030004074820302c103ee78c81591f4d021e2d2808681eb259c0888972809f27bc02740eb96e6262c0ea8a92810f2d5c278406d80da2b22041c0070b09009e4b481d5159d007e0418027003e38e2041c5391de100b627f80868017002c041400589ce00b4002811481b70acc160847a81ab03540038a5114a6252c05d90df149a41042368403148d035600390c71432294c4a589ad022e0ab486f8a3708da1e443838785039e) (ReplayFast.packedGroup 6 0x1c2c37686b3005201242d7900b130245dc8ac898303c600e200ec0170046261c00382e30a8e04d44b88289003a1544184896d01ea19c438486ed19de01244c0401d802e25c41718177003a25b407a80210047048408c8985017624ea010c2e30a8e07941448017130e0094338898b0e0a00bc37a82710b5d007609a9043000d005e00382e30a8e04d408e81dd0042005c01a801d02ee410c1718ae7049600940118b72804b0794125828904e6470200ec2e30a8e005c01a81dd023a001c09a8551213e0c245a48ae7009a092c00e89d9005e2dcc8dc803e803b2b9c0f280b50081005e0ee800705c6151c6708135030600941848016800f0b8c6708135000e00740ad8027030600940e081c3050e041487d4027826a0b8c00e815b000e077408e854700a2094401a82890cda1c1437a802716e600b408080a102ee2d7c87c80f313b202ec5b5402d85c6151c0288251000e04740ee802716e6163c01a82890bf20ce4216866d0e0a1bd46708135003a056c09b85a103c61ea401e90531a1e27645b28177018203fc0e1402785c600b200ec00703ba0474171854700a2094409a81b915ce007401a828903ca153c3368b730e121c1401780110dda1bd42d791ad19de09c4021863f02ee154479a401d800e0774171854719c204d40128017808a0a845b9400785c6151c02882511b16338409a8007004e01144c582a1002e062401c85af130605f46b9401780220b8c02880070a8e04d46708251004e01144c580170062377451a82b9003a16ba022c0110a1a0aec30280f9020a059c87f816901b9009e1718051000e005c2a38251004e008e01780110b5e00c400ec07f2015001e171854704a2338409a80ed000e056c12d913f0046060c58984c9047e00cc00e898b0b1e087a00bc07d05c6338409a8547049e011c00b81dd0bea19344b6844f00de013c17180510b6207746c58ce1026a0b4c6b987090e0a1ba405f80450a8625c489d897c802f362c171805100fa338409a8547049e011c0ee896d002e078c037916904ea060c6f381c10b5e053c6b991b71c25005e4b682e3049e151c6708135002e013e49d802f0312009a00bcd8b05c601446708135023235cc38486e9008a25c401c8017130603644c54045853e0464022813a808f0b8c127854700a201f46708135130e2b9c08e804700a6009433680350e1207942a786e916e6089c01780450b5d011e4c382e319c204d4021806f22d2276413a8c2480430b8c2a3898719c204d4010806f04ea113c329804722d20094612829f0b5d011e12e816c804304d4010815b008d00861718987026a33842a38053004a00d457381e5004202d40274053850e0a240b38b028043099c171854715ce092c7998021009f00dc4ec402185c6261c01280350a8e2b9c125807d023a03b406682cb00422d7c67781cb0dde016c06b404583ca02d414f824b05c604d40dc80511b1616c43368d850e121c140d686ed0dea024c119815704e1010e0f181dd1caa2b9c6c582e300a204d4076854720960a7c6b980250e1200d40fb81f50dda02d467784a509561274039803b16be0c941f8403d83c60a3405a82e303ba466c37a8705199600f40288251158100f656081350496410c573402585c633840ee811d026a060c2a8803d0b5e00941848ae700862d9406580390a1a151c0f18b730496199c17387090dda456401f404385c600f42d78ce103ba047409a80b70086059c15d854716e6199c2fb84af2015010e171803d0b5e02dc0ee8ce1026a060c012830915ce44ec5a4804d0aa204740f18547049601060e5803f80922d7a01ec13505c6338415c8c2503120b1404e91bc804b07745608d8b05c6014409a8ce1030615440ee811d04a235cc38487070dda1e14008913f15ce00945b9835f0c0a0aec322801700ee0372012c5b104a2163c25881cf07e62d9401c81e3004a45645af40038dda000a01dd15f213e053c0bb8a771c2500d657c81dd160500ce007801f005b14f467040018cea12b400040238296056c078401f801e14d42988007143228dc08a854d007a016406a904106ee01e4008842f07e6056c513824b07ba0d0200acab115be153c591400fa1be003c86b867b02521cfc2e98007002a063c52880570b42427c1a885a8802b003c86b867b0cbe1cfc14390db04c2174c56482b3004600542d0909f01b605dc0138033005a2dcc5ba8aeb160e0dfc00f80428067147c083402d804e046c0168b03160a2b741bf801f04f500b6357826f003e45fa013c96d1312259c4b8854f131500562e980eb0172009c01686af023610fc8bf80bd0b1e153c03e81ed002a0fcc02e808912d9008e5b5898507ea07542d08a8e801f435c33d90db04c21cfc2e991b5001e2b24159802301d602e4013802d0d5e2dac4c281d5151d00b649d89d903aa26da013cb0312e2075453f4023a36a0984564867b056600ec32f81b904ae036c1fa811b003e11f43b7876b0dda1cd4011898b16e62bac5a68ac5160e0d7412691ad19de18fa011c11b00462b9c5528add148225b2011c47d0ed616c413d8ab71582160c555401f87f62b8c57f8ab90a9e2d62007d0db236a0e3c86b867b0c8609842e98007031e2864526894b14a629448638257023e289c126827b1ef6144c1ab400b801614d4007800b003e00447b38551036606c47c68ef10a7a)) (q (ReplayFast.packedGroup 5 0x4542a38003163e029c08f800507e609ec2e28b250eda00bc02290590b5e2be400c900a800b001c0078003163e0004010824f0022120c00440038002003c010824f0022001c07680bb0256000c0048d89001a091a001c00f000e000408a8ce10042093c2a3897300a202ec2d78005008a10f4592801715be000c00883f3201616942208d40800b045c09580bb049e2b7c57c8545002a079405a8b250076098c58b8409009a072c58d4003822e045402e837d162e049c89d822915f1000613380130002005c007800712e6028c0178b2500061db43c28af90bf2402c2a3835906dd000e01b9065085a02ba000c00f000e004c57c800b029e008456f82d712e604542d78117016a000400181e5156100060078ce10362003c6708021022a002c0ae8013000a061c0c2854703d203b400d84ad000202ac086401b801e151c00389730b5e045c0098af9002e2c9433181e720150016007850300160594003801315f216bc05a8973022e053c0108adf05ae338408a854703ca000c0c3800502660b2c0fd40038aa2427c0248b17163601342d98095000608e2009c017000e003c08a8ce122762c5c2a1802b030615440108adf05ae03b401480490a8e16bc19e8b1b201614342d98b250cc6164c6a78235163a2c7c22483aa8017099c0078ce10026151c003811522be2c5c01585c700422b7c0dc8175029605bc57c81e500360e3c26b800b003a3d3c78784dd09761b2c651401d801e0084003811522be2c5c0158ce1002605d40a5816f0a8e2be400d8b1f01da12a423989b509ea025c59283f30442402a00dc00f19c2004c0ba814b022a03b425484730819004e007811519c2140c003915f162e00ac0108adf0a8e004c03e816f15f2079401b85af00362c7c357853d1649006e003800f12e6045c025900b1a8a2c92009c267001e045467084a901da127c09b800700262be40c181f30035004e00780130b5e151c08a800722be2c5c0108adf12e6005c00e80b5022e150c02686630bf2290425a8b1f048e2c6a009c00f0a8e0454670800722be2c5c0158021004a02ec1c781710025008600781152086003c0038023004211bc0514023802e003c0288669000e16bc0118af905aa005c003800f022a168458b854302b6096c01980c91649008e0078ce100460452010c00f00a204546708021001e001c4b98b1f023e04540ad8ce1005e2c940128af906b217e46e9900a804b060c5568de680430084011c1832285008600785af0a8e001c58f801712e62be4520801d80662c9200bc007001e2c82003c2e319c204d42a38007002e008c00e81830aa20c244b680f5008a262c15091c10e12) (ReplayFast.packedGroup 0 0x3e003c0008051000e008456f897319c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25395 : (runProg 6 (evenMask 217) (s25395,get4 s25395 0) p25395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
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
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h70 h76 h84 h88 h90 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4172,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1290,Z5191,Z1290,Z1290⟩,⟨(R Z2265 u12 12),(R Z6067 u70 70),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3152 127),(R Z6906 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4458,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1496,Z5451,Z1496,Z1496⟩,⟨Z2497,Z6204,Z2497,Z2497⟩,⟨(R u127 Z3297 127),Z7111,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4669 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5668 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,Z6416,Z2684,Z2684⟩,⟨Z3604,Z7277,Z3604,Z3604⟩⟩,⟨⟨Z1048,(R (R (R Z4862 u36 36) u72 72) u100 100),Z1048,Z1048⟩,⟨(R (R Z2051 u36 36) u38 38),Z5823,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),Z6567,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3823,Z7677,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4288 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1306,(R Z5337 u90 90),Z1306,Z1306⟩,⟨Z2327,(R Z6090 u70 70),Z2327,Z2327⟩,⟨Z3209,(R Z6945 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1513,(R Z5509 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2529 113),Z6234,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z7154,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z768 15),Z4706,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),(R (R Z5714 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 Z2781 118),Z6455,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3645,Z7422,Z3645,Z3645⟩⟩,⟨⟨Z1081,(R Z4897 u72 72),Z1081,Z1081⟩,⟨Z2109,(R Z5847 u106 106),Z2109,Z2109⟩,⟨(R Z3012 u106 106),Z6615,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3880,Z7724,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z261,Z4340,Z261,Z261⟩,⟨Z1389,Z5371,Z1389,Z1389⟩,⟨Z2367,Z6136,Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R Z7023 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4568 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1541,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1541,Z1541⟩,⟨(R u49 Z2550 49),Z6272,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7201,Z3489,Z3489⟩⟩,⟨⟨(R Z885 u20 20),(R Z4784 u72 72),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1923,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1923,Z1923⟩,⟨Z2806,Z6500,Z2806,Z2806⟩,⟨Z3694,Z7587,Z3694,Z3694⟩⟩,⟨⟨(R Z1176 u88 88),(R (R Z5108 u90 90) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,Z5871,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z6643,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R (R Z4010 u36 36) u72 72) u100 100),Z7755,(R (R (R Z4010 u36 36) u72 72) u100 100),(R (R (R Z4010 u36 36) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4404 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5403,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6174,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7070,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z716,Z4636,Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5609 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6312,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3550,Z7237,Z3550,Z3550⟩⟩,⟨⟨(R Z969 u67 67),(R Z4810 u72 72),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2009,(R (R Z5777 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2891,Z6540,Z2891,Z2891⟩,⟨Z3742,Z7639,Z3742,Z3742⟩⟩,⟨⟨(R u24 (R Z1207 u20 20) 24),Z5167,(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2214,(R Z6040 u70 70),Z2214,Z2214⟩,⟨Z3111,Z6688,Z3111,Z3111⟩,⟨(R Z4048 u72 72),Z7809,(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4180,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1294,(R (R Z5317 u36 36) u100 100),Z1294,Z1294⟩,⟨(R u76 Z2275 76),(R Z6074 u70 70),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3163 127),(R Z6912 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z484,Z4470,Z484,Z484⟩,⟨Z1501,Z5461,Z1501,Z1501⟩,⟨Z2504,Z6211,Z2504,Z2504⟩,⟨Z3317,Z7115,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z4676,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5681,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2700,Z6426,Z2700,Z2700⟩,⟨Z3616,Z7286,Z3616,Z3616⟩⟩,⟨⟨Z1057,(R (R (R Z4866 u36 36) u72 72) u100 100),Z1057,Z1057⟩,⟨(R u102 Z2058 102),Z5831,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2961,Z6580,Z2961,Z2961⟩,⟨Z3854,Z7684,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4298,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1311,(R Z5345 u106 106),Z1311,Z1311⟩,⟨Z2345,(R Z6099 u70 70),Z2345,Z2345⟩,⟨(R u118 Z3218 118),(R Z6977 u70 70),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4512,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1517,(R Z5521 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2533 113),Z6246,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z7162,Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4716,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1817 u67 67),(R Z5733 u106 106),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u118 Z2788 118),Z6464,(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3661,Z7446,Z3661,Z3661⟩⟩,⟨⟨(R u24 Z1088 24),(R Z4903 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2131 u106 106),(R Z5851 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6620,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3886,Z7736,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z300,Z4356,Z300,Z300⟩,⟨Z1394,(R (R Z5376 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u102 Z2376 102),Z6143,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3252 127),Z7040,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4576 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1548 u90 90),(R Z5562 u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2570 113),Z6280,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,Z7218,Z3496,Z3496⟩⟩,⟨⟨Z889,(R Z4788 u72 72),Z889,Z889⟩,⟨(R u118 (R u102 Z1962 102) 118),(R (R Z5765 u36 36) u100 100),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u127 Z2834 127),Z6507,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,Z7607,Z3703,Z3703⟩⟩,⟨⟨Z1181,Z5127,Z1181,Z1181⟩,⟨Z2150,Z5890,Z2150,Z2150⟩,⟨Z3073,Z6652,Z3073,Z3073⟩,⟨(R (R Z4022 u72 72) u106 106),Z7762,(R (R Z4022 u72 72) u106 106),(R (R Z4022 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z4418 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z5411,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6186,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z7096,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4646,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1653 u88 88),(R (R Z5615 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),Z6328,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,Z7241,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z1005 84),(R (R (R Z4819 u72 72) u90 90) u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2019,(R (R Z5782 u36 36) u100 100),Z2019,Z2019⟩,⟨Z2902,Z6547,Z2902,Z2902⟩,⟨Z3756,Z7646,Z3756,Z3756⟩⟩,⟨⟨Z1256,(R Z5175 u106 106),Z1256,Z1256⟩,⟨Z2236,(R Z6050 u70 70),Z2236,Z2236⟩,⟨Z3118,Z6697,Z3118,Z3118⟩,⟨Z4140,Z7822,Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4256,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1298,Z5326,Z1298,Z1298⟩,⟨Z2295,(R Z6079 u70 70),Z2295,Z2295⟩,⟨Z3177,(R Z6921 u70 70),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨Z1505,(R (R Z5470 u36 36) u100 100),Z1505,Z1505⟩,⟨(R u49 Z2514 49),Z6219,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z7123,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),Z4684,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z5698,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6436,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3632,Z7331,Z3632,Z3632⟩⟩,⟨⟨Z1071,(R (R Z4885 u72 72) u106 106),Z1071,Z1071⟩,⟨Z2083,(R Z5838 u106 106),Z2083,Z2083⟩,⟨Z2981,Z6597,Z2981,Z2981⟩,⟨Z3866,Z7692,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4306,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1356,(R (R Z5353 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2351,Z6108,Z2351,Z2351⟩,⟨(R u118 Z3223 118),(R Z6985 u70 70),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u76 Z614 76),Z4542,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1526,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1526,Z1526⟩,⟨(R u113 Z2537 113),Z6254,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3454,Z7171,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4724,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z5739,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6476,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3668,Z7485,Z3668,Z3668⟩⟩,⟨⟨(R u118 Z1109 118),Z5083,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2137,Z5856,Z2137,Z2137⟩,⟨(R u63 Z3025 63),Z6631,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z3992 u72 72),Z7744,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z4372 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1407,(R (R Z5380 u36 36) u100 100),Z1407,Z1407⟩,⟨Z2384,Z6152,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z7046,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,(R (R Z4588 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1552 u90 90),(R (R Z5571 u90 90) u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6292,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3503,Z7223,Z3503,Z3503⟩⟩,⟨⟨Z934,(R Z4795 u72 72),Z934,Z934⟩,⟨Z1977,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6522,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3725,Z7617,Z3725,Z3725⟩⟩,⟨⟨(R u24 Z1190 24),(R Z5141 u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2154,Z5943,Z2154,Z2154⟩,⟨Z3087,Z6663,Z3087,Z3087⟩,⟨(R Z4030 u72 72),Z7783,(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z4430 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1468,Z5416,Z1468,Z1468⟩,⟨Z2465,Z6194,Z2465,Z2465⟩,⟨(R u63 Z3273 63),Z7101,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4653 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),Z5639,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2647,Z6404,Z2647,Z2647⟩,⟨Z3579,Z7250,Z3579,Z3579⟩⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),(R (R (R Z4839 u36 36) u72 72) u100 100),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨Z2027,(R (R Z5786 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u49 Z2921 49),Z6552,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3762,Z7662,Z3762,Z3762⟩⟩,⟨⟨Z1274,Z5179,Z1274,Z1274⟩,⟨Z2241,(R Z6056 u70 70),Z2241,Z2241⟩,⟨Z3122,Z6708,Z3122,Z3122⟩,⟨(R (R Z4150 u36 36) u100 100),Z7831,(R (R Z4150 u36 36) u100 100),(R (R Z4150 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4268,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1302,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1302,Z1302⟩,⟨Z2312,(R Z6084 u70 70),Z2312,Z2312⟩,⟨Z3200,(R Z6935 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4492,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1509,Z5499,Z1509,Z1509⟩,⟨(R u113 Z2525 113),Z6224,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z7132,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z761 15),Z4694,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5710 u36 36) u100 100) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z6448,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,Z7355,Z3639,Z3639⟩⟩,⟨⟨Z1076,(R Z4891 u72 72),Z1076,Z1076⟩,⟨Z2104,(R Z5843 u106 106),Z2104,Z2104⟩,⟨Z2990,Z6603,Z2990,Z2990⟩,⟨Z3875,Z7711,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4324,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1367,(R Z5366 u106 106),Z1367,Z1367⟩,⟨Z2358,Z6128,Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z6994 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4560 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1534,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z1534,Z1534⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,Z7191,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4752 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),Z5746,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 Z2797 118),Z6492,(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3688,Z7573,Z3688,Z3688⟩⟩,⟨⟨Z1129,(R Z5102 u90 90),Z1129,Z1129⟩,⟨Z2141,Z5864,Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z6638,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z4002 u72 72),Z7750,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),(R Z4392 u90 90),(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨(R u76 Z1426 76),(R Z5398 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2394 102),Z6160,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3260 127),Z7058,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,Z4628,Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5583 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6304,Z2594,Z2594⟩,⟨Z3524,Z7231,Z3524,Z3524⟩⟩,⟨⟨(R Z941 u20 20),(R Z4802 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1989,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1989,Z1989⟩,⟨Z2859,Z6535,Z2859,Z2859⟩,⟨Z3733,Z7629,Z3733,Z3733⟩⟩,⟨⟨(R u24 Z1197 24),(R (R Z5154 u36 36) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2193,(R Z6034 u70 70),Z2193,Z2193⟩,⟨Z3099,Z6675,Z3099,Z3099⟩,⟨(R Z4038 u72 72),Z7802,(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z4444 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1478,Z1478⟩,⟨Z2477,Z6199,Z2477,Z2477⟩,⟨(R u127 Z3293 127),Z7107,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4660 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5653 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6410,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3593,Z7267,Z3593,Z3593⟩⟩,⟨⟨Z1025,(R Z4856 u72 72),Z1025,Z1025⟩,⟨Z2038,(R Z5818 u106 106),Z2038,Z2038⟩,⟨(R u113 Z2943 113),Z6558,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,Z7670,Z3774,Z3774⟩⟩,⟨⟨(R Z1285 u90 90),Z5187,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2248,(R Z6062 u70 70),Z2248,Z2248⟩,⟨(R u63 Z3128 63),(R Z6900 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4164 u106 106),Z7845,(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4174,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1291,Z5192,Z1291,Z1291⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6068 u70 70),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3153 127),(R Z6907 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4460,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1497,(R (R Z5454 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2501,Z6206,Z2501,Z2501⟩,⟨(R u127 Z3298 127),Z7112,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4670 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5669 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2688 84),Z6420,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3613,Z7278,Z3613,Z3613⟩⟩,⟨⟨Z1051,(R (R (R Z4863 u36 36) u72 72) u100 100),Z1051,Z1051⟩,⟨(R (R Z2052 u36 36) u38 38),Z5824,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),Z6568,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3842,Z7678,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4290,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,(R Z5339 u90 90),Z1307,Z1307⟩,⟨Z2342,(R Z6091 u70 70),Z2342,Z2342⟩,⟨(R u118 Z3212 118),(R Z6960 u70 70),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4504,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1514,(R Z5510 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z6236,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7157,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4708,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5715 u36 36) u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6456,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3647,Z7429,Z3647,Z3647⟩⟩,⟨⟨Z1082,(R Z4898 u72 72),Z1082,Z1082⟩,⟨Z2121,(R Z5848 u106 106),Z2121,Z2121⟩,⟨(R Z3013 u90 90),Z6616,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3881,Z7726,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4344 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1390,Z5372,Z1390,Z1390⟩,⟨(R Z2369 u38 38),Z6139,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3249 127),(R Z7026 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4570 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1542,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2551 49),Z6274,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,Z7215,Z3491,Z3491⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4785 u72 72) u90 90),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R (R Z5762 u36 36) u100 100),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u63 Z2814 63),Z6503,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,Z7590,Z3697,Z3697⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5112 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,Z5872,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z6644,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R (R Z4012 u36 36) u72 72) u100 100),Z7758,(R (R (R Z4012 u36 36) u72 72) u100 100),(R (R (R Z4012 u36 36) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4408 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1438 84),Z5404,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6176,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z7077,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4638,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1606,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6320,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,Z7238,Z3553,Z3553⟩⟩,⟨⟨(R u84 (R u68 Z999 68) 84),(R Z4811 u72 72),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z2010,(R (R Z5779 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u118 Z2896 118),Z6542,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3745,Z7640,Z3745,Z3745⟩⟩,⟨⟨Z1235,Z5168,Z1235,Z1235⟩,⟨Z2217,(R Z6042 u70 70),Z2217,Z2217⟩,⟨Z3112,Z6690,Z3112,Z3112⟩,⟨Z4128,Z7811,Z4128,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4184,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1295,(R Z5320 u106 106),Z1295,Z1295⟩,⟨(R u76 Z2278 76),(R Z6075 u70 70),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3164 127),(R Z6913 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4474 u36 36) u100 100),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1502,Z5462,Z1502,Z1502⟩,⟨Z2505,Z6212,Z2505,Z2505⟩,⟨Z3318,Z7117,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),Z4678,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5689 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),Z6428,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3618,Z7289,Z3618,Z3618⟩⟩,⟨⟨Z1058,(R (R (R Z4867 u36 36) u72 72) u100 100),Z1058,Z1058⟩,⟨(R u102 Z2059 102),Z5833,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2965,Z6584,Z2965,Z2965⟩,⟨Z3860,Z7688,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4300,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,Z5348,Z1341,Z1341⟩,⟨Z2347,(R Z6100 u70 70),Z2347,Z2347⟩,⟨(R u118 Z3220 118),(R Z6978 u70 70),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R (R Z4514 u36 36) u100 100),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1518,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1518,Z1518⟩,⟨(R u113 Z2534 113),Z6248,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z7163,Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4718,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1871,(R Z5734 u106 106),Z1871,Z1871⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6467,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3663,Z7456,Z3663,Z3663⟩⟩,⟨⟨(R u24 Z1090 24),(R Z5074 u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2133 u106 106),(R Z5852 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6627,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨(R Z3978 u72 72),Z7737,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4360,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1395,(R (R Z5377 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2377,Z6144,Z2377,Z2377⟩,⟨(R u127 Z3253 127),Z7041,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4578 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1549 u90 90),(R (R Z5567 u90 90) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2571 113),Z6282,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3498,Z7220,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z903 84),(R (R (R Z4789 u36 36) u72 72) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R (R Z5766 u36 36) u100 100),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u127 Z2840 127),Z6508,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,Z7611,Z3706,Z3706⟩⟩,⟨⟨(R u24 Z1184 24),(R (R Z5128 u36 36) u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2151,Z5902,Z2151,Z2151⟩,⟨Z3082,Z6655,Z3082,Z3082⟩,⟨(R (R Z4024 u72 72) u106 106),Z7765,(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4420 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z5413,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6188,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z7097,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4648,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1654 u88 88),(R (R Z5616 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2634 113),Z6336,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,Z7243,Z3572,Z3572⟩⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),(R (R Z4825 u72 72) u90 90),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨Z2022,(R (R Z5783 u36 36) u100 100),Z2022,Z2022⟩,⟨(R Z2910 u88 88),Z6548,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3758,Z7647,Z3758,Z3758⟩⟩,⟨⟨Z1257,(R Z5176 u106 106),Z1257,Z1257⟩,⟨Z2237,(R Z6051 u70 70),Z2237,Z2237⟩,⟨Z3119,Z6699,Z3119,Z3119⟩,⟨Z4142,Z7824,Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4258 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1299,(R Z5327 u90 90),Z1299,Z1299⟩,⟨Z2300,(R Z6080 u70 70),Z2300,Z2300⟩,⟨Z3196,(R Z6927 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z529 15),(R Z4486 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1506,(R (R Z5472 u36 36) u100 100),Z1506,Z1506⟩,⟨(R u49 Z2515 49),Z6220,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7127,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),Z4688,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,Z5701,Z1783,Z1783⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6438,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3633,Z7338,Z3633,Z3633⟩⟩,⟨⟨Z1072,(R (R Z4886 u72 72) u106 106),Z1072,Z1072⟩,⟨Z2084,(R Z5839 u106 106),Z2084,Z2084⟩,⟨Z2984,Z6598,Z2984,Z2984⟩,⟨Z3868,Z7696,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4308,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1363,(R Z5356 u106 106),Z1363,Z1363⟩,⟨Z2352,Z6120,Z2352,Z2352⟩,⟨Z3226,(R Z6987 u70 70),Z3226,Z3226⟩⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨Z1528,(R Z5539 u90 90),Z1528,Z1528⟩,⟨(R u113 Z2538 113),Z6255,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z7177,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4726,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),Z5740,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u118 Z2794 118),Z6482,(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3670,Z7567,Z3670,Z3670⟩⟩,⟨⟨(R u118 Z1111 118),Z5087,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2138,Z5858,Z2138,Z2138⟩,⟨(R u63 Z3037 63),Z6632,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R Z3994 u72 72) u90 90),Z7747,(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4376 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1416 u20 20),(R (R Z5381 u36 36) u100 100),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u102 Z2388 102),Z6155,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3257 127),Z7048,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R Z4622 u106 106),Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6298,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,Z7224,Z3505,Z3505⟩⟩,⟨⟨Z935,(R Z4796 u72 72),Z935,Z935⟩,⟨Z1978,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6524,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3726,Z7618,Z3726,Z3726⟩⟩,⟨⟨(R u24 Z1191 24),Z5147,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2155,(R Z6030 u70 70),Z2155,Z2155⟩,⟨Z3088,Z6664,Z3088,Z3088⟩,⟨(R Z4032 u72 72),Z7786,(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z4432 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1469,Z5417,Z1469,Z1469⟩,⟨Z2467,Z6195,Z2467,Z2467⟩,⟨(R u63 Z3274 63),Z7102,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4654 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,Z5643,Z1659,Z1659⟩,⟨(R Z2669 u20 20),Z6406,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3585,Z7252,Z3585,Z3585⟩⟩,⟨⟨(R u84 (R u68 Z1016 68) 84),(R (R (R Z4849 u36 36) u72 72) u100 100),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨Z2028,(R (R Z5787 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u49 Z2926 49),Z6554,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3763,Z7666,Z3763,Z3763⟩⟩,⟨⟨Z1280,Z5183,Z1280,Z1280⟩,⟨Z2242,(R Z6058 u70 70),Z2242,Z2242⟩,⟨Z3123,(R Z6884 u70 70),Z3123,Z3123⟩,⟨(R (R Z4152 u36 36) u100 100),Z7833,(R (R Z4152 u36 36) u100 100),(R (R Z4152 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4270,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1303,(R (R Z5333 u90 90) u106 106),Z1303,Z1303⟩,⟨Z2318,(R Z6086 u70 70),Z2318,Z2318⟩,⟨(R Z3201 u54 54),(R Z6939 u70 70),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4494,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1510,Z5502,Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6230,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,Z7133,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R (R Z5711 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6450,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,Z7356,Z3641,Z3641⟩⟩,⟨⟨(R u24 Z1077 24),(R Z4894 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2105,(R Z5844 u106 106),Z2105,Z2105⟩,⟨Z2991,Z6608,Z2991,Z2991⟩,⟨Z3876,Z7718,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4328,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,Z5368,Z1369,Z1369⟩,⟨Z2360,Z6130,Z2360,Z2360⟩,⟨(R u63 Z3239 63),(R Z6997 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1535,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1535,Z1535⟩,⟨(R u49 Z2544 49),Z6262,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,Z7195,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4758 u36 36) u72 72) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5747,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6494,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,⟨Z3689,Z7574,Z3689,Z3689⟩⟩,⟨⟨(R u24 Z1130 24),(R Z5103 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2142,Z5865,Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z6639,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z4004 u72 72),Z7751,(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨(R u24 Z356 24),(R (R Z4396 u90 90) u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5399 u106 106),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2397 u106 106),Z6168,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3261 127),Z7062,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,Z4630,Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5585 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6308,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,Z7233,Z3525,Z3525⟩⟩,⟨⟨(R u84 Z948 84),(R (R (R Z4803 u36 36) u72 72) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1999,(R (R Z5774 u36 36) u100 100),Z1999,Z1999⟩,⟨(R u24 Z2878 24),Z6536,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3735,Z7631,Z3735,Z3735⟩⟩,⟨⟨(R u24 Z1198 24),(R (R Z5155 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2209,(R Z6035 u70 70),Z2209,Z2209⟩,⟨Z3105,Z6676,Z3105,Z3105⟩,⟨(R Z4040 u72 72),Z7803,(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨Z455,Z4448,Z455,Z455⟩,⟨Z1481,(R (R Z5424 u90 90) u106 106),Z1481,Z1481⟩,⟨Z2478,Z6200,Z2478,Z2478⟩,⟨(R u127 Z3294 127),Z7108,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4662 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,Z6411,Z2678,Z2678⟩,⟨Z3595,Z7273,Z3595,Z3595⟩⟩,⟨⟨Z1037,(R Z4857 u72 72),Z1037,Z1037⟩,⟨Z2039,(R Z5819 u106 106),Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z6559,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3793,Z7672,Z3793,Z3793⟩⟩,⟨⟨(R Z1286 u90 90),Z5188,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2254,(R Z6063 u70 70),Z2254,Z2254⟩,⟨(R u63 Z3136 63),(R Z6901 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z4166,Z7847,Z4166,Z4166⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4176,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1292,(R Z5313 u90 90),Z1292,Z1292⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6070 u70 70),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3154 127),(R Z6908 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4464,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1499,(R Z5457 u106 106),Z1499,Z1499⟩,⟨Z2502,Z6207,Z2502,Z2502⟩,⟨(R u127 Z3299 127),Z7113,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4672 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R (R Z5670 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u84 Z2691 84),Z6422,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3614,Z7282,Z3614,Z3614⟩⟩,⟨⟨Z1052,(R (R (R Z4864 u36 36) u72 72) u100 100),Z1052,Z1052⟩,⟨(R (R Z2053 u36 36) u38 38),Z5826,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),Z6574,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3847,Z7679,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4292,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1308,Z5341,Z1308,Z1308⟩,⟨Z2343,(R Z6092 u70 70),Z2343,Z2343⟩,⟨(R u118 Z3214 118),(R Z6970 u70 70),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4508,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1515,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1515,Z1515⟩,⟨(R u113 Z2531 113),Z6242,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3415,Z7158,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z787 79),Z4710,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5716 u36 36) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u118 Z2783 118),Z6460,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3649,Z7437,Z3649,Z3649⟩⟩,⟨⟨Z1084,(R Z4899 u72 72),Z1084,Z1084⟩,⟨Z2125,(R Z5849 u106 106),Z2125,Z2125⟩,⟨(R (R Z3014 u90 90) u106 106),Z6618,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3882,Z7731,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4348,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1392,(R (R Z5374 u36 36) u100 100),Z1392,Z1392⟩,⟨(R Z2370 u38 38),Z6140,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3250 127),(R Z7027 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4572 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1546,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1546,Z1546⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6276,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3493,Z7216,Z3493,Z3493⟩⟩,⟨⟨(R Z887 u20 20),(R Z4786 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R Z5763 u36 36) u100 100),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u63 Z2815 63),Z6504,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3699,Z7596,Z3699,Z3699⟩⟩,⟨⟨(R Z1179 u88 88),(R Z5114 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2147,Z5882,Z2147,Z2147⟩,⟨(R u127 Z3063 127),Z6649,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4018 u72 72),Z7759,(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z421 1),(R Z4410 u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1439 76),Z5408,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6182,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),Z7081,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4640,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u24 Z1617 24),(R (R Z5613 u36 36) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2623 113),Z6322,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3559,Z7239,Z3559,Z3559⟩⟩,⟨⟨(R u84 Z1000 84),(R (R Z4814 u72 72) u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2015,(R (R Z5780 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u118 Z2897 118),Z6543,(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3746,Z7642,Z3746,Z3746⟩⟩,⟨⟨Z1236,(R Z5173 u106 106),Z1236,Z1236⟩,⟨Z2223,(R Z6043 u70 70),Z2223,Z2223⟩,⟨Z3113,Z6691,Z3113,Z3113⟩,⟨(R Z4136 u90 90),Z7814,(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4186,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1296,Z5324,Z1296,Z1296⟩,⟨(R u76 Z2287 76),(R Z6076 u70 70),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3165 127),(R Z6914 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4476 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1503,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6215,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,Z7118,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),Z4680,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),(R Z5692 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2717 49),Z6432,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3619,Z7291,Z3619,Z3619⟩⟩,⟨⟨Z1063,(R Z4880 u72 72),Z1063,Z1063⟩,⟨(R u102 Z2070 102),Z5836,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2977,Z6588,Z2977,Z2977⟩,⟨Z3861,Z7690,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,Z4302,Z194,Z194⟩,⟨Z1343,Z5350,Z1343,Z1343⟩,⟨Z2348,Z6104,Z2348,Z2348⟩,⟨(R u118 Z3221 118),(R Z6981 u70 70),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4516 u36 36) u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1519,(R (R Z5525 u90 90) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2535 113),Z6250,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,Z7166,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z794 79),Z4720,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1885,(R Z5735 u106 106),Z1885,Z1885⟩,⟨(R u118 Z2790 118),Z6472,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3665,Z7480,Z3665,Z3665⟩⟩,⟨⟨Z1093,(R (R Z5078 u36 36) u100 100),Z1093,Z1093⟩,⟨(R Z2134 u106 106),Z5853,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩,⟨(R Z3980 u72 72),Z7740,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4364,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1398,(R (R Z5378 u36 36) u100 100),Z1398,Z1398⟩,⟨(R u102 Z2382 102),Z6148,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3254 127),Z7042,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R (R Z4580 u36 36) u100 100),Z671,Z671⟩,⟨Z1550,(R (R Z5568 u90 90) u106 106),Z1550,Z1550⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6284,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3500,Z7221,Z3500,Z3500⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z4792 u72 72) u106 106),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R (R Z5767 u36 36) u100 100),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u127 Z2841 127),Z6512,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3718,Z7614,Z3718,Z3718⟩⟩,⟨⟨(R u24 Z1185 24),Z5137,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2152,Z5911,Z2152,Z2152⟩,⟨Z3085,Z6656,Z3085,Z3085⟩,⟨(R Z4026 u72 72),Z7781,(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4422,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,Z5414,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6190,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z7098,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4650 u106 106),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1655,(R Z5634 u106 106),Z1655,Z1655⟩,⟨(R u113 Z2636 113),Z6338,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,Z7245,Z3575,Z3575⟩⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),(R (R (R Z4828 u36 36) u72 72) u100 100),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨Z2024,(R (R Z5784 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2912,Z6550,Z2912,Z2912⟩,⟨Z3759,Z7648,Z3759,Z3759⟩⟩,⟨⟨Z1259,(R Z5177 u106 106),Z1259,Z1259⟩,⟨Z2238,(R Z6052 u70 70),Z2238,Z2238⟩,⟨Z3120,Z6700,Z3120,Z3120⟩,⟨Z4144,Z7826,Z4144,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4260 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1300,(R Z5328 u90 90),Z1300,Z1300⟩,⟨Z2302,(R Z6082 u70 70),Z2302,Z2302⟩,⟨(R Z3198 u54 54),(R Z6931 u70 70),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4488 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,Z5485,Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z6222,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z7130,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),Z4690,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),Z5704,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6440,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3635,Z7346,Z3635,Z3635⟩⟩,⟨⟨Z1074,(R (R Z4887 u72 72) u106 106),Z1074,Z1074⟩,⟨Z2089,(R Z5840 u106 106),Z2089,Z2089⟩,⟨Z2986,Z6600,Z2986,Z2986⟩,⟨Z3873,Z7700,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4312,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,Z5362,Z1364,Z1364⟩,⟨Z2354,Z6124,Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R Z6989 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4548,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,(R Z5541 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2540 113),Z6256,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7183,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4728,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z5743,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6484,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,⟨Z3680,Z7569,Z3680,Z3680⟩⟩,⟨⟨(R u118 Z1120 118),(R Z5088 u90 90),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2139,Z5859,Z2139,Z2139⟩,⟨(R u127 Z3045 127),Z6635,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z3998 u72 72),Z7748,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z4378 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5391,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u102 Z2389 102),Z6156,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3258 127),Z7050,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,(R Z4624 u106 106),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5577 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2576 113),Z6300,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3517,Z7226,Z3517,Z3517⟩⟩,⟨⟨(R Z939 u20 20),(R Z4797 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1980,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1980,Z1980⟩,⟨(R u127 Z2850 127),Z6531,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3727,Z7623,Z3727,Z3727⟩⟩,⟨⟨(R u24 Z1192 24),(R (R Z5152 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2156,(R Z6031 u70 70),Z2156,Z2156⟩,⟨Z3091,Z6669,Z3091,Z3091⟩,⟨(R Z4034 u72 72),Z7790,(R Z4034 u72 72),(R Z4034 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4438,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,(R Z5419 u90 90),Z1470,Z1470⟩,⟨Z2475,Z6196,Z2475,Z2475⟩,⟨(R u127 Z3291 127),Z7104,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4656 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5646,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6407,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3589,Z7256,Z3589,Z3589⟩⟩,⟨⟨(R (R u84 Z1018 84) u88 88),(R (R Z4852 u72 72) u106 106),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2029,(R (R Z5788 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6555,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,Z7668,Z3764,Z3764⟩⟩,⟨⟨(R Z1282 u90 90),Z5185,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,(R Z6059 u70 70),Z2243,Z2243⟩,⟨Z3124,(R Z6889 u70 70),Z3124,Z3124⟩,⟨Z4160,Z7836,Z4160,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4274 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1304,(R Z5335 u90 90),Z1304,Z1304⟩,⟨Z2319,(R Z6087 u70 70),Z2319,Z2319⟩,⟨(R Z3203 u54 54),(R Z6941 u70 70),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z550 79),Z4496,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1511,Z5503,Z1511,Z1511⟩,⟨(R u113 Z2527 113),Z6231,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z7136,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z766 15),Z4698,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1791,(R (R Z5712 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6452,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,Z7361,Z3642,Z3642⟩⟩,⟨⟨(R u24 Z1078 24),(R Z4895 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2107,(R Z5845 u106 106),Z2107,Z2107⟩,⟨Z2992,Z6611,Z2992,Z2992⟩,⟨Z3878,Z7722,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4330 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,Z5369,Z1371,Z1371⟩,⟨Z2361,Z6131,Z2361,Z2361⟩,⟨(R u63 Z3240 63),(R Z7016 u70 70),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6264,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,Z7197,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4765 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1907 102),Z5749,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6495,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3690,Z7577,Z3690,Z3690⟩⟩,⟨⟨Z1167,(R Z5104 u90 90),Z1167,Z1167⟩,⟨Z2143,Z5868,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z6640,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4006 u72 72),Z7753,(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨(R u24 Z369 24),(R Z4398 u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u84 Z1429 84),(R Z5400 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,Z6170,Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7063,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,Z4632,Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5588 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6310,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3546,Z7234,Z3546,Z3546⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4806 u72 72) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2002,(R (R Z5775 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u118 Z2886 118),Z6538,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3739,Z7636,Z3739,Z3739⟩⟩,⟨⟨(R u24 Z1202 24),(R (R Z5156 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2210,(R Z6036 u70 70),Z2210,Z2210⟩,⟨Z3108,Z6680,Z3108,Z3108⟩,⟨(R Z4044 u72 72),Z7804,(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨Z459,Z4452,Z459,Z459⟩,⟨Z1494,Z5443,Z1494,Z1494⟩,⟨Z2479,Z6202,Z2479,Z2479⟩,⟨(R u127 Z3295 127),Z7109,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4664 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2680 84),Z6412,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3596,Z7274,Z3596,Z3596⟩⟩,⟨⟨Z1044,(R (R (R Z4860 u36 36) u72 72) u100 100),Z1044,Z1044⟩,⟨Z2040,(R Z5821 u106 106),Z2040,Z2040⟩,⟨(R u113 Z2947 113),Z6560,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3794,Z7673,Z3794,Z3794⟩⟩,⟨⟨Z1287,Z5189,Z1287,Z1287⟩,⟨(R Z2263 u36 36),(R Z6064 u70 70),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3140 63),(R Z6902 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4178,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1293,Z5316,Z1293,Z1293⟩,⟨Z2274,(R Z6071 u70 70),Z2274,Z2274⟩,⟨(R u127 Z3162 127),(R Z6910 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4468,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,Z5460,Z1500,Z1500⟩,⟨Z2503,Z6208,Z2503,Z2503⟩,⟨(R u127 Z3300 127),Z7114,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4674,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5671 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2694 u100 100),Z6423,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3615,Z7283,Z3615,Z3615⟩⟩,⟨⟨Z1053,(R (R (R Z4865 u36 36) u72 72) u100 100),Z1053,Z1053⟩,⟨(R Z2055 u36 36),Z5827,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2958 113),Z6576,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3848,Z7681,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4296,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1309,(R (R Z5342 u36 36) u100 100),Z1309,Z1309⟩,⟨Z2344,(R Z6098 u70 70),Z2344,Z2344⟩,⟨Z3215,(R Z6971 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4510,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1516,(R (R Z5514 u90 90) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z6244,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z7159,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z788 79),Z4712,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5729,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6463,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3651,Z7439,Z3651,Z3651⟩⟩,⟨⟨(R u24 Z1087 24),(R Z4901 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2130 u106 106),(R Z5850 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6619,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3885,Z7734,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4352,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1393,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1393,Z1393⟩,⟨(R Z2373 u38 38),Z6142,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3251 127),(R Z7033 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4574 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1547 u90 90),(R Z5560 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2569 113),Z6278,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,Z7217,Z3495,Z3495⟩⟩,⟨⟨(R Z888 u20 20),(R Z4787 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R (R Z5764 u36 36) u100 100),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u63 Z2826 63),Z6506,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,Z7604,Z3701,Z3701⟩⟩,⟨⟨(R Z1180 u88 88),(R (R Z5117 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2148,Z5883,Z2148,Z2148⟩,⟨Z3071,Z6651,Z3071,Z3071⟩,⟨(R Z4020 u72 72),Z7760,(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z4412 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5410,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6184,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),Z7095,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z720,Z4644,Z720,Z720⟩,⟨Z1629,(R (R Z5614 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2624 113),Z6323,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3561,Z7240,Z3561,Z3561⟩⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R (R (R (R Z4816 u36 36) u72 72) u90 90) u100 100),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨Z2016,(R (R Z5781 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u118 Z2899 118),Z6544,(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨Z3749,Z7645,Z3749,Z3749⟩⟩,⟨⟨Z1248,(R Z5174 u106 106),Z1248,Z1248⟩,⟨Z2229,(R Z6044 u70 70),Z2229,Z2229⟩,⟨Z3117,Z6692,Z3117,Z3117⟩,⟨Z4138,Z7818,Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4188,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1297,Z5325,Z1297,Z1297⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6078 u70 70),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3166 127),(R Z6916 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z4482,(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨Z1504,(R (R Z5469 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6216,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,Z7122,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z753 79),Z4682,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),Z5694,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),Z6434,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7325,Z3620,Z3620⟩⟩,⟨⟨Z1069,(R (R Z4884 u72 72) u106 106),Z1069,Z1069⟩,⟨(R (R Z2081 u72 72) u100 100),Z5837,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2978,Z6592,Z2978,Z2978⟩,⟨Z3864,Z7691,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4304,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,Z5352,Z1355,Z1355⟩,⟨Z2349,Z6106,Z2349,Z2349⟩,⟨Z3222,(R Z6982 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),Z4538,(R u76 (R u68 Z611 68) 76),(R u76 (R u68 Z611 68) 76)⟩,⟨Z1520,(R Z5531 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z6252,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,Z7169,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4722,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),(R Z5737 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6474,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3666,Z7482,Z3666,Z3666⟩⟩,⟨⟨Z1107,(R Z5081 u106 106),Z1107,Z1107⟩,⟨Z2135,Z5855,Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6630,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z3986 u72 72),Z7743,(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4368,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1401,(R (R Z5379 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u102 Z2383 102),Z6151,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3255 127),Z7043,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,(R (R Z4584 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1551 u90 90),(R (R Z5569 u90 90) u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6290,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3501,Z7222,Z3501,Z3501⟩⟩,⟨⟨Z917,(R Z4794 u72 72),Z917,Z917⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u127 Z2846 127),Z6520,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3722,Z7615,Z3722,Z3722⟩⟩,⟨⟨(R u24 Z1186 24),(R (R Z5138 u36 36) u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2153,Z5922,Z2153,Z2153⟩,⟨Z3086,Z6660,Z3086,Z3086⟩,⟨(R Z4028 u72 72),Z7782,(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4424,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,Z5415,Z1465,Z1465⟩,⟨Z2454,Z6192,Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z7100,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4652 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1656 u88 88),(R Z5637 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,Z6340,Z2645,Z2645⟩,⟨Z3578,Z7247,Z3578,Z3578⟩⟩,⟨⟨(R u84 Z1011 84),(R Z4835 u72 72),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2025,(R (R Z5785 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u49 Z2920 49),Z6551,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3760,Z7651,Z3760,Z3760⟩⟩,⟨⟨Z1260,Z5178,Z1260,Z1260⟩,⟨Z2240,(R Z6054 u70 70),Z2240,Z2240⟩,⟨Z3121,Z6707,Z3121,Z3121⟩,⟨Z4146,Z7829,Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4264,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1301,(R Z5329 u90 90),Z1301,Z1301⟩,⟨Z2303,(R Z6083 u70 70),Z2303,Z2303⟩,⟨(R Z3199 u54 54),(R Z6934 u70 70),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4490,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1508,(R Z5491 u106 106),Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z6223,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R (R Z5709 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6446,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3637,Z7348,Z3637,Z3637⟩⟩,⟨⟨Z1075,(R (R Z4888 u72 72) u106 106),Z1075,Z1075⟩,⟨Z2096,(R Z5842 u106 106),Z2096,Z2096⟩,⟨Z2989,Z6602,Z2989,Z2989⟩,⟨Z3874,Z7707,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4320,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,(R (R Z5363 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2355,Z6127,Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R Z6991 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4550,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1530,Z1530⟩,⟨Z2541,Z6258,Z2541,Z2541⟩,⟨Z3460,Z7190,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4732,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,Z5744,Z1897,Z1897⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6490,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3686,Z7571,Z3686,Z3686⟩⟩,⟨⟨(R (R Z1123 u70 70) u88 88),(R (R Z5092 u36 36) u100 100),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2140,Z5863,Z2140,Z2140⟩,⟨(R u127 Z3049 127),Z6636,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z4000 u72 72),Z7749,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u84 Z1425 84),(R Z5397 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2390,Z6159,Z2390,Z2390⟩,⟨(R u127 Z3259 127),Z7052,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z692,Z4626,Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5580 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2577 113),Z6302,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3519,Z7227,Z3519,Z3519⟩⟩,⟨⟨(R Z940 u20 20),(R Z4798 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1983,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1983,Z1983⟩,⟨(R u127 Z2852 127),Z6532,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3729,Z7626,Z3729,Z3729⟩⟩,⟨⟨(R u24 Z1196 24),(R (R Z5153 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2191,(R Z6032 u70 70),Z2191,Z2191⟩,⟨Z3094,Z6672,Z3094,Z3094⟩,⟨(R Z4036 u72 72),Z7793,(R Z4036 u72 72),(R Z4036 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4440,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R Z5420 u90 90),Z1471,Z1471⟩,⟨Z2476,Z6198,Z2476,Z2476⟩,⟨(R u127 Z3292 127),Z7106,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4658 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5649,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6408,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3591,Z7260,Z3591,Z3591⟩⟩,⟨⟨Z1023,(R Z4855 u72 72),Z1023,Z1023⟩,⟨Z2030,(R Z5817 u106 106),Z2030,Z2030⟩,⟨(R u113 Z2940 113),Z6556,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,Z7669,Z3765,Z3765⟩⟩,⟨⟨(R Z1283 u90 90),Z5186,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2245,(R Z6060 u70 70),Z2245,Z2245⟩,⟨(R u63 Z3127 63),(R Z6896 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4162 u106 106),Z7839,(R Z4162 u106 106),(R Z4162 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4276 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1305,(R Z5336 u90 90),Z1305,Z1305⟩,⟨Z2326,(R Z6088 u70 70),Z2326,Z2326⟩,⟨(R u118 Z3208 118),(R Z6943 u70 70),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,Z5506,Z1512,Z1512⟩,⟨(R u113 Z2528 113),Z6232,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3376,Z7151,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z767 15),Z4700,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,(R (R Z5713 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6454,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,Z7387,Z3644,Z3644⟩⟩,⟨⟨(R u24 Z1079 24),(R Z4896 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2108,(R Z5846 u106 106),Z2108,Z2108⟩,⟨Z3002,Z6612,Z3002,Z3002⟩,⟨Z3879,Z7723,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z4332 u36 36) u100 100),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1388,Z5370,Z1388,Z1388⟩,⟨Z2364,Z6132,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R Z7021 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4565 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1540,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1540,Z1540⟩,⟨(R u49 Z2549 49),Z6270,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,Z7199,Z3488,Z3488⟩⟩,⟨⟨Z864,(R Z4766 u72 72),Z864,Z864⟩,⟨Z1911,Z5750,Z1911,Z1911⟩,⟨(R u118 Z2801 118),Z6496,(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3691,Z7581,Z3691,Z3691⟩⟩,⟨⟨Z1168,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1168,Z1168⟩,⟨Z2144,Z5870,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z6642,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4008 u72 72),Z7754,(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨Z406,(R Z4400 u90 90),Z406,Z406⟩,⟨(R u76 Z1430 76),(R Z5402 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6172,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,Z7067,Z3264,Z3264⟩⟩,⟨⟨Z704,Z4634,Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5598 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6311,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,Z7235,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z952 84),(R Z4809 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2004,(R (R Z5776 u36 36) u100 100),Z2004,Z2004⟩,⟨(R u118 Z2888 118),Z6539,(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z3741,Z7638,Z3741,Z3741⟩⟩,⟨⟨(R u24 (R Z1203 u20 20) 24),Z5166,(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2212,(R Z6038 u70 70),Z2212,Z2212⟩,⟨Z3109,Z6685,Z3109,Z3109⟩,⟨(R Z4046 u72 72),Z7807,(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨Z478,Z4456,Z478,Z478⟩,⟨Z1495,(R (R Z5444 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2491,Z6203,Z2491,Z2491⟩,⟨(R u127 Z3296 127),Z7110,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4668 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2682 84),Z6414,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3602,Z7275,Z3602,Z3602⟩⟩,⟨⟨Z1046,(R (R (R (R Z4861 u36 36) u72 72) u100 100) u106 106),Z1046,Z1046⟩,⟨Z2050,(R Z5822 u106 106),Z2050,Z2050⟩,⟨(R u113 Z2952 113),Z6566,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3799,Z7674,Z3799,Z3799⟩⟩,⟨⟨Z1289,Z5190,Z1289,Z1289⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6066 u70 70),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3151 127),(R Z6905 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4170⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25395 ok25395)
