import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s34022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 118757188632596) (lf 57349)) (node (lf 129205167055019) (lf 10939760724) (lf 9002984000946279481426) (lf 129205167055019)) (node (lf 50033618214931) (lf 7379562420672666271798) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 860290894866645042) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 1933348) (lf 11476787339)) (node (lf 16443220149) (lf 8855337954478412857360) (lf 16443220149) (lf 16443220149)) (node (lf 66526963769429) (lf 9150566950839874437184) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 16375513151) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 1008913530592428078) (lf 9003001993354556440618) (lf 46732801155093)) (node (lf 1441187619047702560) (lf 1008911876090232856) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 778327) (lf 1117010363385823316) (lf 778327) (lf 778327)) (node (lf 1157561459784024256) (lf 1098986069003108360) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 846764701211852940) (lf 927848738507571264) (lf 115461874925636) (lf 846764701211852940)) (node (lf 57730333745221) (lf 1008901980485746734) (lf 57730333745221) (lf 57730333745221)) (node (lf 135255904018630) (lf 972882532268441612) (lf 135255904018630) (lf 135255904018630)) (node (lf 3506485) (lf 9002893890470824935436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3309929) (lf 1098959680724336660) (lf 1597579)) (node (lf 11745452175) (lf 123156242071648) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369429) (lf 8265105215404137693238) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867061) (lf 12617244732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758472325) (lf 1116999919636250640) (lf 11408850982) (lf 13758472325)) (node (lf 2039991) (lf 79173159387152) (lf 2039991) (lf 2039991)) (node (lf 123159866687688) (lf 1008916274136907848) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020102025499227619420) (lf 76968229961736) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838659591) (lf 963877534721294388) (lf 9002902918560800620594) (lf 5838659591)) (node (lf 1663171) (lf 1008918473160097816) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 1008923972597448790) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326221) (lf 118754235842568) (lf 3326221) (lf 3326221))) (node (node (lf 516111) (lf 109962102210632) (lf 1062970471492583492) (lf 516111)) (node (lf 99739700883462732043010058) (lf 7600923348458071916596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 9932890132) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 9003001976861882023948) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 891810587452260388) (lf 13221601413)) (node (lf 32439284441139) (lf 981863889643962384) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 102262903570490) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885383860) (lf 1004421477313478724) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 7600842263877932630150) (lf 112161125400600) (lf 14496235558) (lf 7600842263877932630150)) (node (lf 138001394393259) (lf 864790088797028376) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 1117002667073142856) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 108856349065224) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330573011789929414664) (lf 927848737836482614) (lf 7969876248729490063420) (lf 10330573011789929414664)) (node (lf 918844288368394372) (lf 1080981565829988376) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876131) (lf 105014769303560) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 9395535884) (lf 3522841) (lf 3522841))) (node (node (lf 8191210140627507527822) (lf 112163272949836) (lf 9003002008747719229510) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 7600977391653600460852) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1564708) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 882786895388786708) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 990899676335603748) (lf 9739988966106397196292)) (node (lf 33538661834773) (lf 8043591143241168617488) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191327264458147414166) (lf 8265060184905422045248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 14094426194) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 819750800632234030) (lf 846770195413827626) (lf 5570256915)) (node (lf 68723839311925) (lf 1116992771199516696) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605909) (lf 1080976069077368908) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 972875381952888840) (lf 2105473) (lf 2105473))) (node (node (lf 10403094669) (lf 927843788759089210) (lf 8117513251714218213436) (lf 10403094669)) (node (lf 127008023060679) (lf 8264952088618760306734) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 122604942032908) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 8117333081340843999244) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 1080977171206242382) (lf 14093713490) (lf 352291)) (node (lf 8707854107422429315212) (lf 1080962874132299828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855513644349823500462) (lf 1564710) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342675) (lf 7748479269057321205780) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 134150351650836) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 1008923977362178134) (lf 129756465791058) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 864791192335286326) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 1004413779524010034) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 900799095143424016) (lf 1098993765584617508) (lf 13624500363)) (node (lf 1499191) (lf 8043699229632225706000) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1008911877969543232) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615675) (lf 1004421478253002834) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840614172431630340) (lf 1116999921649516590) (lf 103366038880306) (lf 83418980840614172431630340)) (node (lf 1441222253865320480) (lf 918844280247222296) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1827031) (lf 1117012562409111636) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 1098987168514752520) (lf 3219847) (lf 3219847))) (node (node (lf 990895282450497676) (lf 963877535526600768) (lf 15839297604) (lf 990895282450497676)) (node (lf 12101460469257547055112) (lf 7084369478396991160372) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642313) (lf 122604942589964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 1062960572129689612) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3408241) (lf 311332) (lf 1089541)) (node (lf 1581231) (lf 131952335093872) (lf 1581231) (lf 1581231)) (node (lf 64327135158341) (lf 7527136375461634375738) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 1004423675799896124) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140973575) (lf 107212048400400) (lf 129754317864998) (lf 1140973575)) (node (lf 2040001) (lf 1008885489690476560) (lf 2040001) (lf 2040001)) (node (lf 136354476007624) (lf 8043744296414825070664) (lf 136354476007624) (lf 136354476007624)) (node (lf 14020088513050675216444) (lf 76972793364488) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282159239) (lf 1008905283517022260) (lf 11946229810) (lf 12282159239)) (node (lf 55531042086981) (lf 113255335444504) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 1117012562677792858) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 1098999263142838280) (lf 3457297) (lf 3457297))) (node (node (lf 1319063) (lf 1008916278633300040) (lf 111063962566726) (lf 1319063)) (node (lf 129206509478091) (lf 8265006135112823734324) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772246187) (lf 990873288258060308) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 801722100888141844) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3473785) (lf 97863514603556) (lf 1006706695)) (node (lf 92487031319405306755432466) (lf 79173158895632) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103366625961301253300994070) (lf 7527172407557188288576) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147447) (lf 129757338959940) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224988445433233416) (lf 117658683621400) (lf 16375513126) (lf 1224988445433233416)) (node (lf 9224227824150620029098) (lf 98961684070424) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 981896874993287244) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 6979616776) (lf 2105567) (lf 2105567))) (node (node (lf 6107127827) (lf 981891933365026870) (lf 9002893916859104002108) (lf 6107127827)) (node (lf 1630279) (lf 1080983764853276696) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 111063492804616) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 76972793561100) (lf 3473695) (lf 3473695))) (node (node (lf 6509830169) (lf 1080976071694614604) (lf 118760812511306) (lf 6509830169)) (node (lf 130305886871749) (lf 8855355988668131672116) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927759) (lf 122610042732580) (lf 7449927759) (lf 7449927759)) (node (lf 3342667) (lf 1098959680723795988) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205143287027277828) (lf 3506559) (lf 13288128548) (lf 9740205143287027277828)) (node (lf 64324987412501) (lf 810727106085814288) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 927847081992372288) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 14496292952) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 878307492130979886) (lf 1062957275608023082) (lf 12013707411)) (node (lf 12685107381) (lf 102260219002904) (lf 12685107381) (lf 12685107381)) (node (lf 68725987057741) (lf 1080977167783460942) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067521) (lf 882808885621522440) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832328845) (lf 981886984287633466) (lf 9002983988851651575868) (lf 14832328845)) (node (lf 118211393151111) (lf 819750795330633774) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 1004400582834143244) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 7231970430594467725324) (lf 3457325) (lf 3457325))) (node (node (lf 6778429477) (lf 113262784905294) (lf 14496366680) (lf 6778429477)) (node (lf 61028197556239) (lf 8855401024664405458996) (lf 61028197556239) (lf 61028197556239)) (node (lf 202318730371182) (lf 122610042732582) (lf 202318730371182) (lf 202318730371182)) (node (lf 3424599) (lf 1062952876085051412) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1062964970713137172) (lf 1335429)) (node (lf 4093992973) (lf 1008926176385433690) (lf 129756868444248) (lf 4093992973)) (node (lf 1089990970954113218) (lf 8855337975369133785142) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 1004421476105519154) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957189) (lf 927831143100301328) (lf 1098997064119549988) (lf 1140957189)) (node (lf 11437512784544503480342) (lf 8043708236831480463376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426767385) (lf 8265060189303468556360) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846315707) (lf 1099000918718709842) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147925125) (lf 837768497676632116) (lf 1062952878098317362) (lf 12147925125)) (node (lf 2105537) (lf 1008916274136809496) (lf 2105537) (lf 2105537)) (node (lf 12986944728738600517664) (lf 123153624596564) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326211) (lf 14496235528) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 1008913531800387648) (lf 945863680867319876) (lf 270351)) (node (lf 118760746303684) (lf 7084387492795500675124) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860044872) (lf 1099000914021089292) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473723) (lf 9396092940) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 882798990016725028) (lf 4630585349)) (node (lf 16174817455) (lf 810727101253746704) (lf 16174817455) (lf 16174817455)) (node (lf 64327672078421) (lf 864793391358541882) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676557187076642734132) (lf 1004413780731969604) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956875) (lf 107214061027352) (lf 1098981670956531750) (lf 9731956875)) (node (lf 32439015923739) (lf 900815587817930776) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978123) (lf 963880279742267464) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056863) (lf 882786895388639240) (lf 1056863) (lf 1056863))) (node (node (lf 13745439023113) (lf 98966986260532) (lf 9002956961756329164850) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 113258019799064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 14965792806) (lf 843843) (lf 843843)) (node (lf 3195157) (lf 666609713080860684) (lf 3195157) (lf 3195157))) (node (node (lf 1269911) (lf 1117002666804314179) (lf 13288407110) (lf 1269911)) (node (lf 8043708269824413548682) (lf 7527172400960118521908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957302051044) (lf 122606955348004) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342661) (lf 9932406804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 972880879511109668) (lf 4765048839)) (node (lf 102816619585683) (lf 6715425569931664982032) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415315) (lf 8265042170506912530496) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130791) (lf 14966898758) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 123158389325848) (lf 1098999263142838310) (lf 9731956877)) (node (lf 1548349) (lf 1116991671687872536) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 112158508220492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 118753161691144) (lf 2056415) (lf 2056415))) (node (node (lf 1269899) (lf 1116999922186387510) (lf 1062960575350915132) (lf 1269899)) (node (lf 47834057990151) (lf 1117015860944044056) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 122610042732552) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 846753699786440716) (lf 3195173) (lf 3195173))) (node (node (lf 1319057) (lf 112163273277516) (lf 134153975529546) (lf 1319057)) (node (lf 130306960629957) (lf 7896134304032744914996) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 134153237332004) (lf 16175194343) (lf 16175194343)) (node (lf 3408207) (lf 7231925398996240449556) (lf 3408207) (lf 3408207)))) (node (node (node (lf 5033271307) (lf 13086916643) (lf 1098987168514752548) (lf 5033271307)) (node (lf 64324987297813) (lf 7379562399781945344016) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603545) (lf 1008911876090396736) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872528070710259515480) (lf 852031) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12013756563) (lf 927837191689322542) (lf 118758665027626) (lf 12013756563)) (node (lf 516155) (lf 1116994970222805016) (lf 516155) (lf 516155)) (node (lf 123709890977997) (lf 8855419053356566134862) (lf 123709890977997) (lf 123709890977997)) (node (lf 8657969249) (lf 129754989035528) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832378005) (lf 1116994973108994106) (lf 1098981670956892220) (lf 14832378005)) (node (lf 8486466154191170060422) (lf 900815588623450158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 1004410478438940684) (lf 7986815079) (lf 7986815079)) (node (lf 3440943) (lf 1062952875548180492) (lf 3440943) (lf 3440943))) (node (node (lf 10847144907794593103878) (lf 119859854393428) (lf 15839494236) (lf 10847144907794593103878)) (node (lf 131405532717199) (lf 981883683135504436) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952557) (lf 860290894329774122) (lf 17248952557) (lf 17248952557)) (node (lf 3178841) (lf 7969876226739257507860) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 9002983966861419020308) (lf 1335431)) (node (lf 164930771042316) (lf 1080987066810892384) (lf 1098999263142936668) (lf 164930771042316)) (node (lf 8929206034056095482002) (lf 981884780365381686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415253) (lf 1004410481660166204) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112709673787531) (lf 981891930814890000) (lf 134148204068900) (lf 112709673787531)) (node (lf 12953510069) (lf 963849490866536464) (lf 12953510069) (lf 12953510069)) (node (lf 136904298930391) (lf 927851480038883400) (lf 136904298930391) (lf 136904298930391)) (node (lf 1130536563082215610) (lf 1099000919121363032) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1677910023) (lf 900818886352986164) (lf 1062957276144894002) (lf 1677910023)) (node (lf 614467) (lf 927853678659469336) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 8265123247394833252438) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260681) (lf 16375513096) (lf 3260681) (lf 3260681))) (node (node (lf 516123) (lf 1116999922857476160) (lf 972885278631592004) (lf 516123)) (node (lf 50033081294923) (lf 9150422829054728552500) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 1004400583371014164) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 9002956940865608237068) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 93465468026916) (lf 2483200005)) (node (lf 1974417) (lf 918813493921251344) (lf 1974417) (lf 1974417)) (node (lf 64327403610133) (lf 918836584202731578) (lf 64327403610133) (lf 64327403610133)) (node (lf 1117027414004498612) (lf 1004418178778546244) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892706443) (lf 107214866432024) (lf 129755525972006) (lf 13892706443)) (node (lf 103916399648939) (lf 1008901980485435416) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072694811) (lf 9150593976835685220424) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007711) (lf 1098959680723648520) (lf 1007711) (lf 1007711))) (node (node (lf 48929945329673) (lf 864791194952532022) (lf 9003001997752602951730) (lf 48929945329673)) (node (lf 112713432342661) (lf 131948912214040) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 122605478772744) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 9002677717688710758412) (lf 3375385) (lf 3375385))) (node (node (lf 1237135) (lf 109964250021960) (lf 9002956972751445442630) (lf 1237135)) (node (lf 1679437) (lf 8043681235024925491252) (lf 1679437) (lf 1679437)) (node (lf 131957302001868) (lf 107764957872164) (lf 131957302001868) (lf 131957302001868)) (node (lf 3260743) (lf 81370840072212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 1098981670956531748) (lf 13745036271623)) (node (lf 8929061900174174208146) (lf 7527082309176361648144) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415255) (lf 7600977398250670227520) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880247) (lf 14966931530) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 10939760664) (lf 97867943788586) (lf 1543675923)) (node (lf 4094124085) (lf 918834384642424856) (lf 4094124085) (lf 4094124085)) (node (lf 53332555817045) (lf 9150566957436944203852) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023615) (lf 129753780928520) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 878307492936286266) (lf 120958896275516) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 136347764326424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 15839518728) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 129751767629836) (lf 3162407) (lf 3162407))) (node (node (lf 15101075617) (lf 981897979403911246) (lf 9003002010946742485066) (lf 15101075617)) (node (lf 1062970472097464516) (lf 927840487606960180) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943791) (lf 122608163455014) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 801722104512135188) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597722763) (lf 107212047581200) (lf 14093533220) (lf 9597722763)) (node (lf 16443154611) (lf 9150449830861283524624) (lf 16443154611) (lf 16443154611)) (node (lf 66526426882121) (lf 8265105220901695832128) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018101) (lf 1933375) (lf 17249018101) (lf 17249018101))) (node (node (lf 1220629) (lf 963877534318641198) (lf 134151828045866) (lf 1220629)) (node (lf 1564859) (lf 927847081589604376) (lf 1564859) (lf 1564859)) (node (lf 123160135155916) (lf 1008919574550937678) (lf 123160135155916) (lf 123160135155916)) (node (lf 17249018081) (lf 945863679390810120) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684796045) (lf 900827140743299136) (lf 7969885260326791331908) (lf 12684796045)) (node (lf 40136939708425) (lf 927837186387722286) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 9396019212) (lf 7986798631) (lf 7986798631)) (node (lf 3195187) (lf 7969876222341210996748) (lf 3195187) (lf 3195187))) (node (node (lf 7181033515) (lf 131952334995540) (lf 16376496244) (lf 7181033515)) (node (lf 1071978770998018190) (lf 9150666023434607001652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 12819185706) (lf 7852679251) (lf 7852679251)) (node (lf 3391835) (lf 9002893894868871446548) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 120956211920916) (lf 155653)) (node (lf 837765199679471754) (lf 13087244372) (lf 990907373722501202) (lf 837765199679471754)) (node (lf 102158438020456222141603906) (lf 7527136373262611120182) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 1004406082942500914) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 837759150552727568) (lf 16375513124) (lf 13624270987)) (node (lf 16443154581) (lf 9150485859658302554128) (lf 16443154581) (lf 16443154581)) (node (lf 53332287332377) (lf 981890280205271104) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389615731) (lf 16376127604) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836929063844724740) (lf 1080959579020197934) (lf 129753781436458) (lf 10182836929063844724740)) (node (lf 1441222253865320508) (lf 1080969471201902616) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 778319) (lf 117656066375764) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 13288128520) (lf 3162371) (lf 3162371))) (node (node (lf 990879889287708812) (lf 105564055699520) (lf 118760409858116) (lf 990879889287708812)) (node (lf 48933166948361) (lf 1080959575597416494) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642343) (lf 1004421473555382284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 108861046964236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3342697) (lf 1099008061383540756) (lf 1335443)) (node (lf 16040452267) (lf 123158389555296) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 1008906380411404342) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306045013) (lf 14966816828) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 918813498284261508) (lf 79173158985744) (lf 129753780928550) (lf 918813498284261508)) (node (lf 1581237) (lf 9150548910053085855760) (lf 1581237) (lf 1581237)) (node (lf 136354476007638) (lf 1080973869248577608) (lf 136354476007638) (lf 136354476007638)) (node (lf 14020102025499227619388) (lf 882782497342062600) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5838921751) (lf 981883685752750132) (lf 115460666966066) (lf 5838921751)) (node (lf 1728707) (lf 1080976068271767576) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191840) (lf 9150666042126304673878) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375377) (lf 129756868313096) (lf 3375377) (lf 3375377))) (node (node (lf 778255) (lf 109964249694280) (lf 9003002007648207601732) (lf 778255)) (node (lf 99740291233316286277107722) (lf 864790090139303988) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 14966489108) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 129751768170508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 11945787428) (lf 13221666949)) (node (lf 30240126951443) (lf 1008885487810838544) (lf 30240126951443) (lf 30240126951443)) (node (lf 102762974708232082422267924) (lf 8265123232001670463546) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 990899682979577924) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 112163272884248) (lf 14764703782) (lf 1187857)) (node (lf 102816351084699) (lf 900818886352863256) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 927853679062138956) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 294920) (lf 2105595) (lf 2105595))) (node (node (lf 10330573015638421454856) (lf 100066497560630) (lf 8117450201319434911804) (lf 10330573015638421454856)) (node (lf 8412634141899923931268) (lf 1117010363385823256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 122607492284424) (lf 1925351) (lf 1925351)) (node (lf 3244315) (lf 945832893064970252) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 963882483530252364) (lf 129755660484678) (lf 1318945)) (node (lf 1495245658989871116) (lf 918833285667848244) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 7584210991) (lf 778276) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 9932423188) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 3408255) (lf 107759119400996) (lf 9740205138888510980100)) (node (lf 64325524299827) (lf 8264952072126085890064) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061571222) (lf 8855355995265201438784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 14093639762) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 878301994572759086) (lf 1062952877561446442) (lf 5570453523)) (node (lf 8389140541) (lf 864793387331960856) (lf 8389140541) (lf 8389140541)) (node (lf 68725718605901) (lf 1117004866096398412) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067577) (lf 97863514603528) (lf 8658067577) (lf 8658067577))) (node (node (lf 12684845205) (lf 927848738104918074) (lf 9002956967253887303740) (lf 12684845205)) (node (lf 118210990497927) (lf 8855247898978539700270) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 122604942049292) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 765688909446594572) (lf 3326251) (lf 3326251))) (node (node (lf 417827) (lf 1080977173353726030) (lf 15839412306) (lf 417827)) (node (lf 1062970472097415308) (lf 1116991671688134708) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 778278) (lf 1974385) (lf 1974385)) (node (lf 3490133) (lf 7969840197942238478356) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 7969939277134040809492) (lf 1106053)) (node (lf 8633913991695749628042) (lf 1117010368419266646) (lf 1098993765584797778) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 7527172402059630149686) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 12819251250) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 900799095143686160) (lf 990910671452045348) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 8265060158517142978576) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 1080969472007602240) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255266875) (lf 990907379560972370) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182981059645083369476) (lf 95668451377198) (lf 7969840214434912895026) (lf 10182981059645083369476)) (node (lf 1581245) (lf 109956800512024) (lf 1581245) (lf 1581245)) (node (lf 1827023) (lf 119855089664084) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 13556596744) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853150860) (lf 981890282822516800) (lf 134153572876356) (lf 990895282853150860)) (node (lf 119310502125765) (lf 819754093865517108) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860044900) (lf 129755191017484) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359035) (lf 115458116829196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3441009) (lf 118753161691172) (lf 872488965)) (node (lf 1433745) (lf 131954482577520) (lf 1433745) (lf 1433745)) (node (lf 46734814781461) (lf 864793388674187322) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582258228) (lf 105015977771068) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3154255887) (lf 95660598911000) (lf 882808885621522470) (lf 3154255887)) (node (lf 136352328237236) (lf 9150666003643397701648) (lf 136352328237236) (lf 136352328237236)) (node (lf 1794139) (lf 8265105225299742343240) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824769596) (lf 129751767416840) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14429642887) (lf 1008905279020490804) (lf 15839150130) (lf 14429642887)) (node (lf 46734412128261) (lf 1008919572671741976) (lf 46734412128261) (lf 46734412128261)) (node (lf 942181) (lf 9150666047623862812768) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 15838543880) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 1008916280780783688) (lf 115462009143366) (lf 1319055)) (node (lf 113813212455051) (lf 8855301945472603127860) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057873101) (lf 1098983322371915796) (lf 132507057873101) (lf 132507057873101)) (node (lf 3227973) (lf 846758097832935444) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 1098976173398310948) (lf 2617319431)) (node (lf 102816619602099) (lf 6641611572038928285712) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 7600959383852160712768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 1098986074036666436) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971784716) (lf 117660831105048) (lf 1098993765584617510) (lf 1224996691971784716)) (node (lf 9224227824150620029082) (lf 963869282075574296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 1008918473160163404) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 15837986824) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 1008906383028650038) (lf 108864268189756) (lf 6107389979)) (node (lf 47834058006599) (lf 1117012562409111576) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 1564680) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 129751767613452) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 1080976073842098252) (lf 120959835799626) (lf 4362346513)) (node (lf 112713566560397) (lf 9150503893848021368884) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 122610311200804) (lf 7449927727) (lf 7449927727)) (node (lf 3440973) (lf 93468420816916) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1138699) (lf 3539327) (lf 972886377069330468) (lf 1138699)) (node (lf 33538661720085) (lf 819734302656217104) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 927847084676726848) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926621024345) (lf 14967046232) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14161191059) (lf 900827139535339566) (lf 9002893906963499352106) (lf 14161191059)) (node (lf 12953559221) (lf 981886979388424216) (lf 12953559221) (lf 12953559221)) (node (lf 68725718556749) (lf 1117005965339295822) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034801) (lf 12616957960) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832607387) (lf 1008908582051905594) (lf 1062970470955712572) (lf 14832607387)) (node (lf 8486466157489772093634) (lf 7527136368864564609070) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134156258156740) (lf 860290892316508172) (lf 134156258156740) (lf 134156258156740)) (node (lf 3506477) (lf 103363488743436) (lf 3506477) (lf 3506477))) (node (node (lf 10773348927598900822020) (lf 117660831105108) (lf 15839461464) (lf 10773348927598900822020)) (node (lf 12322848423038629232654) (lf 963869284625989684) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723048) (lf 122610311200806) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473751) (lf 9002857866071852417044) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 9002956945263654748180) (lf 1597573)) (node (lf 4093943821) (lf 1117012567442522202) (lf 1098997064119681112) (lf 4093943821)) (node (lf 981902380672499858) (lf 9150485880549023481910) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 1004423675128807474) (lf 2007157) (lf 2007157))) (node (node (lf 5167521805) (lf 89619862028304) (lf 129757136781348) (lf 5167521805)) (node (lf 12282388631) (lf 8265069165716397735952) (lf 12282388631) (lf 12282388631)) (node (lf 103972048137830297584173128) (lf 8855355999663247949896) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846250203) (lf 990910678095855704) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966046916740) (lf 864790095440904244) (lf 9002857882564526833714) (lf 98966046916740)) (node (lf 1597507) (lf 1080973869248479256) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095537184) (lf 1117024657037197396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 14764703752) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 1080969474624847936) (lf 1062964973934362692) (lf 778273)) (node (lf 14497161414) (lf 7379535397975390371892) (lf 14497161414) (lf 14497161414)) (node (lf 13282196226605860028488) (lf 105013292859412) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506491) (lf 15838838796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 11408850980) (lf 1409392645)) (node (lf 16174669969) (lf 837748699420622864) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076821) (lf 900822185693216826) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641320629) (lf 13154902084) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956871) (lf 98966985670680) (lf 13153894438) (lf 9731956871)) (node (lf 94905178124558541550665770) (lf 918829986595848216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398212635) (lf 8265123239698251857992) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056831) (lf 9932275720) (lf 1056831) (lf 1056831))) (node (node (lf 48929945346069) (lf 107214464319540) (lf 972875383026942002) (lf 48929945346069)) (node (lf 97926681115941660810297348) (lf 117653516222488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843811) (lf 1826879) (lf 843811) (lf 843811)) (node (lf 3277077) (lf 7231790286609372577804) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 1117002671837872200) (lf 15839313990) (lf 1269903)) (node (lf 8634004080183119200394) (lf 7600959377255090946100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152652) (lf 122607492284452) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3162439) (lf 945837291111481364) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 990895278289027108) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 6862999522521609830416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 8855337980866691924032) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 1099000917913403462) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 131952334995480) (lf 15838543910) (lf 10805715085)) (node (lf 35738222026805) (lf 98964368424984) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029609626) (lf 9150548943038434689100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 15838003208) (lf 2056383) (lf 2056383))) (node (node (lf 1532059) (lf 100066497888310) (lf 9002920938456868274236) (lf 1532059)) (node (lf 98531217821735768226848834) (lf 123153624596504) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 12818645000) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 882782497342275596) (lf 3260709) (lf 3260709))) (node (node (lf 1581217) (lf 113260637093966) (lf 9002956974950468698186) (lf 1581217)) (node (lf 121509793800333) (lf 8265069185507607035956) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 134155384815652) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 7305712375291212873748) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5033287691) (lf 123156241842243) (lf 13556596772) (lf 5033287691)) (node (lf 11363716799950764785684) (lf 7527136352371890192400) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53332287348809) (lf 1080969471202066496) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872528070710259417176) (lf 1564776) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14161240211) (lf 927848737299611694) (lf 120957688315946) (lf 14161240211)) (node (lf 516151) (lf 102262903357464) (lf 516151) (lf 516151)) (node (lf 15101305051) (lf 981897976786665550) (lf 15101305051) (lf 15101305051)) (node (lf 8657969217) (lf 1098981670956531720) (lf 8657969217) (lf 8657969217))) (node (node (lf 12684894349) (lf 1116999922454822970) (lf 1099008064067895356) (lf 12684894349)) (node (lf 8486466157489704943750) (lf 9150485876150976970798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 909832137485139980) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 9002857861673805905932) (lf 3457327) (lf 3457327))) (node (node (lf 10847144912192639614982) (lf 123156241842260) (lf 134155183489116) (lf 10847144912192639614982)) (node (lf 1071978770998051014) (lf 8855446060660679245876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 882810541734133802) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211609) (lf 8117450179329202356244) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 990873288862040084) (lf 1597575)) (node (lf 1433647) (lf 1080987068958376032) (lf 1099008066215379036) (lf 1433647)) (node (lf 51133264076883) (lf 1008906378532257846) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329415221) (lf 891816086688284732) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13758472331) (lf 1008895936393117712) (lf 134156257230884) (lf 13758472331)) (node (lf 1499317) (lf 981863889644453904) (lf 1499317) (lf 1499317)) (node (lf 136903762043081) (lf 927851482723237960) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727732084829) (lf 1098999268176199772) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691192343) (lf 900827139937992756) (lf 9002893911361545863218) (lf 3691192343)) (node (lf 680003) (lf 112155823800344) (lf 680003) (lf 680003)) (node (lf 123709890961569) (lf 981902374833176662) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 972892974139195400) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 105564056027200) (lf 1062968272469295172) (lf 778267)) (node (lf 58829979639883) (lf 837768495059386420) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 1004406080929234964) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 972854492306014220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 1098971775351734308) (lf 4630683653)) (node (lf 16174817425) (lf 927820693310210064) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045637) (lf 981886979388637242) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498548) (lf 972885277557686335) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 11745222791) (lf 105564055535640) (lf 1098986069003108390) (lf 11745222791)) (node (lf 103916399648923) (lf 1080959575597105176) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 1008916276016054344) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974959) (lf 97859890610184) (lf 974959) (lf 974959))) (node (node (lf 48930482233353) (lf 878307492667850806) (lf 129754318307378) (lf 48930482233353)) (node (lf 125907571875973) (lf 136347495596056) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 12818087944) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 76968364376076) (lf 3408153) (lf 3408153))) (node (node (lf 1564823) (lf 927853686511222860) (lf 972886378143219782) (lf 1564823)) (node (lf 51132458688581) (lf 8265042163909842763828) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 122608700391460) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 129752304484372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 13153894436) (lf 13745036271621)) (node (lf 8929061901273685835922) (lf 7600869285471334072336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 918839882737614912) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 1004418179181199434) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 13087244312) (lf 7231970447087142141994) (lf 1812111379)) (node (lf 68723570860085) (lf 100061195714584) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817037) (lf 981896877275037772) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958111) (lf 1098971775351734280) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 900827140340645946) (lf 12617318460) (lf 12550627467)) (node (lf 118211393167559) (lf 7084360467899201519662) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258181) (lf 134153237331976) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 7231889365801174908940) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 981897981551394894) (lf 129755928920138) (lf 1335331)) (node (lf 990904631520952460) (lf 963869282075836468) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 122608700391462) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 9002812830075578630164) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10403029131) (lf 783715955024183312) (lf 14496235556) (lf 10403029131)) (node (lf 134702859460787) (lf 864770301614358544) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106505241) (lf 9150548936441364922432) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712114393) (lf 1933503) (lf 16712114393) (lf 16712114393))) (node (node (lf 29138736029715) (lf 981880387217866798) (lf 8117513241818613563434) (lf 29138736029715)) (node (lf 1564855) (lf 105558753935384) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 981902372551442516) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 972885277557686280) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832279693) (lf 918839882200670272) (lf 1062958376864497732) (lf 14832279693)) (node (lf 57730333745223) (lf 8265069182209072152622) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 14966423564) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 8117450174931155845132) (lf 3326259) (lf 3326259))) (node (node (lf 3959775243) (lf 131948912214083) (lf 8117540285406610391122) (lf 3959775243)) (node (lf 8781650092016033906830) (lf 1080962874937835572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 11409285162) (lf 7852679219) (lf 7852679219)) (node (lf 3440987) (lf 9002902902068126203924) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 9932963860) (lf 286725)) (node (lf 1053944579064422562) (lf 981902379597906006) (lf 1062970472432107602) (lf 1053944579064422562)) (node (lf 102157552558725185994768402) (lf 864791189650931766) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 882810542271004722) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 864780748316999696) (lf 972892974139195428) (lf 11476885643)) (node (lf 134702859460757) (lf 900799098633388048) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426865737) (lf 8855446067257749012544) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389615723) (lf 16375513183) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182981044251920580612) (lf 1080971124630487086) (lf 1098971775352242218) (lf 10182981044251920580612)) (node (lf 11806492703664705601568) (lf 1116998268757737496) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1843423) (lf 1008926169741606996) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 972886377069330440) (lf 3187075) (lf 3187075))) (node (node (lf 990895282853200020) (lf 107215269298240) (lf 120959433146436) (lf 990895282853200020)) (node (lf 57729259970569) (lf 1116988373153251374) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 1004423672578670604) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424567) (lf 1062958373106401292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3285391) (lf 93461307244580) (lf 1597587)) (node (lf 16040452239) (lf 1117024659922944112) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045651) (lf 1080963974449463350) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 1004418178241675324) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171471) (lf 89619862355984) (lf 846774590507466790) (lf 1171471)) (node (lf 16711688373) (lf 8265123208911926280208) (lf 16711688373) (lf 16711688373)) (node (lf 136354006221000) (lf 1117002666804412488) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672658288700) (lf 9395339272) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 981891933230809140) (lf 118759201898546) (lf 12282159251)) (node (lf 1613893) (lf 1117004865827602456) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 1117010363654537302) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 1098997064119549960) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614215221262) (lf 963880284506996808) (lf 129755526266948) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 7896071253637961613364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 972882532805312532) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 1098955282677825548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 107762072780933) (lf 3424633) (lf 972875381952888868) (lf 107762072780933)) (node (lf 63225610018867) (lf 1080943082922508304) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 981886981670387770) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1004423676336767044) (lf 8121147495) (lf 8121147495))) (node (node (lf 9346855575561) (lf 113262784528408) (lf 852006) (lf 9346855575561)) (node (lf 138001260109995) (lf 918833285130780696) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 927853681746493516) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 118753161674760) (lf 2105591) (lf 2105591))) (node (node (lf 10330573015638421438472) (lf 107214598209590) (lf 882808888037507132) (lf 10330573015638421438472)) (node (lf 1026930679425286276) (lf 117656066375704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 122608163454984) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 972854491231846412) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 981896882039767116) (lf 1098987168515031110) (lf 2214797329)) (node (lf 1495245658989821964) (lf 8043699249423435006004) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 7449960527) (lf 1826852) (lf 7449960527) (lf 7449960527)) (node (lf 3244363) (lf 945837291111497748) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205143286557491204) (lf 3441023) (lf 129755525972004) (lf 9740205143286557491204)) (node (lf 29140480991253) (lf 8855247882485865283600) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061472918) (lf 9150503900445091135552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 14966997074) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 837765199141748782) (lf 9002857878166480322602) (lf 10134659219)) (node (lf 8389107765) (lf 900822184887795736) (lf 8389107765) (lf 8389107765)) (node (lf 53332555767885) (lf 981897974504915022) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067569) (lf 129754317864968) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832328853) (lf 102265520816186) (lf 972880880585080892) (lf 14832328853)) (node (lf 127007083520135) (lf 9150395804158429397038) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 860280996711710732) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 9002776796880513089548) (lf 3375405) (lf 3375405))) (node (node (lf 1400995) (lf 1117005970372755534) (lf 134154512400466) (lf 1400995)) (node (lf 1695823) (lf 98964368687156) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 1826854) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359063) (lf 8117414150532183326740) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 8117513229723985657876) (lf 1138821)) (node (lf 4093992997) (lf 117660831416406) (lf 1099008065544290386) (lf 4093992997)) (node (lf 120410953375891) (lf 900819986669961270) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 11946156082) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 900827137522073616) (lf 118754235842596) (lf 1155085)) (node (lf 65424633159703) (lf 9150503874056812068880) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 1116998269026631744) (lf 53332287234073) (lf 53332287234073)) (node (lf 8255135803) (lf 1004423677276291154) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981059645284720644) (lf 107214061666350) (lf 8117414167024857743410) (lf 10182981059645284720644)) (node (lf 17248559293) (lf 963880277192015896) (lf 17248559293) (lf 17248559293)) (node (lf 1843297) (lf 1080987063388209236) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 972888576092618760) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 981891934036115520) (lf 7969939303522319876164) (lf 270363)) (node (lf 118760746303684) (lf 8264961099116549947444) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282160193960349040712) (lf 129757338501132) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391803) (lf 118756651761676) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 15838003236) (lf 1409359877)) (node (lf 1974447) (lf 136350381604984) (lf 1974447) (lf 1974447)) (node (lf 64327135158293) (lf 8265006138411358617658) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 129754989060156) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301739535) (lf 95668450738200) (lf 12616957990) (lf 5301739535)) (node (lf 1531963) (lf 1080943083728535568) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 8855401035659521736776) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 81366276538376) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 1008913530995081268) (lf 134152364916786) (lf 14429905047)) (node (lf 97926681115943860034904130) (lf 1080977167783411736) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 1117015861212676192) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 134148204068872) (lf 3522833) (lf 3522833))) (node (node (lf 1564833) (lf 1080973874818842696) (lf 118760544075846) (lf 1564833)) (node (lf 129207314784459) (lf 9150449850652492824628) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057823949) (lf 1099000914557960212) (lf 132507057823949) (lf 132507057823949)) (node (lf 3260741) (lf 882786895388770324) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 882808885621522468) (lf 4764803079)) (node (lf 102816485367955) (lf 783705505637187600) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215052822) (lf 900825484228100160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 1099000917779185732) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 119859854393368) (lf 129756868313126) (lf 1224996691971784712)) (node (lf 9224227824150619963546) (lf 1008905279020367896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 1080976068271833164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 134148203511816) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426299748362) (lf 1008913531129298998) (lf 1062958376327626812) (lf 10404369013426299748362)) (node (lf 56630151028807) (lf 119855089664024) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925315) (lf 778248) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 1098955282677268492) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 1117004870861127756) (lf 13556842570) (lf 6509830161)) (node (lf 130306960629963) (lf 918833288352202804) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449731119) (lf 12818645028) (lf 7449731119) (lf 7449731119)) (node (lf 3490125) (lf 1062942980480253972) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1812045835) (lf 95668450910254) (lf 108858631045156) (lf 1812045835)) (node (lf 64325524299813) (lf 819734305340571664) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106603593) (lf 963875879145603136) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445950943320) (lf 14764728412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 918829992434565166) (lf 1062958375119667242) (lf 12013723795)) (node (lf 105565801365684) (lf 1008908577555300376) (lf 105565801365684) (lf 105565801365684)) (node (lf 12839366271999406669900) (lf 113258019848270) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 8658034785) (lf 972880879511109640) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805747853) (lf 1008913531397734458) (lf 9003002003250161090620) (lf 10805747853)) (node (lf 7896134315035445444742) (lf 864786791604420654) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1004406080392364044) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 8117414146134136815628) (lf 3359023) (lf 3359023))) (node (node (lf 10846928735012479320070) (lf 119852807913507) (lf 134154915053656) (lf 10846928735012479320070)) (node (lf 12322920488879339945998) (lf 8265123228703135580212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 202318730371176) (lf 15839518758) (lf 202318730371176) (lf 202318730371176)) (node (lf 3490135) (lf 107762072190996) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 8117540251321749930004) (lf 1138823)) (node (lf 164930771042340) (lf 119857707188314) (lf 1099008065946943576) (lf 164930771042340)) (node (lf 1089988771729391762) (lf 900819989354315830) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 129757338812466) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887797105876965343236) (lf 107212048072720) (lf 1098999263142838308) (lf 9887797105876965343236)) (node (lf 16577388723) (lf 9150512881256066826256) (lf 16577388723) (lf 16577388723)) (node (lf 103971162662587912732344344) (lf 9150503904843137646664) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16846250171) (lf 1004423677678944344) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 878307492533633076) (lf 107764085456946) (lf 1237015)) (node (lf 565315) (lf 1117002666804314136) (lf 565315) (lf 565315)) (node (lf 12987084341976450695200) (lf 131949717749844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 851976) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 1080971125838446656) (lf 9002956971651933814852) (lf 221207)) (node (lf 14497161412) (lf 837768492375031860) (lf 14497161412) (lf 14497161412)) (node (lf 1925227) (lf 122605478903828) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 134149814779916) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 945849385739436068) (lf 2483134469)) (node (lf 1581201) (lf 864770297587499024) (lf 1581201) (lf 1581201)) (node (lf 64327403610181) (lf 8855337977568157040698) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205941) (lf 13154115652) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892722831) (lf 107214463729688) (lf 945863679390810150) (lf 13892722831)) (node (lf 94905178124558541550665754) (lf 95663149137944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 8855419050058031251528) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 945837291111350280) (lf 1007735) (lf 1007735))) (node (node (lf 48929945346057) (lf 837769597188259894) (lf 1062968271261335602) (lf 48929945346057)) (node (lf 97926681115943859833552900) (lf 119852807913496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 105012755791880) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 81373255860236) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 109959484866595) (lf 134153707094086) (lf 1564827)) (node (lf 8634058123378647646346) (lf 900818887158333492) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957302051020) (lf 105015977410596) (lf 131957302051020) (lf 131957302051020)) (node (lf 3211591) (lf 972858889278357524) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 103361072824356) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 7084360451406527102992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415303) (lf 9150485886046581620800) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 13557555274) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170764) (lf 136350381572120) (lf 134156257230886) (lf 87970662170764)) (node (lf 4362575931) (lf 864791188308672536) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956382669815962) (lf 963882478765523020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 882798990016725000) (lf 2023663) (lf 2023663))) (node (node (lf 1794203) (lf 107214598537270) (lf 115461338054716) (lf 1794203)) (node (lf 98530627489893313900199942) (lf 1117024657037197336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 6980100104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 9395552268) (lf 3309861) (lf 3309861))) (node (node (lf 1843361) (lf 113262784577614) (lf 9002983996548232970314) (lf 1843361)) (node (lf 130305886822541) (lf 8855364995867386429492) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 122606955348006) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 97866467393556) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033385995) (lf 13087244323) (lf 972888576092618788) (lf 5033385995)) (node (lf 12685058227) (lf 864770298930003984) (lf 12685058227) (lf 12685058227)) (node (lf 66526963769431) (lf 1116998268757901376) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130805) (lf 852063) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161436819) (lf 95668451049518) (lf 11409358890) (lf 14161436819)) (node (lf 516143) (lf 900825483422728216) (lf 516143) (lf 516143)) (node (lf 14832853197) (lf 8855446074954330406990) (lf 14832853197) (lf 14832853197)) (node (lf 8657838145) (lf 891820483057057800) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832377997) (lf 102265521143866) (lf 108864805060676) (lf 14832377997)) (node (lf 1646665) (lf 900815591307804718) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1004413776973873164) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 107761535320076) (lf 3506479) (lf 3506479))) (node (node (lf 1400875) (lf 123158389325908) (lf 1933416) (lf 1400875)) (node (lf 999912930287337614) (lf 9150593965840568942644) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 891806191083634730) (lf 1990771) (lf 1990771)) (node (lf 3277145) (lf 882786897804951572) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 9003001981259928535060) (lf 1204363)) (node (lf 11142328850567594852366) (lf 1117015863829921888) (lf 134156257230952) (lf 11142328850567594852366)) (node (lf 48933972369477) (lf 1080963973643927606) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867109) (lf 1004413780195098684) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940485) (lf 1080953530431176720) (lf 846770192460890150) (lf 9731940485)) (node (lf 16711606453) (lf 1008885487811330064) (lf 16711606453) (lf 16711606453)) (node (lf 136904298930377) (lf 963880277192114248) (lf 136904298930377) (lf 136904298930377)) (node (lf 70926889558109) (lf 134153237332072) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838675991) (lf 107214463991860) (lf 7969885250431186681906) (lf 5838675991)) (node (lf 1614019) (lf 963882476215304216) (lf 1614019) (lf 1614019)) (node (lf 141302345441441) (lf 8855446079352376918102) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326217) (lf 990907372917112840) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 107215269625920) (lf 9002983993249698086980) (lf 188431)) (node (lf 50033081278475) (lf 7379562419573154644020) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 882810540257738772) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 1062968268711198732) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3342709) (lf 846774590507466788) (lf 4630814725)) (node (lf 131954281660560) (lf 79170474541072) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 1008908577555513402) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498612) (lf 972885284470063172) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892706439) (lf 107215269134360) (lf 1098987168514752550) (lf 13892706439)) (node (lf 138001394393267) (lf 1116988373152940056) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 9150666034429723279432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 103358119837704) (lf 974943) (lf 974943))) (node (node (lf 84628054144109948558278664) (lf 900827140072210486) (lf 1098976173398753330) (lf 84628054144109948558278664)) (node (lf 125907840311429) (lf 8322187288) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 14965571592) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 846753699786424332) (lf 3424537) (lf 3424537))) (node (node (lf 1564815) (lf 112155823800355) (lf 1062968272603512902) (lf 1564815)) (node (lf 42336231399437) (lf 8855337974269622157364) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 108858027065380) (lf 7584211051) (lf 7584211051)) (node (lf 3342663) (lf 1098959680723779604) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133315338245) (lf 3506557) (lf 945863679390810148) (lf 40133315338245)) (node (lf 1482805) (lf 810727103401459728) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 7896125303430559924288) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1004421477716131914) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 810743601377476654) (lf 103365502009386) (lf 3422724115)) (node (lf 8389107771) (lf 963870381587218456) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057755) (lf 9150593979034708475980) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 891810587452260360) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 918836589504331834) (lf 15839232060) (lf 14698111115)) (node (lf 127007486189767) (lf 7379508373079091216430) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258149) (lf 860268902083624972) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 93467883945996) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 1008919577168183374) (lf 118761349382226) (lf 303139)) (node (lf 1062962225558880396) (lf 981883680853753908) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 122608834625574) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 7453331363877431509012) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476770955) (lf 810737552788455440) (lf 14764703780) (lf 11476770955)) (node (lf 134702322573461) (lf 7527172381168909221904) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882073) (lf 963875881695756352) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018073) (lf 1933407) (lf 17249018073) (lf 17249018073))) (node (node (lf 46730922074131) (lf 981891932828155950) (lf 1062968270724464682) (lf 46730922074131)) (node (lf 1564847) (lf 963875879145439256) (lf 1564847) (lf 1564847)) (node (lf 794719) (lf 1008923970718318676) (lf 794719) (lf 794719)) (node (lf 17248952513) (lf 990899676335603720) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832607381) (lf 918841539252813888) (lf 111063828348996) (lf 14832607381)) (node (lf 48933166964745) (lf 963865983540953134) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 945860934504169484) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 882782499758440460) (lf 3391797) (lf 3391797))) (node (node (lf 90068884532267569981440010) (lf 131954482479188) (lf 972892975212986450) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1116991671956865076) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 14966669354) (lf 7718199347) (lf 7718199347)) (node (lf 3490139) (lf 111060607123476) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 15838904340) (lf 155655)) (node (lf 1053937981793255562) (lf 1008923975214694486) (lf 9003002015344788996178) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 9150449851752004452406) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 1004411580500721714) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 878307490117713936) (lf 990907372917112868) (lf 13624369291)) (node (lf 1098981675319574676) (lf 918813494458548240) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48933972287513) (lf 9150593972437638709312) (lf 48933972287513) (lf 48933972287513)) (node (lf 8389615707) (lf 16376389748) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981059645284720658) (lf 1116988376039227438) (lf 7231970451485188653106) (lf 10182981059645284720658)) (node (lf 11806492703664705601568) (lf 105561438289944) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827035) (lf 1080983764853276756) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 129755660206088) (lf 3195139) (lf 3195139))) (node (node (lf 990895282853200012) (lf 963875884313002048) (lf 13154189380) (lf 990895282853200012)) (node (lf 57730333745161) (lf 95665833803822) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642341) (lf 105012756545548) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 111060070252556) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 103358119854116) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 1117024662070427760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 7379562422871689527354) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 1004421476776607804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973579) (lf 79173159247888) (lf 11945787430) (lf 1140973579)) (node (lf 2039989) (lf 981863891926204432) (lf 2039989) (lf 2039989)) (node (lf 1117015867454570696) (lf 109959484964936) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020102025499227422780) (lf 972854491231649800) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429642899) (lf 1008905279020367907) (lf 120958225186866) (lf 14429642899)) (node (lf 46734412161093) (lf 112158508154904) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564909216) (lf 1008926171620704346) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440913) (lf 129757136781320) (lf 3440913) (lf 3440913))) (node (node (lf 1319067) (lf 981894683016511560) (lf 1098986069003403332) (lf 1319067)) (node (lf 120410416455883) (lf 8043645206227906461748) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 990896931314827284) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 1099008060846669836) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3449251) (lf 990889780730806308) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 1116971880478343184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 1008908579434659898) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 107764958167108) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 13086916632) (lf 1933350) (lf 10035172900632860393480)) (node (lf 7010609527555859234970) (lf 927840484519739416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 963882476215369804) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 120952453365768) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 963870386754863158) (lf 1062957276815982652) (lf 1269787)) (node (lf 1026932878448541828) (lf 1008926169741606936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 122608700391432) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 990868890009763852) (lf 3440927) (lf 3440927))) (node (node (lf 4362346521) (lf 1008918479804039244) (lf 115462277578826) (lf 4362346521)) (node (lf 121509793849541) (lf 8265060178308352278580) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960495) (lf 122609640030244) (lf 7449960495) (lf 7449960495)) (node (lf 3260747) (lf 129752304500756) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205143287027277830) (lf 3473791) (lf 1098986069003108388) (lf 9740205143287027277830)) (node (lf 64324987412517) (lf 9150395787665754980368) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 918839885421969472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 14497079384) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 864786796906020910) (lf 107763548586026) (lf 10403094675)) (node (lf 12953559227) (lf 918836583665713176) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057749) (lf 1008919572671791182) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 1098976173398310920) (lf 8658067553) (lf 8658067553))) (node (node (lf 12684845197) (lf 107214866645050) (lf 1062968271932424252) (lf 12684845197)) (node (lf 127008023109831) (lf 810743598760230958) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 860285394758287372) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 97865930522636) (lf 3391789) (lf 3391789))) (node (node (lf 1466531) (lf 113260637421646) (lf 120960775323736) (lf 1466531)) (node (lf 61028197556295) (lf 8265105214304626065460) (lf 61028197556295) (lf 61028197556295)) (node (lf 202317723713640) (lf 122609640030246) (lf 202317723713640) (lf 202317723713640)) (node (lf 3408215) (lf 846758100785922068) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 945837292588253204) (lf 1204357)) (node (lf 2885984269) (lf 1008926174237950042) (lf 9003002018643323879512) (lf 2885984269)) (node (lf 133605092909203) (lf 7896107283534492270646) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 1004418177570586674) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957195) (lf 918823943845543952) (lf 129756868313124) (lf 1140957195)) (node (lf 11437512784544503578646) (lf 918813497142902800) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 918844280784126024) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 129757339074642) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925139) (lf 878301994975412276) (lf 846774593460338738) (lf 12147925139)) (node (lf 1581217) (lf 981894675969933336) (lf 1581217) (lf 1581217)) (node (lf 12987084341976450695256) (lf 1117015860944044116) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293443) (lf 14093533192) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 1008911880586788928) (lf 8117513256112264724548) (lf 270359)) (node (lf 13490503876) (lf 819754096549871668) (lf 13490503876) (lf 13490503876)) (node (lf 13282196222757368004680) (lf 1098983321835044876) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440955) (lf 120955675049996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 846770192460890148) (lf 2483101701)) (node (lf 12953444497) (lf 136352529088632) (lf 12953444497) (lf 12953444497)) (node (lf 51133264076869) (lf 9150449853951027707962) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676543674628493180980) (lf 129755191410748) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 95662008287256) (lf 129754989035558) (lf 5301985295)) (node (lf 33539064487979) (lf 1116971880747565072) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278171) (lf 9150548940839411433544) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056879) (lf 801722100888010760) (lf 1056879) (lf 1056879))) (node (node (lf 963870385950048390) (lf 1080962877555081268) (lf 7969939293626715226162) (lf 963870385950048390)) (node (lf 97926090784102505085681668) (lf 1117005965339246616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 1117024657305698416) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 134156257230856) (lf 3178773) (lf 3178773))) (node (node (lf 1826977) (lf 1117002666804314147) (lf 120959567364166) (lf 1826977)) (node (lf 8634058124478226456770) (lf 864790092823658548) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1080994218402152652) (lf 14965588004) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3293509) (lf 891794094777729044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 12616957988) (lf 4764852231)) (node (lf 133603213615283) (lf 783705508321542160) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748167) (lf 8043681241621995257920) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 13288333382) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971768328) (lf 123156241842200) (lf 129757136781350) (lf 1224996691971768328)) (node (lf 9224227823600260169882) (lf 1080962874132037656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 1117004865827668044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 311304) (lf 2056431) (lf 2056431))) (node (node (lf 1269907) (lf 1080963977066709046) (lf 111063291478076) (lf 1269907)) (node (lf 56630687948871) (lf 1080987063388209176) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 1826824) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 765688905285812236) (lf 3178789) (lf 3178789))) (node (node (lf 6510092321) (lf 112161125793868) (lf 15839346762) (lf 6510092321)) (node (lf 130305886871693) (lf 927840484922605620) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194347) (lf 15839518756) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 6936777493816350752788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2885787659) (lf 109964249595939) (lf 129755660206116) (lf 2885787659)) (node (lf 64325524299797) (lf 837748703850086416) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882133) (lf 981890277923520576) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259515496) (lf 14967079004) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161207443) (lf 918841538044854318) (lf 115460130095146) (lf 14161207443)) (node (lf 532543) (lf 1080966172666970136) (lf 532543) (lf 532543)) (node (lf 12839492372788973043788) (lf 8265123242996786741326) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8658034753) (lf 103361072824328) (lf 8658034753) (lf 8658034753))) (node (node (lf 12684894357) (lf 1080966176089964602) (lf 129754989396028) (lf 12684894357)) (node (lf 8486430125394151096454) (lf 7527172397661583638574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 882810539720867852) (lf 7449944167) (lf 7449944167)) (node (lf 3408175) (lf 846753702739410956) (lf 3408175) (lf 3408175))) (node (node (lf 10847144912193109418018) (lf 119857706909780) (lf 14764802140) (lf 10847144912193109418018)) (node (lf 12322920488879339913230) (lf 9150566944242804670516) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 134155384815654) (lf 16175194349) (lf 16175194349)) (node (lf 3539287) (lf 7748515297854340235284) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1062968269248069652) (lf 1204359)) (node (lf 164929563033612) (lf 119859854671962) (lf 129757136879708) (lf 164929563033612)) (node (lf 1089990970752647314) (lf 8265060179407863906358) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 1099000916571226162) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940491) (lf 981874338628845584) (lf 15838543908) (lf 9731940491)) (node (lf 1107989974220161174) (lf 927820696397660176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509769) (lf 918844283468480584) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846119099) (lf 129757339123800) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 900818886352863267) (lf 7969876243231931924530) (lf 1677910035)) (node (lf 581699) (lf 109959484866584) (lf 581699) (lf 581699)) (node (lf 12987084341976450662432) (lf 136347764326484) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3211529) (lf 1933320) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 1116998271643877440) (lf 8117540277710028996676) (lf 221199)) (node (lf 1663051) (lf 8264979113515059462196) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 122605478920212) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 8117513225325939146764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 990885382684229668) (lf 4630618117)) (node (lf 1974465) (lf 900799095143333904) (lf 1974465) (lf 1974465)) (node (lf 48933972254741) (lf 900822188377571386) (lf 48933972254741) (lf 48933972254741)) (node (lf 136355885498596) (lf 14966882372) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11745222795) (lf 107214597963800) (lf 972885277557686310) (lf 11745222795)) (node (lf 94905178124558541550600218) (lf 981880382318559256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 8855446071655795523656) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007727) (lf 129752304353288) (lf 1007727) (lf 1007727))) (node (node (lf 18143619751945) (lf 878304194132918326) (lf 9002983983354093436978) (lf 18143619751945)) (node (lf 125907840344261) (lf 123151745450008) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 122604941836296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 7748299120674179547148) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 109959484866627) (lf 7969939304621831503942) (lf 1826971)) (node (lf 8634058124478159274122) (lf 7896107282434980642868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307833233612) (lf 122608163455012) (lf 130307833233612) (lf 130307833233612)) (node (lf 3227975) (lf 990873288056274964) (lf 3227975) (lf 3227975)))) (node (node (node (lf 108861718642823) (lf 3416479) (lf 129754989035556) (lf 108861718642823)) (node (lf 8929043885775664726162) (lf 7379508356586416799760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 900825486912454720) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 13556768842) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 136352529055768) (lf 6936777505910978658346) (lf 1204243)) (node (lf 68723839311931) (lf 900819985864507416) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 8265123241897275113548) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 11408850952) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 864793393975787578) (lf 118759872987196) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 131949717749784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 15839256584) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 972854491231862796) (lf 3326245) (lf 3326245))) (node (node (lf 15100813457) (lf 963883583041880142) (lf 1062970471895236682) (lf 15100813457)) (node (lf 130306960629901) (lf 9150512901047276126260) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 122607492284454) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 7969795161945964691476) (lf 3539279) (lf 3539279)))) (node (node (node (lf 5033517067) (lf 89619861536784) (lf 129755928674340) (lf 5033517067)) (node (lf 12148170901) (lf 8265006115321614434320) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348761) (lf 105561438453824) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130777) (lf 1826920) (lf 16712130777) (lf 16712130777))) (node (node (lf 7748434236364146507923) (lf 107214061338670) (lf 15839084586) (lf 7748434236364146507923)) (node (lf 1581247) (lf 918839882200645656) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 9150593980134220103758) (lf 15101305037) (lf 15101305037)) (node (lf 17249018097) (lf 13153894408) (lf 17249018097) (lf 17249018097))) (node (node (lf 14832607393) (lf 107214866972730) (lf 7748524331441874059332) (lf 14832607393)) (node (lf 57729259987013) (lf 918829987132964910) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 12818939916) (lf 7449927719) (lf 7449927719)) (node (lf 3162419) (lf 7748515293456293724172) (lf 3162419) (lf 3162419))) (node (node (lf 3959808043) (lf 131948912214051) (lf 16375513192) (lf 3959808043)) (node (lf 1071978770998050958) (lf 1008905280899776564) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 1004413778987139114) (lf 8255348851) (lf 8255348851)) (node (lf 3359067) (lf 1062957274131628052) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 129752305041428) (lf 1335435)) (node (lf 11142328850567594819598) (lf 1117015865977405536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610195) (lf 100063880314934) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 12819333180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13758505101) (lf 1116982327450206224) (lf 882798990016725030) (lf 13758505101)) (node (lf 1581239) (lf 1080943082922999824) (lf 1581239) (lf 1581239)) (node (lf 1117015867454570696) (lf 981894675970031688) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329235005) (lf 666609712007053320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659603) (lf 963869287243235380) (lf 891810589734125618) (lf 5838659603)) (node (lf 1630403) (lf 981896874993221656) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 9150593984532266614870) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293453) (lf 1098993765584617480) (lf 3293453) (lf 3293453))) (node (node (lf 516119) (lf 927851487487967304) (lf 990899677141106756) (lf 516119)) (node (lf 99740291233317385855918146) (lf 7527136372163099492404) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726059) (lf 12819005460) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 1062970467734487052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 882803388063301668) (lf 10000375941)) (node (lf 1466419) (lf 963849490866044944) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1080966172667183162) (lf 64327672045589) (lf 64327672045589)) (node (lf 134706416615604) (lf 972885278027612228) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892968591) (lf 109964249595928) (lf 13556596774) (lf 13892968591)) (node (lf 103916399583387) (lf 95665833492504) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 1080973870054113352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 107756703219720) (lf 909407) (lf 909407))) (node (node (lf 10330573015638421454868) (lf 918841538581725238) (lf 107764756545596) (lf 10330573015638421454868)) (node (lf 1026932878649893058) (lf 1008923970718318616) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876163) (lf 14965587976) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 882782497342259212) (lf 3490073) (lf 3490073))) (node (node (lf 1826959) (lf 112155823800387) (lf 9002983994349209714758) (lf 1826959)) (node (lf 51132458688525) (lf 900818889842688052) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211047) (lf 122609103093796) (lf 7584211047) (lf 7584211047)) (node (lf 3457353) (lf 801722100888158228) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 972885277557686308) (lf 40133852274697)) (node (lf 33538661834789) (lf 7896017190651223769104) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571270) (lf 8043699256020504772672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 1099000918181838922) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 878300895061114926) (lf 8117414162626811232298) (lf 5570207763)) (node (lf 4362575925) (lf 1080963973643681816) (lf 4362575925) (lf 4362575925)) (node (lf 51133398294605) (lf 1008918475039309900) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 11945787400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 918841538850160698) (lf 134153036005436) (lf 14698373275)) (node (lf 113812943986823) (lf 810743596075876398) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852564549) (lf 1004384090159480844) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 7748398199865981878284) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 1008919579315667022) (lf 120960372670546) (lf 319523)) (node (lf 1062970472097464460) (lf 1008905279020630068) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040714415) (lf 122609103093798) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 103364025614356) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624254603) (lf 878300893047848976) (lf 852004) (lf 13624254603)) (node (lf 12685058197) (lf 900799095949033488) (lf 12685058197) (lf 12685058197)) (node (lf 53332287332425) (lf 8265123235300205346880) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315284696) (lf 1933535) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 29138736029701) (lf 1008901984982138926) (lf 1062970469747753002) (lf 29138736029701)) (node (lf 1581121) (lf 981890277923356696) (lf 1581121) (lf 1581121)) (node (lf 778331) (lf 1080981565829988436) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 129755525971976) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832607373) (lf 927847087293972544) (lf 1062960575887786052) (lf 14832607373)) (node (lf 57729259986953) (lf 981880382318870574) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1004418175020449804) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 1062957273594757132) (lf 3424565) (lf 3424565))) (node (node (lf 102816082649227) (lf 136352529055828) (lf 1062968273408819282) (lf 102816082649227)) (node (lf 50033618231379) (lf 7084387493895012302902) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 105014769811498) (lf 16577896691) (lf 16577896691)) (node (lf 3178845) (lf 115458653700116) (lf 3178845) (lf 3178845)))))))
set_option maxRecDepth 524288 in
private def p34022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aa619092a8a56b183c95a529986424a62938c31524e149b60f3926ca51b0bc4946529f86424a7a940c317250149be020926ea4cb0c74932524f85f2493a113c2fd044d0fee28583fa84070794101420783ca081a102c1e504093cc61908f3086870c741a144cd8a0e133219fc31d067d0ede19083b687630c841d843af86420eba320c1e70c810fd628583f487e7142c1f943f98a160fe214bc2fb052d10461918410859f0be416742c985f20b22163c2f9058d08260f2820884a7079c129425783ce095a20cc3230831104e191841286e30c7c1b844678a12119a232c50908c9118e284846284b7079c12d425583ce095212cc1e704b1082e0f2820a86e70c7c1b9436f863e0dba1b5c31f06d50db618f836c87670c841d943b586420ed220bc323082d117e284845e88c3142423045238a0a148a917c5d3245d135628384d489a3141c26844cf8a0e133a269c50709a5148628285208a3f141428f45258a0a1492977c32325dd4b860f292e0a4d31424934528783ce4a1a98dc04324854c661e885b6a62f04fc98ac80b0e7b211c39e531380760cca988c5450c714c3e2708be2a61b1e1c3f6c8110fd91e1642387849f9318b419987af10753f067e08fc8a61708840408206a6131cd441d52498ace492205bc0bb016e009a199c315066542d627e86f50a253f167e2841f087210d47f74fc59f8a10b42148ff09f8b402c220918c882b0c8c20a4fc19f823f1422090b49f8310b42148fc0a60f10b48c75305888210b48c853038dda140498083ff0fee1fe44308857100e1f9c966818f08954bde0e792f6a603052c34683ff0979145e27e8516a5ff1224240846f167d173e2e885cf0aa94bf64058845908e211297dcff9233a10848ca52f9a03a468c2159206882b183c20a50cb8a12196c1b084649f933f24865842b2175458e7f591630856452220ac0f508294bde27e86f50a264a4c91652f5864216a42aa434780820d1a165c2f905951d8e3cb8762a5e703ac20b52f18a12141425152ef8a0e1424208424783c6091a976c32301d61052975c32308294ba62b9804d0b1e4b9e032925390421c6e402871a8edb494c3b652e58156087a166c2f905994b8e0a98186a5c316a40448208a5bf1b8c31086a4a5bb156c2c745d98bba17642aa432f862a0cba293c6fb0a4d46ee8dd919906fe45e28ddc38506f246ea96dc49119553e7e23e847708f632e27c4cf9f1f120eec7bf52d9870a156c19952d78dca1a9296ac3bf077a46823d7c8050f5d1cd640287349e53159431c4f1d8f621cde3cb87369dfb3c7479484291df94b4e2a185450d314b4629d853d0d314b3e36786d106b60fca966c4810a254b2e37f8524a593170c17a80ab04394b1e372868709c61a9c2f492c590aa215c41443078dce0bbc0e782e3060d4b0e2e185e8860b1ba418252c189fa1bc428a52bf863e142c2848372a5731bfc95c52bd827210e408452bb844e020c05f83b28eef213c3bb52b98a0a076429352b7816a035295ac0f508310a3e179828ea5671c5c3d452b188d611dc58d529185de4a42957c03106614ab618f8053017e0dca955c46b08ee2cf2954c07f07614a9e28485b9004e053c0e052a590c21db2951c1ad037a0352950d2530f9d4a7e03f83b2a53b462494dd1cf077a3e4a1fbc50b017e0fda94cc07f07694a5e8c483c11f254a5627e81cf25221454949c7a1101f20444075291839e0c22947c03f248a009a946c68d02960ad2945c2f90d2a173c36f52898a0e0be434b86dea50f183c07a8256831717fc2aa86510c7906260c481a703154a16134844101ba042a941c55d03d54a062bd805106b149fe031927d8ea21c5e4288716a4f707743a787a7103a07ac19986250b1d49e63f288610e7149de38287a6a4eb05840b681c0a4e70afc0e047c18f82213c3d352718abe00ec2208334a4df154429e834787a60d1a936c60d0d2e0962935c42d01be042a934c65f025a118a933c7530e672094399526580820d0a931c67324c31cfc408884aa4bf1414293525d864216a404483b2a49f1a54164524581ce03940e05241a4824914017924d063a00a41a3802f0ace4202002c575000a163c3acd24f0eb10fde2ef83f6a4b7142c2ef83fa86830c741a0525980aa009a914c1e704fa48a23afc50b07ed1c4e389875ea4af1d743ddc8050f75495636085eb10be494e4308826a4a3213c3e047b3863a0d1a382c7050f65001600280010aea07c2927c84f103949361ea9080a4870c749214761909e1d82923c7b50f851f7640e8835248d1c3638687dca49715cc1ab524987a20d1a40fc58f0e131c2440f52478b1e14bc31447b58e121ed21a2c31d06894916018802f20b51d6e428875aa48715a41a35241805e00ac7a0523f8dd619c291ec84f0eb148ee2ba858ea473033c91bc80d0e5320bc39445b9824e04ac01345b58b7214ec2da523582520494013523381560332918c093078548be28383a707ed06860d081970d120adc353878b10c2214a916c2ef060d190613b80e904ad18ee320853d0c7548ae241848108d62d0a615c2d9185548a6074860504ad489e0d481b1030d48960d581b3030d488e1bb838507023c12910c9c507fe270a90fc6cb0d86054c1654f318082487a74fd2211d3e00ac0178f309d3f488475680351d3d4886016803300723a8290fc3cb068d) (ReplayFast.packedGroup 6 0xfb29dfc6910596182630486dea77b17340fe535185c64d429ddc58f27731c243a853b78e9e17ec3a653b58f42203c28b53b38d9a118a9d8c0ab0b864b2a9d7c0ab01954eb60fa92c8a7571bec29253a98b3e08129d3c32722f94cce2b48344845f08bc11c9332a6771ba49d1533394ce08bc168933b0df607549998bad0396149426b84f317fa2fbc9d2c6e90d0e4e8e91686a7274320e43cd539d8396024c9bc533b94ce2fd499d8bfca73707dc15b533ba6662eb40e682d126a14cce11b822e95a31fa4226422fa6762eb41178a6715a22ff2117c22f17962fe41688bfd0dca4cec5d681cb26654cee5fc939d17f908be11784f703aa2ff499d8a67105e2eb4568c22b16ca2fe4168885710661e8c9a481c715a14cee5fe8bf905a24cec0e5939b17594cee5fc8bfd0dca08bc27b82d127422eb4176934902a61e6c3cf8839105a17a499d86b717de4c3c35353a1a73a2fe29cfc05f01994d560aa9354a6d3074404f92b6845f2ff45fa8bf905a24e7c5e584e9045e2eb4981c1cf268108be27486f105a20b9c5cc868926d24c0c353818d14ce214c3c5822f056d4e7e5fe8bf517f20b449cf8235175a073c9d084d709ba2fbc0aa934926724cea9d0cbad039e0b449a05337a66e17a29cfcbfd17f22fd41688a67039a4e749a88baca73b0b449cdc2e717324cbc9ccc22916c94e5e0e6805f091a4e5628b931502854c0e378930326394e4e1cb83eca72301041a0538f8eae1ec29c6c05f091a033c9c5d2370a2d4e269528722a70f1a341cc84bea70b02bc1f753838d2e13529c0c64d0246113299fc5c1267d4dfe05683ef06fe17aa9bec53d04ad4dee0559379a45a4d140655377a67217a29bac73d027d4dce0af84d2a6e3023410783df25c243da9b7c14b0d1a0ada9b6c14b097d4dae1d38beea6d31b9c2749367a60614529b2c5d50be54d8e2b3833ea6c304740a1535f83aa13dc292535d82aa134a9adc1b301a94d6634384bea66748b43cd879f107220b42f486b726661a9a9abc79710b94d561d384d2a6a7075c2925351a55e4d0299dcbfd0dca0bb434b85e909a6170499d534f874e0fda9a3c6e5268e4c72997c68910ae170c0fb8827254a1e2c99781fc83431a2435381a110a64a940fe534d874e4d2e0af869709a517b61ad83f4845f07dc11745e78bda1abc2f3422f845e2d929a3c809101a20e44169346a6931bcc91653478d4e1adc2f453458e561e829a1c6f524594d0637a922d2526145299fc0ad07d94cf641685eaa6770e9c5eb53398f4620ca99bd32b0a2d4cd639f87a0a66713ac5f1533182fe1492997c197056d4cb628a932b901e20c295ed2bd01994ca62e6821ea64f1c343d653258d0e12f2991c3bd20b54c8628993038d4e4c0641c8808a5f7027c0c152e9902a201a972c08101121d7a91cc1cd012648e428a52d98e1e1d22966c1a510314b2e06585e9257b1cb441952bb8ba60fe27e4c55f1f914abe2738be2a52f174c2f9529586b61192942c0ad01994a0e0fa82b6a4f703d43078258a49720e435552338abe49ea435c647260521a61bf92e890cf0c8495d47dd8ab21f72432cfc525f5218e01692bc90c31bb496648578dca4b0a42ac2ef2529214694b91f0909f13fc980484780624b6241fc2f525c920be28292ca860b0bbc1824811862a4aba402c31724951ff60ee9282861300ec942421d85de0c220fec2f5043907860f081fc874b0c641d247a5839648ca28ac4fd0a290d4e18b835286b30c5c1ac429185e60a420f9c1df03e507be0ef81ee83e3077c0f841ed83be07b210fc2f5043d0ace17882b283d707740f5424983c60922181c2ef06050c06177830086630c54198432d862a0cb219ac3150669101e18d840686ab0c5c1aa4357862e0d5a201c31b0805101618d8404897f13fc25f43ed8a060fb225dc4ff09751d163d287448f471e943d147958f4a1e523c4c7a50f111d063d287408e5b1e9439641a5902206923f1c8110fc51f3640887cc8fab20443ea479790221ff2395c8110e551cfe408873e80131e5c00447578f2e1d5a390c7970e411c763cb871c8ef71e5c3bd470f900a1c3a38fc8050e3d1f7e40287de905b20bc41647d3905e1f4a3dfc82f0f7d1dce41787728ed320bc3b4477f908e1dfa3f4c8470fd120e642b88548ff3215c3fc478d90ae1e323bec8570ef91d9e42b8766902b218440a471190c21c423fbc8610fed1f9643087e48f9f21843e7478b90c21e2a3c1c8610f05209641288389007209440147f5904a1fd20a6c83f0299200641f88008f8b20fc3e247f390a21fca3a6c84f0e991c0e42787028fb3213c3ec46c190ce1b0242fc86b0d81206e43186c0903321a4360481790ca1b0240ac85f0d8114de40b85368e9b205429b474b903614da3a4c8190a6d06963a581a48e8f1d240d247458e9a06923a1c74703491c463a281a4829b1d0c0a640098e220022387c70f00111c2e38580088e0f1c1c00447038e06002298fc0430f650ad617882b4856f0bc415b44bd89fe12f2225c501089511262808448889b140422643eb8a060faa1f7c50307dd0e8618c83a087470c641d1439f86320e7a204c31b0811144e27e85128a1f13f4287451189fa1442985c1e52615492618e9248a16b073c85a45278a0a149a1a3c31d068d4bd60f292f4a5e70c8c979531d839a4b02948c6f52521)) (q (ReplayFast.packedGroup 6 0x391e2a185b69b9b1c6ca654db99b9a15742ad8db89b9b391c2b18dcca5bb0e1496e54d7823a5114a6ad261027d534e961876d107d53462ce929ea99f152c2db54cd8aca18daa65c04d00c94ee600580170225162e9dc858aa7d74fac0f554c98b52022410554c7805e099c3fe54c5a492163aa61d3b90b194c2606e8269297a4c2443154bd8ab209a4a5e53bb8aba4eec3fe54c18ac2099c0f554bf8a0602bc0d254bd8bf652baa5dc13916293a762b08e9ca973167494c54b78ace1ecaa5ac75703d552ce33184a886a715cc1a954b180ee165c1d154af8cd210e431643478ad20d1aa56c3d50f6552ae3018636a9530be417d94a781ea183c12d54a580821ecaa51c3d50685528617c82fd2929527e17c82fd27515216a4281eaa93b0bec17b949b8cf60aaaa4cc6030c7d525e17c82f705d9525603e8202a927159c1e8833e86b30dfc2b9804d06b1524601c948f8212499e93381eaa91b17cca45c2fd05ee08f2a44c44f25d9521e0758112a90b18b44128752a90717ec316545388fa514aa40c2f10d122052a3fd47f173a0b5c5c9547f85b60b84613547d8f061e62a3dc6f326f3072c9bc54798f46217aa3bc54506de51d620784668c13183430454738d121a9aa38c6fb26a54f0605793c0a8df0474226546d813e07440c3527d80ca49f40f5432f809600c403292b3065d49660e080ef24b11ce6323811d039204fc39c87e5089a0d241c7546b82be1a5c26853f38dce4fca98ac1c900be4c52a34c0b10166009aa33c6f90a3d20be9a2821c83b3076441754658cba0a5aa31c6e709ba1452a30c4db28bf0e648e5545d83ae497aa2dc7d728b31e8c9485457839a4fb2a2ac1cd0a2d514e08e8647089551463c2878ea89f08fc3098286a89b17042f4528f80fa079494754498236192414852db88fa122467e4f9f9f3e2d445888479167d3e7e7cf92db1a3d50f6a1e8b3b08fe2c52a23d449091a511aa25c12d08cd4e560e49394a6cf1a1c9b35449a89232bc2478b0ca89311d423b8b14a88f122c2398b42a88b191c3385443829e0602a20cf8925aa475a077c0f301de0702a1fc48d09063292a1ec48b09022c2aa1dc1c5259550e60a982e903014b5e34384e125ad50de0e3943585c20c129d1c6e90d0e138c9d1543385f2054c0e0543189e61492a17c153059950b60e8809f016603521d6c155075a134aa15c05f27bd50a6273848325ed509e378868709ba1a9a568c1230c9a2b443ce4a67840e175c53354258bbe02fc1fc53ab82464eaaa11c2d503ee4dba1d5c09b07560f6aa10c16f2489507e0218112a8370adca0d922ca83b073c9a1c1f705aa1a340a59343056e506e3c6879aa83301f4a0b4bfd97fa0cc2a0bc59f040d50562e182d503ee08643b28769254a1e7c0fe81912691504e0e79342a82307dc16a82190eca1da4952879f03fa1abc916540f8d1a4dca9e8c81527a1503691b80caa8171bc40e693e88f0f048c32681a50f0e0a3a3a3c747019504ce0e684fd019a1c8c3948711101a04cc28b53fda7fa05641295409809607caa03c05f02854ff694393fd04a950162d38208a8071a1c353540184b249b430784d0a7ff1b3432c865f25da13429fec60d09a14a36120928ca7eb139c0e493f4a7f703a412953f9825a11929fbc4e7268d4fd624193f38a264c0435253ef851e1e2442f41a183ee06829b3c6e726cd4f5e1918321099d4dce0fb92c926e60ada9e7c1f725914efe0a98184a75719341475399874e1b0c36384d303661d7a9b9c78d0edd4dae39e8742a6a3012c2ba92d8a68306cc26952498e1214da5fec58f17f31c243d44bf583aa4eaa5f1c04124912f5e17c93be975b02bc0fa93bc97331cf43ce821c94cf16a43af422f94ce2e6404f8be3175a08bc5fe82e317ad2e665338b9904722fe25cccbfd26822fd45f18bad05c608bc2f1915d173216d29a0cbe3175a073c9a852af82aa13cc0c3526f8a76152c31e5231840e080c2d4937297c708d45334bd7a2ba2f2e11c85b496cb1fa44054a6794ce08bc5fe8be3175a072c37482e324de02349bd937916ca02b45eb83f7255e2fd40ea8bcb0a4a1bec8ae83cf0b692f2e5fe8be3175a299c0e582e30dd249bc0469379015a2f5c9bd8b6507ee4abc5fa8397245a1e843e684d709ee48c45e552afa68213a426e936b179549be5fe8be3175a0b8c53381cb045e4d447b58bf501262e645e54be383a64f3c9578bf50dfe4ae429284f702f613cc5f1863b27de401c8fc8441085a46248f1804124de0d0424b8410a55f4f3c0468bfd14ce4e645fc823116ca4abc9eb5399a7322ff29e7c1d317fa299c9e78bf50dfe149427b8bcb01263e4c9f7c2370b694f3e9f7939994ce4f3c9cc53f18d9e17ca9f7c23717f14c3e91b93ae897f1e5c25f4bef83aa13dc9d54b9983aa08bc27b818725c605545cc8bef05ae4c3c8ac53ed815a032a9f5d38f06654fa62e080ad25954f9e3f288070a2d4f964078514a54f027495353e38eda17a29f0c14f02a2009a9efc11b02854f760aa8186a7b712f420f86a0a7b31aec22647478e521d1a3e8c7f90fa14f5e0e680ab01961ca440685150dce2ff298ac517262a05129eac5690c794f4e2e187cf27a3209c2f453cf8de24f34957931ca79b170c9e5c80d105a17a29e4c6e905c64e729e3c6e905ae4de29e2c6570dbd4f0e1cc93c18b9a) (q (ReplayFast.packedGroup 6 0x368aabdc59f0b6155e6abc8e591cde4bbc7329559083639aaaacc4ad0a0a141c682850919f639ac23b9558aaf355dc6e282131c4555de142950aaa2b12b4a8a55758c0a03a413e8258aae748a470a5571879a54e2ab7c845102d55a6ab785050a1255a4680556f8a0a142496d556d80a215ec1ab54ad8082159ca56556b8a7a1ecaab4c4771a1d4b6e24792da809f013c3815567823a072423b86e7262e144a723c5391c8d5596282850707ae13e2ab1c3d5263555861e8955f8ace4c7aaaec3bd0669556e283850b011216a41db55598a0a141c5a3846b16690ebe283850b07620ebc00695578a761ecaaaac2b905d9554e28485072a81554614b82aaaa9f0f0419a554b81d2044aa9dc6050c7d4ef605793bcaa6714ec98f55318a12141c26e84e719f5346e28485071a06136468d552f9e3a04123f9c4950fe61ea26c4c0df0bf24b626b4c6f30605357e17193a48cd74e84352413b9b12156ca98952f1b06357ca998d692a760ccc3d887a90e121c743d3923d1a6e36243358d630aea012c0f8858d00ca018c05585c302764b2a6b4d52f1b06357ca998d691b1154ce20e95491afd364607584189ad30c54a9988210f5e211c69b4d5faa5e360c6c495310ab6357c01d843706661ea43848d691b2219a4a994d699abe3624a978d83086e35a4331803b2a62156c19987a90e1254ca6b4cd5f007654c42ad8d83086e0ccc3d487092a66357c01d95310ab6360c21b83330f621cdcaa58d6904ba042a6b4cd831abe552caa78f290c0a35a41328d60aa9f14142848109091e553623e8be6aa97142428380d701be03746bf8d690c1e1062a97d52f1b11552628485072a8d4bbe30192eeaa8f03ac20955458cf6128aaa0c323256954bea979540aa8709c40f55541aa6254ec2ad83310f521c24a99953f8cc64bc2a9ec30b055554ee01e8d60aa5f0ee4a9c952f2a6a3612a9cc5070a1654de2ce83aeaa6b141428384f8aa67156c6b185750b1e54c61c28d36aa5f0eec1e08d74aa5b1a5c0af82ccaa5713f4273861f10c24bf43384bf997f216329adc1a726b554a61568208aa4f01440f843a380e20efc1d15525aa4a099c1348eacaa4b3abc1388ebaaa47152c10455218daa17caa8fc30b05d9547624e8526aa37167c2db54f58b3a0eca3f0cb1b091e332a19ec5a907690cee02080430ad2159c19e833b29ea1f82a8bc2a7095153d6803842d23f101b618d80e100da1c0aa79c15509f152d627c883582aa13523f0c8350fc2401aa57c575009607c241dc2671fa91f86014800f001a002c8fc8f170aae1f84a7a8557208609a4a79883aa3b715cc1bf804d06ad20ee41d91da8fc314e42ab94f50bf2037c29e853b295e097412b94b50f7a1f842038409088a12ac1b883b520de15cc1bf804d06ae323c1cc9076a96b0a24389944b205952bea5794f3107552be2ab94f523b717e4a57862d0cc6476c2fc80df080e1114252908ea89715d4a0451db8fc21cdc935475b8eb61c1a41ac53d0a7200a4007800b200a512c8fb92110a76155c29c8029212e3cac7d18271296a17e406f8029001a002c2038409088a12ac1b883b52386476c0268071106952d6a5a87e0906b09c40ee85f901be0c6c3818009106a1f84a75c4070c5a111433184a4a89711a41fe944b06e211149348f2b243a04e406f85f9080e1f8439b810904ba09a413882572091512e8e1944b06fa3caaa25cb0b02723caa749c65f289539861ca836a9c9700d40178ea29c871d6c3a84e3d89824bca702c563007a07aa6f9c6ef245a3676a8486709b030be417b828105d935be6e094eb1b0236747218d6e9b4b15842fd81eb048e1ddc3a74d6f9b8237cc71e8d6f1b4a369c7254da5887e36926f9ce611c0a03741328d6f1be6398470280dd04ca0bf47494e439ade39847028d9d01ba099417e8e431be63a4e5af82811d26392a6f9d4a11be60be47498e4b050207dc5ca4e93807215849334e439b3a10cc6d2c17f1c853606a758dc11cc236946ae8d811d253a6e140863a9d2739846b380dd04ca158c01e92669b571c443cc4d81886e11046c08d8f1b4f0a04a854da5aa2e3a4c6d2817f1b4d369621d842f1b56369417d82f72a313a4e17d82f7087a10dc220817f1d363a4ca8cc2812935545ea508df91c16545c2b1803d2a32367c06e9266aa33099c1328daaaa2f0be417b951704ba0bb2a8bc2f905fa0a045ca81f716bd499e933810aaa2b038c2fe8408a9d753ac70f55138aca18faa75cdc129d608346b2949f1b1553aea758dc0aa2304e4032550f8aca0f3ca86c59d0b6d53ae10694eaaa1719ec31d55098f462132a83c2ab0cc6163a3bdc2490ef61d2aa82c6ef0ce221343d1821caa071bbc10e55018a7653fe2a58636a78f072c9e354fd8e261ec2730ce611b811cbe381872ea9f70ee49384e619b723982a7cc00f003a028aa7bc0150145398671994ed007a52a46cf94f729ea3982a7bd4f71d0553d613894f4a9ef0be417d860504f20952a7ac1eb0eaa53ce39a926aa9db0be417d94ec907b52d441e54cf8a7a533aa78ce6108523a0aa77c04b00c953b613b93faa9d752846fc54b9879e52e21d1c4ad074553a603192530b19539e1c98344a91b1b74365948ca9cb15cc2c654e38c064baaa70c1eb271e0cc2a6fc03d006234eaa6ec6030aa9536e2a5820aa9b300c419992b300c5) (ReplayFast.packedGroup 6 0x379c203844d0fde1d1425784b72afa1ce4ab88d329bef0e14018852906661e9c298853300921c0c05394d88b0b15d47488de886a30d442b68585021209742b985751bee37bc33d85690c7a18147038e0984ca1a726fbc1091bbf09c434e4351821215d40368da31ac61a747488def04da05e471141098ae615d42b681091bd20d4441b8ddd0b0b1424285838b06d50d462ba8ddf0b0a110421583511bdd16162ba81091bd216146f7867b25e237a22c2cddf00761a7429485849bbf15d40848de90a52368c34e95491d2200f46f38def085216169f585290a5e1614a4241099bbe15d40848def0cd211a436b86c90cfe376c59d4ddf8dae11a436481090cfe376cab441098aea04241a8d2ef1bcd04266ed85050a120d440848bdf08ee2f6a084cddf02121a726f5c7170e6104262ba8d3f070e15a46ed84690a5215b401781eb0eaa1cd438d80651b7e001c0848da30086539a084c03902110d466ed85750a520a0c34e83510072037ca4781391a7d377e41b8ddb0a52377c34e4ddb8aea376c6f792ef1bd6379c20e88369bb715d420f84391bb6379a6f5c57525de379c210841b00da55f41a38d629bbf00f41c093ea9bb755246d14dcb967a0b745744dbf8a12142c1b592bf06ea011c0324dbb82f237626d7c2772a95361691e87149aff03a46bac03f022535c601e93ea865f012c2c7875903e104ee6d1806d1cee141caa4813b1b8e3584a5c95632aca36fc6dd8dcb0ab60eec211832d0f4e48f43ec95151b6655d46d78575065e1b440db941902f20b32654c07d040d0cbe9148daf051232a209dcda31cee04ec1978d712ac65594722803d2a923a342ae8e911d2a107419987a7247a05e4ab2957d0da206dc714825f1c2655d491482cd0512167c03e8207195237aa6b8cda300da376c6c2432f827639dc2ae8da300da141c6ba8e53297235c419787391c6200f421183330f4e48f40bc8ddf1c3a097c704820d245237dc144859f00fa32a41034d718a0e52e426b8e770aba552471c8e5b007a0cc43d3923d1cee05e4aa486d1036e389412f8e0f2aea48a416682890b3e01f46f382070aea32a610d81ee865f12b46ba85050a12141c7488d71072a32cc6548e6b08ee38dc6f28d4f07760cba6b8c4231ae135d66d1954900da4c6c1e495631aea35fc7308e918cf64bc2732c71d0f7935c620d8e40827739dc2ae8da32a9201b42838d71007a04ec0f594b90eaa1ebc1988333077254d472d84231cdd39866c1841b2ab13976017804b24f93946728954d1599394623a848f159535c66d1806d1cba39446b84e5daac638da72dce8d0776396a729c13b1ae139466d1806d2ac635ea726c5670082528a70cc041068937f6283850b07964aa26f6d2490b19376e09d95611ae136c609f93352459365e07185fd0ef501b60368dc49a6715d46f64d0984ba044a4f6c227047901b6036955b041e37f2314c0e304910e8e1c2881080db39fc6d1806d2ac20e8c01a89ec874705f46998d972a92371c73b95611a1236dc1088db11bb60e8c6e987ad085217e44128e190c5a0b943144e198cc619a49788dc89bb7167c36881b70aca09f42d882cb045a08126cbc21302fa388a6c8c5750b1934ceab08dbb042605f470c4d098aba156c6dd49ed806e36ea3eec59f04110e8e3ee83a31cb610a472f43a39cee1b2428285090dae0ef41d183310cfe0dd425047ddaaba396234ec5751b5d09f6302827d2a250e8e1de869d066255fc1d1469d877a0e04198452d839e1bd410e929321690e8e7208e5d1d323a24214955c80db01b46d143518aea365a036d5491cca55e4737806d084a3a1a0dfc5050a121282036d5791cde0e8c72c84ad0a5a3424234808d1cee06fc2828509035e13ec283850b1a0a33ec67289ed09422cd41ba838b0392047406a813f15361cf4056880b1d0e39446998d4f0e86145c1a8802b00da1a743ee4d09aa921b2436b85070cfe364473284ad083634226c8c5071d323a2421295848a5b39bcabc8e592a9254fc28285090a0e14b474c8e9108365622296ce770cd23a242129558874739bcabc8e772a9238dc18a855b006e0f0429683a31cb6397c21185f9066a1e9c39c874d03ba36fa39cc5751bbd0e8e73b855b0bea0f0401b842307461f0419a452daa9214b473245f5aa923992296ce592af23a1c29a8e6f0bea38dc21183c1006e39dc2ad83350f4e1f64256840324a201c41d087a90e121eb440188250f621c842968469011a1ce496e8d908e73198c23485050a12129c1ed85050a0e335c39c8b1e9b2318a434e809509da02b40e6938b019920de2ba8dda903f207c41b45f59cde55e473b86c90dae19fc2fa8e311c9a390433484311b2212b4aa48e389b23141c68445f58dae55e4364867f1cde39dc2fa95830cd239aa2face770bea15d46f745f59cee3a641c080370ab6561caa787a724a2397c2fa8705062a1b5c364867f0a12141cac1958b1b2215147298323256a385c0f1874d1bde141428392812ada11d423e839b168d394e284850b1cc2394aac5ce990a0a14242838e912b1312b4682847519f5561e21d842f1d31560eac18e5f1d3210bcaa485071d2256162568d089b2314242838d908beb142428385350bea0e8c6c88e90ab071414283843b1a12343c26e8d16ab0303a412c557f8a0a14241ba84a6aafb15d46f55579aaf2)))) (q (q (ReplayFast.packedGroup 6 0x1c1e38b8706ab8f08fc93e55c589a613340ac92eaab870b7cab855c1a66a232aadfc647089956f63788516ab77046c09f51bb89be31fa7dcc6f10a1d3ebe7078fb89c27384c7d7414da3760532adccec320b60e1483f55b788ee33faadac03d066956ce922812eab6313ac355536ba6d604faad7c0f10381492e925879aa72b1bc49ca52618286498433855ad9c8607aaad5c02f006a3aaaad4cf1723ea0dfc8d950ef885243baad3c48d28a9470e79591a506f2470a063c1cd0916145c91b80c6aa4f15eca9355a58352497aa92ceb704ca3b920a2d5251d7209947734141828a063c0a055a390a61a8a695c78524f9218e06e88629a4734ac5aa84771a45568684b8ecb070a4192acfc479090a2cca820c3d306813ebe8388faf04d24102acec1c926cd566e1ff8dd6a8f31924a3c470b8e162d5468984831a55321e5828c87090631d2accc15f059d41de83b90650776424a931c64924c650aaacbc04b256556563ac858cab275494766547d893a0aaa911c6ef038e51f2790cc732ae23432385c70b169e120459c470b891e122468643ed8c924ad20a6cf2124463bea07fc6210dc602b428181c50ce2212c420873f0faa0694a408815027e050c1f680db00ea1a1c07f8059029a1c2aac8c05508ae0dc2ac7c2bb04b150f6a1f943cab1b0724247864902361bb428b880b2b171cf43c2884524fa04fc1348670ab133fd47049020a59b192408d92ccab0f1bb40e4848f0a2d4e5624693948f771d743dd9280a6c311f49b05571839e55c2a3ed44928fa48b2ac2c02d1d7d560e15f8208aaff4c5c28b557d86961132abcc101027d55d60748256a2f70dfc1c2917aaae31bd49da9412aadf494c031556981de1062ab2c6490ce54ace01880632566204297ed2fd0a2d558e0a982caaabb55bc33955598f5e0e8aaa9c3bd1ee1553e03e80a2aa9b1cbc085554980620e1402594af2a873614031553f83a20602a9ac5fb01ba09225fccbf9066148ce91e828903dd091e06e8246862b0c5491944bf8dd212fa6cbc31b1b2d535e23e94d68f0f14043c3538d838a4e329c5c657271536961338da4a56b1b8c95a536789ba4d9a98ac48d2629534e2e194d2aa631b9435553f58dce4fd2a15c1c528554cbe16e932ea6630754998537b83964dea435c47510d5219e17e88669a3f4bfc68f4dd788ea375aa95c5650b6154a601b955caa2b00dcaa74d1baa62346aa5fc2f5297d50fe247943ea78702bc9e1538782964e1aa73c1cb275d218627e8860a91f158ca474e4b807a392aa3ac65728e95276141949ca8630754a1843ad89ea0eb2957c1d5255d4d5627a9354908f0c5442354a3816a4aeaa47c03d066152160f381e528ef0bb49fcc153059d0e8e2ad83a2a7d70e0c21b8332a73313041da538b8aa615442dc802706c611929bfc65f27f14afe30282790c794ad6240952aa4fb1924147526789e62fd2924c15509a148ae0ea8520a0371a3c80d513d80aa0db2890c1b10352060a80dc155081613d42684ffb802e049ca3b4fd38b420eda781c6dd0daa142409584651deb014c0e04e99815a0faa74ace95194e120c58b4e9588fe123459e4e8d9d1a3f5c12f8fb49d1b09ac13090449cc3044c0c14e5b83a202cc0e04e098876110480d4e079cb6381c704837f230d381e7038ef69cb7396c7038ef49cb738248ba4e4581ba34ca714c57503e120ee41d8e2584ca09c4896483b90764022709ce1304ce09947fd4e139fa609c48904e0f9c1e44f41388fd89c1f099c13290209c130e141bc91b09c0f3c541bb8f029c0709dc13a81849bfb182412c48cb838e04fa464c8c9119615526ecc4751bb1347e9158b51245611c468f4df78b8202b43d0879f0e561f54416937f019937be801907d04e247ca6f4c5d70aa913c627883a7273214940d381ab09a61b3c3af48558dea21526f3c6e50bd1377e05685c107dd131e04384c70769377603e8208897f138c3439403274621740c684be9bb70734a314dd98dda5112123c5fb048d375e37681c927ce514a6eac27104d236ca698c0f91a6136fe26e8b269b7709e412b4d6381be03747074d3f8c0a18e2699c03924cd34c60368d7a9a131594abd4837a88a1ce63f288408d3b1a746d9826b1c051a7613282611b6d16161c784a08ae310fc74345338f761d52298c38b094d12bea6181ea86a300e4aa141378eee078c3a682490b2a54a2084c5751a7e04242ba81371bae38242ba81371bae04240368da31ac61a7412f8dba826f04242ba8351026e377c6f7413786a20424302813704d61a7209bc5750ae6554c6f3835101be04dc09c802d0212097429885330ada377495f8dbf095e376402380170e2a358c381825900de0ae46ea44af8aea554c6f380df026e04e40168ddb0212097429885330ada4afc6df8dd9008e005c38a871d0e0609643d882b9108e375441b80771bfa1ce21a8c57500da368c6b180e9007e34240844137821215d42c28def026e01b46d18d630d3a09b46dd41378aea16146f78de906a220dc1c28031021214a4220826906661ec439b8dd72aa6379c09b80df020904de2ba85851bde04241348dd72aa6379c6f48351106e0e14018852908820ccc3d387d90a5e03ec20481370ae615d46f48351106e16146f78109088203ec6fb8d31026213ec2b8852f070a00c429483330f4e1f641348dd72aa6) (ReplayFast.packedGroup 6 0x120465554e19942329423a8c9ca68743dc7c9820f2101472684b96831f4543868c183c11f1940d67c691c9077a460a7c3c8651f8a10dc20e90129ecb56dc6864f5fa0aa3dbc10790e09eb74b841ed47ab90021eaa7a6c3bb1f0d3d0e7ad8f5f206a08447a184291e993d7e109820d1ebe10a47b25031841e4372812c563007a53827bbc42d1eed3cee79d821120493d6e7ad9030a043482c21590209eb708341098f5a9f673ecc9a18fbc9f6710a42208fb29e1f0d0419f800f0a7a0cec97591e123560dfc787569583ae4adab49c6f127963ee2adbd5b716725a462358b40ab6f120cadb4c2182360474610532d8de24cb42f45339a67259bab47c55d06fe013493f568da1fa3e74107908e9ddf113c07b4eed9dde3bb2b45d34926734ce4b2f503b884210cc903500d887210c420f900ca06340c41088f3e9e9f084c1068f4ea06b40ec818842920693c7e21d84231e3d550e0259542ad13157c84c52d98ab6425a75cc55d0ac6469275ac05103be01dc96c4eb1ad123ac475a84291d715a26b44844108563c7ab44cf01085a3be29a1c42b21112c462fd862e961f17e43174ae5a0ba3eb4216906695632c4457a8ae515624d0c5874cab88de32aab43ccab08e22c422ebc5d7253258f2aebd5d71dad5a16775915b070a44fab41c20f22055a06025927eacff012c2ae927f805e49fc0f5567da0ca43a41069146aca308348b34fc9807611047e4460f8c1e5942b3dc0391d6159e67528ec3041e3b5ab36cecb1db2083c7555639991e2c242448c94ab3f567cb1c542383ee201c95293bc99bb59e466e4791a84607dc3c88773277958960e3966e990f321cb12966cacf32c842448ccaacef3e4c8ae821121ed43c67c690f1041e41eab3ac3ff23c559ce0778412ace307dc9de563b8b1217aab1cd6392c7632942388caea87f40342148ff2a87b50f4a1f8b11166e12145a8566f8de60872b36d66d16014cae99585e6a76b4ed4948566d89022bea99bc6f1266d59ae1098f8cacd3340423b8b3aaccf15d49dd5665a6724d2297fd2db25fe58aeb158b36acc730f46829423170159860d481b901a9597e37985e8871b0c7c18e838cab5f1b3c0ab95af059d597612d8286a88313a428a53f389ae4b8a97ec6ed08ea4bf46ec52d5a4fa065415a517f8c3e120427393f29f133e24a2092d5078245fa07fc47d0c8e047407f41f380a207ca865d0cb0aa9596e279935cab1f1bbcac74b7b815a02ac5bd5659828a383c7098faf1cc95426a849444acaf09ac8045655839e145ab29c8390d41594607a8416ac9f58c4233436986d2015ab26c1d524bd50fea1e943f0922122465046298bf618a2b25c37729c9563e3718c888db71b7436d86d5052e0704ac795af8dba1b6c07695aeac931bbc9165647a25a097c8415645a09e4424133915e9a47348cb239645169d591e247847d1a39591623a8b40ac87113c1c756418afa0dcab1fc60504ad58f605a83f4990b1bb43778c84a35b02cc02b51659e2246b41bf91e8a28b2efc5dd84dd177145068ce8267222d3bbe7778381070e3ba2777d14507063bba776d16522820e14776563b891211f464e563996162c342378b14ab3f567c23d8491090e3402acfd59f167611b45a156379e22460c1c291e8ac6b4dfc7cf54d78afa0daa094c0b30252015aa23c6ef038e535a7cfd4471f3d303e08e811b181d58ce07494690aa2095a03dc07b00f20702939c6dd0db6587caf99272ac63014c1b7562f8b46081ab16c085038158ae23a8b32ac53096414b543fa87e343c2438cb8ac4f0e147535625891e1224638562383ca079c4c5959912ad4fd634482dd27e9588608a82969bd318843768de8ac3f168c102561d8fda1e82b0dc11d0c8e5822b0cc399239d58262449608849f0ba41279562ab17046c324958a8c2300641b7440b88161842b0bd5092aa553562a2854b0bc1206e28193870d1a206a695c11b0c9253523a1cd2b0e8514ce2998358ac2b1274a2e561387fa514ab08c35b08bd4ad60e492b4ac1f16642d855f58b4632a26f4d5f50a25206e3fc881a8bb7176c6f455538dc6187c3385151a2a2554c8a3560da02210747fb560ba74248b2b04c1010c4a5352b03c5892ac95816191831f08bd580e1379090ac0309a48224dd7890604746eb9445085a55faaffc155082d57de37395f6abfb0b5c34495fb8c3e1a92afcc0c1038157de274850eabeb202c4048845107219c435a92deab9b1194ae6845eabe7020410355f19982329c3128bbeabdf338c3128bcc8fa34e1c3e893c2abb3072408d95d8abdb187c3108ac8abd357a45c295eb8c4e08baaf4c6210c3e2d7a159c6890565579e1718304abcb211441c95d58c425752925c6e3286e0b84310924aabc7037c69955b18dc6187cad843c5864e0f12af0c15509ea134aa6ad4d50ce1577e3768516abbb007400b80c0abb7125c29355d9a62e1442aebd0f5070a439a7d7ce0f1c260dfc0a24ee38246112a707ce0f1f5e3b8c84c55939076420c7d882692085399602683590e7f39940314145828a564a39dc6e30e761cfc41c884b2bab1a8c35a8670a0933a947c883851ee93b8e134827120911eee3dd95269d933b241338ee2aba71b9c2738512aba3574465e84871a25574624884891945573e24b937eab9b049c20b4e61803a054473055cb87320f0aae4c11b24f9)) (q (ReplayFast.packedGroup 6 0x3f6c132826b22253f6e7f5825f1fb54d169a280c8a993080c05c94c8aeb314ec2a5863eaeaf0dd419f4b9b97360b545d7575588765452ba9c79f2ea320b4a2653c58a124f12ba7c60904b55026096865f052d19ce9228112832307440c240cf80c63614a0440c98192064406744b98dd61e743cf8845105a12e4339474585e6046c3a257498dca51caae3c5390a8a18fa0c7c18f2e914fce1729346a6570234a054adba6564c720c7c2a3167a2b2414f8adb0f062ba41738229031d1e0e16d8782831f063c11b8b38831f2cf43718ab503a6063c59b974f0b8602ac0e6932f25964f3428a8ae9011a4fca0c7c311031e4d7c58d418f956a2cf411a8237147a2ce404986e5265e4b0c9d88ae91056209c0c7815305ce1e1495292c903ea0a7c15482c715b6571c59d574f846a28f2ba6d2a127855d2e37893e4ae070f3cb81574985522ceab16c203010258b2ba3c48d0a2d5b7e37893cd28a957beb6f95eb2bdd43ee3078e929187230c4608026a10f3e5c87d820f210d5d161ff94529733071c5cc574387720c74b06929ca6474c8c83957418b3a0ed2ad9d5b303815cfe2a785410b6d5cf63668466ae770f6cb5a83e2ad973f4488d82651ff15a262ad9688897f0e6425f4cd3ad965cec669847116495cee237848916395b2e58d8cc708fa333a8dbd1b722f158362a6853f0b5d579629c8370a3ff0794113519ba7c20602874d0e920ca083c7bf475b8eb607c28c9d193202e466c21591fea327583421b842123252c3e0e381cb148520f62b0883d161d46fe37496cb020d0c1637483050f3a57943cd51b7a37e10a48db44098bf210223c1c2410d121b8c31087832b454b560ea85268f071e0c3c592d4ae731a8c35b85e4a5275154949966eae6f05540ea84f303095cd6270884eae67017c09e57318ff21f9a0aec4f3245505660ae8158ae5f582c35147ab8f5613b2b96c1d70a415cae1c59722ae532114aa957278f664a72b92c15f0d2e0b2a94ac65309364a52b91c569067d05660ac8026ae434a949d6571f87e60fd436a81b908cd4d061f983f50d9e4d02b8ec09f07b54e0e0af93828d1f1a3c3498554ae37174c3af5719816a0fe2b8bc04306895c5611b8c6eae27113c26093990a961042b88c80309d95c3e01b83a10f820cc2b86c5ef0dbd0e9628184ff00ee165c1d2570b8a0613fc28084fd1a320d6c67757098dee17cab83c6f72e0b194c33f4cb389fe13f427a84f719655c0e03f803f01455c061e796ff80fe028ab7ec27128e95bee24b92b88743140c27f83a0adf313fc28085f908055bde00b92ea892b140427e813908421254b7987d90fe15bd603c807f0ebd0d4e281850106a50e8603883a0a64f4c9cb79c4ff0a02037c20256f1874249443ff50cb863a0cdc86556ef8df6147ab76c6fb252d5bae0268354ac3f00ac03152e5ab7a2d9422647438ba64b94a0b40d981b6036406e8742a993587ca64875ea4c7124493156e98922559219ec08906795b9e008801f01453f46b73827104ce3f42a02c2c128095b9e7d68269207d57c6af895eb176a18846524933adce280c517862512655b9eaf589ff0c422472af5c61f2bd5182e30586070dbd5b9632b86df0c16119a82ec42520b95b8e2149086adc309c46994fb7887611047db56df99a22f0c3108cceadbb15d4aca56db87820e8ab6cc6010bfe1b7ab6bc1cb2a131bbca84821cadab1a1c27086a0ada7072c171922cada3043c08880b6a653072c16a922c815f02bc99453b58dea4ed2b67c6bb0ce54ed60e793b48c9f19443278554ad9b08740ce879d0e7a501aa15c1cb173250aab65c6b70d455b262cf8ddc905f072c41756c78c8e11f433956c58ca60d6c94a81b907f120be41780ccad87047432386ef043a1e7439e87e9108a232ca29842d0ce156fe08e847d2b7d5b0624b835b07255aae11e80bf0bbe5aaaa03c1c5280d4cd699a966ea8ab1bc4a2a56bf86b65092b5ec08d030117ae375945510162034422882d0cda12e635d85ea80d3173417a84ff0f3a1e843cc87e9297e205425c844a80cf194c232400180d2000403356bb85d250bab5cc6f9093a147ab5bc11101420622b5ac59d076d5ace1b594d72d6315fc36f56a3a8fe5a8ab57c3df07b65ab62b38344a417108c21d920aad570fdc9708226ad53014c1b656a789ee2fbc0ec823cad4b072c91656a398ae0b4c61b56a183961bcc6fb922cac771bacb1d569f905e032aa47c7af291d53fe2b294ff0b6130ae190831d0a9a14fc2d883d8972b30ac16f82d5172930ae6158ba2a04340848d3461189ee48aa2a4c5490c215a76b4e8b9d05c62efab4ec2df05ca315ab4dc5c12d155a6632384792af95a5e2e08106ad0702b4a3d42b78d120adab34c5390a8616c2b15c36b06e2014c3af561580860d02a0dcddd2c2a08223c6c59b0b610ade16a81f70de6170c15b81fd0322065ca0d42b78ede4a943c68799056e06349a453778be608f2086c6f924bd041e37993770605000e0868003020d58560428186ab1f484c1bf91bea7d700b49f5486b89b221aa96cc56325b15386376958e990b1bac64253858b9a4e127fdc6571ff551d601787fca4b31be4b0a424f8d22093a657c12728e90eb634983ac8ef70c7c92c41e383c61dea655d4e1195632e42358caeab6f1bb42894d1f9a3e56dcb348d0eab6f4b6cb154caba9c2) (q (ReplayFast.packedGroup 6 0x4cbc4ac53db917a2644b8e84d71fb623a42e186e7283613d44c689850bd24cb4b498831105206343cb883927b55c762f188bd13223f744c684dd110e0c7419091f12e3a5832b3ac5c32659221e7ed88e90b86233444348bd917a573627b979a917b22f4bc9898d12fa5734b069675132a1b947ed88e9063a0c7c190929d2c7a02349d88886aceb58344be83212c322602ae6c98512fa5e4c4c681d50aa214fc19083232f6626041cc95cd2bb654744c489990c6e0ffc30f91d2917b5e4c4c681d5031a5edc4be84e3130a59d4bd9898107324d64ae687fb2bb654743f488bd13125d144cc5675af6e26144be9793131a0c7c19083232c1a58644c0971f2cea2622bdbc31d064213dc45e81c52e3a221aa0dc32106461a24a0d57b59fb623a418f83210b7617341f98980af670c7c19095b6ab9b25f418e8321274e25e27edc22b2b993f3e7e78fda919b073499648b9919a4e0c45c495b86420c8c4ad9383134d5ec618f832302360474bd7c94d1d262822bd6ce93127d5eaebd58a1f0de2289abd5c6eb0dda286abd4ca2b12ee27a450b8a2f11b625542e086eb05e2052c28180ad0d1a071496655cd84525732bd3c5c1266d5e963299604af470c7c19186490c8e24ec7498988af3b13d44c689850c3e5b52ae6c22d2b995e4e2798fdcaf1b12741c655cd910e573418e831f071e25e402f88bcab9b4f5c4c089950b82221c05695cd13395e1e32984992c095736ae680cd0e5620c46f355cd838a22f2ab3c4f51fb94f5e2ef93d6a8372564343938313194f5e18f8321017e0fea9c4c1b1035206128b5c31f063a381a87fd1fb232e10a49075093a126083487f4fdd82aa4f5a7c4c4eb09be285a118cfdd13ea2fd41188f89063a0c841ed960c9fbb08c47ee815513e245ac44a831d06420f6c4e084db01263e3a7c4c31d06420f847c489c0a3af073c16b9366a2d708c47ee815513e2054c4b3916b046a26128b5c31d0642507447b823307b614fc2a6831d06425e1c4e042319fba05544f8815312ce06cc8eb89f5046226148b58895013e270426d82d522b145ae37a808d22d60b549bc4231a3ae27d40468fdd02a6259c18f832128362254ab3823111ee07dc9c489d52b6f174c1f95389a8ae4e249de55679fba06cca0d889522d6475c4fa81cd011a0c7c19089fd0de20fd44ea85c12595506e8eb89f51fba05544f8853f0a9a08ec04f89c10b66136c8f851d79fba054c4b3853f0a9a475ca38809f0b66506c0ec8984a8370b548ae51d79fba02340a98967036622540ec898522d62fd450189fd05ae51ea8b5c31f064202ac05697929fbb3f7448e978d283627d48b5979b138145ae9eb89f12ace506c4fa979d14061ba446381c705de573404684ff06420c8c271916b112a2fd44fe93b1240a475c47b84b707321d1c4ea85df2b6d5e76bcd8bf52c195e6e5f78c2aaf1b0a8c4c25427891e11dca1389ff0ca627aaae6c31f0646046c08e9794ab6f0c7c19080a507f627540568399112a027c4e0542788d211dcb0289eaa8373f7448e88c727ae27c42a8831f14061374bc68967283627fc152898505ae4bdc234847713d6194cae6541baf1a259c9eb89f11406137446381c9091e56dc40987a32836261416b9412a837202441c941aa4b702fc92d541b83a65e344b393d713e2280c26e854d28360b74a1390df13fa07dc11888f6af1b280c7ee891d2ace5e340b6979b130a5e74010854d2f4308a4103579f847e092cae48944af3b380c163579baf36280abc6cfdd123a5e344c2979ba7ae5e5c4f8579985c64cea8b5ca032ace14fc2a6809f0b6e0b8c8b5579789ba2152ab3d3d713e2489c0c4818701f2074c0ea88c7130a27d450184dd063e0c8cab389eb08c211a42965795928a3a4c4f5579393aa496c47b4fdd94060b9412e802500263f744fa81d5022606127eec55104ba14fc31f8a0327ae27c426e8fdd22d93f9611682069fbb137412e802500260c84191905304e2044c7ee4fe184da41127eecfdd1fca12b47f05791829e043c0c24d2b8c3e1224695578f89365c1ab0ad3912c2a060a39cc64728a61ce4338578d83a60bac0c2578b823a1cf43f488cb084e1122825c2d722fd3fa67f4905704e245ca7d4cfa904da3f6a7d4d04b1f7a098c7d4504b84c209bc82557898dbe1324bae448baf1212442458accaf132eec2478ac2af0f16cc7c45785a30647b42209000af07462c804842b23c951ce16b9472ad9713ac19391849fa33f44b65576b83ae0432a6ec31f06c25374bb557818b32166c36f55f980f657e2bbfd0191f6a099c7eb577da27e0f047b5577b82f648aabbcc6f92c995dde82f908508563ed268ec4831a395dd6093976aaee7180c20b4eb99d724b648324ff39ff210c47f95023aee6405c21a9022aee710dc2209214aee3081c101976f8b4e0b2abb6c57f0ca60dcabb5c65308c553461e794d0aed302d405883b2881f0c7c1b08127081d09262fd8248881f118c207855497f3156c2ba8bf895f7063c57d4d718ac635c219dc34106760cfabb3d031209d5d9637c849928b9577e0e695de8bcb4b142f256cbad96419aa28c4c10c1d4eae1ad9718a51b0b6c120928d28a24eaabb1d2530b1d5d862d284c507695d7e04485a9040d5d763058416aeb715a431f4dcd9b9a1d52889c6031fd7130420b4fcf84ce09b41388fce9fb7) (ReplayFast.packedGroup 6 0x23ac0e68511101a1ca404993af12124f5ca2b89e489ab0c8419184d529e6133225bc38d127a12dcbd58a2713024f2a49ec38d143e27fcab38a1309b212dcbd588eb0a1d12de25b84f51fba12de1c689ff142623ac2a8853f064618dc517893d096e282c1ff84a323b924f6517838d143e27fc26c88eb1fae1b9c17190b52602500a46bc31d0646460422091e4896f0c7c1918e9312a20e3450f89ff09b223ac45084b711ae25f48f2838d13fe186431384a9063a0c8c1ba8fff1f92460246bc38d143e254447580f92bb2235a25bd7b313ca0e3450f8ddb101220e440981cd015a1a1c37389ff09b213f418e83210d4210a48be88d7096e1d121c6c93d071a2fbc4e651799fda10a480449b386463ffa1c6c93d2f662794190832322f20e344d991c6a2f324f4bd989e5063a0c848be89b387325e4c509438d927a27fc19389b3071a125c50583ff24ce284a8a9c4291f2924f649e89ff0aa214fc18e83230c6e58348fc91890852478a49ed153077224f28a9cc2b0aa214fc31b89cd13fe0c741918a2f2c1a13ac897d205234210a490d511784662422845c1c92afd421640387cf10161fa4b4c834b033a0faa71fc31f0646191c71f507585ce1002822c2e1282526461908323102a52043438990916f154429f854d0a8e0c7c19186470c92232474988b6a0330b8c47592f709ae13747ee89a69faf08ec0d04f87863e0c8c32386492f5d3c6e17493be9e1b140427f8a049e0b51c461548b986420c8c45c4941863e0c8c4a08e9313ad3b4632495c9049219c249dc31f0646047408d893a9bb31bb4475831f064619c46ec8e3f8c9224ea71dc31f0646238c74988f893d723ac02449e3940a3a4c4a4499faca620224cec6f90a452666ba58830932b1ba4417490185de0bd47ed8900932328449c1896c931317042e189df27ae2402475c98911d526361909742931326244c688bf08da231a4c6c47108f6268a4c4c469071923ae47589eb08d2154429f854d0a8e2324243838d1349256e1de9152927b13dc4e648eb91d611a4bd2831f06461184b0288d703521b1449e925f143d24f6241942691d723ac2478481118d23ae47588d1091227d2475c4692c0a1b1418f83232b4a1182446c5c313c521be34386e90d4916be0db86de88133f6c47b440182a60b1a039c31d063e0c8c8db837723fa10a4909404f80e6013a1acd7b30b5d0536136826b20310366089897c80930c7418f814d0091014639594e68093012414d838d127a012402882a7054626cc0d088bf0c92071c377811b043a1e7439e8845119619c422089a280a30c7477d831f22f20134191918d1c7638fc024825d071a0a6c15382a320be24f44d981a1117e466485b802f0236192437781c72d1e1ff410e874f0f3a1c1491e87d90e7a21144028359295e232c33880ad00d25b0c06c840880930e3418e891b0092417c028831f06463a4c4d282a1053e26cc0d088bf0dde071cb0d89a280a30c7448d8551004a095c88b826708024672024c38d12361544012831d06420c8c0249075210a014449e8257208a09044ad84ad211621bc828817d2eee268a437d04504c610048484051871a0124191908500a210a44d14051864642144c6898880930e3448d8049045a08dc11c88eb0342223416f886f00a21734bd9899e90df08dc0d08239111a072c1804051815606843d087990e564a940fe820f29cd01261c6891b135a01249eb8fdb133e0b7cb4b4049871a26b4028831f064621bc74989a51236158c47585c31322223411a81a1117e0b7c37981c7023a0c046d8879902024a94a6c804b0092087a4c8c38d11d626b4061823d2dbe4ae44d5486f8aa20094009825710de044c191912f1fae263621589a290df15440128257123614fc132886f0c7e5dfa437c93d123609044ad825f04ce0c84191840122d2475490084ad02fa483a200c5510a7e18fa028c38d12361544012853f1d8a014412b8ee104ce18fc79240519d8a158c4c6838d12360144770826704ca2622028c38d063e0c8c74989a506423c3478d8f0510de1544012831304b23b44156805112b610041ff83330f4e1c14381839d2ad92636018803d1d89262618f83231d260a8414f89a513660684a2388be930b170c2e088ef27ae26ea4c0c5c30b8227949eb890883e715ec0f9497d863a0c8c7e2919d12f340642159200927725547498a0c922b0c7c18e838e91d308dc0d048bd863e0c84b1e41a183422672443c4691f0d12f60e680ca8343261445e899103423f744c684dd2f6a1b9c27e941b1fb623a417a888710322054407879710a6145428786a1031a107c25e4887917a26440d08fdd131a137444389950dce506c32197a312fa2664287880910721a84309862722d624544bc893b2f1e26220d0c1a1117a2644373941b09ae26144c0979d0d42266431382a7122924ee326829d127526064c284d72f6a22f44c886e709fa506c7ed88e905ea2174429880f102a143c321897d88d211acb028988834322f44c8897d110e26540d08fdd131a0c84bd994611301068645e81a1095613e29edd40d0a2906860d0898c92b316dc94e41a19fb623a41908323106a1b3c18f83f3130217349c189591fb622f44c8897d09d21b9c47482dd0341221e45e89911fb623a418f83210646178cb8e84d7110e58f44c093db12fa5834b0c898d2706))))) (q (q (q (ReplayFast.packedGroup 6 0x942a8825b09d6187c29f863700421534189831d063e0c8419183590fa23f6c105881b0653476490391a3238244e488090d10bfa038c194832b0af6165c75a481b877214fc2a6831d0642256418e832302fe05ec16e916286b3187c323864906b11f4627584b78dc623acafe972910b10abe157831f06463a4c47597930a8d0abe144801b0d1a0e3430f85510a7e18dc157864706b312dc19091d1077214fc2a6839912820d648fc42af80361a34275838d0c3e0ee42a8853f0c6e153415785118b6e486a157c31f06463a4c346838d0c3e006c37185510a7e18dc18e8511131a05fc0bd916305ae0b6c0d0829912420abc49245119e1a1b8c34482f12f6614444ed8a050fa220542e688fd1fb608cc16b88990ff702b49ce47d18c3e1b8c475884128891446275861f0dc60bc415789d7270e206c2e687f711f2214cafe8fda855f13ac34487d080370e3434686e30d120c7c191801b2f260abc4e089c50c3e13842888e9313861f46b9a87f710a61a82288c2af13821a3400d838d11d65e4c4e2893f0c92138427f86e30d120bc4aa988411086205441c89852bfa23a44e542afab9a006e346801b1fba0abc4fa8a1109c22322157c01b1fba1a341c688eb0a220abc11889f109ba1f444a2878310ea247417581a0855f3f741c6868d0aa214fc31b82ad004a00842a6831d06420c8c30f84e7129a4be43e88fdb04b6082c89c9101055e45b40bc83da8a233f7434685510a7e18dc156838d004215344e089c512a2187c4a68fdb041623bc0fb910080371a341c6831f064614444e089c70ff63a4c482801a8ff723ac2a3c4a30091006e012801b0042004c95a88c28a23135c1c6868d0dc61a2417888eb0a2224244fa84fd0ff5144626b84f50a8e0e34346861f119214449fa88b68a23135c28884fd0dc61a2417888eb10d62062288c94d1fb60c7c190832313125c7c288888d11e52626474894d8d12073c82548c98d1a0e3430f86890aa214fc31b82f1063e3e1c50884ff029623249ac898914365ecc4ef894d07ce46d24a6c6e30d120bc4475894c93133e1c37188eb13122536b9488169193187c37186890fee214c16e86a48a8f1f44346838d11d627342a38a091f0e28444a68795927a5cc4b9a45478d1a0e344e6861f0aa214fc2a685470f2a4fd446449cd9e1a0e3434686e30d120bc447589cc8fa30e3434686e30d120bc4475831f06463a4c78687d1139b24244fa87fb8ff6275443588190b9a23dc7ed887585ae4bda435c80f0a1d1fee47593d7117a5ecc47b889513fa51542e192e88fa30c7c1918e931e1a0e3434686e30d12154429f863705e20c8430f87d114123e1c508973507fe1e5c8e991b910320f9c4c489df2f66286a3e8c68d071a187c18f83231d260a2437186890f2a28140a582dd22fe1a940e788531fb61e2c9cd8e3a8f2b3c34346838d05ba21ac323861f0dc61a248bf86a5039a073c42988991fb6520445e88fd0b9a276a346c38d063e0c8c50187951d26283434689d12b9a288c4359567142d1a3618f83230f2a3a4c506838d14061fb43468a17109e0ffc3fd87e928a6236a346ca030fda0c7c19187951d262834280868d071a38fc17888eb2f261f4451189e90dda143c4058807108a20542e6890d1fb6236c0e786ed1bad1fb626b8fdd1f111e56501879514465e4c43a89d11f121e545119793142e0e341788a030d1a25543f689e910ea27441cc81d51c7e23ac18e8321270e1fec3f4893d141a273451595db274e26e24e6c2f10dd6273243ac38d05e2280c34689550f2a288cbc98a170fda0ab427b8bef1e0a5ea445447ed89fe38fc475831f06420c8c9eb97b3121a28ac50986eb10321fb449e971f14191e563ca868d071a38fc50182f1063e0c8427e86ed10ea285c26c8861100e20542dd8a1f07e627a250fc5cd121a0b547ed4875871a1bb428684fd12aa1a3471f8a0310ea0bc447583131fba1f4426b89e90a1e202c4038845102a17042e285c92aca01246ec84a90c46185c1ba8dec8f2b1a341c68e3f05e223ac3ca97931fba288c26b84fd0dda1f444f4850f100e204c40a87a30b9a289c48647d186420c8c41a86cf063e0fca3caca03071a285c50f8a230f2a135c26f979b13a11e5650b87950dd61bbc5158fdb17de5ecc48689d10fa227a23caca2f121a284c0a584ff0d1a38fc178885f0f2a4e6a517ce3f27ae3f6c4f48a2f0f3248b40e388da945f13fc34682f10fee20549c385c113a22fbc5154a1f942e13fc346838d1c7e280c17886ed09b221844038813102a287c3d18a27a8263f6a50fca131219218643081c911b51a3619083230d021a3441a8a16942717342e189e92f6628aa505c2a3034127fe375858924c524261c6831f064624224f2cf7522a63e2a4f1d7ad138527362e0881a93035cf4251497d9e9e3cea4b9c1cd2bbe024c987495189b2136c4e0493d87fe3b8a484c6470c925e52482c649127d14462e085cd120912de18f83230c8e19244f1438d91d60e3450f84b7139a144451389ff09ca3ee4406882d13025eac2f445118a220e3450f89ff096e273427288eb06420c8c4848a13270625cc51786e72bee202441c94731fad24261c68a1f096e273418f8511294627944ff84e511d608ec0d090b5100e1f3c9e1911691433dec7cb84291f411446450838d143e12dc4e689ff09ca) (ReplayFast.packedGroup 6 0x1cc00d8a2300420d3200dc04907d2573400d4049818e0e3430f86e301c2140c2a8853f0c6e008418f83230d0e5b5402480d91d02214c1f388150c8e19244f1838d0aa214fc31b80c70c3e13848f984f70037031c1c6861f0dc601cc07085030aa214fc31b801b063e0c84191896d12023e1c9c18a112daa46d4429899107ce474206cc31f236901ce18f832304623a4c06c88eb018e078c28685510a7e18dc010831d09464674848807320490abe34286830a6d08c6475838d018e0abc27382311016211400d834f062624da1a7c8eb071a031c15784e70462202c422831306460c849c1894903c60e3437682af018e23ac273840904610366475838d018e0abc273823110261e8c40392a510162114070801b0aa2009412e90451fb6068406c82570626238c49b8bad20e90c4e324955281b30974286831f06463a4c06385510a7e18dc47580250026128c06c42af83c6031c00d838d11d60c8419189772706285c26c8231101621146ec41e3871a1bb40708503018e006c475831d063e0c84191861f0c4a188c30b893312ee38fc9c18a1709b208c4405880f0fd20abc1cd81e312aa0bcc1898429096a45d41f3881886270c8c01089d1018e154429f8637071a477c46b84b683c70c8c19089772706285c4758313063e3a4c1258a0d07fe46ac2259123069e047c0f143e98042006c190832312be4e0c4e2435987fe112c0ca932481c3038406385510a7e18dc00d838d11d60c74190832306b2462c8f291ed08460fa4371840712c6277c9c1823113b6102640488392da9101e18f832106465c7c25143e9863e0c84191897713d24e0cb8f8a1707fe28321acc0e1018e0e34475861f13d2288c9eb88bd2f66243445496df14550386010831f06420c8c070971f13762fbc27b84d481c3031c010838d01c2187c1a6d5cd13a1038606385510a7e18dc010831d0646462c8f2842323e60d6427b9220818f006c1c68321064624244b38a0327061b8c4f884ff0d0e102406389d527ae5ecc47b89fd0b8649542c480e0818f031c070c9151345031e0708321063e031c8d483791e15031e070838d14061b8c19183210036259c9c189f10d0e031c01089c1063e0d348d584ad09ee46ba1a6c40906460c8400d8967270627c427f8909071a23ac1f383772ab903861c68a030dc60c8c190801b12ce4e0c4f88687081213fc48485510a7e18dc18e831f01c20e6c8ba83e7102e1e1448a89a3069a231c8c5831d06464604501801b12ce21c41c686210c3a24cc6cb979f2229038618e832122f9031e190831d018e45f406388eb071a280c19183210036259c9c189f113ea137411888070fee4d6434384bb01c213fc3718909081220542e485c510e2008418983e90c3a18543a687490f4e1f7c1969085080d0fa62a8853f0c6e0122063c9f511d60e3450183230642006c4b3938313e2137411884ff0dc6201c3438909081220542e688f70b9217142a8853f0c6e0c7c1f383e90a2246d41c686e3004221c4189861d0c2a1d343d3832d066a54a401880c704562252288c31d063e45d2204c2ef05ea102226ac021185626ea1acc02100360c841918358896f23ac27b8a2311b621840e4893b262d0d6627a938312bd08c6376850e8043008411885510a7e0c84157863723a10abe18e8321064645f421491c680930c848e8402180925e4c02480212f6608c41c685510a7e18dc25b861f055e2fd418e832302f65e0a157c31d06b20aba25bca17073227a2195c4d717e9012611887ed071a006c191832100924e0c4b686ed11d608c41dc84d512ee1a0430f832a81fb192433840498042006cbd98049118a0e6445c4049871a0084bd980fd0462012425b83992b36250225bc8eb063e0c8c4a48e930a8d03f6508839913bd01261c686490042178c118801b11d60c7418f83230dda143cac695d9101603f43c2884500923b44ab2867109521de42ac842d08820dd438494e522ed0d661de918a855f0c7419189e4804308c41dc838d0aa214fc31b960d004208ce30f91f88043154429f8637046608c41dc801b0042004c18f8321064625dc9c18a17131a05ec15789e92c7a028a157c32106460e648e88ffd085a471a119c2310772154429f86372c1a1fb4119423ba28610a48b04233863a0c8c897423194060c8c190801b12ce4e0c4f8890907720e34010831d00261b8c11882af0466068411d835901464a72119c3230642006c4b3938313e224241c686e304620abcbd989d504662254194c0ad279108ce17797b313aa0c8c190938313e2138c34384ff046623dc2e6881510a60b8ca0142af877258344c6817f055e0b8c8ae42af93fa1a1c27f8fdb11ee0bd428842318aa214fc31b83230642006c4b3938313e2138c118832905d224ca00dc01b0d1a0abc25b8909071a1b8cbc989f109c61a242a6936d0fee214c16e94028a9b5e4c4f884ff0d120bc41cc89d527ae5ecc47b89fd0a23170c9e844b7855e006c1c6868d0dc623ac4fa84e9096e24cc5059473260242d225bc9f50d1223ac195c4e9133e57da194c3b90a7e153428842af80361a342a8853f0c6e0ab41c6802500421534189831d063e0c84191861f09d60abc12d832b096e3f6c105857b065112de4a68f87096d15ee00d868d071a187c2a8853f0c6e206a1acc53f0a9a16da195c38d0d1a006c1579793055a)) (q (ReplayFast.packedGroup 6 0x588a41fd4132d4a226a3efc799254a1e8417a80ab039620fc14681a48f07075427b87738df214923b8c6432c4115ee4ba84dd12d10ac626c8a00833708d40fd81e70a82153c0f2829f0ee2066c11b9075126a16c416e81f721c5066e3b881fb05ea0a8c15487830b861b94432887d045e22cc0558649038a15ec3ef89110d1221ac0cd86c110be1dcc3c492c905625722435c1fb0b8602ac0e287df26e624423efc1fb05ea079c0f281a105920b1c3ef89228af7079c0f2857a90cb0a8c0f381e510ca15ee83a857a90cb1dc415182a90a82154c31c87830bc6079c2a781e520ea219431085b122e521960fd81e703ca25c412081f721ad1e0e3c18237125d1e0e0f381e5046e28943c1907512dd1dc6452829f12a608dc51488d9038a0aa451681fb015621943b8897490cb1bac0fd85c305ea079c0f281a105920b1c50a87df8d02051c27f92cc8ee323641548a2d03f607dc96487710f0a572412082a312611de60e993dc8af715ec48882dd126115ee17282d912e915461cb83ea83f715ec0fd87df045608a4442822d113a154444181a10ef2225c430c2d12606137445245518aa222442e081cf05aa5a2a3efc7df0af607ec2a8822d045225fc4c985410a9e07942d8932b26851f7e2bd81fb10c21f7c43281cd0aa2504cb4d879f105a21ac05291ff0b76379c4f3486b8bc615042a781e510d651ea432c2d510c11f7e15682ff10ca08b43ef80ad0dea15042a781e526f221ae046886a90db008c008811290c315ec0fd886110da0b443bc822d12dd21b60fd857b10c2219405686f526f2023411685fc90d716c49a148658aa208b44f04861839a154443093032d3625840d089d909ba279a430c55105a21de44b0940b03ca084410990328af715ec0fd855113ba08b450c82290456263c44d86a905a20b543bc896a90a71fb428a484f89ce224a420d473274a1a3240cc6e92da51fb627389828fcb4c0c27389f88fa3079c0f293f88af707ec115857a818f072c37980c68f2b072cb374623a81212922bdc7e503ce1e5436181e503f61b1c11381b3059e06ac05286230df21bfc370857b045a15443f6808d09ee061407c87d10fbe206c40c82d51105206e4cd82dd12ad20660e5821d2ea60b544b047df93260b544b747d18fa21f7c4c98a2913f2234c4a78a25039634aa3f6c7e50f2a07940fd86c7044e15ec27b92248fcb079c3ca86c303ca07ec363822703660b3c0d580a50c461be437f86e10af608b42a884f7245611a417687e504fe060a3f2c2d1011a1f443ef8993145227e44a78a250606192430f8d9c8fbf1f7ca3d897e8fbf1704b41943b11751f46448889d110a229444f88831102140c2e082ef1ad21a24a3c4795a6be15ea2fec5410a9e16c42fe477983ce079416382c903661b3c8ff46ab815a4f1a311c1e703ca1b1436382970372089a00fc54f003e0ecc2a086228d53072cb4d468d912e0684441468585ae5a92311c0112e4d15ee0fd822b03f65b9c116868c8aa302fc2ef91fe8a9b5cc442744d58c9a1e520fdc685121615ec2a8817f02f2059c26a86230a9a23fc476854f0a8216cc43681e703b6079499886c3290a0b3c12e88e51e2e47c4840912b21ee431c803804b09d600bc0fd80dd2a991a362a785410b6617f22a6c4d511ce15ec476854d2606139447a46238c461a162bd81e50cd75cfc9a146238af608e4b7345fd83ca4d0a2bdc90b0a9a1354473857b11fe23d4a1488ac8af715ec2fe88fa8af7242c2bd84e111e915ee48584d511ce15342bd93a48bfb15ec2a684d511ce2fbc27889032d3623c22bdc4d511ce071c45645518af615442a0854f0bfa027c11c85b28bfb15340f297670bf918762e08617839e5a2a2fec54d1ed515ee2a681e50af6413c2e4d0311ed515ee26a88e712161ba443d96d30f421cac11e85512e7e2fbc47f85ef0a9a02341e7945711e21d7c05293788aa345742a6c4d511ce0b8c48545478d124cea29fd16d20a6099c88644d5853e2384154890709aa239415188dd0f06242a288c6e50d4513560f381e520e906860af81a0896f07242418516896b1aac35686a88897123c6f443ef86961f3c3f283ef0d7655f220fc2e72a59102612882ce880f004c9ad809d27c10fa6324811b0e7a1e14422813f2b9219c407c944e87cf0b2c16385a719510e6e0a99075059a183414f8256871b1244b03434f8aea15742c7432180760c821a6c6d50d8e19fa191c03b01be0c86a978332863f3f14432888712f10c765dd885517390c4e374866b060508c621a841f231d078e218842f083646520d0c1e703ca1a5c16740d9a6b60602063cdf72cdd006e0e393351195004e4f580d90026031c00d88eb05520a8415381a110fe22d448786f3038a4a4ca15892d093a246a06cc013018e006c11a81a104560a9c45a88df038e170c99c80c6804b157c19940138026009446888eb2b8606840638fdb11625b7c11a8878804b004c06c80c711d61bccae182df038e5ec46d8810113e9004e00d978d13d6004c012825d022645ac45f89a30202006c18e83231ffe19ec8bc40e1839a4ec206cc1a10552006a063d16b122a26e448a80c7135626b480c88e8818f009448a8013018e246c00d9787134a22fc08989a3020226cc1ff9793134d031e153801a80e7193449e40498b865d34b2f402185d2074404f92e28037) (q (ReplayFast.packedGroup 6 0xac60e6819b05a20c043cd88390dea0ac450a86a513dd0ac60e6819b05a20c043d0880f03360b44a3182b1260503fe159823701fd052636188c281ff22140a482b304ba066c45282ed034203fc44b45c7838a22ea277d23d0e12512c1449506888f04746d8434ba8120aaa10fc25d0aa6150431e821f056707ec10d819b051b0c2c11e421f84ba007c2a986f72a264a5a10ac6f90ebe0fcc0d5925f093a12641b841db83f607dc05586850f324a940fe85c70b96066c168878b05661e6c41c87670d121ba40e581db2822085435180910ac24edca604149838e21da07fc0ff09ae13745fa889a81ff2214374819b05a248b4057c79b1072210200fc1fb01fe007c05786f127a502be07f80af0292279c99f8ddf043e007c0a481cd01fe1bc427e81fb2dbe4f3428a84b1096611a41a481fb0b860bd40f394d30bd24f444188643088e52fc08a828d052e11944a3421f829203fc057801f03f61bc410f88312585087e0fd89e7039a02ac39580cb019a1bc4407851528aa4cfc6ef83bf06fa087c23584ef0ffe4944a58881a843f02ac2e192c3104e4a94964821f2962491c9404149914a02be07f801f03360b440578149109e4c0a0a4c149110902be00f81cd01fe1bc40fd93b1011a178c2fe401f815e03fc00f819b03f628841738936803f03fc2f1819b0a82153c17385b1126a5b9c00f81fb139e4cbc4ae4149833607ec173888281ff02bc11b876e815f24ec0cd82d1015e226c4429303109e2292057c0ff133628844f381fb03360b4437a937b28261e8439587a500561e6495287d5260655c42e693c1270a4ef405783bf00e2052425887c282930df4026831903360b44a0987a30dea073427e81fb01560bd40ed885f088e4a043de87b700121f14a58814909b21dc43ef894281ff07ec3e880ff09fa1b9c1a5897f10ca24e42e687e48697066c168941326061e843cc84e909ce13743ea92a513a607ec9e09385277a02bca5887c90e2607ca07fc19b05a207ec4c789dd0dd24decb5287a10f321cac3ea92a50f4a4e14057802b03ce252ca048a07069607ec2e6887305ea076c0f982a10eba287438d829b299603fc49447d183360b440fd82f510a6263c4ee86e90a061734b5287a10f321e6c3ea92a510724f049de887912d61f440d08681141e2054a0184b30fbd214e0fd819b05a21b9c429957128264c0c9bd87a10f3213a427384dd0e561f5495287a50056274c3e1d3c1270a4ef4057837d29621f243e1871d0f6a532c23b928090a707340cd82d112fe214c4ab81a126ce262a429c6e7039a214ca1181fa8fcb07ec17a81e728120a844c3899708ea191c97495de8edf24ec0fd89e11432066c1688a290dce1f944c982e705d625bc497868903ee4ef43b788390d4a27e23f2ca191452066c16887e49277079449d866badce19aa49dc1fb04365a9a441d32f110524de997896a926b1bfc9af490f89ea0554487493380aa3bd2496c6e50c421a8c492d3a11ad124860af869728d61054165491d89d24b0248dc8f50305245636193f0921f074497d490da8b2204a485d05904d240f2484c0bd004d241e0ce8142920b07348bf4903813a54fa22fc45f26fe195c12b49018dca500a47fc10108e20474ae083008133026406a48fd89d24cb22c9c1c500be4af4b1d45918086521a294c5930a52164247dc02d2a2115f62be96b08e73495ca93454d89120ffc39c40738a9a01ca347c2e525bd004e009868e82b3004c0ac48f98026466a47bc013254d23d600993e08c9f004c32748f380265b422edc0130bb523c6009946891df004c94745d9802617622e7c0130b9d062e009818a91db004c91a45b9802616e2013c013004d15560098554896b4e8425a48eb890655e2474ce51045d239e1e6953691cb1bdc94b46a58c4e139c35248e3a146083c7ac4895912a0f72470c4d12e75237e49484dd124516be0da85ae91bb128c1c948db8dca4ec246bc1cb04391a163748684846310c411848d38dd251ca468c2d11f5123260e49746918f0ef4b8748c589365b12458c2231161230ea42819a8813055c20448bf8dea595245ec55f2ea922e62b19688916f073c58740b78026086c0fd80b6916b1b8caea48b38392375a18ac03d0629175e2eb97189163168c93948ad83ce58ca454c37f1cc9227e37495fc8f0f0bcc3c3489d887240ea44cc6ef2ac922561f184f5076d224e0f2907f041e43d2448c1fb03ee2442446c1fb13de260ca0e89f2910f052ca07488181264b2a070c6f101c121fe247958707d2202a43dc2a3047921e60fb81fa90e3097c7df477189fa07ec17a81e70dea504c3d08799034a1dc440a486b83f6086c11e481b8b861bc49f192c8833707ec0f2881b10f221ec4358871033625742758964833721ac438887b0a82153c0cd887f0b61066e0fd819b10d621c443d821b03ca59dc04f823d10ff2fbc4b584e712c921ee40d887b2e7e457243dc19b10d621ec4ab881b10e2456427b84f512d625a40e793a490f7206c0fd81e510f307dc86e48758472272240dc8710336079c0f282e30802206a438c19b03ce07944cd887105aa10044ba48718336266c438829b054e254c46c8a2d038e1bbcb24879d07d21224500487183f6154c0f3854103ca24c4435897503ee435c817824104ce254c87282a10c7121ae0f381e50801219634086870d12) (ReplayFast.packedGroup 6 0x15c673b83870cd6042428285091b4623ec97f9762873b3a1c2b8839c8d1b00bca77439d9b6e09c41ce4571821639bc136826f0ae11a1600e8208896312c4130825f0beb042c73785719b4601b40bd8d60896308fc258869d0962099406e80f9047e39dc3428da725de37943468dc7084234f4016804b070e04e447d87190e66041227dc42b1d1112c61ce83af8eea368a1cecd9b021639bc036817b1ad90cd672083871a8d0ad62b08267162106de28485071c2a550474741af8ab600ec19a41218a0a142468f411f9c0a158c9c795b48217135c0db81af0f86060c08583af1cfe0f3c72c410b9b8a15c408585050a0e047c09084e709c22fb40808b46824315c408f810b0a0a04845fb810116a5048608f84d90ae2042c2838bf10202141c5a6411f823e1f4408f857102160ebc26b81b7035e1f0c0c1809f011a17d416885050a1612c42598d1102420e741738be519da2a846208265056a1e4c3959456873b14242858c6d18d22e8c53a827104ca0734056878725fa30141508c7482430b44a0987a10e5633b4a2b8aa0823f15c401c81dd0632042c1d784d7036e06bc3e18183013e17d4282850909f6141c28587df153a2f7c6738d0519fa0e7425987e518e21abc08e8121023e1cbc08247e58a12141467e85071a0a0b9c61e928d053e306a3efc3af09ae06dc0d787c30306027c04685f505a2141c28584dd0dce339454d80ad039a4fa468393792e291f462838d0a8ae31f0c6d1410b8bea0a043e18da3021600b401c8d3c82173a1c2b884d7036e06bc3e181830bea0ebc1dc87d11c6e0f5473b810b0e661d4c6e796fd1ab1042e12e810a8fa3097493887b10e6e042e08582750fa115c63e185711b451f46284850701ae104c6b147c38bea1dd60bc8d308da3003400e81128d5f0bbc0568819039636aa223c1c7088d17d60db84d7035e061c0c283af014217d468d8e23011a51b4283850b0d5e139c26c846b19e61dc40e680ad0da21dd435985168eeb1bb437a8d29054a320a368c6d1036e141c5f882d90f863112357c1b709ae06bc0c38185075e02842fa8d1b1c4651b4368877509ba2a843578be505b231043e1d54b05951abe2858ced015a073435746b3901a1ca425e46af836e2cf408e92ab035e061407c86d109f6380c35782cb0d6631040a5936a8eeb1b440db85071a160b9417182dd17ba31bc3e88c3a8beb388c2fa877509ae06bc0db81850da2141417282e305ba1f7c25684e10f862f7c61e955b2d751f7e3688505036e141c5f68c7f18861f4614c824f0c820b2a2fac4d7035e06dc2fa81848f8714140db84d7035e061470e869f05ca397c1418bde8eeb141428485071a42349c1ff8d108ee32a6c2738aa68edf2a3c26e8a88875f0ebc28285070dfb1a9437e8cd68e274ac458e8483198d1bf666f84e119951a9635284e709b2336a357c11d21151a9e6df8b1e8d4b334426e8cc88d1b38441328dc88d0b1a146d68d9504ce3662342cdd51c2e09946e943af875e39641dd8e371cfe0ebc72c83bf295a35ea1d7d539075d19ae0258de48c6b002ca7b43af8a0e142c95483af1c920f046c6463386820cfc005853906dd17f627b94668b9713a442a45c792fa42747a8820f204d15ee373939688bf21743cb88590fd20d62159c64d1dc50ac623f84871641087e2f8970c83fb16ac2d6855483b718d431985548343068455a848f1709068624084831579057e244848319ed03fe22f812708c102be0af86972a5a0b2cbaf92872705007e05788a5015e03fc00f8930829307dc05587750f42076a00fc0af0336007c0e582eb1335007e057819b003e0ba44ba401f815e007c0a481470296068450a41db83fa1abc99441a183360bac4cd81fb015650442a980230022023404989cf074e4d5427a85c72d5d05260fd81f7015607940d08dfb03f60bd40d281490536254a0d0c1fb03ee066c16887750f2607f435b939a8293046c46c40af829202bc0fd80ff10fa066c10d82eb047902be00f81a1043e06844478237110a1ba40cd82d1113620fc27481cf015d068611b8885003e154c00881a1011a2fbc0ed8897074e48bc0d981ab09ea4d540c184cf2d5e4b3c97641db8336218444d41a183422fbc44d41a1846e22140cd82d103f61b9c18381cf0f361d9c41c8219108207dc26e868c8293052407f801f03360b440fd81a1046e0bac173892f12222244443881b124613c449441a1829203fc00f886b05620acc0cd81db03420ba446f41db8af621cc4c781db12d515ee2e585fd09ce19ac446857a8cd7135c2a98023074e05549aa85c78b8e133a2fec9a909ce26822e5c19b05da172c37481cb03360b4491687a10e56203c0fd80ab26f6033402f8893054e0e1c46795df11a9172e3f6898e856721ac158814901fe007c0fd81e50566068427a93550d02172c4ab81f721e5172e0cd82d103964cea2e3d2cf25d50ace0fd819b05a20acc2e3891310ca263c4c582e90dce255c0a5939b27ca1e4a159c19b05a20acc9818a0e8567072c0cd82d127490ac65f78148843f5cfcb76414983ca19aa07fc2b304ba03fc37e814881ff0acc11b82b3003e4a5c07f82b304ba066c168973f11860bb45f786cd0d02068410f898f1442283c0e5933b09c227ca10fc21f03360b440e682b11316266c37384dd0d4e2174407851308d219fc4cb89051305)))) (q (q (ReplayFast.packedGroup 6 0x160250fc555131b196c4c64a1da6463d0250dc2f9038128665048eca942f15d4aca944a9413282476c48e391c640b250ac6c52a411f863f08cce9427150c1b94a11807a2fe2506cf932102084c8ae4a0b8a72151431b4a09841a3bc2503d65121f9281687b820d22b9280e1a890069123459c448908e94032eec97b8b9c910b30cc6268885194124c60368931038127f67919211211e5a3c8de49f599224c0c624424b825a197c125829693e727cc62b82dd184d27ce17182d5186d27c63648609050d27be2cd85b693d7094417649e998924ed464849e780865ab24f2c0852b05123e2478bde93c7196414b49e188b612c24efc0850411103e9c5840f195d2776364863c8d2b0b3c348869493b725e480e49d9890e2f7a4ebc27504fe03da4c9c2f9096214162828992857f0afc39749d58c9e19fa4e9c7870b6123de04b88f6938b169c4e249d18d2e56624e7c7870d3127363648f289397153c2a085b093930a4c12b4965802a25924e3c06d06e5271616082049387182c975444b8392112a4e0ce4706dd26ee0368370937307440c149b38d9a0af414b49ad8cb212c24d5c4692c6926a66448c6718d6518464140ffa50e03fa4d3c9a520c210fc83349a5887a110484a49a398de316c26d8c70934310f43f6499b8fda110497c49978b36264e348855493234f1432d8554931f44641328ff6911f5dfc447960121210cd619a8afb18da11dc638498d86c2160219ac335090611c463c498b9b0a01924c4c5672a351dc63b884d909ba2a824c3c1c914691a5634a85548817004c2054985885611047cc49838c1625fe07792ea92fb3ccc79c84291e6d25e621b84390866468a32ec57d06dd196632e86590aa925de009815909a525d63248adc92e308242a5825a92df50144ab496d8b4a12c24b5c4892aa525a633a86790961259e7e88145070a383a4b2c01d025d050624481010281258e1338f6692c3182432042bf857e07024afc459025d25760d981b9016e3bbc95649598556255e33b867d0961255604080c092a7075425449518b7244f24a7d1c322f63bfc1bb8f06929b3e6cb138f7892971e1c2db4949871e115c1ca4137a4ba4a72035c06b026d251e03e83e7040524e649c913e928b06cc0d58184928705d40b481c092834a2427c487f90fe3012190c43702724fac19087b1000e1c7447d493f8aca16da49ec441127709c46b848d591aa457a49cd1590776453a49bc04107aa028a499c8fb1f7524c622b836c925f012c2ba94e8924701ec051491181d2009a486c0d301a20702485c569293124167a5855d1f45122e245822e91df16e423348e782b2134246fc69f23f10d462b0835091b316e423046298eee18a246ac2711fbd233e13891689177182412b48a584da097c898489ba0de3e1410790ec912f16941db44cb899616ba449c01309a522461098f9c911f5dfc1388265226d2236800907b04ca44920adc15b02ae009a092c12501ed221e24693b4910b0b54ab8488391e2035243ec90d2b0d21e6a96860e90ef07442b848739f9e242c7d5486ba8064d5c99248658ac656d2430c0b7044d214e2ac826724fd213e1c28d709083156491d483f8abe4c4a123c269048d0c2622083091e3a009240fc16103812056231812702251fb63f68815202610ec7f74815884610947fc47eda87e40723f2c5d30ebe0fdcaf947df810a07023e8c1d302a60b9c0c043b387660ec42d284d08bff1594a8997590bfe180410f85b080db01b4499457d80da15f210fc06d043d1f0e03695f88f0f01b4bc0477b80da5e223bac06d2eb91cce03695b28ce701b4339472f80da58b238cc06d2e9d1c1e03696728dbf01b4b7246d780da37f203dc06d00f5182e036860a8d9301b4b6c46af80da5aca34ec06d1cb5182603686088cd701b43bd45f580da50822b8c06d2865142e03688ee81df01b4077450980da2f5a283c06d24e91416036928a89f701b492244b180da1b7a0e0c06d038111ae37195fa884301b43059568866b2c042358afc837f0fdc533412180da24cc1b7410b8ab2207c31641098df21264b82406d9b8a353c017810b00da39dc08492f1037e0dd433193ba821739ac6a78121054e198c085806d0d921b5c73b867f02124bbc1ce8dc70bea04e42108334873b00bc9dd433580da2b2218dd687036f11ac2418b0c8277328464e84771615042e1c38e7680db01b40858e6f02fa368c09d8e8704e2371209dcdc500da369c73b81b702760cd41c083851aa106de73b855d00da042c737817d1b4e12c412e85690c7e181470885711a8504ee6f28e77073a04ec01c81dd00da042c737817d1b4e4bbc25885070a1606dc4738e5309f6351c71c8e411c6204e4335831b01be01c4383868c89f704ec0368da725de141421b84fa8a0b12c40858e6f25de01b46d3817d027639dc6f281b70aba042401c825d06661ea4384834f0b1a198c2f183afa4de54aa0dbce490aba06dc6ac91931d2e04e4191439d821639bc0bf806c82770ebc036c10b1cde04ec6a28d3d04d634e40bd806d1a6d04ee09d839d021639bc34e850500da368c748817b1b0514161ce85050a1209acaa28e268d3b0e7428285092a8a372209dc39d0962097409d8db30c0a544c6e7413b9cee0e1c1ce8de5021212c42ae857101f204ec34e858f103a48f4a2582892ae51a76282850925fd) (ReplayFast.packedGroup 6 0x3df61c183871ef93e26340933a9eaf121c2428b248ef711443bd46518ca23d5a1b3c35d06ce12827c3c2e328512d969c08b652ba5371e6e3879c9ef75d7c1ed42d599120b546234f69858a3da21b4c12b017a0da239cc7392ad9020e04183b48b0316044c94f7988a252d279ccd712311337679c8b0705ba2b8a3f0c7e119ba120c2408b249edb4b9c2c643718c16104218dc00b06e104ee18d813a9ed708bc240848915993da62d386989ecf0a1431d405786c6015a265c4cb03813d96a5795490eba024caac4f61a8ea390e72194ae9e9b177c7a64f578ca60dc2503ca07211d3d3e762837f20d53d16b35907a9d4f3e6c7a28f571e8e3a9a7a6c0bf044d3d1e2ae94750aea530a79dc03f021e026c0134f3985c60b545794f37896215f43304631a696183a315c0ed04b511b62368b368a5718c4295862a9bd737ac0014f33a89a4a846ef4f1d8f3e20b42f34f0d9bda544a785c2232c5d26664cc85e69e0b4a443cd88391b7d3bd6017834f009615d440e8821247a1c6c0f896df00c53bbe239848d15953b8e3d183069db3170c99b425981da0962768c257250e5dd275ad07b1f1a084c8ab45db8bb60fca74bcb9705ae2fda616cc2d19410016002966695130b8468849db9d2e2a224bcc9db12f13a5e23b8cfa9d23084c7d144c587c60f7426288969bdb152c6f64e8fa252099483f4e8d994221546264c2d8a5a313216dcc2d05b632225dcd47f2d462efa024cbb917622e745ae8bbd00922eca744c26521513a1e88482651fbd394e136965691ab23548274ae59f662b92711c55d095f15d42574dab9b56394c7114e81a282417a73fcc5d15ee11f46324e778936019a737c561243939ae16082ec9ccb462c13391149cbf316c66882e117850aee14982bb03812346468826d04be446a468d06704c640fa439c8d110e5396e2ef96409cb30cf41fb4e5387823d3267dcd0309ba33ea6eac1b11ba905ae0bb816b0381394637c8dd30a4939268c18d7120f539060bc819a9c7f05cc0b381c09b3b14e498849a1a1f6128a4cdc25929aa1b5a076c0ed1b3917460fe85d10b011fb64cd87ed087e268271dc6f90c75195632a867e9c7311dc5be447188e23d9271bca63146211dc52f4e3197e62b3c23b8be89c132eec9da8b9c9ab34e642a58fea8997132c6ac4a1bac7e1814078c0f101da286c12a4ddb8b420ed24b6d5891c12376a2d0c5a112d9389e5ef852d174513062d085a512ad104e26084129c473dd41df917c9c3b098c13690429c2b461c70a91cc8b47169c2d189689c0b3814baf4e09ab12382421e92189c2f1adc99d49ad85f626b270ac3bd1f2138468598f55077a42fa6cdc2c329b6096a158c2b11b3612346654e05a84a497268ec2e925c111c62389691169d11c62388d1c9bfb1b34361867e9bef108c9004df194ea14b454e41db8cf2076a6f6c53d0b6137a6a35973a9bcb1b3c1fc4ddba34e10fc8cf4dd99bb209ac12f8fd89bb3443c1328fe69baf0b846c14dd583520602190c38306411536377854c91d7138c6af445f89c2117a191c42b06450c5e0e488ea809f0c5c0274d2b8dc634aa6dbc1c71b8923e60cd88f892a3071c6db45498a922542184c03b06112406271890081fb1bbc07e4099816202621d8c60d0761374e02090409b7718146dd41fd83fa08e400f4dcf89820f1c29d83b5003a14f420b4dc9a9ba019a3adc1df0eb5371e238978a9b8b170c99c4dbf85c646fa6dbc46f2d8522ce37688b287370b9c1cd438d8de60e322e7c5cf0b0136ce6328c670c3e316a09bc3b9026d276e21789da92f336cc4bc8ff29b67465c8ce843f1fe1276e21a89da9b63457c89f84411fbd047e08f918288ff09b41319046836f11fc0db4dad991231842758c709b57472c7c783bd2309268621389a12329368ea7a9537003a49b26cec0f10381366e1588b1a9b33066c4784d9797522b345fb8b97038e0b5c99d4d9596a62c042a38aec9b1b3a347f1905104ca442a6c2cd11187a0b5c6384d838dd25cba6bdd0e123cd35b66b789f09ad716e42314d6389ce319a6b0c1c915ed266e97c899b260e1fb26acc0ef0ee9267e373899f0a29354627484e518ed353e7899185070a47ba4c8c9910961351e0e3830585c20c121d8c2bd04a9021e04383b09a8b025c04e80269a870af413a86d68b5f05542d7487790ee0bb269ec12b11ed34e61a493849a6f0d24adf49cf821e044401345af836a16bc0a989ce9a63074404f80d49a5351b404f935a9a371bbc1814cf7a8d610544e84ced82ce24324ddc57d1375335e9ad83df2ebe0b3a64ec3c92a1923fe0e388fe98f315644974a2394460dba622c37f1d8525de1b0836312ed05660ac84ce98873d1c10890369883084c1068f6098770b149d44c379ed2413410790da9623527c588473391ea1cca203c19b080e0612615d6852b720834aeb42c9882a0c7a0edc67503b5055e166815711760b225ebd0df1eda083c8294bad85f623b401381c101e20a5a5a3c56514492c466da8d6b041e37c2587c2872872096a585c6e726412b7604f89b9a6b626e22c5c58b0ff92a2659a8b3709ba2cf2516c5651b0228b20edc78703b528be9ad92a3256e271a516c9ef12d128ae7ba820f21cd28a662d9571199526ae23483931355289e3a19417002a0dca512c6c90c6d288e00a94169443128c1ca465b8cb6)) (q (ReplayFast.packedGroup 6 0x4d7c9c481850d8a053c0a99628a0a33d0c5ca435dae760d741c750479b620f6a4becf4d04791f764be85b50fba00fc1e7809b02da411caa59044a08f0bdc2518113290e005c27d90ff2e3e43f23eec97d0fba1b4482885c88fbb1c0415582fb0b921b443ee84a3208e197c16291079e1612c287fc35b21f90b6616f82d905ca30c2646c2df05ca323287ec229018136c697080892ebe51acb5a802706be50924bec5b512fa0f441ea818892fb36c44be85b50946007c187906b831202840c288f506c60e3a6d8c4a30b6a0f5c4be838f008a0d8c8354419830a053c0aa841892fb25f4137822f09463fe4b2187ec92fb11a42da84d707ae128c1378e27071e113c6d88ae5042625f287dc0e508cd2c3ea218b0ea1ef1a142584e599cb23d32687cc75276a343a873c0bf047941767b9823ca0a3167cbd045c9a0a241742e44bf1844a08f256acad517e22f7a7b5c03f29f2044a620cc4117ad123e7b5848f15914176109820d1eb941467a090330422413a5a6c4db169937166e28b5b20ba2ea24c8c6c513213ed60e68a549dfb159c1ca4ef99df23bf2467c0ed04a50536467814d2c063ed27d5c49d2ef12a6e35b8106895b45648af914f22aa10942568a9a82a33f7c8ab8eeb02720542792cfab04b505461378f248117054404541578b360be492781571fc70bec14a878690f313e443c88349e4b413c775915f1e4a42b2467cfe3119e4142318c63124f53ffe873843f084a3ffa41bc47d0c8e047441b844ca1df3ec483c842d210543b687391df085a400a873d00923ca109c8f95015a02a483c21691fa9127551c0aa88929e4b158472e4771ab1e3c9232cc65920791ace3b886b2a0cf195c40a5063a3ce47b421291dc8c47188c1554f1f9e3e22e4833855920c5132e22984510995439617c899712ad438614a82bd0961437e05c83f8a1b7256c89f842922a93fde7fb822e9ccb399482d50d78c92046c93050d185f2094a08fc11f20f542463859091190d0c36186870081cf039c0c450bf9fda40141c28eb29a4b10fc31295eb16b234942238c8ca16b08bcaf59012992b325452e50a39fda09c48c5509da5861db49645091916e4ce24d0c2ab134241127eac8f316693a1e743826b1f7b097c7ea4deb9bd601927dbcfb71f79422694387eca10b1adc9964c2398464e04690506b83a623e2359ca9d15521384552448f891e08ba287c6b30a1d1cce0888732a0c31bac2f449e18c1627824adc95b2291039e08980e7030d3ab6018803b1d593f667ec8ca6a0bb3b645d550558da221ca449d2ed2a8e15144495053889e1052825cba32ae22f7a18bc123270249e418b5047854241161a584a286cb0d940135041a9fa512a672d26f13c7278c1554b35836606ac0c04ae9ab3a2ba254dcce5153631bc3548d0695d32ba457d91d7166940feab88c4ca07b1b4408988ed01d20a5a81dd63720760e041c38ef6a077461c1c18f1488f3124423c8a3ea06f2ecc52b8b9d0d522ef2484d05504ce443a130c2611f6120f634f883c817302e44845031a3ee462c1c28f18a05f416c1e08f40a04309bcac08e1ca03b0fe405c97409b8b4ed45f98dc516c1354e7198e6707060e046a94f73a55a089a4adc95b1ee5387670e964482e305c40b281c0a0333ac438c944b1f81404e5d78beb12a22b4a64aca3114aa254452f49e1a5e6130c4f08fe0981706b447c4a7d811616e218fc28710f20c7a46acb09192a325c53e88d51815403e33496669ffb53c47194ff995922e8c43e8bde9fef11bc2448aca9feb479c8f6843b23053f5e826910704ce4522306d3fb0c821834a174db797522d845668db717e513667eb84e509b2317a7f9c8ed052d3fc622783709fdf09544394fb98972589278fc8b90ac215748d34ebb9e3e3aec7dc4feb97462f84b4b8bce9fcf127424c836c9fc3182c9764fddac3a56fa7ced20b1f3908c60f182309f7341748334f9da32210948d34f1fa12a5b8c8304f01a432467c2149202847708ec8b64ef99e3e3be42128f009bef49b49244c4797ca13745ee4bf197ba136c5e141e383c62fc421d8f9c97e3078c6fb919c978b13642738bf095ab3ee45e284d9178d0b6e56a82d385b60b841698c469fb73c74b374fd989ba327a544ca8918e13a5e5d1885517bd2b8e9348d1e95ab3a5c5d44231a1fe08c48d1841d240d01ce56a8ae315fe01cc57e4fd7a37631827e8d1df23e610a48c24d6389ca358a60bcb212b76305a7e7c155099d3f2621291809f8b09dc43c87ec9f73139426f8bec8a7f0624971958088ff11fc29f48a584be2294136842322353aee21d84232111098e76682631d753ece20894d506e13eaea6a89f09f53495c0f94e1d9c3a591a23fc47f212a097c89c4fa19f423ea41318fe09f5344dc12f90909f4345a4885826720a1264636686d50db22642078c0f104ad3e76212918c90f321e4a5348d5838a34aa137c8d51ca6420c1378fb09f37169494f4f8182221f0e0b6892282eb05d40b487c29eef0b5cab84719a0424c1480784291fe91a162d382c50d0a1c624c2c20f20910ca66268c8f14fe329c1948c9892fb25f44c28f771f013db602585751ed93e661d6901b0aa93e5e03681c1024202e40134f8da1ce43bc87c47df81021f7a7c5ce33204a370215fd5f3057d3df624e83949d53003c4e1494d929a3df475483811d45) (q (ReplayFast.packedGroup 6 0x1fa441c8645216a404ca8286b5154d19165ed95bf1591151e3f69287082221cc67b82ec85a71064a6781c31e523c7c1ca8469071e17c42f7823706ea0aac82284a3116e0a2417d865f1fc60d6c227821f1b461a041698547178e3f3c34c82bd04de3dac6d595ef0d4a2a3c66f4547916e3f442968bdf1512375a169c5e309ae250429685472b020b4c3228dd6883310645fa8237071e0d240e183950832125c28d8e47045a289ca3e94cf1e5217c42f7887929121b447b5817d24ce5d047a190db2bde457a43cc2fb05123c7c2f183750c8a13cc7f846459f821c64b6e90188adf08bc5608baf174a42d4763451b974631d463b8c6d15f61b8c31088368833533c0e18f29072a11a41c785f10bde08b411b851b12e6128c1ad894906c6113c22a82ab208a0bec7e8821f187625040ba82ed0b910b567a08f9504e23cd20e1d4cf072a11a41c785f10bde08b411b85e306ea007c12e829b299a3c7c0e1948904fe09dc20c849712920d8c22a8a2905de22dc43c88d71d763be453e802f29c207ac10e87510f461c242b7970302c200fc1f38f811f16056449c84df05c614b416a456fa9c217c42f785e311423e742d7858d030e19142ba856f035a378c42f8681043d228645082130475235e2f885ef02f623e243cc25d1e16235c43c8f8105c64ed4bbe8cca9453533ca66851b1ffa3e0447c8fd112e7358c6d648f992824ea42e4441989462fd47238a27083121e612e8f0b1f6a235c10f82e31f1110660bd85c88387533ca66829b04ba0e54234838f045a08dc1ba841906b6125c1b1844f08aa070c43c87ed0a364ed454e8d1116f64f24665487985a2533ca6685e309ae05fc74f84af1e16146c10f88b70a5a1a0463741c3a99e533412e85f10bde070c3f68f0b0f0e062494f851b11ae0b8c49c8a288a37146c53a41c3a99e5334143825d0bc6135c4a093a904b6003c00e94f929ea3a7c47c8879095e070c3408df10a3614b446b8d852675146e6388c7516da25cc62d441989462fd472394cf0cc2128c12e834908d217c42f785e309ae146c6cb808d29f218d40bf8d6f083204bc143821f124608fc3408029095e3e0c7da979911af3ed468b8aa1167a307c37783e90f3a235a7dac1c7039628f2257cf1f095d3e0e63a8c6d180a2bec7c195be9b2f128c28d8e47299e198412e9267287210446cb8e3329e23c2a4c3c1cd130d3e0e98695c89e1738cc6b88dc094d729ac53a4309a006449c8c2830923e536c600f8db1004d22ee86888ba9a0b34442718d048f8700fc3e14f018766133a6e4cae507720f5c74f8a112146599a53ecf1f1d763be40178dc903d521fe53e887f087610fc7f64a998616053a261c045208d1066305841909863fc2535ca9d14d62a64766cad125213b1e371883692bb25740b54dd7a5ee31be99d8d1095d331dc6388ae918dd365e2f8821f25a2252a257cae50e3212bc7e04cdb93a20a549444c7f97d611dc5fb4b979b2e2fdc3448b9697db0e2c1fa454d954e336c5938cd50a9a319a553c6e30d412a9680091e917da41ea547cdd718fe138c6304a8b9f6a2ea23b7c76f154a2a9c545476f951e1dba553c4e31551130e2618f36951f13a426d8aa6951b29cc51c8a8d24962a3a6e5c113290e43ea5e3cdcb17be2fdc2758bc69b97372c5e184e71799372e27284e917c9151e29685469b931d4438485291a4f3e747804bed8aba34ca5e2c71b000e0192256c4ad178a2fdc2708bec9a17136c2748d0a89bf139426f84eb1a4d36c647a80f68a8f2fdc5d48b9705b6151a6cdc69d0c69350e37293e892f311a44bc4c87810a366a4d1c6c3134524460f3891090eb21d400f49f9803e08e44fc4c8592f25e12207c53d081d101e0e88406925b0b844964c47893637224d1c6cf1a85136626c89a28cb316f42df874c895b311c5ef415f9e1643da08fcff5023d053e2568567190a16d40a786592c1e0f241ea922b244a1d7c1518eb5190e1c2c84885c119d6057c5978481165519662da84ad06720f54642865905ee0c3c9128673031119662568c85055616d400f856707aa0ce4b07823d244a0624113859f0cb133ae5948ce710fa33aa449c8930a7a4bb2687cc6918e65e9c6384c858b6a0f44256c14f07290cde30f8836829f053c25682a3092e16d400f83370479310e7e08ae52d023ac219bcded03aa13dc9af96b72f221b1c97580b710c255ec6d8833707b6026cb6480270ae201541c74c4186be437a5ebcf75204a3d0253ed18b204a420a43fd185204a41f23eecc4118862f5a299c1b1037229f2256c4ad0546053a283cec71d9a10ec75f44ad829e0a6c25184690b6a007c11e96bf0a660f5c1ea83cf0142026c4a4838f0a0e0d8c227828720d6009c7e787ed038609342568d0f1b96361464293b510fd14ce251814f053611141ba87dd031209dc7ea838b047a086c87e85332296084c7c145338f76429c76790c5219214cca6350ffa1861eec8d750fda0521eec8344fd5829e128c14d87dd0312043c2da96b7003e0f6c1c7844f1b6217223eec01f047a3f542da82fd07a225241c7870102e2115414385c9044643da283c2fd003e23cc283453fa27e4094827414f8b6a1f7449a87dd28fa16d400f814f03aa13dc9af86c50a7e00fc81e453f9bda489c29f8296829f37b43ee947d029e16d27b9c23d1ee60e3a0a7c1d509ee) (ReplayFast.packedGroup 6 0x564c7038e08898b0f74262975f05990dee1bd86a490ff4724b36837f11351dc6117891f08ea24a239dd0970e6315742ac909a86fb3b9476582671e5d0dee1bd87b506fa1cea352c7710d4a1cc484646a58d4a099c770837f223921e65d5885517e51a4ea3592e104121a4c26647b59d923cb239dd06d238a099c88f437b86f60e1c3528edd04ce3c22398c26722651b6eac98e088d4b3d3c1c3837b1d81191673781ea8adf423c334909a8a373c6476182711d650986743904304c2413a261d07d1f1e083c879447f916e261a18bc8b7062e071453b4419837203dc05c43afaebe59da1d5c57f06e50c5e45b898716010c1637385168567191c4ba41b58f6a1cc207fd37f01fd05ae0b5839509360e3c1548317036a37b42da966905660bb417c8153047a4ab418283ab06e6005400b805525d638fc6f443ab9e9a177c1d5896e860b0f340bb83f7138d0ace0da831702d60e3c1ca849b2cd216d46f6867b08d20a84154947d06ea522c11e82b3060a0ebc3209088875f0ee41d794891d764ee41b9934f083211fc1ae88a50876457a20cc4c3095a46121d7c3b910e621fa182cded08323874320826e85674ab41dc84d707ae0f341fb8373002e01540b892eb04ae21cc7138bd70a7e084c572416b82d606d418b83ae82d70e540b58317036a125c0a7830b28fa0bec168846906ea007c6f685b52cd20bb41dc935f09ee07540a986e10d8a1b1c11e8f73071e3c7c95681ff069201b40e0897f175a0454050804501f20acc77c8ebb060a146c26190b51cba42ea182c3050a373f4469291e50846462a182c22f216a15bc809873b11950ace28d8fb506021e7439e87e9027e1a945648305167505ae1ca81b51bda0c5c322870110f20bb411e838f05f20b4423484a30556411432f812d2d7e113c15e82b30962089436d816b02de1fb243cc1b5029d19160da8a988a9b432481482711f85151e7a9820f213d130e81289a51d764bb47db441997ca2e8c171904a88233e84320814c86bb23447eb432d86b6176a195c9a71f590c5e0da82a71bda53341ca81b50b6a0a9c0a7827f062e59a46f682a3003e125c11e838f05fa4ab4195935f03aa0ba4363897f2d563dcc1b9859f1bba005c261432b89ee16d218bc395036a0a9c0a7827f04ea0b441518469094608f41c789492d7e113c18b87ed05670acc45b898718e10c5e17e96690b6a0f5c022895c85673c84687957119d61aa454e41c39b0e083c6ff41b5871e0d241ca84690be217bc11682370bc60dd40e181b505420a9c7be849b062e22dc159832b065a4ed45a98d2105be23fa196cbf708325874948432b9a22307c7668d02856719dc33d8663077211a4374821d0f3a1e843f4880f0656574c15986d1282e0cb417086271b06234c340949712ad0cb65c6938117cd0ace43c88a107fa2e341598be686573c7c234835d08220b8429684dd0a8e4a2417693a906564fec7eb88d3065a1ea4384852912110cae19582548a8f151c67d435d97b64e045c54317872a06d424d8f7d054e0a841c7834908d208dc1ae8baf18ee31f46048c89062e2c1a1aec395036a19dc33d849b1efa0a9c1508663038616b41dc838f069211a42f885ef045a08dc2f18375003e1534322862711421b44a0b88d305da05f40bc90e525120d72469c60d08020b648a491712162284482c48a190f24a1c439949705da4a241b848798fda3f046e487188c8b2ea45c48ba515162d922a6cc6d18e230144c386e727ce4e020dac1c317de06d22a3d3811831143ea0b85c8836b070c1c783950be217bc11b81b514420d8482282ab03fa0bec3044419971e4e045f5432b85da0b6443986091bc238cc6da8a111c5509561768fee836b070c2d6839508d20e3c2f885ef045a178c1ba801f09460d841b1844f08aa07f44c993a904aa22dc195825d20364ed40da84191a222b94758802f095d1066374821d0f321e6c3c588390832598a0dac281168e35b40da81ad2d7910663f684d707ae234c74f84af18790956116801f0bde17c40e185ad072a0e3c251845506c2264c9d481fd089e0d8c4a482370bc60dd412a832b84fe3cec2e44255a036095404680a1013635b413a8db084ab09740228e9f04aa0b4414084af15d1095660589f083870e3c1a4839508d217c42f7822d046e0dd472394cf03860a841538f7d093619ec513825509ae2f1c16988b7065610642a380f92912190475d88a506021e7439e87e9182e13ac611441989ce13949488cd51b8e2c9a195c2d32b861042169cdad1aa225cc62d42558cf619dc331846905a622dc296832b0822143c29682ed04aa0b6443983011b2a03e43ce8c2126e9104659b8cfd1a22306c56894368657178c7138b97128233dc2088a7c85a719dc33d846906560b4c20c850f928233dc2088fd088330bb481042d394d631c45b68c7705a6316a195cbaf17522e7c52a8b5b05a71b9c04980ab0a1d070e169832b05a62fd411b85ef0be20e54234838f0692070c20c82d3092e2284322947d299e3ca443c94890da23dac0be92672e8215340e58a8d05be436a2a6c8d70a9a338c64690da8a9b1bbc312821d2a0a1e6c35a88390a9a0b7c4ad48d7abd60c1417093a512b63362450c6451f6a0b7c180879d0fd21a94182933b1676340435a946e8d4b345c59e95bf1a0519161178c950dde072c10e879d0f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2474f80c3095245940f340cf85da598414489b910ee02d40d58e9f018613ccac982b90c1e06443198375071649a4517856d0a9a146c02580ce832308e42da82891d3e030c749819106ea079e2a6851b0096018c38a923d03e6512c8d84191894a567cb4640f1847216d44dc84d705a2030c11780f114ee47d42c385890253431c78b9681210103c611c85b5055626e4b308877016a0b4427980f10c1e2ba4319838b24d247ac7fb8fea81e3598443b80b5047216d405980c312e2247a076c09f03a202340778239018608d411580d101da04a415080f110e6079c78f819102a60554a4a8c2b13260e5492c849b08d22b54383854e8323074406880f103ce3c7c43981290336025c04e808d0472030c0c8893907ce135c1668c2b13260e541c784690cd6153a166c23924b230ac4c940f1919e03c40a9869112720b320f3c1e705b7251c0a9949483cf21cc0e8812903ce08e404f85b5013a0b6c0b4815515aa0d041ba909308410b6e200887303a204a40f3819b0472027c2da8097013a24340c885b909ae0b6c03683430716281c44d8e30884308e42da80c3143242bc888905722de214c8b94343abca0d0a16dc2391ba60e4c234842105b63372210c2390b6a030c4a041e7a4b23942094c19b01a208e404f85b5012e02740e882ab11da24344a1857111ea0554a4a812903ce108493d87ed172a4572210c1d110e6502414b86c50daa4d4c2108ad511d21fb471341e783ce55ac12c41e7847216d44399409052e1b149a988e90a62281a076c0d1045608d404b809d013e0744077823905a221dc0bf87710542240c35281e7250e03b46fb85b90fda2a942eb838f1c0e24a2352c771120605fc068887705a2025c04e823911a607944e295f51952299c2dc89590a865de481d839512f21a92481c0d1013a027c0e8890311a655ac0784903aaae32a2469c2ed05a2027c9fc89d10d864cc4ac98ad515ad1dc6068887705a2025c04e82ab11da04b414988c30d864cc43b8472fad0a0d8c95990251d790d8e1b1904c8a9f310c713435f9dd60e1c8ad40ef81de09d41af809f01b10d8e85596811dd10d7e077827503ce0a8c153829b04ba08e41b1822b0e5e1c040e880d901a203b46a2854f072601b41af81531e49153e469854e81b3074406c48d383a2079c068926501da14f46a2825b0ae204ac02a8f9f11ed1cbe12e829b054e03bc13a836303ae5cb4a2e86c52e6e183c397839301b2079c068809d012e250c0768d6b15491cbe2a7834127224d6c481456f94265144231454fa07615ba1b1c0ef04ea0a8c153829b0456153c0e880d903a2079c068809d01da351425484a306c629aa2a7c27503ae036413a973703ae08e42da81e704ba030c068809d012e03b46a28047161a01b4643816902a6096c2a5853d076a1ecc78f8fc511a641dc6158d7124fe3bfa077c0ef077208ac153825d0186153c04f966103a226e4a1c86110e5e275c78f8395207650f44e549d787a24d0a4e5c9cb204a42dcb408efa9397417c81595971d891a56b348567139655ec34a454f81de08ac14382a704722d94b30935b16f601145c48a210952128c4eb838f06b6074444180990a9e272c44a4547971640942a3820f2d023b525c5d0250a8e5a047514b8989ee26e25bdd6611d3e030c0e889b9287213dc1e8872f0952128c1c58a7d888a29f2458c9c5116212c25b2c09f01dd2b467ff90ec8adf3c7c11c80c30b6a2dec56890231ae2423c76590970ade52ea4fec2390b6a4d0a47bc2390b6a030c4fe40ef81de08ac11c85b5050e07440bf94392686598439740ef961a0a9c14d8b6513720a1c07788f7072a128c4a48cec954b015409748f781de034c068828704ba0e2c02087b30a82059c036809711ee35143358d1f01ae418c55240ef86ea5cb424b838b01dd2dee85c90652d023bfa469ccd118b633345bb82b7187103be06980d1047216d4143825d1c7e015409780ef0fda234a5b2c9b9050e2c3411c85b5054e2d94a8b943d23d52d96b968167121a2cf622b84a4961b0974574c2390b6a030c48f48798472226c43c4ad78472226c53b4ad1a04635c47dd4a99a3920e1cb364a8f9baa1cbc6ea857092130a4c4844a8da81204b4484c9090381226e11c8db710aa2b045ad81c92ce91cc643f889b23921cc4b364a899c2605147078faf0e6315cc02680630e625d8a4bcc979125129f644d91c9115259b253bcbab26062fca535c09711ee16e48d64a13816602d4509976885b70b6c0e48dc4945300b463c4a218946590c2544a1188a625fa4fac6091ed212c2091cc0f161a048c56b4607869a19fc45d80172ed915fe22d857f0c0e19824e3d56f0b1d269621d900293272d745de8b93282a2e720b8c17d1b3205c23b8d5930ee1261e35a866e92eb277c11349419282415a429c04b10a525ceaf9976f0e5d24a66518929189925c6a04946506e525be43f8cab2d1925767d29105041e42624add03f19412506778916f2d1e453249ccca9128e152c0784929ad2e326248fd1b31e2e4204b4791f4922715a4b8b42c3acda43a41c291c8810b021407682c312e1242604282c32a46096247cc99108cd098e131825f04da3b9a46bd2530001234e79c908091a33c6476182671dbd1dc648989290ee255c245bceed22a227d2452c203040a005450948a1844e3d34a6b46a586d6) (ReplayFast.packedGroup 6 0x16ce2ce85b2907f13acba447f98d8a0a5445d41758c6a05d23b8d01d2a6d1cc61e493628e5f3aa43d947078ad23862352c441107d1a7621980028b67159c1e485b28d2b0f442da466ba68a1e522f6c0b90bd918ce97984628c2f032c25e831686370cfc1a085390635178658d8c8f199e2a1c1f78c5a8baf11544dd45a79bba27940c1457b942207022b7c237055515b60cd8d3d244d134e33d92be810f4aa4043818288cb42c481382672149118623284610d8a1b3426987748a9f12b474b454d9d1a3f6465045478366054c4ba45439762024c52b45318916382228dd28728d64ff2287c1c51a850e661cc933e833f0904700413380be1b9c2bd9315033a06540cf81328a0f0d241c944c5823a11eca034421838e11f4a8444198156170c2c944098dca51321f7c1c500be124437796cd105d0f76056928507de1c8a0ccc6470d0e0ffca2987e70fd21fe440b819926490f6e65b852d18a50ebe951804885630ac46474363a80a441a0e7c1cf18c2071c59041cf839e3582166c65311dd0a5e3a988250c5a520c2fc912284d313cc28f41e784d254d20ebc457154905c6227865a82bf00b46f5413783661062077c2f305de300206aca6d14f62abc9118a488167328c6268c990d5229fa058d0af1eca451a024c0f101aa0ee407782a1054e08d40248239018604dc115809f1a6234a4058956109ea505c6f6860d08024bcc61590511c3a02ca09bc04901e2035407782a1054e08d411c8ded05da55d404f936902fa058c1158d310d2a0f6c05896b52ebe2742078c0d501e203fc11580ef05420a9c024935b1a6202c40f3860d0c82152c98540f1809205f406a80ff01de0a9c11a82ed04564da4698942d07c60f7c058859100862444a35889719ad03565e581d1045605c409b80ef05420a9c11a80ff26b6061c26b80d5072a5dac07840d583a20354058935b0cfa19dcb3b815f2ee105c60248179026e05f4428822b05a208d411c81712e5a0e5481d8c4919222dbc64985c30c2d05c6024817903a208acb3080ef0cfa19dc4589342826f074407782a1054e012402180ff2cc24d6c06a822b115a075c07782a1054e012402181d101fe035445680b126b608ac11a82ed026e37f41679557040d04de077804903a203fc9ad817d0456598433180c30cfa19dcb0a88b12cda0e2c398802f00563d2a07fc04901de0a9c0e880d109f635d2078c0f12d3a253410995a081e30ebc45b40ef81de01240788171045604dc368850e81df08d409b82ab009208ac0b880f101de0b4436893b902fa4da40b1966101fe0a5c07489111346010c470839520a60e3a14bd409052e25c4362935311b903fe69896610da2505c9b493b905560ee407c82390186279c78f83db2e7616749ff8297047e03a44888df7280200a420a84452cd21784b188cdb1c0e03fc37095f108d2257416682730efe1df43ce885910860c0c62a8343916a315a166cbb50a8e141c454907083e709fc2e440f1846a05c40778049047208ac09b82ab0da24ee49b4966126b607cc166817d09ea1c0407880e91222266c02184c481e30aaca04904512e2347c7d080f0859b0aac0f983e307be010cbaf954b28124114164cd1f21e107ce27b935f07c61b143618043118640f209bc04902e204da0f3d7712ced05c604f80ef847216d407781711419075e4b9967682e303bc9ad96610d3a05c4024817d2cc208d411582ab03a2035405881d710a257bc8fc41d78086244414b86cd28ee54cc10341918b4e081a0b8c0ef009204de13f966126b607440c3810f022205c2077c191026e066c024803f02c2025c11a80ef12190646024825d026e066c01f816103220344069890d09f6025c6a285b900da128c68f88f6832301240b0825d026e066c0eb80d109f635140368ae8826f05e402441259dbe44a41c2911481df23b415540ed999e124458d40d98b865a2a067d00523ee09c483f40b39e3e0d8c3979025204e012c75e404981da0364076822b046a4d6cb308e9f01de08e443b82ed035602c405a89b909ae033c150804909ee049405981372cd2505c0c88395071e126c517419190ee02d40d581211c0e3a340c88dfd00ce0b24a3b4191818619dc250844508ce4a1cb2c4137a6b60f7444a854309820e540908190824b26e402482ed07a204dc09241918cc60642092c049016726e427b84d710f1012606789b92cc221dc05a80b305a2049402482390b6a0bb409bd59305724d0a024c4d715ae08e4bb5925909e63f9c7038048824b08e42da80cf0cc626e4b308877016a02cc74f8125026e079cbb68633071637f4ac992870ade52d20f3c2390b6a0bb40c8ce9f01862a2415c8730826f198c061976b24b23f9c1a0833f1512003c9be412589ae0b4456b82390b6a198cb308877016a02cc0d580c32ed61be433b8fe711621cc2067c9b92cc221dc05a80b303560bb49ad8239055626cc46180cf121e13dc18681251106011419c83d1026e12a432e959326fe0ae44b7412584a20494a048fb2826f0aacb3083d101e225c432e82510672220a078c48f134247aa067c2ed2cc20aac4d988c310ee02d405981ab047216d40678045110609442048971026e0e3c70395931761033e1769661055621dc05a80b301e2033c4b882b913f9033e15580cf047216d41768e9f018606441c9904509460ae453e41919356)) (q (ReplayFast.packedGroup 6 0x2b5e03b8b46954b01dc87b44cb80ee132a547c0771fc12a2603b8ff093c301dc4f0477b80ee1dea1b8c07706e1250e03b8942924701dc4914a7f80ee3e5a342c0770d0925e603b897894fb01dc79b49c380ee270a12cc07704b129de03b8dda93a701dc4e944c180ee13022d1c0770b4525fe03b897e94d701dc71f45a180ee1682512c0771449076e03b81da93e301dc4f8493180ee24c2533c07719d9273603b89cc92b301dc4ac465d80ee19724b4c07712d1255e03b8956929701dc4a54a2f80ee366a486c077121917fe03b85fe824301dc090406d80ee01b22bec0770af9087e03b821e8f0f01dc3c3477580ee1dd2339c0770ce5288603b93c48dbf01dc36f46d780ee1b5a03dc07700f5182e03b860a8d9301dc36446af80ee1aba304c0770c1117d603b85f489f701dc27d44b180ee12c20e0c077038111b609d846d090e11ec67e446d88da2cfa4c1c077130525d669390311df20e147e48fd08af701dc2bd496180ee05844e7816d00d921de1c98e1887b30e2c1ec43e3887a0f8a3efc58917691ec60dc964e841701dc3ef820a8dbb07149cf46cb838e4f7a356c1cb0b824ce22fcc0772772030433945058d9a14122cbc435086e40221ddd1cf077647c2284c3cb2dfd0f8e21d9008809301dc02442fd9f4e45cc109909a85f70bbc17a8b6c85f338ec29242f7808600fc1f141df8bf210b406f94ea83871ab435141bb838a4cd4a03419f870a47d203bcdc1033e01dc2b481bb05f20bf41a28e19001a080c0e18d8b1aca36041068b1083873604510407780ee06ec0cf96ad1cf506f65cc88ca80ef370417b819f03761b7436585f30e62067c0218d9f0d961b742f9949f05f600a46f081df037a382c13280dd03d61d5c0e1857500ee356c6a48d410bf60c642cb874a80ef37840ef8e831bf239542fd80768387067c02081c285f7157474e41bd833e010400782f905f652a412981bd04ea288217bc19f00824a8ca4540778b2e01da0dec19f008601040148de103be34d46c78d871aba35cc6b28d7d0ab206f42cb85f900ed0afe1388960837b037406f8d67295235f20ddc375057e06ec12e948d018614220ddc2bf03760be40de82f7291a21dc16c8e1e857f0afca56819e857f35dc951948d293e37e41078dc0835b0f1c4ba419f833e1ec451781bb035a0bf469d8d57057e083c6a049c78ab62ff23d8c19f1b7237840258e33006228bc17d82f71ce60e1453380c3138e018c331871d0f620aac12e827f050249fc6c986a51ba1299e7198db9145e39cc53382fd0519299e6f083850062178c3908093125d28be0cf808d144237024e3c04b0062156c2ba8385138d067e6bb819f1add28861098b111c5d284e3019488940b113ca7140238046005c087891a93fb3eec1068fcc93bf126c1c949dd87e20f7a4edc9911ad522b602589d70cd222b24ebc38711f522b692988408827113c2094077863201dc9a84737a2520e1476f441388260074b894721870a2fe2081c7370e42040c004805901292276456889d087e109c90049cb867a5c9497049a5934a3fb24ddcb35151d261e502908091a7234c7d8802d1d8505260fa952c80a3024c02881488d5b1ab44c349a385420ec44ab49759b9e1ecc006800f1ab1258601c835129222f143aa440f8a96103a3fcd4ed12c11f0e2ad964a8aa7067c3e14019803225d2272c4e51a15102e2a9840a8d0b1b0c342450b833e142a0c8c191246111fe36a87f8862f0c5c286847e8da71b4c4d149038472240a40fc16d033e207a4d9cd3f19c926ae3668f78934314344ed41578b32055a4cdc86d20791dee3bd89c29327097481049798ad22772207c553081d25d60058c408817151420546858d9e1a124b9cfa92ad925c617986e30c921b024b7cae502f63aea4a6c6eb0dca33024a0d07f188a41a249cd6c91eb5240ea4f8d0900910afe2cf949f057d23de7a4903904223d7a477c567193923a6168818891c30bb461548d3805e00e475948cf97762edc56182a908ee3822376c8cf0dda1bbc62848cf99721bd462a48c3918641fc2ad905a918715742b19186916f2ddc6668cd1265e30e245ac8b50de61ba467048b598c61b9463348b1928a0f5c59a48ad913a4052454d4fd1021228610990488817195c205489b8d0e13745854895836606ac0c148839e9a5aa445046d98b7223e22e7c5ad0b9e07f2353cbbd14ae2ecca058bba88c3009c03685b91e06118233fc6a709d22d32277c7a709de1ea20cfc19f291639ec04f8bca833f08e4a4686cb0db2067c441867f1cce06b411c817b0a4a52b40b5943c910706b4365823902f6149444194ad054e05ac2544883847205e4a5085e31bc20be417b888307720f54719816b1856537c5fc8bb91c55220e11c82f905ee557c0b58c2b1772387a217d4ad02d5067e17d8283293a067c17b82ab0dba06f4217948b1a624c6c1ca442f8da208e4b8489370729067e0cf949d1ccd067e4898dc108d2354c17d9229050605e44898e33085e0be417d82f7181a30cc6b88b95033d10be217841d050600fc0bd94871d151836331834e830337744ef818085b30b645cd82dd05c62e42167c1532d760b3a26dccc519e6136c67c42c782a6183416342cf94360b3a43ccb871a223454b6f8aa08a1337846e08e732cfe352a0adc19b02b61422429d0af04263d62428c267201d) (q (ReplayFast.packedGroup 6 0x140c27f850109fa33bcb8f8d1886a700946a685692e56370c73a8e4f06a61ef43ab94751b4e19ec95f8260887736840128d4d092a10c220dcd79004a10ec71a931b12260ee41c58e69092639b42af841b086b1ffc92884348abf0a0c0124493aac239f221dce4f004a38d498d8e7506a61edc3e28435882639f220dc02509fe13f4276841b0863242c73143a586a60e946aa44298702156c19943a58a061404b75437790061eb44274025804a39f20dfc0710a0613fc1df96f110c9009674281bf06ee0e9471a8d7906ea157c46380251cad0e961bb8375037e3a141d2838b1af239d46a68e4f06a61ef43db87570f8a104caaf8da12dfa370a209c3b907920e8472b43a5837e3a1427f84fd1af239a41d283b907920f4472b8e6d074210c4b8887c6874b39a42b383771d0a23bc72b8413074a19a473a43a586ea140427e84930fe249441d2951b1bf5104e21c955f1b410dde3988e3508263a142af88770f8210ec73687f51b42104c43b8e850abe1f0421488c7086a398c44383771bda5222443c5f10bde27841bbce7506ee393a43bc1bf1af110d62098731037e3a146bc8e351cd2157c21a87c08827104c72b47f58e62104c0df87f51d09219627f84fd077e13b23facd791cae38d42af84410f811cc620981bf1d0a159c6bc8e570e62524c736473189fe13f41df83a10f8e200cb8b8da1087e13b2209c1bf1d0a35e401287311c69009673a88651cda0f34a678025088210a46d08e3d1cc5009601b80251c9e104c3d688471a99104e28084fd0e1a1fd4b7c8e63082639a433483810925219627f84fd117a0f0421d87aa8f830ef41d087c12a511af66bc8e6d078238d2012c377004a49dc1a941bf9d0a06fca568dfb1c6a39d46e1820d1c4235340bf8179070a368435e893a909f21946e146bd887611046d441bfa83208b4742808d12061af443b807d126e167c71a930b037e5c0c6a68da10882370c73a8271109d21de35f85030326068c35884fd15264b2c67a46bda832240c04686bf0a0613fc0c981a30d6221dc2da83cf07ee1af454892cb19e121de11694188d7b5b24341c6972cb50d562818501009a0de41aa45938d7e1af435886830b26318a341c4fd18c213fc9338c5e8b27140c62c84fd18c2140462e96c1189213fc62f81a310ee29cc57b85930d06319243bc50318b213f4630850118ba5b04624976515ee3194248963b0b1220ac4228db30cd91a0e37c849904d10916122868327dd11ce24684731665187680490bf2be112fe0e5969e89672f0c5f28bdd179e12fc5d141a19e3a206209ac05f038a202c406873d0e52050c0ce86dc80cf019c5b682a90341049e309810880cf02d45268ab5038a06845a383010f3a1e6c39e883900ce1be409a8b71098a2df424c84b316ee07541348527024e2e1a259c1a103f712642fe413580ce02d45268ab5038a2d1c180879b1072068424e86f903aa1e0c134951d170e2ddc093cb7f12022e0a033c06716be0a9c0d04067956a02d45268b81110e2dc437a81c5168e0c043cf882d0f421cac0d081fb04ba019c2598b7d09364c0c26b813516f202b4a2b861d273a02345c18b771dfa5e3c2d58c471292049ca0f9120826b068494a835b03724aec09a47118ba62312259cab508ee4ed2033cab5016a29340e28b4706021e8440788bf1c7202d45268ab5038a2d1c18087a1101e221c5b888bf10aa09743cf882d0faa1cac3cc81a100ce239409acb83170e06846f385bb1189019e0d0849b09ae1bd427e82ef016a293455a81c516f202b4a2b9285273a023409a8b770e222ba443b806716fe0d242598e9895d306a40dc912105ee19ca43bc3ad034202d452681fb0936406c033929521960d245bc83e1072e3a623e5c877072106863e58ae9170e1f2c0d08b810df602d452681cb24ce4d7c5bf88eb16ed1f2e3e580b504791f2e5c18ab50f962e0459a8b848f971f2c5a68b788f9702d452681c5170a1bac95c81d908d2135c151829f16be2da449a958b16ee1c9c3e5882b0126032c83083c3014a16ec1cb875e969b1bfc05a8a4d038a2e1437580ad0b8222049af8b76966b0a8c14f8b5f2b1a2da2574c23716d91036013840d11cd02d61158ae9169a2d945c08b35156a071c11c8b8326921e7c416879d0fd21be4b4d965f16f21aec2dd80b528ba0fe4bb28469069251bc5be4b65956a2cd4ab88b65091a2dc25b2c23917062cd455a81c72d3655c4b458b7908ee16ec9d58b7c969b2ba459a82df054e2d7a5a3c2e3170d2ba65a38b4d17022ad459a8b8504722e0c37981c7043a4ce43ce85bb0b821fa45bc8ae91a6e5c620d0c1a127692d365c28ab5166a08e45c186f3038e08743d0880f2b0d2d1e55a8b35170a08e45c18b710b1212447dc4b3f85c65a2a59ac23504562db2574cae92d8208ac5bc4ae984562df239fd1db009a1cfa2ecc01f047a17644f6489d95d2227480690088c8b1ff43224b1184ca44b2586ca57173a2ef4b418bb28bbb17741134b0b9bba27b2574c89d202a4024212900a934751d40178dcc80ef01dc4d1462b80ee18aa230c07708c11cce03b873281e301dc078472f80ee1cba0bac07702e9175e03b85d686c701dc1b1456d80ee15b24ddc077137503fe03b80fe921301dc48442bb80ee0aea546c0771519021603b8084942301dc50849f580ee27d2572c07721c1) (ReplayFast.packedGroup 6 0x4cbc57842598572377403e854b040605cc12c44938c4e402223cd4cf1e5100de01b8031007a3a8221dc5c91206283221ac525094101ce0398afa8863139c58d43dd823a071402f83dc885719ec02444298d6e5a2a0e1c6e5084e21140e1866f10b61aec99e44278dca20ac42c97388847379c17292c52a610afe2ac82be883b39ac4b4401389a2571c009441b950a12fc62b44138f46068a202c3910ad21f2a1c1c40507060e047954405a34a0e1c77f40edac723d5c076440388f2291c23d8aa287af00bcb3d43a18eea270c22883a08793457c8aa83bb209d0f1e11c801f05da1414a3b43bb80720eea1dec425084e40221ddc3510eaa1cd4138926a874b0eec8c443a1802612c21bcc45514f909ee302827b0c790dbe112836f17e1080e110820286ef11a4571436f8ba603021b3d23728a90d768ab821320f50d565ae8bbb14ae5b7c5de4353801a3982122c9fd1fbd00960128244865b00944b842d3804a55720ccc025033109f601293d084af00943a24255804a520211dc0250e8d08560128816834b00940d241bf804a1b020d1c02510bd05d62ba84ee82bb26b432782aa81c7053c25440bda766239a029c2d32ae234446658ce7153a30f404986aa8067002c15385fe801752b42f786f7047208dc78f800b0c1200cc1eb816b054e0a843fc92870a36095c3f680d717de153481895b92dc242fa019d4f9054e0a8445d400b845a50642f782370dee08e401986cd1bfa05ac15384690016038c00b86350b5a2fbc0298e09017a35d443940bd8472007c176816702e601b42c040539c0e2384029840102a602f2071c00b00660a84153823902d637f4366822d283217bc11b86f701c6381c1b785390a8a057404d88e10b5e030405e83e682bb270470340e388d21bdc11c80e329f23dac36d810917ea04bc0ba40e388d217bc11c801f0b5a02845f7809b11ea03040138e09017a21cc0b684fa817b08e400f82ed02e624c42c0400b847217bc071800b017a5c043af40e380660a9c11c816b1bfa08b4a0c85ef046e1bdc331801f0bc6023407183b907ae0f3c2d6935f0ebe0fcc18b80a506ce265c00988e105da0b64544815d1a4e3aec11d8529095a2084a47835c82bb019c61994111899038e0198e47047217bcb7a80a3007e37f423482a1054e05ac366822d283208dc37b808d13de14f42d780e313a20f9ca5c817f042a0fcc54487ed0db6259c2568e2681c709544708a5716ba2b0c5ce8b9301560714a084033845a506411b8239043e194c33b816b054e5de481d93f905da3874467402582ba393c07181a31c6a00cc01281af8082064e1c5933281c7353407180251cd239d433d81931b4206bc7318603299a39f20c9cd4d1cea0e140718e6900660094509819302f6398c2118e6c835f10ac9938846834739a4071ce750346038c09c8d4c81c7068c07184370076140427e83810fe610a2071c0e31c69068e6d081a302da00ca0d1c1a3006600940d7809b263638d20d7c1af006600fc0bc816102f6066c4b094871c6a00cc012856912263cc417c84cf2e1506be0ae8e4e8347068c6d08033035e05b40df41af8066009430192ed035e007c075803f02ba01e401380531c9d06fe01981bf0362207a0dfc033004a180c976815d038204ac22e850b1b7a05e46fa820d1c3506be075803f1c8205840b68d4511e204ac0e041a39cea35341c081af0327156c01883330f521c243d387d90066023435f84ff0326068c35885011cc6101420180070a5e5364965858c835f1074731415d9a9a39d40718e3506aa1c1440e87a70f7a1c74026837900621afc0c981a30d620e8c03188810f85038e01994ad1cf900ce73e802502ba36841a98501035e398c27f8377004a05746d0827d1c1a038c202870d0f5a35e40198037065a39a42148e74835f06fc0d78e7486ef05740128da100661074734832d06a70a0c31d432d8cf600920dfc1bf1cda00cc19286bd09fe13f41bb84ec837f39f4736815d1b4200cc01284231cc6180c0df82852a2506fe7108dc3042635e20aece7d1cea05747318033064a35e427f84fd0ab606bc35e8e6d087a1eaca8a41af8066156c0128d79035e395c46383851a9906be1e6859d27320074889415d9af200cc012842b2de61f6c38687c510021eb473e815d035e0ef472b859d127d06be0d78e7482bb13fc27e83b90742395c1e684ed1cd900ce6bc802500660dd471a89130ad20cb46d08e75068a35340ae800f06fe39a47278a051cc606fc73694931cf906fe21381bf1cae0f2473e432d804a38d42b49757006505766a683871ce9040e279815503aa060a019c41b1c6a00942b48da10a0613f4019810324860d4cb91800f002239a46a68139092a398c30181ad2ee6538c0ae832d1655040e01285690a0613fc28084fd19660f1c27a84f70672283c6778d192e1617b4657832c80670e9412e8d791b4200cc0128e6d03120b4413d82e905d6370c70681dd01ba10c421a843b08260f243e48e57063201c40818d4c88774dc46bc443583261ac42c9922d0f3620e473e80250c261ae435884fd0b6a1a8c5fa8cde88630efc72b88ef1cf90e966bc8da100660094281843b1cd235342498e6d086a5cac7278e75074a1ee439f8803012610c221ac3b9086a10c601284ff09fa13b42138430892700941a98cb3078e13d41c5890b09ee)))) (q (q (ReplayFast.packedGroup 6 0x2c9c58d861f038503b6593847f16462c6c1ba86e515ee0b8c2668b2501da187c2c48427108a19b435a86bb0bca1a8a266c1d5164e0b8c23f8b2316361b9437c852524be50c426b8499163e2c741ff818da74a0634435447f846e11fc5908af725221e844078af708fe2c8437a82391472072c28a8431164d11fe57b847f164a08e451c81cb24ce2fd458d8b1f164e135c171861f0b5d11fe7d58b0908fe2454284903b099a381a284c6fb0be62454b91834d02123c3c266c6f709325bb4357447f80660bec584822d2092381cadc820f2bae1d0ca0b80151381104e7118f5087430a6c7f1855485f716d49b1822d0ace1ecc0069417001e52942f188750be217bc47785b7299e391c2cd878705f6104c4ab83a1296a125c330829b08fe1722209c5670a120e4ca5a845b0e5d0bee2da85f126c6159c2db87870b36533c477822d0f660034a0b82fb0a120e4c20984cd08b65712209d4a50dfa130a17dc5b50be208e42b385b70f0e190c2cd8e47299e23bc3d9800f294a557c11682370bc621d42f7831b029e0e84adb84cd15a22a1c62d8cd105f6019c6618cc911d2072c18086e90b9a1a1c209447f88fe1552109ceab1d96084c77846ab803a01f443046938ac247e2269c56909a519beab080e68c9b139c981463d83aa13dc971463383960714581460b8c3e2c6a304d22d269213222ecc49928cd153eac9854e8bab00ac01a8ec2806f00dc7258ebf00563cfa2e9c1d10ce514b665d852d18ad131e4f68d1d0555020e2638a77010625940e045cf844225522d8c5d50ba6577209ac48d026a569a2d7c6e92c1621ba2c6c1d509ee06122bec613009114ce7af88f7041a084c7b14463833601f40b0816d1222009c4a3822109f50ea61d485da887345bc7489096857f04e421c8387057d0ebe1c388ac86bb0e1c42041f3a082211a0d5c1751179053e33d94cc81cf039c1d785af06ba06ac2f7839317de07cc366814e835705ac2b3960f0f1a06ac1c981f392ae128a0a7c3af02d616bc0f980e70b1a010c2b388ef003e053ca43954b0da23f3c23185ab0bde17c45f7857d0a660c2c2c082ec8afb17c42f78581041114ce3ee8e1d0959118eabd878d08c61554912414f84fe0d741d785af03e6039c0a7839288c755ec6f689d3062217620a7c16b0ace118cb07878d12ae053a231cbef054e23721aec3af02d616bc073858d0086159c00f835d0b5617bc2f889911b9609fc91386df0b9d0d760b581f30086159c477801f2af606ac2998e770b26118c4e940e7875e05ac2d7858d0086159c477801f071607cc073897706c20d74bc786532af637b4299863286bb14241ae85f10b250d760b581f30086159c00f835d0b561e1c231c65f08c51556185947688c7053c13f953c86bb16c44c885550bde182c833846304fe489a0f9c2830bfd039e0f985af01ce16ac1d7816b11de1f942f885e3071614242c680430ace007c1ba8237045a2294513857d0582182412e82a71a3e0d7475341f381ce0ebc0b585af0be2159c021858d071616ac11b801f03e618262ff954b0226275407289e281cf0ebc0b5858d0086159cabd96692c1e4174185830f0546039a2d7c3af2abe05aa2c6c42f075f08e42da809f04720ebc1418f0c8af7058c0b781c08abf0a8c5f0403b807a3ab201cc03b0072561226dc0932761132637786e91a5d105e5aa8cbd00be2aaa1dac3b52ec213243498866880f03a413b941e87eb09d494343c9812e23b4535430d97c22eac567895117d103fe33e830c81e703ccaff40538082490c18d80530b1a4e442af80ff07924e24aaf931f080e14ec94c81b9271206a40cd82a3054e0a6c1fa86350e650fd60dc83f5011a11a424b91f109b645721e4c58d00a60104921831b0abe03fca5294ad080e14ec29e82a3054e0a6c94c954f08d20f2420b857b0aa60a1a2bdcdaf04b63c6ca1781d513010f26046810f2f22251414381d507ea183c80383c923e2136e3b788df1352136c9da80ad1a5a538425f40538082490c0248041067606e4185817f02e605e4921831b09fe0fd4a5284070aae14ec29e82e91422014c5fa85250d8e2c2a029c25d06160b442348ad100a641f480195e323bd101e020840702da35d433980e501a2154a285d30b0ce5101e2af94a50a7a03fc020850b0af6105c00e8017080e028a2bdc55f294a14ec94c939101fe142c4a28bed04de2b445e18bdd179e16bca2f450b8abe529429e94ad01fe01040b38173067606e42bd850a8bdb1b1c4f643bd877a483421f90108a170cec568804929f2142c8f885af97ba2f0c2718be481ff01049218be301fe553c0bf89868abf010492180ff0abd164e18887008abf157c0bf80412a9e2f8c4c3458d8082490c024455f82aa010418d94a5295a14ec29e85410abe13fc0518635269605649ae80790d9e24542bd81d31615157e0aa80d101a6025c2bd92491bca3c02285c9c92b250cee533817312450c6e1c593630636478c1c5833a86370e2c227831a867b0224349833c8a130e5496a8695245514161b8860b143d140e1ea85c8835705ac1e881d92d720f5419c8567003e37b4abd960f047a176443081ab0176149448d80230d8a14064cd82aa89ff010428444fd805e3c5a277c17907c50bc617982ef05e22ffa276c4e909d62cda267cfb515f50ace1598ae10c9a2d0a24acb59157a) (ReplayFast.packedGroup 6 0x3e8411790631ff105661418049050601cc0bc819b02b206e44b0839283730a0c0398159085e05e403e898682b35deca1e825d02f205ec091d07b22ae3c448f391ed20c64774017883c817b0a8c0bc803f27721b446d780732ef6066c0bd80bd1a3e08d409181592e4a4b84b818a06824701ccbbd803f1b5e1b4405e8d1f02f205ec31d8122817b05e40b6803f0ce606e49dc977b033605ec46c80bd0c76034411485f906b650f4091cfa1095a479a03cc073007e01e40919487102a49a4329856e824700fc6d7817902c2048c1168947130d052e1c9943d140d048e11b8239085e01ccbbd8033287a52b481d8283007e36bc0bc817b02c208b41f38ff5110901e611c803f1b5e01ccbbd823700f20a0c153829b1a3e052ca56842f20761bb409194ad047205e411b8317033605ec0b080f90be217bcb81822d151e0f741f38231156206f4626414b80e65dec03c82a71a3e05e401f8daf02c208b44a38a0680f308dc0b6803f0ce6044c2d38079142a5c24280407982f208dc11c80732ef652b4019842f2076347c31d95f12d3a45a2039c17b02da00fc166831100e608e45fa84a30cfa23949b2829d01360a9c2fc4073859a0d8425180730da200fc17c80a326be1b1437f850080e70d8417c82cd094605ec0b681d90a4a1b1c039807900fa27b2039c03f1b5e05e40b6817b059a0d842518525243e1b1c36286e103b20a0c17c84a5062211a40cd8161011a03e44e780171fe60dbc02983cb07ba08f447981c1022a052c66e807316ae29245989683160d01ce159807306061e7442282332aa628f42678b291a862ce2119cb2f16aa5a0c523407395f62bfc270807282970bc40de814b075208cc6408c7b180e135461743a998e629d42878c688297320c53d8c6b1862052c0e280ad04750dbe1b082cd02f2066c4b0838f09490be616684a3062205ec0b682f90506012217cc2f901e10d861b080d106c205e40cd809702f60584a3680530cfa0b340b6803f0ba62584292858486c30b341b0829d01360c4433e803f02f205ec0b6935f094213041ec82a70ce6152c29d819b075217e4110898686c30c4401f817902da0a9c2858986853b00fc7b580a30aa60a744b24311859a05e40bd816102da0c4433e867b009210bc21a431186221294217946d0b690c4611c8033085e1292166c179033605ec01f85ed059a132c2dc809b06220f04254431182f2066c01f82cd0b7205ec265807d06210b362f6803f059a521ca8b8161121a00fc166816d038203ac05b81791b5e251c188c42f130d0b3601f8161121a05b403d81c10bda05e40cd8311059a119c25486c50daa10bc1b088f305464dda1b0c161121a17b401f816d00f605e40cd8311059a12a46d79045045217e41c784ff2e3d0c460b0890d0aa605b403d85ed02f2066c0bd845512c20dbc188840109520e2c0b583d906b60d842d083b71f32542c2b5440185520dbe01f8161121a36bc0bc816d00da118c200807b0336258408981c10bda11a4822836f093619ec29c823d00665c2229ccf4d1ff6048429c89932e2e30ac70445ed82f600fc24c8daf0bda07641a545ed892e05ec303809701362fd40bd81d90bd9181e0bc819b02c205b401f85b9139e07044868a2f01762fbc43d45ed878205ec0b6803f0aa6553c0dc84a90bda14921e0c2a71ed5002e33d800b0bc60a8415383b1225a0aa433182652012279c0be86070f5e0f041078e6b21d64404b6d8eda87833c7c8d392190f6a0f044084607904214a4735895c8be70a9c13780772b25179689a8f23298e423a2ebd501050d16c605281972506089a1eec8931f9d04ae23d83dc80af04ac02b4023801e008a29ec0310e4114263668508899706a4265440f8cae103a264c00d0d550f5e37984c88407020410141b3807a0f5a042c1c72c9100660d98084802f005c00c440b8a7a102a2d3c2390b6115b632a86068a2b125c4d5419989c206620c0c5a70301142636285d6899706e42b641a78996260a0abc59f02ad02160d38084899b1ebc198918a88ff53fca6686fb0bde1b22218c75f0d9e4d72214c4eb084f385cb4542b78dce51020ddc05f132a06740dd41cf81da2c845938431084e03b415b81cf164211fc591932d0b8608ac559442788fe0adc57b80ed16422c9c5918a3905c6109a15bc0ed16422c9c23f8b23046a28e415b8ae705ba109e9fb8b1a856f03b45908b27086203b45908b2708fe2c8c11a8a3905ce109cb92823f056e2acc0e981cd263a4fcc996880b158a17043c282a505322c645928ad9017e49f408a8570884f03b45908b2708fe2c8c11a8a39039a2c7c33f868727e6267c56282a50c162c9215bc0ed16422c9c23f8b23046a28e42e1881b265e23340fa8ae7083e19fa076c0ed16120adc57b86ff16362c9c7d581d925725beca188b2509ae11a458e8b1f0c8e1a1c22f84cd08d50ade0768b0908fe2c8c59386e505c60adc51c81cb10321e6c41c8fab164a2c6c30f84290d450ade59382e308fe07540768b09164649641158b2515662c6c30f82b715ce054c2139695163235a458d8b2708fe2c8c0768b090dca1e643cd92a510724ef4a9896d503ea135c58f8521092e33da213cb1b164a2c9c23f8b231182027404b890d11da16e41598cd32c2e35a2076c0ed055203b421384cd964e0b941518ac4884f11fc5918b250b12)) (q (ReplayFast.packedGroup 6 0xaca18ed0c91eca47da159d129214e449c0ba96da8357230cadc9083205241f40d5907e83cf3e544b18f4081d7101c13740e381c639342b3957b0b91038e0f3832b03ce03ac15380b301c60acc1dc943d0b924974254903485670a9c12e853f095250f47a241e781d601e408fc2b10182047c12e823d04363c7c46981e7056607ac3a7831d247a078a18ecd710b2e5e12159d07b1d863ec4841907f075e40a20f3c0b32a2d078e8c390b3295e3bda08fc0b32a2e40ea075c0b30182038c78f80eb011a01e413788d30d4e56e40f5874f0eee30ac03c90bf206240ec2cf96c926160ab40f38125063a0a844a9890881d716d41dc82b11e3e0cacb4e8eeb22b642b4075913e81c70304059811f0542038c08f82a101660ac414d903b0a6250f403d411f81820ac411e897d07ee02cc15981e313960ee41e783cd068640ec08f853f2d3a0a9ca1e434388d2545c704832bad0a2284adc41e381820ac44be82b30166078c18ec68501820ac411e82230166545c4ac41e3a076078c1538277287a5e1472441e3a50e0c740f18bb4856738741378ded0c810ac605982a909520acc185832b0ace16d4abd82b0856708a418582a3053e0aa406080b305650cae151829f05520304059830b045240ec159c2b31bda0caca1e84108657122c1aa42b385463c32139c67d0b25039e7358958816702cc060c0c1009102ce05980c18aca3c346f682a70c6d02ce05985b507a203042b3960f2af60f540ec889513d903062b380e72e2d02ce05989350b6902ce2da80b30d8e4d7a059c23d043609ccb34816b01823c7c153825d003e16d41dc81d50c2213dc2528445026e24e411388f3128a58c444a82d11c0e02cc4b690ff09de0cac0d987fd0eaa133421f89a484e703042da81d509ee5aac09bc2e9026d030606082ab0f0616d2060c16b0b6a0ee414d82a1075204b41e080c107ce5a14af8914922e222e477990b101d705d440840c1854205ac16883d9078211a41d4812d0cbe0a6c2da83b92cd237b417681d509ee15c4b1887b107fa0f741a9889501f24ee407592f3018200dc9a5834b044a1dec2e7823f1c0e1b8405995f112ba0acc81b82730f021dfc3be87e30f3a2164421844306060d0c4e343dd89ee075417685712cd258c4168808d079e05e4703934b0c3a02ccaf88b0d0c1e2c444d343d9875204b414d83dd07520f042da83d9025a0a6cb4283e785b2075431e857100e622c21ecc3a902d60a6c1f3969d07b10f9e09683dd85da0754873857087b305ac150829b2be2457a1e0c6110b690ea62da82a102d61294308438f95a2153a1bbc56726310dbe2ff89d48563140c61541b984522d7203fc07f07250366a2e8da7009101a60348ccd0562323c0dc8c5b06de03b40e3962519a216d43cd82e32d16036441c84270b76170403380b51b7e135c66196b9017e57bc1fb915d0536131a1b7c1b918b601a466682b1137a26fc66593b525221e7c41687e10cc633447828de70bce15642de85bf298a0a9c30d8bc283730aa403485b5037208a445b41b999a20b9c1518bc30c7657bc172917280d308dc62d822d00ce08e454381cb00d2330c0dc926717ea334466484d71abd06e60e78c5b0562323c66581b9276a1c44389406984722a1c62d81cb0562323c0e7836f1f56075429395db24ce333c2348cc719921bbca81811d0c8e01a21b7c1cf18b60ac46478ccb03724ed4389945b1a72277a158c37506ee0e3c2f081cf056233440ea838f150e0ddc62d81cb06de333415381bb1cbe11a44ce84d7084d0e3e1bb8c5b039e071c1b78ccd016a170c59f8cd086ef0ddc11a8a8686ef073c114806706de333420c82a9199d0ac61b78ccd19961bc40e788c9101a1ca41588377150e1b74055816086ef08d4158c3750562316a1b7c23718b608e454381cf038a017c11680670f4a1ca43cf95e719a10ac666582b12769022608a844c8103020404483fa86db3bac8ad838722ad0dae8a28a0086d352dc0b543618b6e16641408a2d08f10cd60e38fdd2a050c462448ca685f3120465342f198ae08a4b6f8b74859b14ec2a5859d0bb505ae0cd816a856715d42b990bc853b51dcaa58adc83b70ce420790ca833701242b28239053a066c15996691bda076c31b42b384723c3214ec23905023c32119c36b06da1514b7b4231838e37ca0dccc5b199e21f466541858236226407e86cb289228a4465410d83aa12640864137a5c601e478d4045808a04da0b6cd0d10f2137468341618452019a0acc0792e6d052e185812383a605543bc8079030902f603e836280ff014c1c7407ba3da41ec136915680f301ec154807b02da00fc153867302f201fcae38073290e044cbba977b00f24ab42028913207604ecb4e915680f301ec0b6803f054e19cc0688079047901fe024817900f60a9c0b6803f0ce636bc70e8073290e044cbba80a500f25dec0bd808d024638c471b83350de612fa03dc07900e65dec0bc819b02f605b405e8159013601fc03e807b112611742da814a82b300fc05e9487054601ccbbd816d017a03ac0bc819b02c200fca43828312c20e4ca1e91650dda273c0bd808d009205642dc846106d20704a6880a522ae479c46f841a82b302f40bc819b007e521c141804912c201ccbbd8393287a05ec449970323d502f601f8daf00e65dec0bc817b017a056415583770c76) (q (ReplayFast.packedGroup 6 0x1dc419488d5143a38547118e10802b075c53f4007800e00360018051045a0caca0c8c2a800f000c00e83b900a205ac11b969d0a7e000c2f785f1000e00cc03c89cd04dd001e001823700a205ac00e969d0772178c01b80b3000600742d585ad000e08b42f785f1282e0814162800d002a056c31f9054803b000c028816b045a17bc2f882370472178ca67951301820aac0198037019e5a7403080df282e007445d8e1c81bf09bc163899280c3150c03040cf80a2391c06740c19c8e014406080cf9c0e30ac028816b000608b43a18a2281830a240288003299e544c78f816b046e178cb4e8eeb22b6285c85640b38a66171c5fc8c36812b03d4a53829b0dad022e00185ad0b5608e400f89910bde17c436f85d080e3000c2f785f10bfe0a9c56b406f84e2388a030cf3d08263dba028c00300a217c4030964d1c9a159c9b183450b5600347f2806f287a43c2037c0030be208e400f82a706dd018600180511c9a159c2f785f1046e08e400f971729262fd40c488ef00c20a9c03b86770cf60bb42c0934b15120e3a030c0512926000c02ecbf5095101462b380030bde17c411c801f11de01441e8837713de0174166835b07161cbc96a94b480bb014400183d11c8e159c4f7951b0be217bc4a594cf06ee19bc477823700ba0e4c0a7851512ae1cbc330883505363f8c1d0815705b221cc8af90b509650176028800307a2159c4f785f10bde252c477838b25aa0da4a5a800f08b6270a028c003047210bc0018bf50cde23bc2b3822d0bde17c411b823903122254b8d805d1c8e533c17d89890b6e27bc1b083a10f0e4d74030838b00a229f4153856d078d01460c48bf504725e3c22d82ab05d20142030c1890726255c155866105d21144028c4c315a2136427286b300ce014461e405d800619bc0c49121112a23bc5fa8567045a17bc2f88239003e16ac19c805d054e0ba4102808b00c20e2c25186d90cb63e642824061803e076c164405d800608dc0c49121112a08b42f785f10472007c17681532696141400386cd138a0af44cb8581011603dc1b24007800617bc2f882370472007c0ae821e8007000c0b580c10ace16d4abd960f0cde0f441ea85c9051a2254113400380063c3400182a729fd000e07180b301820ac411e821b00ba0184003902920fe3b0ca57875d247a1cd438f87af103a0acc03788d31f62000cadc86a520b5000e1688e4d0b661a547a0907320fa01c41df843f0006025402f895a80df001c05980c1056208f410d805d00c240a483f8ec3295e48f440e82b301c609fc70489e72b71001e06082b1047a086c02e806101c6158403780071d6601e40be8ea51e2600d40f587550f5e22f44f38ef6800f0304158806f1e2a3b3c11e821b00ba01842b083510e9e1d5491e87af1c52001c0678f13087e34ca067c69501ce3bda037c0c1056208f410d805d00c2158401781eb0e9e1d5491e87af00de4314025952703da07c48d882890a5e15e42bb80cf200a037c8f7869503c6039ea7d85b481bf43140258e710ac200bc0f58753104a1d5438d80b3087e0eec317862d23c21b8c34d86630afe164c16989d308d223ec2b3903a819f0304158823d043601740308561005e07ac03787550f5e038c03c817d1f2247bc10788bd21ea037c8c3406f80ba0304158823d043601842b0802f03d61d543d7874f0eee48f407194af019e429c0378223020a039c7e1817d2186279c03c81e32db63d52073d309048e430414480e6820b02cc06082b1047a086c02e80610ac200bc0f5874f247a52bc06790a701c609fc7e193092a2e4302037c05d01820ac411e821b00c2158401781eb0e9e48f4a5780e3214201bc13f820f1eaa393408f406f81660304158823d043652bc03740cf80ba02cc06082b1047a086c0308561005e07ac3a7923d295e038c13a955500df25f4850820f295e3d543538e4d070a078a030d0c9210647dc7b08f1880bb0304158823d0436038c12e81ab2aaa01741a1908280bb017415880c101c608f412e81ab2aaa086c16a806f00c23d7481990f5214209c4aa4810480df39340bc80cf00de09c47f695491f8501be814954920b5018616a805d01820ac411e81ab04360c74814907f1e8255240258575295e00ac037905b0eba16cc38d840720e601847d8831901f61d6a18ec23d043609c41078f551f22552418e8f3485ab0ac4071825d0356555476182711d6601e4b3c405d81820ac4071823d04ba06acaaa821b00ba0d0c13882d51d663b5c03c820f1d490d0e86491f71e3243e4a57820f0eba3e543d78e4d0b6a462c1dc83a285ab01740d5825d0562038c13882d51f8601e47aa9555041e428216ac05d03560ac407182d504ba033c03c8f91041e555487a42d580ba09c406082b1047a086c2ba94af247a20741a192dd05a90d0e06082b1047a086ca57875d0f5e01741388625108e0b560d5825d020a0c7416a8e4d1fd90c7603c84071ee9041615880e3011a083c08284072aaa28aa082cfed1f96037e2b3957a80bb030415880b3047a086c07182d1210640a483f8ec3295e1d7491e8735103a0acc83d805d108218944ad405d9d8656e402f805d1282159c2d986952e2e0fdc83e8fb1087e041406f90790467113c11942b38cd20d720d5c0c1056208f410d80e32b2601e40be89e703ce234412e88c31cca06ac18e8267024a) (ReplayFast.packedGroup 6 0x11b2007c8f90945003601c8fac801707d47a64007967200745f082a7001a002c63980071946003c54f401d801a002c639800719462a7c68a86e9286e1e743d0873d101e1314ad38cff1a1a0434007c3ef1a25002e01b8b391a2a001c651800d02662a7a003cb390016343400e86f9001e31cc689800d0016343468a8a9f038a0dd44fb89fb10321e743d1873d0fd221140198611092e33fc003805926c100ce68a800d153e31cc40c879b0ece0b8c03493c90126086405681f512fa33a200ec00f18e6002c6868d15001a2a7c0e2935f00d20b8c9d194311a0d003e01b800b8016003c674850d001a2a7c0e2822900ce01441548d132b0e201c40692a50e524ef4b38945703ea084461f841f1a2a226c683400b801a2a7c0078ce9015a143463986f5006601a443e8855097e4ed468984d7011a11a4238945b00160e4400183490aa20f82007c00d153e0714007801d18e601a468a82b71dc6204a019c5cb1a29007600e800f801e31cc286804517c20a94175870b045200ca022c00f18e61434114804505ce00cc028c2a90e150116033800f18e634541728c3f299207dc18590dc801f345400797971a0d003e28684f5269a003c61f84711eed00de6868935003900ce1548d150dce003454f81cd1a2600cc26b84f50a26341c404868710721a3c2af40339a262ce42868d15001a0a8c5f082e50896048c0b6402189d248e200ecb3900d208a40068a9f00ce024c0e293af00d208a468a800d153e024c033801d0e4e1c943c28767043207d40fb8c3f20ea0a7c154823f183a5724689401d85ca157a00ac6e709d24f6a006c23518e60054686800d1a29005659c81c7003a008403492591a2a344caf388eb0f3a341c3f484f3286200543618cff2c264922006c0210019007601080691a2a08d463980330b963434bb28b39046a31cc68a86e9194633fc23d811d037a00dc07c802100d2172c68681c7016a086c4758d072e6e040c27982ed012e007201bc2a700672ce4ae88d131a2a08d463986e9038e08743ce8845006630742be80fc8067000c14d863b01e1008611a802080470bdca43402183a2027c010815509ea061c48780b5167231cc0e389f91a2a579c3cc92a5006630fc17696710046044467480b9074e10c2019c7a10faa13d405a934d269633a41cb93c0804300cc04f81d11a0e31cc05a819b01324adc0108ce90f2230fa019cc7309ae13dc6868d1500530b8c9814021813e26e41ef82f7076e225c2d48021053a34a200ec19119ed005624b972c801f0d6c1d39340801b172c034400b9672072400585691a2a13742748d0700d2406c153863e80170aa46398d15054e2f84a1a87a10faa203c0248a9f1bfa0d3415b946300d2341c46295e119d20e5c056850707d5001e37482ef2d8e56fc21086470ab253942b98615103a1c24382874d055e20142e281a28007000c003800b00e205f4006805102d6135c81d8015001e08dc00e4015800600342f8964c801b0144003800b02fe00dc001817d09ae05ac11685ef0be208dc11c85e31b4e05dc00682a7054201dc4ab867705da1a042cd89c513a200540848bef06e2020c723962b1c0e17cc0594015800617bc0068957046e001c00582a705da1a4411689c500ee27446d3846902fe05f4028816b09f212840fe81712b2638242a78f8d130a43ba006c05102d612940288003000e05ac2f785f1046e0034254801505d2166c0018bef24ce533c34c4015801601440b58003046e17c42f78007001a09d414d825d1b4e05fc01b817d0472007c2f1821f144211641bc84511c0e022c2578329008a0fe2006c2ab05da2b94a04400b80160034001805102d60172005c00d08d2001c168800300a205ac2f78237054e00cc33d807712ae0bb4160869717ea0ab400a802906d6002c03080950a5a30b43139094812b40bc37e40618016000c028816b001a0a9c01985ef000e19ec03b823705da255c160869717ea0ab400a80290d2207f40b88ebb0a99002e00382d1000617bc006846900a205ac11b82a717ea0bb44ab8697006619ec03b82c1055a0054014836b03ce000c11b85ef000e0a9c17689570582014403b816b0016083c13390d8805300dc70395b9206204942278267298212b43a78629210d00560018bf5001a01440b584a0801b000cb77800d001f000c028903b02d650f409d80712e0d00360068003000e05e411b805102d65bbc81d82d100e232144ad400d800608dc116805102d640ecb778d7b13d23dec8784007800617c400a964d00a205ac00382a7001a50f403c8eb4801b000c2f880152c9a003400382a700a205ac2f78237001e135c56b943d003b5e14616400f800608b40c49419003a000c2f785f1000e08b40c49419054e54b40078fcf012a2b5c143400f800617bc2f8800713e20a6c11c97012a1e003cb2e401d800617c400a964d001a001c14d805102d608dc038831f0a990056003805102d6545c00185ef0be2001c00e89f1001a0a6c153825d00a205ac11682370472007c2f18bef03aa499c5fa847f1c8e2c3c26b8169050e5064a7c94b90c1e096cb5d868100c20fcc00a8029016712bc6268ca71f6a5e62030c3291d623f044b78f470e310076006800705360a9c12e800300a205ac2f782370472007c2f180f900f2043c088803709522fbc0ea926717ea391c0b2801521be))))) (q (q (q (ReplayFast.packedGroup 6 0x15a498d863b2a0218dc127800f03aa14645128da71baa59dc111820a801f490c008805306364c6c6d38dd5001d04a6029931b1b4e062207ec4df09ca3412007c5692956540400740e38c3e191c2378df281a7157482b40d1838a2bd204ec0930029019e015805180a232dc04e8c5325221e8440786f5000e12dc589405180ce1be402882d1000e0c2c6298b13197e071c0688bbd11fe32b424c81fb04d2324c4758cb481a30a9c033c067197e01441858b132ba232f45de8d4718a50276185805080cf014465e8007197e187c168806718a60ba461a8b130d12071c6c1406785d6014665f8b1300a2001c0338cb70906139c15183da80cf019c0688c5280cf001c0338c9309d62c4c02881c70dd208743ce879b1072027465e95d112a20fa444f8cad1822092c61a406780a2019c1538cbc80cf2c4c0688c53038e1ba410e879b107201440ea84f7026e30d416b8689000e187c235806709c201e4b9b8cb481a30a8c02840c382b24aba04ec2a700a32ef40038b13013a030c6298cbf00a201e40e380070c4e0b84a148067196d030e0038bbd1626040465f82a9046a2a040e28007197a34ac14f8c10813b2c4c04e8c53055218ea04ec007177a04040618fdf00f20272061c2e1197d02760e38613000e0c043d0880f00ce32dc37a84b680cf001c9578cb5197e13842d7404981f204c4062403988aa0eaa000c003210200e40018f1723ea000403c900704e247e4863804901fa0e1cad48077035e47aa024c003000200e412e8079200e0994895827123f247d478b802f01860274068828901a6286a000c039000605740018f17005e47d42ae81eb0eaa1c6c061804923d604e41c380008093000c78b91f50aba030c48f8039009201dc1c28128809301040c980488073000c01c843b1e2e47d409d837501fa16241c3807300ee47ac803806701c610ac11740678006019a09dc13300063c5c21d90c7009647d42ae830b0baa030c094809d2c3e0974144871d0556208c30640d989f6507a04ed543289500e611a803900060a9c1508049293647ac0248003045600e4061809d0b4632a409991f51e2e1754863814f070e24ba04ec0030072198c0618987268647d478b8179070e401c294813911ad00e611a822b0006012409d803901c609e416d8986807304ec024822b013a00e413d815702b60364361855482b7000c11c8049055600e404e827b2812348c82291ea82af49bc65440398092000c115926f007104ee0248003013a28349a19661050207944d94129818604a204ec003045614ec04e975f195247d402480710ad2431c03b929d0a7902769a1822b0a7600e4068854101c60aac04e83c8816b072c074409582723f7a037c5630641006600c89e5050d0076236801d08e604ea035d081140647e2015c02b012d00f604a915c806b000c9a1402b8006420401e8077006a00aa033c26504e244ac26991f8806b000c01e806b06ea01cc80380351e2e157403390c680d7000c01a803d1e2e1574863806b016900d6001803d23d601bc78b8133006a15742f190c702b602d605a900680df000c8f58f17000600bc2ae85e3218e056c0ae403d8aba000c0378157007a157400185e323d60e048638d9110421ebc199843702bb01e4803406f80de04661c28f1680df000c863815700f23c5c035900680cf000c01685e30aea01ac1ba95a9070a01dc38391f904e20eec08c91e30cc6019c22796ed093d01ae001802d0bc6388c50b806f04ba09ac14491f922ba0c2ca4d402b864a000c2f18133141a3c5c0158013200e431c8fa814f02b601ac8f5415b870e04e47b6406b800647d40a78f17026608b450690c7009615d49a1975f239e0c641928013200e00ac0ee85e31b4e47e4138835100de1d3c3a98375247a1f64035882503be512c89591e305120fd20abc22d0006178c9a191f51e2e5d7c863929b0a79053e2ae9080828f0a0ca85413380063e4a062c08d018a060c0a381a4824b000cb76411f8da217e208cc55d0b15045e7e782e925a5044e74790048223045c08c870e821f0e1403b41058c3e4b5a07ec19f1e2d03de842899e81eb07fc1b140f3925a0b8454d40f180620cca074d6650bcd039e0fa821881c70a0402440df88a60704079854b0a8d035e83787bb2059033e241806881833f7c4488139042502d600980b880e701dc00980432d5a283403980b48173000c03c8a0c816b010c1a08913013202d415385910f06044c6d797751c3a04ec777846c816b010c1a080990c2250f2059c0031419025646f91f0802701dc04a80130006431a009c27f0006420404b8013000605e49a1809f00e200bc1c388512255027e07482b902de080c48482528027000c00991f8812f000c8fa4013a6360a142c88569008611a40b1817d2eb2507c43686d102f248ac00989db0bea347c31f8601000625a41ef83f11fa5025604a80970133000c8f54097800655dc8fc409580ee09fc001840702fa4204021811301ae01e42c8800301f2431c8fa91e323e244ac7c9842504ce00d404a8ac91b4a198c333828905160aac84581d917bd02562b0829703d5022e63f8ad2810702dc15d406b81ba17ec035870280ef000c8c4407180063c5a033c38b04650186255839e80bb0dfc4d140518202124a022c223154900e64c38ca9141900de02080a280671b441b1401d836e) (ReplayFast.packedGroup 6 0x16fc3c2872901f2065c15c808f032a056c02d80590292318463186f112f6422c06d875b0522056209fd6bf18b104d60ad8c4900e2017c0e740f9839e03e40ad8c61039a3164056816881f3073c07c8c5d023a056c63081cd18c604d4ade880b0fd204fc1a4844d0d764cda09fc149284a2daa07cc1350e82073c0a48b6b18c2056c0e681690ca606740568c5902da126c94a835b2c2206c40d4925b027e03e41c881ad030600dc9c4416d839e3184631815b1892017c9ca416984ae05661508c028293086c11e4135839e033c63041219746084456081c50242000c0158bab0b8202b409a8baf0dca22045cf87830c7657ac8fc4135958208440e2802b175604842e08ba9175e139c99641219742056409a8fab02ce0a2c5d4813500562eac2ef8ac1024223149a79425174a2e9c1a4811d08ee56f440587e908920ffc5d14121958204d41ba8663175e2e7c108809300562eac1458ba9123a008427488fd0242202402d9347133216fc3b393bb05a20b640a48216826b04d437c8ba300062ebc5ce802b03aa4d7c5cf8121064e13ac27981552c2a468209acac1175e08445ce8ba900562eac372813482cf00ac11e415997420564117816715822ea4ac3880b108a00ac5d188b3174a5afc11e4167974208bc0ac837500562eac37582112d822e940b38349284a2d6c155828912e6534a0b3cba3158200ac5d5822f0dd620dcaf58bae82b308bc0158bab04222e7456081238b121bac248812310662134b67963a82471cb43a086dd033a501a090c121173e2eac5d781231cb22d6a091c2110126236c0e28ac082432e7c1088bab174e2e841cc87cf104e10245d7408588ea191c972819d010903fe36780fe80431b9c01040d18396034208fc4f302450096325802481ff16941da40fd8006478a06ac6e3033102f64848226801f003c308800f09e22bfcb608af515f612645828589017a146458384e123dd02f69af800fad822bd457d81cf064e2c1c05e8499160a187c06a81d50a4a01dc007949323f1035627585192d96003c8f940bd95f6073cb608af5064e593437c8b05090a48ac03b949323d5021e099939100ed02161b384bc80ff080c02f8acc80c75b7c0dc405197a225445e7403b8c0218fa01cce1d1afe09ba016c30b03b205ac11c823f02da00e40ab82d101aa02143ce87d7109a00ec0168489035500b63c295c90e7a046c0e386ef109a1924179813f0286562cab28671030a0374025802d0aea15642fd80630e2a1ddc32c874d04921a2c0d1403b810a1e7439e811b038e1bbc1c684912dd205a40a1800306fe55c40ac96ed045a078c9c281e4807305ac16887a30072055c04281d8807305b40b5878903b2572417582e7043e09040fb400d807606cc0064037806e369c01b805300a200ac146827b050a0c2c0b3817f00f205cc168808d000600e424b849d00fe14941a48e5b0dc21b0c043841525d615142a582c1030207d417480bd2b2608bc18680fd1ad22ebc5608337174903f63cd8767043102f6ac9822f17462b2419a8bda810f13443f68e59010e0b3201cc037005603fc029805106ea00ac146827b050a0c2c0bf807902e6000c03f80fd007201dc05e8121044a12c43698f9b06120e9408f412194d617744a4837281fb177c15780bf07ee069c19e403780a20e54028802b051a09ec142830b02fe01e40b98003008200dc1638283067602dc26486c70d9e147c9ae807f1cb6117409682c915a201a407e91f080a34e44185817f00f2000c75c807700a2401c78b908123e247d4863893d064210f40f991f923d6045e144951880a301dc0bf80791c0e40ec85f95b91a9e05cc0b3850900a200ac146827b050a0c2c0bf80ff017a0abc44181210cba113c3698f9b1f9e1cdc08b826515a90146015828d0616059c0bf807902e6000c29287730a421b1c02984c900a202fc11081751c0e220c2278e9b076625d4166c3a500d105d60018eb923ea01dc8038f17210247c4863843d01e235c412e817480a300ac0b9817f0a4a1b1c29080530ee60c2c168808d000629ac15881f5167a381c702805104321da43cf8d69074a3122164c281059e0bb208fc3e300d10006000811e806f000401b42c7800213fa160c00120b90af6000841685770004201401f803e1032146c00105190ae60008616856300044f640d580020352157c00112f90a760008316852f00046d8428b80022a2a142c0010c690a0e000954e84f70004a7c425b803e193a0c5c01f0315094e00f88ec849f007c2dc40a38002028a11ec0010479092e0008a3c848f0004522423f8002229a11cc001114508de000888a846b0004444423380022972115c00114a5087e0008a688423000452a420f8002295a105c00114a108160008a5e8407000453141fd800228c2013c01f004d07de0008a6e83e3000451941e78002292a0f2c001149d078e0008a9683bf000454a41db800228ea0ecc0011491075e0008a7083a3000454241b7800228da0d7c001154506ae0008aa0834b000452d419f800229920cdc001150506460008a9c8313000452c41878002290a0bbc001147d05c60008a4682db0004536416b80022aba0b4c001155905960008a3482bb000453c415b800229ca0acc0011551055e0008a7a8277000453041298002290200fc001003d004625a8d68801f19ec094800300a6)) (q (ReplayFast.packedGroup 6 0xee41e994ad087e03ec349827106a21d3c3a99251104a06f48e791f500c200f4722912b04ea18c20dec3bb23c503ee926805280c3001c73c852b0c5e0ad437586650a6a17dc895827d0c1e1704030406ba18e01ac72191f481cf407c84b921d07764822067c25314d5030e378938c80132c5c11c8cbb03a2019c00484690186315c3ca879b0ece033c4f980e7012603ea073cc5703a2019cb418c9b01ce06b2067c009037a305415080ce837b030c11c8cbb02ce086c0e8806718ae1e543cf882d0f361d9c3ce87850de6002423481c5136e0a2408d81bd192e1ab4b2f80931fb6023c64d86bb0b7e12fc33581ad05220a3c054805b03ea52bc3ad8217247a090c3a79474837b07542fe84f7026e0aaa07dc611192d033e1888cc0801301c40048c5701870a8c5df81d1038a019c14f82a9182a33044a6864902365824653400980120bfc02cc21b02cd00260618c570012330402c82a7177d016603386f30542305408d81bd0202329a004c1d100ce030c62b87950f421e743798b7500b2016c0e28239197626dc4da8fb90b060754047823b177e5a74ac58c15019e12fc11f819d0f7a06f407d8008819f08e465d81d500ce1bcc17781d1038a024c64b84f70092033c22380bf047a3d3211fc0670de6074425f9683014a326c1ab8f4d066a08f65468cb08477074403380c318ae1e543ce87850de6016402d89b7047a06f411f875b289208ea11fc0dd2b9208ea047c08f014e12fa11ec11b04770a6c60a423984720aa462b8e95276908e666082f903a2019c66095df10261e8c94882f0845b071c10e879d0e7a241c41740cf838e087411680cf03a108b60e3821d0f3e20b41f7944d1935089e23e811d0842514c6c4801a842b542c2fe863a805700ac13940078056001a108c02b0c1107de015863283e700ac1eb41e580560c320f1c02b057906e6015828c836700ac49441b180560ac20d6c02b055d06ae0158e30834f00ac12341a380562bba0cfc02b16c506660158aba832f00ac5ea419580562cb20c2c02b16a9060e0158b4e830300ac0cf417580562b3a0b6c02b17d105a60158bf282b700ac5a0415980562b7a0aac02b17f505260158b48828300ac581413f80562f2209ec02b16ad04d60158c8a825700ac61241258096275a088c25f225904361318eea82130a544fa40ed94320e1c50340e9858621fc54c831b2d19036e50480372cd901d603a823a81ab01b401340cf8b12124425c40cd85c6071cb37879f105a1e6c41c87a10e561bcc17780e90196597c4178dbf0b0e160c048808f0b7a012430a8669037a04443a440c384522dd2040c0cd018608b45b5812518b21734633808118ca033c62e80ed24ce01a406a8c5e8187036c0ad80cd01da071404080cf1cfe319463386e318ba191c034961b0242042462f810d0186319c16882e918521a2412a95a2821b03340768c63010231940678c5d0b82170c62c8b6b284a0d2441b41098dc6191c22f96d481f313cc49040db9b6602060408c491f560332040c15b18ce033c62e80cd039e04ac62c812518c6020406d8b6a81030a84601815b019a033c62e81cf0256316409288b508f6017c0018f2302b6033c62e812b18b2177c02f81c518ce01a44ab8f4d0bbe1a0407c834924b6020407f40f988f604749c087e70fd61fbc41c87bf0e820e2409e843d08821a8206dc0ab0dba1cac4188856819f033c150815b019a319c0678c650dc6036c63180f92d82573c62c83491e6503e66318c65039e056c0918c4881b703340ea806918ca056c0e781c5019e576c0928c4918b2017c94287270e7a050414d8120819f033460181d501da036c62496c12bb6316463188b5019e31943248c6700d225acba88848819f033c5b580cd01b63124b608c590b9a0754aed8c63092e319ca3384d701f1036e066810d02b60334076805f038a319c6018c650dc612446d990d6819f300c066815b045a318c06d86f918ca033c09a8c48819f300c06680db0df2319463386e1045a033c631821b088a056c1ba96c118b202b40848c5f00d236cc6018c650c920bcc066815b03aa03b427981c5091234ac86b923f0196012442541098b82192417980cd02b61a1c19682150fa61e146ef87bb289203b206dc0cd045a318c0ad80db02125b0462c933f0b821f3c4138de718cd04d64ff81ce821303341168c4918c6300c0ad80ed13fe043463240db872e0fdc0ad80cd01da08b445a8c6703aa033c6318c59015a170436e8c49092e09a42918c5f09ae1a1c06d80f982120a9c30984230241036e60182f318ca192413e40cf8e5620c460180cd18c601a40768c670236036c067839707ee102462c40cf98ce1a1c270815b038a22d4631872510721c8c3fb87cf0e4e1cf4066933f09763164b608c49019e10b435040db819a03b40ea8c630e461f3c601815b18be055427980db038203e41cb933f18b25b0462489ff0bb2319207cc4f31f9e596c22986c304d1036e45a8c630e5620c405f944d18b1033e2439732819b00ac63081cf019e318463186f102b6073428b880d10261ca406d80cd18c9036e0ad8c61026a073c06d8c5d18c61bc40e6851710161fa4adf866302920dd400197a70e72128c86640db82922dac09a8c6318c2056c0e697a7027d033607c8197019a319c0ad81cf18c631840e68305266e202c40688130d76) (q (ReplayFast.packedGroup 6 0x16c26b84eb09c2073c09483ad28d601d407c8cf705d24c2c00d800312fe189c30191f880eb016c27581cf09ae0594031806903aa07ec0b8861f034e070c2c481b7092e148202dc16500c601a40d3807500b6049c008405b82ca018c0b3806900ea1be40ea817700b604a4279934b19ee51ac2d4930b0446260a02dc3ff00b501d60d3806302ca05c430f801080d319340c3406385c6059202dc1a70dca06340b24023800613dc01140578cc6189412e863b00a3000c8fc404d84522afa00fc4eb00e9006e00d8121003e0aa411786ff000650c4028805715f62f740038be5009a39e434386eb2df62f6c323827d0b86058202bc01f0036048415489352bde08bc02b861f02aa2b4c37581c50452136c5b3405180360484154863b23f1013600d8121055208bc02b8bb5000e10640b040498c8e11bcaa9401b80920dd402b801f00a20f94b608fab045e018c00d95ed15922b2c0c996d68037007c02480511f56018c0f9822f2d820f941ba805703960bfc0f2821d0f3620e400d8bdb2bd636fa00dc1cb043a1e7442287e90e7a11f408e93612d8e108419a94530036013402d858306ae06d49354063803e01240288fab045e5b045698beb12a22f92028c05700c601440aa86a917b101460318057039601fc0cb8051178210a45e7405180fe007c5638069045e0124308849700a101fe03180570d5201a41178063003e012402b81cb00fe04fc3088497000e038c0b6407f80c61ba43fd805680d3007c7d5804880c7018c1718bd880c70b8c0aa86ad00ad0126024822f00c61e0c00f40638116015c0318bcd17ca0c9c049808680c7022c02b8063159201a402f881901264d12031c05700fe072c031808b00ae01fc0e784870375022e02b807f03960bfc5df808b17622ed4b4e84288117007c0248783045d012602b804901162ecc356807e8117012402b807f07de031c563404980ae012400483ef15a5012603f8057009216240d0404980fe1bcc02b82e32d4a1e7c416804910ae2d72024c04905c6177c5c98689003e07545618917123201fc37980572d4a1e643c581cb084e135c2d880cc8093007c0ea8ac3122e246403f86f300ae0b8cb52879b10721d9c3d081cb05de0ab40458b5d017e15c408a81a1011e5a2c6df84270b0e160c2de86150cd2135c3a5822d00360124044408b8de65a943cf882d258501fe0338175000e121c02b805f02aa1ba4116405780ae01fc0c44057803e1e0c02b407f8302087c1198057055204840fe81c700c70b8c214405783fa007c03184d7245608bc02b822f030201fc107858908d23ee4090407f88d2018c117801f043e125c119863b040a57ac275864703124d7c00186ff11be08c40904063845e018c02bc07f00ae060203fc22900fe0bd40f3407f8302087c3728229053e079c10585c310ae04c4324882d015e06fc343813a80c7060410f812105c6109c0e380fa803f01fc031801f0242022c0aa8f87000d022e0318174803f018c0ba82a9045e01fc11480630302067c05581cd2b0e203439480cb011a007c059406380fe018c10f81cd01160244b6f97a716ce2f645e3934f095902460318ad300fe120c5f2408b80c601fc378808b263a4f345b3822910aa0482045c063043d02263b1875703c251d410b406380fe007c001806322ba0b8c16e8121011608ac0e98091011207240fe4089ab7a5e9c76c9337101606940f386bb0fd2509405f96bf069215c40448204812301fc0fe84830465018e03f8063041e07f437881c9119212344098ed90f46079c18381bc81170aa4001807f003e4574378863b11be47e498e93cd045257a2031c01f00fe000c8ae82e302420aa4117848b0116018c34f85ea80c701fc117848b0b12018a045c22f00fe073407b8adb2bd61f7a00fc30b003d015e173821f026208a40f3401f85a201fc09094130f42203c45f82d100fe0484a0987a1101e1bd49818123003e2b244648bb4803f01fc09086f505a2504c3d0880f02ce4c0c0b4822f0006048c150879f105a1e6c41c821b06ea024400f81ab011636fc2f38de70ab216fc2c7810b103a17ec91e8ee5295e42a200fc2a109ae000c04882ed02ce06740ff8e6b0446088420e898d00ae12b49a5840b003e4bd45e383390ad5067617689d1095905a6331848e8247139c25b8ad28123135c28d84ac80ff05a410181230242059c0e5879526721e6c2e0876717a63d340fa807f04320b8c5fb407f82d2080c091812103964ce42e08bd30f2a1e743f485bd0b7e3f6c379808f02ce01fc1ba89271256000c04896bf210201c4863814f17ce0e7472e804b044d048e0b4820306160aa41148acd045e2d840e286eb25864ec4413808d254a4eb42e4407f977605a4101807f05522b34091822e80ff01fc5dd8169040604843798795105e1e740ce873d159a2764a03407f80fe2eea0dec2290241064e7fb8ac32d822b1a0a3c2e7073609ec2e44131a65e08aa07dc1cb03f90376a57804b131501d631d95eb2435018600191f080a705fc099403d807a014c0a388d280bb13f48404053a95a3c5c0de80fb00c200f4020819300a60f2ca56808d09a60984027c1dd200e39e48e791f5236644ac48f83190ffa013402e80dd0e9e1c0c0e28131009e01d20decda7007901860a3803d807a52b48fc403d80f2014c1e994ad23e252b480380530796) (ReplayFast.packedGroup 6 0x8418589b1135e019c00486e5000601d41518229053e456c8578e2d20ae006c5b98c13162a034c2ba834f0b86046c38480250a6e16540fc90e30c76081c3688fe88043066c00480670006315406882e304221e7c41685e7218e053c011401f803a0aa40b382a70436006cb4e802105da007c0f48039005205e401f826700a500e615482a7003607a4150800304ca09c401c8053004600dc10a90d4803f007415482a7000640b484b80230aae1cec75c8215067d0076001801f0552059c10d801d1d9640b484b804b004652bc39d8eb90eba19ec489871b1266423a00ec01f05520a9c0b3821b2d3a0084176801b000607a400e802902f200fc309826700a659b4aaa837c80a7000c02695552276008c854403f82ce000c01f804d0446107490e802321a9013600191c90046238a01fc00323f259b433c867501e9007600f82a7003607a4154816704365a7401082a1000609941388039007e008c8fc8ee50cf6181400e8f22807f000c86a90a90cf61814866801d9da2007201cc2ed02ce000c89d921d2aaa0ec46dd91c912d205cc11295ae8053000c75b901f1f8e008e0b3821b0aea0cba010c00322b63bac82b90af069e1d64a57401f994a32e40cd81cd136226bc033800909ce2b6c99680f70b7e16f42ac86192989005e50c967d070a456c881820d2b41005618582a9054618ec01c801a801f003c09e80150306005c0148140802f0aa409e8015030601240e68007030a015c00d829907da056200ac00b039e24d400581cf001e04f4003804903ee0504af382e30f421e6c3ea8839002a0524343846b0f06061200ac2e3039e13dc003804909e206540568783030a227c23581a30d6e4e4c9a5400f827a001c00581cf09ce060c3c1813d000e13840a484d70296001c0c280490016073c09e84e7030613840a484f1032a1b8c05684d702820b8c9bc808d255e040c13f82ed004651aa005c00f027a0124007800b0306073404985cb002a050405582290331002e007800b030a04f40248093002e007c0a484e30d0e063c30f8aa710b221743f487970f9a00840ad83c500ce5b04ae581948043191c2378358802f003c0058185027a01240fb81412bce0b8c3cd88392b62001a005c00f027a012404982a902ce07dc0a095e705c61e843cd872b0ece4fb410c800b0329003e01080490126016c375804d00a600fc0308b07001e2bd42c480170bcd003e02480210126016c026805300c22c1c01f86eb001e379c00bcafb105220e441887cd09d6187cb6a83c315fe0e5c341400f80920084049805b009a014c0308b07007e07541dc800302a6059c33185bb0b822be405f800f038204cc00b8afb04f6187c09791f9053618ea030c2ad02ce086c37580490f2a1e7c41685e90bce16f42c481cb0f421e6c39587670192032c92080a70152019438a87170ec21d440f08219042e0b7c3fe403f853a2c045a982e3007d014e02683b9000633740248093026600dc8ae404d80b61bac024805300c22bcc02692c30eda4f3a030c3b900a6016c3758049054608a40a38abf03ea4272029c05b0042014c00f806104522ae2030c049265e215c57688272e42107a00fc0030cc6047c27982eb003e063a029c3b900a601241148ab7265e215c5758827254a0a8c96481f5028d014e00180490126138c03a806100a6457202dc05b009201a403782d101262c1c0e586f3273a5a94b4580a50f3616ec3b3821903ea06c202dc04900d201bc16880630772000c024806900de059c10d809300b6075437c8037054e3d2c75595ab05da3e8c4828f59009621a40a994af1f0a1d74036871b00ca0dd4074865101e9016e010806900de0b4402d406f84520b9c154849480d30084034822905522d64037807585ca0a8c00d406f957a12545a885c3010e4b1c5a5406980d2006c03a82e500dd018e58281cb00c501d600d8003160e0b7c8ae406980d20a9c5ac406f80064572034c049054e2c140e582e300c710a459d405b853a2c0401fc4ed084d008602480930092038401f8167157e012407088af1156073415b84e927e60274996802101ee20244cc93470036029c2df85bd0ab21d9c16e82a501122af430a874a807f00fc024940b04522be42e58b30807f0ee402d85df0006012409983f7284a5bd416380a31e2e01dc01f92d92102401c037945523d62034227882d01fa179c08c832280b7016c5a285cb04522bf202dc0490772177c00181cd02660fdca1296f5058e028c1a48f1700ee00fc04291f5218e156c8409007070a0c8477a404980b60aa40ec807500360b94024806902c9012602482a900b701d431d801b03b205c431080508093092c0ec807500360594170805b0c4e012409484e10625012627981d900ea01242ec806280b7076434481f10d0e04a402d808785ce047a03ac2a302ca0764171807500d301a41254075834e01d40ed85c1054605940ec82e3020d01fe332851080eb01d4151816503b20b8c0d384f126be04a437c81711ad21e6c41c81050495016e02d824a80eb0a8c0e7824b03b20594171807500b607c203ac1d902ca069c492883e80c705c402d81f10d12006c0b2892d034d01260bb805b03e2018c02486f9034e4d7c0e784eb107e21743cb9735025213cc030404980b607c43448063034e1b940b8861f0d462164422804880b7018c0b2806903aa)))) (q (q (ReplayFast.packedGroup 6 0xbb4854802b2a31003601e801502f200341ba800302ce086c00c80271d7200b48d28f2b203e012c49e800b243a045c0f6402d806e0ee40b3821b000615d40168eff204a0cc44e3825d0f4e198c91982aa805b00dc1dc817902ce086c00194af00461d7491e86630f5e1d3c40881eb04ba263c17682ab005709440b980a10105009e75c9057212e40b48328ecb006e52bc1dc88a8802f059c00191c904460974735955512ae44ec1328267002e3d9c013400b80621d7491e87af0e9e204407881eb0202002a010c2651dbd00660018019007a3ae400a82d102ce086c05c8071012e003400fd0c72102401ca57826b2b59006616880b2802b0c2c0018015141900460c88c712d06339a007c003003609fc00f84388013000c0584005800a026400191f500120e1c03840058032003c0028663006e026c0508011004229aa008c00f006e028404d801104ea05e401e80090006088405d894f1e9a220c2a4844f052d004611480050cc60aac001800f007a002400c801b02f200ac4b38259129e004422b8037014229ac4f580b68057003c00c8037000a198c11482ab0056088403e80a1019d00ae11480050cc60aac00c800f007a00240018f4d129e00440968d9d2c6229aa007c097001e00240878070801f00d400c8229001e09d4aaa400f8032369c00191f9003200ac007801b001200142c48625000d003e00480050b12198c6d3822908d20a6c00780510cce001c30f812b026a50ac016402b8032369c01a82210056001433184a9094a006413f8da7006a088c110800303aa037c073402b8036383c0b780d8804f000c90e4019801200646158019000600f4b3b40118012000c441894e801308a4008821b0012001400191eb218e47d478b805d01ba122462640098012019c00280270f2a1e6c3cf882d1072004400185e71b7e19a48f540278022001403381d7046e08d400482e31a361e7c416879b10721bac00185e90bce03cc6df8587003619a430a91670cb209d43a785e48023000c8fa84690056019c0018009004e075c62580d11a8602340089342804f0024002806705c6346c3ce879b108a20e40139553036500ae0088f4c804f1ad403f4011804e545c00c827f05020a6c002822905a2088c0fa800905d2004410c876b0eca1da4395878b0f3e346c0eb8c2701a21a242d880ca8023075411480ef00320b4423481f5011a040c0088af503ae30046138c4f01a2024c08d936f01021e3c3c984f70e7a03140a140118206001400c82d1044608840fa8663094a001403386eb06061e643c581d50012000c06f802b0c3e0ef4008402b993e4dbc6194027800a198c11480192aaa188a012c00304263a7c06e88532059008612784a480330064059401f803e52bc91e874f28ea413a00fc00310a6409a00cc01f0032008436682952ac500861108229003e006414d8021003601e411180050cc6009405e863b10e5009614d81a90a3a554494481088043088c0028663094e0d2c32f82c5005612c200cc0050cc612a40028663044208a4155801f040201f403c822300420a1c00c824d03aa5cdc701858d0ae21464142895f13e9008612e803d011a00143318279094a282c2228021001a086c00181d502a615c4165858d2b2203fc06b804f1e2d00860028663094a00f4703845703aa250c09b401f845201f41108079000a198c104854b00420aac00f85d703aa18aa010c07d0412152c29d822900f20a6c00d80050cc6000c31c82d91fd1007ea598004803b03d4100825a802f000c80f4005800a00740b38017004a0a9c01082230839001600f8469003a005c012800500060a9c00d8021006600a41bd838302ce0884021816305da05bc2fa81ff01a9007e01282a7004e007a019c01d2aaa005a00fc005007e007a013c027002e009400181791e4659b433e86770065009e00e8017004a001401c801f007e027c0b38223083a088400d800305da39ac2fa857b03fe255c1bd921100aa0e1401380431d0100fe012801d002e059c111841d003655547358957111d00e61538024802f02cc0468025000a005c1b682a9054e006c16f82e52ef200e200bc0b3002a059c01e8025000a000c33d867d0cee0a9c1508017008a006c03c887280732c1c09a815701863222014c1451c1e0e1c4474025803a001403880250052017c0ae82e302d500a658282e316b10096001915d00e2007400282d103c60094014815d0092077c0e3969a8053017c58296a1165d009600e8167284a00740108029004a01c40f182d102ce086c002803f00be2c140e583010f3620e4001803916b100fe0b3821b0006057402481c706021e6c41c816b007336fc309806a805301c40f182d1003a001401482bb070e017c05a8b048053001400e82d1069201c40f181670436000c014805f160a072c7ed838523d601cc6d3806a8053057402481af038e0c04083811d0f3a1fa49ec402584fe027c1a54021800a007e00191f51e2e4d0c1c2838700ee00f48f5401d8616001405c82a3003608a4185830f000600740109495003e09148ad826b212d00864dd85c8803f000ca4a8017007a03b200ec0150fa1001600e80090006007c7958ed31d9615742ba834f103a48f4010816704360014714952703de097417280471e0e0a2477582ed05561be432880f501b607ec4414021861601d4775401f803e) (ReplayFast.packedGroup 5 0x9ac4384013800a00c2000c0070ad2000c00280132636010c01d817d283e5d64072816f0bea062c00089692aa100064ee82250001004e00d80170026001c2b4801b02ce07a474d86630cf2013400e82ec8033001485382651f85004e00d800706ea244c0098017800a00847594013800e0dd4489801b000a044c1ba8387000a001c4898011111a006a008d50b000d00360028eeb04d6097c75740078006006c0028007061621cc03c800d000a00cc17e4007800e002e00b8036800f006c003803d002201e40054011807a000c34980051c4a05e40a28e0f2012223c01482670cd2008c7df4007803600340018693000a001c00b915b021a11947d0838700560bf2006c00504da0442003c007064a004a003c01b10760016003802d00f2009c002801b008a09ba003c30b004e001c0028044800f001c013802d007a0104002954b0017006c729814d1dd6456c7ef803906be00bc13890b100b20372003c02d0016009c016817f001a001412c81ad00f2059c168803d0082023400d8325250e146c44e8007002200646f782ab069a2184bba89a0805b00b43028005008d00b601f830b000a00b43028047aeb6009a022c5692a7500b6016803f800a006c0758026805b0014004800f06ea000c34995550059007e7e382b3202d00160138275007e0a8c0b3827704f200141ba94ad0d26086c01e809711a6054400f8070807f09d412e800304ee09e41518e9f02ce191410d874f247a10e410994af10a500e604a8eea804f009c00b8395000900de1ca800e80130024007403586ea003a019c267222100c67ef8265214900b6b3691f92d1a4724334804c805719a40114027802a059a00cd07b23da01ec13880132001005e0048015001f00140b3400d801a09d4185800b055500363c1803680170a4c13a80372a3e06e412880a1016e29aa004c0032102002c0018a0d00063c5c00a80091b4e0c9400181670436004c03540098016000c00a801902ce086c1ba8eb90012009c007800d234a3e8c00b902501265a02013c01502ce086c00c800b0012000c1ba8eff2cda009c8fc893d1d6e09fc04f837d0035009e33d82811ece006caaa9524801b000c75c81670436003c2ba94af0046003491e86631efe0c5474d8fa6801f000c85c88e3001e3f1c49e90d50502006caaa8e88801f059c00188e30446086c13f800f013e39ac854895704ce3d9c86a400d82ce086c7b280768013000c8ad8eeb00123dc2005c0150032059c10d800306ea00f475c8027001a456c7759147215e52bc00580791fbd00361ba8003002a059c10d8019007a009c0bc80370772003485c8fc7204a24f412e826521aa)) (q (ReplayFast.packedGroup 4 0x1a348674007800e3f1a005c003002200f4000825d28ea1d3c91e82a30015004600680030426000c00684390006431c00082a304ba004ca3a400f88663912006c0010546000c13f8281001a00f40b3821b1e2e000412e8005005e19143aa87350022000412e802f0c8a1d5438d874f247a52bc866800f057e3f1a006c00300020a0413f825d1d3e19143a98825001a002400291f91e563adc77294bd1e45004e3a7923d000d0036000828104ba000c13f8e9f0c8a1d5439a800500120034008d2112276407c431921c801b0024000828104ba000c13f8e9f0c8a1d4438487550e361d3c91e82a3001a003e86a9009024a4852006c01f057e002e00390cc801300041518008800f0164a574001802a002c000800700f200f400d80051b1a376400680130aba0e1c01781670046086c33180dd0072122423e834b05be31b2003c001003605e400b800700020d1c0b38179007a006c002802f00220074007802103d2006401281128033006400d40258436037401192db0cc60d2a010d6b90c750076002838702250046002888c8003000c0008213000e0044000801d12260dd4021890b0006006c75a8167087207a4b3b88530046088c331897927aa38ec83392fe803b000c00d80051b1a3764006838702ce086c01280c102723ef2009c0050026) (q (ReplayFast.packedGroup 2 0x160008003000a0034008800b000e01e4795803d00020974002855d1dca3c8c793800f1d6d001e0088079001a001400080110016001c01e82a3000609748699211242e407c0258139086600d40af400b868e05ec1434007802201e4001800104ba51d43aa871b0e6a1d3c91e82a300160e1c00381390d3a) (ReplayFast.packedGroup 0 0x190810002001400482a3006d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34022 : (runProg 6 (evenMask 217) (s34022,get4 s34022 0) p34022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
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
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h54 h76 h78 h84 h86 h88 h92 h104 h106 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R (R Z7153 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z1064,(R (R Z4670 u106 106) u126 126),Z7836,Z1064⟩,⟨Z2096,Z5598,Z2096,Z2096⟩,⟨(R u113 Z2943 113),Z6406,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,(R (R (R (R Z7276 u40 40) u54 54) u82 82) u104 104),(R u65 Z232 65)⟩,⟨(R u92 Z1327 92),Z4865,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2254,Z5745,Z2254,Z2254⟩,⟨Z3124,(R (R Z6649 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z475,Z4356,Z7485,Z475⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5008 u76 76),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5841 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u126 126),(R Z6847 u68 68),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u78 Z718 78),Z4524,(R (R Z7748 u40 40) u104 104),(R u78 Z718 78)⟩,⟨Z1832,(R Z5490 u106 106),Z1832,Z1832⟩,⟨(R (R Z2645 u83 83) u116 116),Z6082,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3569,Z7000,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R Z7171 u116 116),(R u65 Z30 65)⟩,⟨(R u88 Z1158 88),(R Z4718 u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2140,Z5639,Z2140,Z2140⟩,⟨Z2978,(R (R Z6507 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z291 78),Z4044,(R (R (R Z7300 u40 40) u83 83) u104 104),(R u78 Z291 78)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z4888 u106 106) u126 126),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5770 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3198 u54 54),(R (R Z6714 u68 68) u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z530 15),Z4400,Z7604,(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5025 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2502 u104 104),(R Z5859 u126 126),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3380,(R (R Z6875 u68 68) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z738 15),(R Z4562 u106 106),(R Z7764 u54 54),(R u15 Z738 15)⟩,⟨Z1893,Z5534,Z1893,Z1893⟩,⟨(R u113 Z2738 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,Z7033,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7218 u82 82),(R u65 Z68 65)⟩,⟨Z1236,(R Z4746 u76 76),Z1236,Z1236⟩,⟨Z2156,(R (R Z5692 u106 106) u126 126),Z2156,Z2156⟩,⟨(R (R Z3017 u106 106) u126 126),Z6552,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨Z349,(R Z4086 u76 76),(R (R (R Z7378 u40 40) u83 83) u104 104),Z349⟩,⟨Z1482,(R Z4968 u76 76),Z1482,Z1482⟩,⟨Z2326,(R Z5788 u126 126),Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z589 u28 28),Z4440,Z7692,(R Z589 u28 28)⟩,⟨(R Z1760 u106 106),(R Z5044 u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2529 113),(R Z5970 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3439,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z757 79),(R Z4596 u106 106),Z7793,(R u79 Z757 79)⟩,⟨Z1942,Z5551,Z1942,Z1942⟩,⟨(R u63 Z2814 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,(R Z7058 u83 83),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,(R Z7253 u82 82),(R Z162 u20 20)⟩,⟨Z1294,Z4821,Z1294,Z1294⟩,⟨Z2237,Z5721,Z2237,Z2237⟩,⟨Z3068,(R (R Z6630 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),Z4318,(R Z7441 u116 116),(R u1 Z424 1)⟩,⟨Z1513,(R Z4989 u76 76),Z1513,Z1513⟩,⟨Z2354,(R Z5815 u126 126),Z2354,Z2354⟩,⟨Z3264,(R Z6813 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u78 Z702 78),Z4482,Z7719,(R u78 Z702 78)⟩,⟨Z1799,Z5427,Z1799,Z1799⟩,⟨(R u49 Z2550 49),(R Z6036 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z6942,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4638,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1975,(R Z5569 u106 106),Z1975,Z1975⟩,⟨Z2855,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2855,Z2855⟩,⟨Z3706,Z7122,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R Z7157 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),Z4680,(R (R Z7840 u54 54) u116 116),(R Z1074 u86 86)⟩,⟨Z2108,(R Z5607 u126 126),Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z6420,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4009,(R Z7282 u82 82),(R u65 Z239 65)⟩,⟨Z1341,Z4871,Z1341,Z1341⟩,⟨Z2258,(R Z5749 u126 126),Z2258,Z2258⟩,⟨(R u63 Z3128 63),Z6656,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z483,Z4364,(R (R Z7581 u40 40) u104 104),Z483⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5012 u76 76),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5845 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z6855 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z722 78),Z4532,(R (R (R Z7752 u40 40) u54 54) u104 104),(R u78 Z722 78)⟩,⟨(R Z1840 u40 40),Z5510,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2664,(R Z6092 u116 116),Z2664,Z2664⟩,⟨Z3579,(R Z7014 u54 54),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3827,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z35⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4726 u126 126),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2144,Z5654,Z2144,Z2144⟩,⟨Z2986,Z6520,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z305 15),(R Z4048 u126 126),(R (R Z7330 u54 54) u83 83),(R u15 Z305 15)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z4900 u126 126),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5774,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3202 u54 54),(R (R Z6728 u68 68) u116 116),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z555 79),Z4406,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u79 Z555 79)⟩,⟨Z1729,(R (R Z5029 u76 76) u106 106),Z1729,Z1729⟩,⟨(R u49 Z2509 49),(R Z5868 u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z6880 u68 68),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z743 79),Z4574,(R (R Z7769 u40 40) u104 104),(R u79 Z743 79)⟩,⟨Z1900,Z5538,Z1900,Z1900⟩,⟨(R u113 Z2745 113),Z6155,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R Z7040 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R (R Z7224 u82 82) u116 116),(R u1 Z89 1)⟩,⟨Z1260,(R (R Z4750 u76 76) u126 126),Z1260,Z1260⟩,⟨Z2211,Z5708,Z2211,Z2211⟩,⟨(R u63 Z3025 63),(R Z6564 u54 54),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4098 u76 76),(R (R (R Z7382 u40 40) u83 83) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1495,(R (R Z4972 u76 76) u106 106),Z1495,Z1495⟩,⟨Z2338,(R Z5797 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4452,Z7696,(R u15 Z631 15)⟩,⟨Z1765,(R Z5048 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R Z5998 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,(R (R Z6914 u82 82) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z765 15),Z4610,(R (R Z7798 u40 40) u104 104),(R u15 Z765 15)⟩,⟨Z1956,Z5556,Z1956,Z1956⟩,⟨(R u63 Z2823 63),(R Z6216 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3670,(R Z7067 u83 83),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3885,(R (R (R Z7258 u40 40) u82 82) u104 104),(R Z167 u20 20)⟩,⟨Z1298,(R Z4825 u126 126),Z1298,Z1298⟩,⟨Z2242,(R Z5725 u106 106),Z2242,Z2242⟩,⟨Z3085,(R (R Z6635 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R Z7451 u54 54),(R u65 Z440 65)⟩,⟨(R u78 Z1532 78),(R (R Z4995 u76 76) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2362,(R Z5820 u106 106),Z2362,Z2362⟩,⟨(R u63 Z3268 63),(R Z6829 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u78 Z706 78),Z4494,Z7726,(R u78 Z706 78)⟩,⟨Z1809,(R Z5436 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2575 113),Z6052,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3531,Z6982,Z3531,Z3531⟩⟩,⟨⟨(R u22 Z882 22),(R Z4648 u126 126),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u22 Z882 22)⟩,⟨Z1993,Z5574,Z1993,Z1993⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6276 u83 83),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,⟨Z3719,(R Z7126 u54 54),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7161 u54 54),(R u65 Z22 65)⟩,⟨(R u22 Z1084 22),Z4696,(R (R Z7846 u54 54) u116 116),(R u22 Z1084 22)⟩,⟨(R Z2130 u106 106),Z5614,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,Z6432,Z2961,Z2961⟩⟩,⟨⟨(R u22 Z259 22),Z4018,(R Z7286 u82 82),(R u22 Z259 22)⟩,⟨(R Z1366 u28 28),Z4878,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2262,Z5757,Z2262,Z2262⟩,⟨(R u127 Z3163 127),Z6672,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4374,(R Z7586 u54 54),(R u78 Z502 78)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5017 u76 76),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R Z2476 u40 40),(R (R Z5849 u106 106) u126 126),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3327,(R (R (R Z6864 u40 40) u68 68) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4540,(R Z7756 u116 116),(R u15 Z728 15)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5521,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R Z2672 u20 20),Z6100,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3594,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R Z7192 u82 82),(R u1 Z39 1)⟩,⟨(R u88 Z1217 88),(R Z4737 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2148,(R Z5662 u126 126),Z2148,Z2148⟩,⟨Z2991,Z6540,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z328 79),(R Z4064 u76 76),(R Z7352 u83 83),(R u79 Z328 79)⟩,⟨Z1464,(R Z4956 u76 76),Z1464,Z1464⟩,⟨Z2303,(R Z5778 u126 126),Z2303,Z2303⟩,⟨(R u63 Z3235 63),(R Z6738 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z567,(R Z4418 u126 126),Z7622,Z567⟩,⟨Z1735,(R (R Z5035 u76 76) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2516 49),(R Z5890 u83 83),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3413,(R Z6884 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z747 79),Z4583,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u79 Z747 79)⟩,⟨Z1919,Z5542,Z1919,Z1919⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6176 u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3641,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R Z7243 u82 82),(R u1 Z104 1)⟩,⟨Z1273,Z4813,Z1273,Z1273⟩,⟨Z2218,Z5713,Z2218,Z2218⟩,⟨(R u127 Z3049 127),(R (R Z6576 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4108 u76 76),(R Z7394 u83 83),(R u88 Z382 88)⟩,⟨Z1500,(R Z4977 u76 76),Z1500,Z1500⟩,⟨Z2344,(R (R Z5801 u106 106) u126 126),Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R (R Z6774 u68 68) u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4464,(R Z7710 u54 54),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1783,(R Z5052 u76 76),Z1783,Z1783⟩,⟨(R u113 Z2537 113),(R Z6012 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z6921 u83 83),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4620 u126 126),(R (R Z7802 u40 40) u104 104),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1967,Z5560,Z1967,Z1967⟩,⟨(R u127 Z2837 127),(R Z6230 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3682,Z7097,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3946 u106 106),(R Z7264 u82 82),(R u1 Z201 1)⟩,⟨Z1308,Z4849,Z1308,Z1308⟩,⟨Z2246,(R Z5734 u106 106),Z2246,Z2246⟩,⟨(R Z3094 u28 28),(R (R (R Z6641 u40 40) u104 104) u116 116),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u65 Z449 65),Z4338,(R (R Z7469 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5000 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2376,Z5829,Z2376,Z2376⟩,⟨(R u63 Z3272 63),(R (R Z6837 u54 54) u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u78 Z710 78),Z4506,(R Z7731 u116 116),(R u78 Z710 78)⟩,⟨Z1815,(R Z5466 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2596 49),Z6064,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3539,(R Z6990 u54 54),Z3539,Z3539⟩⟩,⟨⟨(R Z940 u20 20),(R Z4656 u106 106),(R (R (R Z7828 u40 40) u54 54) u104 104),(R Z940 u20 20)⟩,⟨Z2019,(R Z5580 u126 126),Z2019,Z2019⟩,⟨(R u88 Z2900 88),Z6306,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3725,Z7132,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,Z7166,(R u65 Z26 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),Z4710,(R Z7850 u116 116),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨Z2135,(R Z5633 u106 106),Z2135,Z2135⟩,⟨Z2971,Z6496,Z2971,Z2971⟩⟩,⟨⟨Z277,Z4032,(R (R Z7291 u82 82) u116 116),Z277⟩,⟨(R u92 Z1421 92),(R Z4883 u106 106),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2274,(R Z5761 u106 106),Z2274,Z2274⟩,⟨(R Z3175 u126 126),Z6688,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z517 15),Z4383,(R Z7595 u54 54),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5021 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2492,Z5853,Z2492,Z2492⟩,⟨Z3355,(R (R (R Z6868 u40 40) u68 68) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z733 15),Z4548,(R Z7760 u116 116),(R u15 Z733 15)⟩,⟨Z1873,Z5530,Z1873,Z1873⟩,⟨(R u113 Z2727 113),Z6120,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7026,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R (R Z7199 u82 82) u116 116),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4742 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2152,(R Z5673 u106 106),Z2152,Z2152⟩,⟨(R Z3013 u126 126),Z6548,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4076 u76 76),(R (R Z7360 u54 54) u83 83),(R u79 Z341 79)⟩,⟨Z1478,(R Z4962 u76 76),Z1478,Z1478⟩,⟨Z2314,Z5784,Z2314,Z2314⟩,⟨(R u63 Z3239 63),(R Z6747 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z580,Z4426,Z7629,Z580⟩,⟨Z1751,(R (R Z5039 u76 76) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2525 113),(R Z5960 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,Z6900,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z751 79),(R Z4588 u126 126),Z7786,(R u79 Z751 79)⟩,⟨Z1924,Z5546,Z1924,Z1924⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6194 u82 82),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3647,(R (R Z7050 u82 82) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,Z3876,(R Z7247 u82 82),Z146⟩,⟨Z1286,Z4817,Z1286,Z1286⟩,⟨Z2225,Z5717,Z2225,Z2225⟩,⟨(R u127 Z3057 127),(R (R Z6604 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4118 u76 76) u126 126),(R (R Z7416 u40 40) u104 104),(R u1 Z408 1)⟩,⟨(R u22 Z1505 22),(R Z4982 u76 76),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2349,Z5809,Z2349,Z2349⟩,⟨(R u127 Z3259 127),(R (R Z6791 u54 54) u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4472,(R (R Z7714 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1789,(R (R Z5056 u76 76) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2543 49),(R (R Z6024 u54 54) u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R (R Z6930 u54 54) u83 83),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z794 79),Z4630,Z7814,(R u79 Z794 79)⟩,⟨(R Z1971 u104 104),(R Z5565 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6252 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R Z7104 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3976 u76 76),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z221 65)⟩,⟨(R u92 Z1318 92),Z4857,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2250,Z5739,Z2250,Z2250⟩,⟨(R u92 Z3110 92),(R (R (R Z6645 u40 40) u54 54) u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z459,Z4348,(R (R Z7473 u40 40) u104 104),Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5004 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5834 u126 126),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3296 127),(R Z6842 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u78 Z714 78),Z4516,Z7736,(R u78 Z714 78)⟩,⟨Z1822,(R Z5481 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2609 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3555,Z6996,Z3555,Z3555⟩⟩,⟨⟨(R u22 Z1027 22),(R Z4662 u106 106),(R (R (R Z7832 u40 40) u54 54) u104 104),(R u22 Z1027 22)⟩,⟨(R Z2028 u104 104),Z5584,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3735,Z7136,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R (R Z7154 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R Z1070 u86 86),(R (R Z4672 u106 106) u126 126),(R Z7837 u116 116),(R Z1070 u86 86)⟩,⟨Z2104,Z5599,Z2104,Z2104⟩,⟨(R u113 Z2946 113),Z6408,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4002,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z233 65)⟩,⟨(R u92 Z1330 92),Z4866,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2255,(R Z5746 u126 126),Z2255,Z2255⟩,⟨(R u63 Z3125 63),(R (R Z6650 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z480 u14 14),Z4358,(R (R Z7486 u54 54) u116 116),(R Z480 u14 14)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5009 u76 76),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5842 u106 106) u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z719 78),(R Z4526 u106 106),(R (R Z7749 u40 40) u104 104),(R u78 Z719 78)⟩,⟨Z1833,(R Z5491 u106 106),Z1833,Z1833⟩,⟨Z2652,Z6084,Z2652,Z2652⟩,⟨Z3572,(R (R Z7002 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z7172 u54 54),(R u65 Z31 65)⟩,⟨(R u88 Z1159 88),(R Z4720 u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2141,(R Z5649 u126 126),Z2141,Z2141⟩,⟨Z2979,(R (R Z6508 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z296 u86 86),(R Z4045 u126 126),(R (R Z7305 u54 54) u83 83),(R Z296 u86 86)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z4892,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5771 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3199 u54 54),(R Z6721 u68 68),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),Z4402,(R (R Z7612 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5026 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2503,Z5860,Z2503,Z2503⟩,⟨Z3392,(R (R Z6876 u54 54) u68 68),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z739 15),(R Z4564 u106 106),Z7765,(R u15 Z739 15)⟩,⟨Z1896,(R Z5535 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2739 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R (R Z7034 u54 54) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u65 Z70 65)⟩,⟨Z1238,(R Z4747 u76 76),Z1238,Z1238⟩,⟨Z2160,Z5698,Z2160,Z2160⟩,⟨Z3018,Z6554,Z3018,Z3018⟩⟩,⟨⟨Z353,(R Z4088 u76 76),(R (R (R Z7379 u40 40) u83 83) u104 104),Z353⟩,⟨Z1490,(R Z4969 u76 76),Z1490,Z1490⟩,⟨Z2327,(R Z5789 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z590 u28 28),(R Z4442 u106 106),Z7693,(R Z590 u28 28)⟩,⟨Z1761,(R Z5045 u76 76),Z1761,Z1761⟩,⟨(R u113 Z2530 113),(R Z5980 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3445,(R Z6911 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z758,Z4600,(R (R Z7794 u54 54) u116 116),Z758⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5552 u106 106),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u63 Z2815 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3882,(R (R Z7254 u82 82) u116 116),(R Z164 u20 20)⟩,⟨Z1295,Z4822,Z1295,Z1295⟩,⟨Z2238,Z5722,Z2238,Z2238⟩,⟨Z3071,(R (R Z6631 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4320,(R Z7442 u54 54),(R u1 Z426 1)⟩,⟨(R u22 Z1515 22),(R Z4991 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2356,(R Z5816 u126 126),Z2356,Z2356⟩,⟨(R u63 Z3265 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u78 Z703 78),Z4484,Z7722,(R u78 Z703 78)⟩,⟨Z1800,Z5428,Z1800,Z1800⟩,⟨(R u49 Z2551 49),(R Z6040 u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,(R Z6943 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4640,(R (R (R Z7821 u40 40) u54 54) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1976 u104 104),(R Z5570 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2859,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2859,Z2859⟩,⟨Z3713,Z7123,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7158,(R u65 Z19 65)⟩,⟨Z1075,Z4688,(R Z7841 u116 116),Z1075⟩,⟨Z2121,Z5608,Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z4011,(R Z7283 u82 82),Z244⟩,⟨Z1355,Z4872,Z1355,Z1355⟩,⟨Z2259,(R Z5751 u126 126),Z2259,Z2259⟩,⟨(R u63 Z3139 63),Z6658,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4366 u126 126),Z7583,(R Z484 u14 14)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R Z5014 u76 76) u106 106),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5846 u106 106) u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z723 78),Z4534,(R (R Z7753 u40 40) u104 104),(R u78 Z723 78)⟩,⟨Z1846,(R Z5514 u106 106),Z1846,Z1846⟩,⟨(R Z2669 u20 20),(R Z6094 u54 54),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3589,(R (R Z7016 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R (R Z7183 u82 82) u83 83),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4728 u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2145,(R Z5656 u106 106),Z2145,Z2145⟩,⟨Z2988,(R Z6522 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z308 15),(R Z4061 u76 76),(R Z7343 u83 83),(R u15 Z308 15)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z4901,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2295,Z5775,Z2295,Z2295⟩,⟨(R Z3203 u54 54),(R (R Z6729 u54 54) u68 68),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z556 79),Z4407,(R (R (R Z7616 u40 40) u54 54) u104 104),(R u79 Z556 79)⟩,⟨Z1730,(R Z5032 u76 76),Z1730,Z1730⟩,⟨(R u49 Z2511 49),Z5869,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,(R (R (R Z6881 u54 54) u68 68) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),Z4576,(R (R Z7776 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1901,Z5539,Z1901,Z1901⟩,⟨Z2782,Z6166,Z2782,Z2782⟩,⟨Z3635,(R Z7042 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R Z7226 u82 82),(R u1 Z91 1)⟩,⟨Z1262,Z4799,Z1262,Z1262⟩,⟨Z2212,Z5709,Z2212,Z2212⟩,⟨(R u63 Z3031 63),Z6566,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4100 u76 76),(R Z7387 u83 83),(R (R Z377 u24 24) u40 40)⟩,⟨Z1496,(R Z4973 u76 76),Z1496,Z1496⟩,⟨Z2340,(R Z5798 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R (R (R Z6762 u54 54) u68 68) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4454,(R (R Z7698 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1770,(R Z5049 u76 76),Z1770,Z1770⟩,⟨(R u113 Z2534 113),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R (R Z6915 u54 54) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),Z4612,(R (R Z7799 u40 40) u104 104),(R u15 Z766 15)⟩,⟨Z1957,Z5557,Z1957,Z1957⟩,⟨(R u63 Z2824 63),(R Z6220 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3674,(R (R Z7075 u40 40) u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z194,Z3886,(R Z7260 u82 82),Z194⟩,⟨Z1305,(R Z4831 u106 106),Z1305,Z1305⟩,⟨Z2243,(R Z5731 u126 126),Z2243,Z2243⟩,⟨Z3088,(R (R Z6636 u40 40) u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z441 65),Z4332,Z7452,(R u65 Z441 65)⟩,⟨(R u78 Z1538 78),(R Z4997 u76 76),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2365,(R Z5821 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3269 63),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u78 Z707 78),Z4498,(R Z7728 u54 54),(R u78 Z707 78)⟩,⟨Z1812,Z5455,Z1812,Z1812⟩,⟨(R (R Z2593 u82 82) u116 116),Z6058,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3533,(R (R Z6985 u40 40) u104 104),Z3533,Z3533⟩⟩,⟨⟨(R Z888 u20 20),(R Z4652 u106 106),(R (R (R Z7825 u40 40) u54 54) u104 104),(R Z888 u20 20)⟩,⟨(R Z1999 u40 40),(R Z5576 u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6280 u83 83),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3721,Z7127,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7162,(R u65 Z23 65)⟩,⟨(R u22 Z1093 22),Z4704,(R Z7847 u116 116),(R u22 Z1093 22)⟩,⟨(R Z2131 u106 106),Z5615,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,Z6436,Z2965,Z2965⟩⟩,⟨⟨(R u22 Z263 22),(R Z4022 u106 106),(R (R Z7288 u54 54) u82 82),(R u22 Z263 22)⟩,⟨(R u92 Z1370 92),Z4879,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2263,Z5758,Z2263,Z2263⟩,⟨(R u127 Z3164 127),Z6674,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4378,Z7587,(R (R Z509 u76 76) u106 106)⟩,⟨Z1659,(R Z5018 u76 76),Z1659,Z1659⟩,⟨Z2477,(R Z5850 u106 106),Z2477,Z2477⟩,⟨Z3328,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),Z4542,(R Z7757 u54 54),(R u15 Z730 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5522,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R Z2673 u20 20),(R Z6102 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3595,(R (R (R Z7020 u40 40) u54 54) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z40 1)⟩,⟨(R u88 Z1218 88),(R Z4739 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2149,(R Z5665 u106 106),Z2149,Z2149⟩,⟨Z2995,(R (R Z6542 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z331 79),(R Z4066 u76 76),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u79 Z331 79)⟩,⟨Z1469,(R Z4957 u76 76),Z1469,Z1469⟩,⟨Z2304,Z5779,Z2304,Z2304⟩,⟨(R u63 Z3236 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z569,(R Z4420 u126 126),(R Z7624 u116 116),Z569⟩,⟨Z1736,(R (R Z5036 u76 76) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2517 49),(R (R Z5926 u40 40) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3417,Z6891,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),Z4584,(R (R (R Z7780 u40 40) u54 54) u104 104),(R u79 Z748 79)⟩,⟨Z1920,Z5543,Z1920,Z1920⟩,⟨(R Z2802 u86 86),(R Z6184 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3642,(R Z7047 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R Z7244 u82 82),(R u65 Z127 65)⟩,⟨Z1282,Z4814,Z1282,Z1282⟩,⟨Z2219,Z5714,Z2219,Z2219⟩,⟨(R u127 Z3050 127),Z6600,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4110 u76 76),(R (R (R Z7395 u54 54) u83 83) u116 116),(R u88 Z393 88)⟩,⟨Z1501,(R (R Z4978 u76 76) u126 126),Z1501,Z1501⟩,⟨Z2345,Z5805,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R (R (R Z6777 u54 54) u68 68) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4466 u126 126),Z7711,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1786,(R (R Z5053 u76 76) u126 126),Z1786,Z1786⟩,⟨(R u113 Z2538 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z6922 u83 83),Z3493,Z3493⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4622 u106 106),Z7807,(R u79 (R u78 Z787 78) 79)⟩,⟨Z1968,Z5562,Z1968,Z1968⟩,⟨(R u127 Z2840 127),(R Z6232 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,Z7098,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3959,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z207 1)⟩,⟨(R Z1311 u28 28),Z4850,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2247,(R Z5735 u106 106),Z2247,Z2247⟩,⟨(R Z3096 u28 28),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u65 Z450 65),Z4340,(R (R Z7470 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5001 u76 76) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u78 Z2378 78),(R Z5831 u126 126),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u63 Z3273 63),(R Z6838 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z711 78),Z4508,(R Z7732 u54 54),(R u78 Z711 78)⟩,⟨Z1817,Z5471,Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6070,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z6991,Z3540,Z3540⟩⟩,⟨⟨(R Z941 u20 20),(R Z4658 u106 106),(R (R Z7829 u40 40) u104 104),(R Z941 u20 20)⟩,⟨(R Z2024 u104 104),Z5581,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6310,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3726,Z7133,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R Z7167 u116 116),(R u65 Z27 65)⟩,⟨Z1129,Z4712,(R Z7851 u54 54),Z1129⟩,⟨Z2137,(R Z5634 u106 106),Z2137,Z2137⟩,⟨Z2972,Z6499,Z2972,Z2972⟩⟩,⟨⟨(R u78 Z282 78),Z4034,(R (R Z7292 u54 54) u82 82),(R u78 Z282 78)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z4884 u106 106),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2276,(R Z5767 u126 126),Z2276,Z2276⟩,⟨Z3183,Z6698,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z518 15),Z4384,Z7596,(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5022 u76 76) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2493,(R Z5856 u126 126),Z2493,Z2493⟩,⟨Z3357,(R Z6869 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),(R Z4550 u126 126),(R Z7761 u54 54),(R u15 Z734 15)⟩,⟨Z1885,(R Z5531 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2731 113),Z6128,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R Z7028 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R Z7201 u82 82),(R u1 Z44 1)⟩,⟨(R u88 Z1228 88),(R Z4743 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2153,(R Z5688 u106 106),Z2153,Z2153⟩,⟨(R (R Z3014 u106 106) u126 126),Z6549,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4078 u76 76),(R Z7361 u83 83),(R u79 Z343 79)⟩,⟨Z1479,(R Z4963 u76 76),Z1479,Z1479⟩,⟨Z2316,(R Z5785 u126 126),Z2316,Z2316⟩,⟨(R u63 Z3241 63),(R (R Z6751 u68 68) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z583,Z4428,(R (R Z7630 u54 54) u116 116),Z583⟩,⟨Z1754,(R (R Z5040 u76 76) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2526 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,(R (R Z6901 u82 82) u83 83),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z752 79),Z4592,(R Z7788 u116 116),(R u79 Z752 79)⟩,⟨Z1929,Z5547,Z1929,Z1929⟩,⟨Z2806,(R Z6196 u82 82),Z2806,Z2806⟩,⟨Z3649,(R (R Z7051 u54 54) u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z152,Z3877,(R (R (R Z7250 u40 40) u82 82) u104 104),Z152⟩,⟨Z1287,Z4818,Z1287,Z1287⟩,⟨Z2229,(R Z5718 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6608,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4120 u76 76) u126 126),Z7434,(R u1 Z411 1)⟩,⟨Z1507,(R (R Z4984 u76 76) u106 106),Z1507,Z1507⟩,⟨Z2350,(R Z5810 u126 126),Z2350,Z2350⟩,⟨(R u127 Z3260 127),(R Z6792 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4476,(R (R (R Z7715 u40 40) u104 104) u116 116),(R u79 Z658 79)⟩,⟨Z1796,Z5420,Z1796,Z1796⟩,⟨(R u49 Z2544 49),(R Z6026 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,Z6936,Z3500,Z3500⟩⟩,⟨⟨Z811,Z4632,(R (R Z7815 u54 54) u116 116),Z811⟩,⟨(R Z1972 u104 104),(R Z5566 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6256 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,Z7106,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3990,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z1321,(R Z4858 u126 126),Z1321,Z1321⟩,⟨Z2251,Z5741,Z2251,Z2251⟩,⟨(R u92 Z3113 92),(R (R (R Z6646 u40 40) u54 54) u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z462,Z4350,Z7475,Z462⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5005 u76 76) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2401,(R Z5838 u106 106),Z2401,Z2401⟩,⟨(R u127 Z3298 127),(R Z6843 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4519,(R Z7739 u54 54),(R u78 Z715 78)⟩,⟨Z1826,Z5484,Z1826,Z1826⟩,⟨(R u49 Z2610 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,Z6997,Z3561,Z3561⟩⟩,⟨⟨(R u22 Z1031 22),(R Z4663 u106 106),Z7833,(R u22 Z1031 22)⟩,⟨Z2029,(R Z5585 u126 126),Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3737,Z7144,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R (R (R Z7155 u40 40) u104 104) u116 116),(R u1 Z6 1)⟩,⟨(R Z1071 u86 86),Z4676,(R Z7838 u54 54),(R Z1071 u86 86)⟩,⟨Z2105,(R Z5601 u106 106),Z2105,Z2105⟩,⟨(R u113 Z2947 113),Z6410,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4006,(R Z7278 u82 82),(R u65 Z237 65)⟩,⟨Z1333,(R Z4867 u126 126),Z1333,Z1333⟩,⟨Z2256,Z5747,Z2256,Z2256⟩,⟨(R u63 Z3126 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z481 u14 14),Z4360,(R Z7487 u116 116),(R Z481 u14 14)⟩,⟨(R Z1629 u28 28),(R Z5010 u76 76),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z6851 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z720 78),(R Z4528 u106 106),(R (R Z7750 u40 40) u104 104),(R u78 Z720 78)⟩,⟨Z1834,(R Z5492 u106 106),Z1834,Z1834⟩,⟨Z2655,Z6088,Z2655,Z2655⟩,⟨Z3575,(R Z7007 u54 54),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7173 u82 82) u83 83),(R u65 Z32 65)⟩,⟨(R u88 Z1165 88),Z4722,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2142,(R Z5651 u126 126),Z2142,Z2142⟩,⟨Z2981,Z6512,Z2981,Z2981⟩⟩,⟨⟨Z300,(R Z4046 u126 126),(R Z7321 u83 83),Z300⟩,⟨(R u92 Z1433 92),Z4894,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5772 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3200,(R (R (R Z6724 u40 40) u68 68) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),Z4404,(R (R Z7613 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1712,(R Z5027 u76 76),Z1712,Z1712⟩,⟨(R Z2504 u104 104),(R Z5862 u126 126),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3393,(R Z6877 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z741 15),Z4568,(R (R Z7766 u54 54) u116 116),(R u15 Z741 15)⟩,⟨Z1897,Z5536,Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6150,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R Z7035 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3860,(R Z7222 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1239,(R Z4748 u76 76),Z1239,Z1239⟩,⟨Z2189,(R Z5701 u126 126),Z2189,Z2189⟩,⟨(R u63 Z3023 63),Z6556,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z354,(R Z4092 u76 76),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z354⟩,⟨Z1491,(R Z4970 u76 76),Z1491,Z1491⟩,⟨Z2329,(R Z5795 u126 126),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R (R Z6759 u68 68) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4444 u106 106),(R Z7694 u116 116),(R Z591 u28 28)⟩,⟨(R Z1762 u106 106),(R (R Z5046 u76 76) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2531 113),(R Z5988 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z6912 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),Z4604,(R Z7795 u116 116),(R u15 Z763 15)⟩,⟨(R (R Z1950 u40 40) u54 54),Z5554,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u63 Z2820 63),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3665,(R Z7062 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3883,(R (R Z7255 u54 54) u82 82),(R Z165 u20 20)⟩,⟨Z1296,Z4823,Z1296,Z1296⟩,⟨Z2240,Z5723,Z2240,Z2240⟩,⟨Z3073,(R (R Z6632 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),Z4322,Z7443,(R u65 Z434 65)⟩,⟨(R u22 Z1518 22),(R Z4992 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2359,(R Z5818 u106 106),Z2359,Z2359⟩,⟨(R u63 Z3266 63),(R (R Z6816 u54 54) u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4486 u106 106),(R Z7724 u116 116),(R u78 Z704 78)⟩,⟨Z1801,Z5429,Z1801,Z1801⟩,⟨(R u113 Z2572 113),Z6042,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3527,Z6945,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4644,(R (R Z7822 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R (R Z5571 u106 106) u126 126),Z1977,Z1977⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z6268 u40 40) u83 83) u104 104),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3716,Z7124,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7159,(R u65 Z20 65)⟩,⟨(R u22 Z1081 22),(R Z4692 u126 126),(R Z7842 u54 54),(R u22 Z1081 22)⟩,⟨Z2122,(R Z5610 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z4012,(R (R Z7284 u82 82) u116 116),Z247⟩,⟨Z1361,Z4874,Z1361,Z1361⟩,⟨Z2260,(R Z5752 u126 126),Z2260,Z2260⟩,⟨(R u63 Z3140 63),Z6660,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4368 u126 126),Z7584,(R Z485 u14 14)⟩,⟨(R u92 Z1645 92),(R Z5015 u76 76),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2454,(R Z5847 u106 106),Z2454,Z2454⟩,⟨Z3324,(R Z6858 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z4536,Z7754,(R u15 Z726 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5517,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2670 u20 20),(R Z6096 u54 54),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3591,(R (R Z7017 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R (R (R Z7186 u54 54) u82 82) u83 83),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4730 u126 126),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2146,Z5659,Z2146,Z2146⟩,⟨Z2989,(R Z6525 u54 54),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z309 15),(R Z4062 u76 76),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u15 Z309 15)⟩,⟨Z1447,(R Z4902 u126 126),Z1447,Z1447⟩,⟨Z2300,Z5776,Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4408,(R (R Z7617 u40 40) u104 104),(R u79 Z557 79)⟩,⟨Z1733,(R Z5033 u76 76),Z1733,Z1733⟩,⟨(R u49 Z2514 49),(R Z5871 u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,(R (R Z6882 u68 68) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z745 79),Z4580,(R (R Z7777 u40 40) u104 104),(R u79 Z745 79)⟩,⟨Z1905,Z5540,Z1905,Z1905⟩,⟨Z2791,Z6168,Z2791,Z2791⟩,⟨Z3637,(R Z7043 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R Z7238 u82 82),(R u1 Z92 1)⟩,⟨Z1267,(R Z4806 u106 106),Z1267,Z1267⟩,⟨Z2214,(R Z5710 u106 106),Z2214,Z2214⟩,⟨(R u63 Z3037 63),Z6568,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4104 u76 76),(R (R Z7390 u54 54) u83 83),(R (R Z378 u24 24) u40 40)⟩,⟨Z1497,(R Z4975 u76 76),Z1497,Z1497⟩,⟨Z2342,(R Z5799 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z643 u14 14),Z4456,(R Z7703 u54 54),(R Z643 u14 14)⟩,⟨Z1771,(R (R Z5050 u76 76) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2535 113),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R Z6916 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z767 15),Z4616,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u15 Z767 15)⟩,⟨Z1958,(R Z5558 u126 126),Z1958,Z1958⟩,⟨(R u63 Z2826 63),(R (R Z6222 u82 82) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3677,(R Z7080 u54 54),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3915,(R (R Z7262 u82 82) u116 116),(R u1 Z199 1)⟩,⟨Z1306,(R Z4837 u126 126),Z1306,Z1306⟩,⟨Z2244,(R Z5732 u106 106),Z2244,Z2244⟩,⟨Z3092,(R (R Z6639 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),Z4334,(R Z7459 u54 54),(R u65 Z446 65)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z4998 u76 76),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R Z2370 u14 14),(R (R Z5822 u106 106) u126 126),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R u63 Z3270 63),(R Z6834 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u78 Z708 78),Z4500,Z7729,(R u78 Z708 78)⟩,⟨Z1813,(R Z5457 u106 106),Z1813,Z1813⟩,⟨Z2594,Z6060,Z2594,Z2594⟩,⟨Z3536,Z6988,Z3536,Z3536⟩⟩,⟨⟨(R Z938 u20 20),(R Z4653 u106 106),(R (R Z7826 u40 40) u104 104),(R Z938 u20 20)⟩,⟨(R Z2001 u40 40),Z5577,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z6288 u54 54) u83 83),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,⟨Z3722,(R (R Z7130 u40 40) u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,Z7163,(R u65 Z24 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u54 54),(R Z4706 u126 126),(R Z7848 u54 54),(R (R (R u22 Z1098 22) u24 24) u54 54)⟩,⟨(R Z2133 u106 106),(R Z5616 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,(R Z6444 u54 54),Z2966,Z2966⟩⟩,⟨⟨(R Z269 u14 14),(R Z4024 u106 106),(R Z7289 u82 82),(R Z269 u14 14)⟩,⟨(R u92 Z1371 92),Z4881,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2264,Z5759,Z2264,Z2264⟩,⟨(R u127 Z3165 127),Z6676,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,Z4380,(R (R Z7590 u40 40) u104 104),Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5019 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2478 u40 40),(R (R Z5851 u106 106) u126 126),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3351,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),Z4544,Z7758,(R u15 Z731 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5525 u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2700,(R Z6104 u82 82),Z2700,Z2700⟩,⟨Z3596,(R (R Z7021 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R Z7196 u82 82),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4740 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2150,Z5669,Z2150,Z2150⟩,⟨Z3006,(R (R Z6543 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z335 79),(R Z4068 u76 76),(R Z7356 u83 83),(R u79 Z335 79)⟩,⟨Z1470,(R (R Z4959 u76 76) u106 106),Z1470,Z1470⟩,⟨Z2312,Z5780,Z2312,Z2312⟩,⟨(R u63 Z3237 63),(R Z6742 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z574,Z4422,(R Z7625 u54 54),Z574⟩,⟨Z1737,(R (R Z5037 u76 76) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2518 49),(R Z5954 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R (R Z6894 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),(R Z4585 u126 126),(R (R Z7781 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1922,(R Z5544 u106 106),Z1922,Z1922⟩,⟨(R (R Z2803 u86 86) u126 126),(R Z6190 u82 82),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3644,(R Z7048 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R (R Z7245 u82 82) u116 116),(R u65 Z129 65)⟩,⟨Z1283,Z4815,Z1283,Z1283⟩,⟨Z2223,Z5715,Z2223,Z2223⟩,⟨(R u127 Z3051 127),(R (R Z6602 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4114 u76 76),(R (R Z7397 u54 54) u83 83),(R (R Z401 u68 68) u104 104)⟩,⟨(R u22 Z1502 22),(R Z4980 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2347,(R Z5806 u126 126),Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z6783 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4468 u126 126),(R (R Z7712 u40 40) u104 104),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1787,(R Z5054 u76 76),Z1787,Z1787⟩,⟨(R u113 Z2540 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4624 u106 106),Z7811,(R u79 (R u78 Z788 78) 79)⟩,⟨Z1969,Z5563,Z1969,Z1969⟩,⟨(R u127 Z2841 127),(R Z6236 u83 83),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R (R Z7100 u40 40) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3970 u126 126),(R Z7267 u82 82),(R u1 Z212 1)⟩,⟨(R u92 Z1315 92),(R Z4852 u106 106),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2248,(R Z5736 u106 106),Z2248,Z2248⟩,⟨(R u92 Z3101 92),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4342 u106 106),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5002 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u78 Z2383 78),Z5832,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u63 Z3274 63),(R Z6839 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u78 Z712 78),(R Z4510 u126 126),(R (R Z7734 u40 40) u104 104),(R u78 Z712 78)⟩,⟨Z1818,(R Z5472 u126 126),Z1818,Z1818⟩,⟨(R u49 Z2598 49),Z6072,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R (R Z6994 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z1023,(R Z4660 u106 106),(R (R (R (R Z7830 u40 40) u54 54) u104 104) u116 116),Z1023⟩,⟨(R Z2025 u104 104),Z5582,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6315,Z2912,Z2912⟩,⟨Z3729,(R Z7134 u116 116),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,Z7169,(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),Z4714,(R (R Z7852 u54 54) u116 116),(R Z1153 u24 24)⟩,⟨Z2138,(R Z5635 u106 106),Z2138,Z2138⟩,⟨Z2976,Z6504,Z2976,Z2976⟩⟩,⟨⟨(R u78 Z284 78),Z4038,(R Z7296 u83 83),(R u78 Z284 78)⟩,⟨(R u92 Z1424 92),(R Z4885 u106 106),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2285,(R Z5768 u106 106),Z2285,Z2285⟩,⟨Z3189,(R Z6706 u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z519 15),(R Z4396 u106 106),Z7600,(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5023 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2499,Z5857,Z2499,Z2499⟩,⟨Z3359,(R Z6870 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),(R Z4552 u126 126),Z7762,(R u15 Z735 15)⟩,⟨Z1886,Z5532,Z1886,Z1886⟩,⟨(R u113 Z2732 113),Z6130,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R Z7029 u54 54),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R Z7216 u82 82),(R u1 Z45 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4744 u76 76) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2154,(R Z5689 u106 106),Z2154,Z2154⟩,⟨(R Z3015 u106 106),Z6550,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4080 u76 76),(R Z7369 u83 83),(R u79 Z344 79)⟩,⟨Z1480,(R Z4964 u76 76),Z1480,Z1480⟩,⟨Z2318,Z5786,Z2318,Z2318⟩,⟨(R u63 Z3242 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z587,Z4432,(R Z7631 u116 116),Z587⟩,⟨Z1757,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1757,Z1757⟩,⟨(R u113 Z2527 113),(R (R Z5964 u68 68) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R Z6906 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z754 79),(R Z4593 u106 106),(R Z7789 u54 54),(R u79 Z754 79)⟩,⟨Z1931,Z5548,Z1931,Z1931⟩,⟨(R u63 Z2808 63),(R Z6199 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3651,(R Z7052 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z154,Z3878,(R Z7251 u82 82),Z154⟩,⟨Z1288,(R Z4819 u106 106),Z1288,Z1288⟩,⟨Z2230,Z5719,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6612,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4314,(R (R Z7437 u40 40) u104 104),(R u1 Z414 1)⟩,⟨(R u22 Z1509 22),(R Z4985 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2351,Z5812,Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R Z6809 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4478,(R (R (R Z7716 u40 40) u54 54) u104 104),(R u79 Z659 79)⟩,⟨Z1797,Z5421,Z1797,Z1797⟩,⟨(R u49 Z2545 49),Z6030,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,(R (R Z6939 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4634,(R (R Z7818 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1973 u104 104),(R Z5567 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6260 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,Z7120,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3994,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z226 65)⟩,⟨Z1324,Z4859,Z1324,Z1324⟩,⟨Z2252,(R Z5742 u126 126),Z2252,Z2252⟩,⟨(R u92 Z3116 92),(R (R (R Z6647 u40 40) u54 54) u104 104),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z463,Z4352,(R Z7481 u54 54),Z463⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5006 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3299 127),(R Z6844 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u78 Z716 78),Z4520,(R (R Z7741 u40 40) u104 104),(R u78 Z716 78)⟩,⟨Z1827,(R Z5488 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2632 113),Z6078,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3564,(R Z6998 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z1049,(R Z4664 u106 106),(R Z7834 u116 116),Z1049⟩,⟨Z2083,(R Z5586 u126 126),Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R (R Z6324 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3739,(R (R Z7145 u40 40) u104 104),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R (R (R Z7156 u40 40) u54 54) u104 104),(R u1 Z9 1)⟩,⟨(R Z1072 u86 86),Z4678,Z7839,(R Z1072 u86 86)⟩,⟨Z2107,Z5606,Z2107,Z2107⟩,⟨(R u113 Z2952 113),Z6416,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4008,(R Z7279 u82 82),(R u65 Z238 65)⟩,⟨(R Z1339 u82 82),(R Z4869 u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2257,Z5748,Z2257,Z2257⟩,⟨(R u63 Z3127 63),(R (R Z6652 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z482 u14 14),Z4362,Z7578,(R Z482 u14 14)⟩,⟨(R Z1630 u24 24),(R (R Z5011 u76 76) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R (R Z6854 u54 54) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z721 78),Z4530,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u78 Z721 78)⟩,⟨Z1838,(R (R Z5493 u106 106) u126 126),Z1838,Z1838⟩,⟨Z2658,(R Z6090 u116 116),Z2658,Z2658⟩,⟨Z3578,(R (R Z7009 u40 40) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R (R Z7177 u82 82) u83 83),(R u65 Z34 65)⟩,⟨(R Z1181 u83 83),Z4724,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2143,Z5653,Z2143,Z2143⟩,⟨Z2984,Z6516,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z302 15),(R Z4047 u126 126),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u15 Z302 15)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z4897 u126 126),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2293 u76 76),(R (R Z5773 u106 106) u126 126),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3201 u54 54),(R Z6726 u68 68),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z551 79),Z4405,(R (R Z7614 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1723,(R (R Z5028 u76 76) u126 126),Z1723,Z1723⟩,⟨(R Z2505 u104 104),(R Z5865 u126 126),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3394,(R (R Z6879 u54 54) u68 68),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z742 79),Z4572,(R Z7767 u116 116),(R u79 Z742 79)⟩,⟨Z1899,Z5537,Z1899,Z1899⟩,⟨(R u113 Z2744 113),Z6154,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,(R Z7036 u54 54),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7223 u82 82),Z88⟩,⟨Z1259,(R Z4749 u76 76),Z1259,Z1259⟩,⟨Z2197,(R Z5704 u126 126),Z2197,Z2197⟩,⟨(R u63 Z3024 63),(R Z6558 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4096 u76 76) u106 106),(R (R (R (R Z7381 u40 40) u54 54) u83 83) u104 104),(R Z375 u40 40)⟩,⟨Z1494,(R Z4971 u76 76),Z1494,Z1494⟩,⟨Z2330,(R Z5796 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,Z4446,(R Z7695 u54 54),Z618⟩,⟨(R Z1763 u106 106),(R Z5047 u76 76),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2532 113),(R Z5992 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,(R Z6913 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z764 15),Z4608,(R (R Z7797 u40 40) u104 104),(R u15 Z764 15)⟩,⟨Z1955,Z5555,Z1955,Z1955⟩,⟨(R u63 Z2821 63),(R Z6212 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3666,(R (R Z7066 u54 54) u83 83),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3884,(R Z7256 u82 82),(R Z166 u20 20)⟩,⟨Z1297,Z4824,Z1297,Z1297⟩,⟨Z2241,(R Z5724 u126 126),Z2241,Z2241⟩,⟨Z3082,(R (R Z6634 u40 40) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),Z4326,(R (R Z7446 u40 40) u104 104),(R u65 Z437 65)⟩,⟨(R u78 Z1529 78),(R Z4993 u76 76),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2360,(R Z5819 u106 106),Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R Z6817 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4488 u106 106),(R Z7725 u54 54),(R u78 Z705 78)⟩,⟨Z1808,(R Z5430 u126 126),Z1808,Z1808⟩,⟨(R u113 Z2573 113),Z6050,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3528,(R (R Z6964 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4646 u126 126),(R (R Z7823 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,Z5573,Z1989,Z1989⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6272 u83 83),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,⟨Z3718,(R Z7125 u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7160 u116 116),(R u65 Z21 65)⟩,⟨(R u22 Z1082 22),Z4694,Z7845,(R u22 Z1082 22)⟩,⟨Z2125,Z5611,Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6428,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z250 22),Z4014,(R (R Z7285 u54 54) u82 82),(R u22 Z250 22)⟩,⟨(R Z1364 u28 28),(R Z4875 u126 126),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,(R Z5754 u106 106),Z2261,Z2261⟩,⟨(R u127 Z3162 127),(R Z6668 u54 54),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u78 Z491 78),Z4372,(R Z7585 u116 116),(R u78 Z491 78)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5016 u76 76),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R Z2475 u40 40),(R Z5848 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3325,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),Z4538,Z7755,(R u15 Z727 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5520 u126 126),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R Z2671 u20 20),Z6098,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3593,(R (R Z7018 u40 40) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7191 u82 82),(R u1 Z38 1)⟩,⟨(R u88 Z1216 88),(R Z4732 u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2147,Z5661,Z2147,Z2147⟩,⟨Z2990,(R Z6526 u54 54),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),(R Z4063 u76 76),(R (R Z7351 u54 54) u83 83),(R u15 Z320 15)⟩,⟨Z1452,(R Z4903 u126 126),Z1452,Z1452⟩,⟨Z2302,Z5777,Z2302,Z2302⟩,⟨(R u63 Z3234 63),(R Z6735 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4410,Z7618,(R Z562 u76 76)⟩,⟨Z1734,(R Z5034 u76 76),Z1734,Z1734⟩,⟨(R u49 Z2515 49),(R Z5872 u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R (R Z6883 u54 54) u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z746 79),Z4581,(R (R Z7778 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1918,(R Z5541 u126 126),Z1918,Z1918⟩,⟨(R Z2800 u126 126),(R (R Z6172 u82 82) u83 83),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3639,(R Z7044 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u1 Z101 1)⟩,⟨Z1268,(R Z4812 u126 126),Z1268,Z1268⟩,⟨Z2217,Z5712,Z2217,Z2217⟩,⟨(R u127 Z3045 127),(R (R Z6575 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4106 u76 76),(R (R Z7393 u54 54) u83 83),(R (R Z379 u24 24) u40 40)⟩,⟨Z1499,(R Z4976 u76 76),Z1499,Z1499⟩,⟨Z2343,(R Z5800 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4458,(R (R Z7705 u40 40) u104 104),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1782,(R Z5051 u76 76),Z1782,Z1782⟩,⟨(R u113 Z2536 113),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R Z6917 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z768 15),(R Z4618 u126 126),(R (R (R Z7801 u40 40) u54 54) u104 104),(R u15 Z768 15)⟩,⟨Z1960,(R Z5559 u106 106),Z1960,Z1960⟩,⟨(R u127 Z2834 127),(R (R Z6228 u54 54) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,Z7096,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3934,(R (R Z7263 u54 54) u82 82),(R u1 Z200 1)⟩,⟨Z1307,(R Z4848 u126 126),Z1307,Z1307⟩,⟨Z2245,(R Z5733 u106 106),Z2245,Z2245⟩,⟨(R Z3093 u28 28),(R (R Z6640 u40 40) u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R (R Z7468 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4999 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2373 u14 14),Z5828,(R Z2373 u14 14),(R Z2373 u14 14)⟩,⟨(R u63 Z3271 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u78 Z709 78),Z4502,(R (R Z7730 u54 54) u116 116),(R u78 Z709 78)⟩,⟨Z1814,Z5464,Z1814,Z1814⟩,⟨(R u49 Z2595 49),Z6062,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3538,(R Z6989 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R Z939 u20 20),(R Z4654 u106 106),(R (R (R Z7827 u40 40) u104 104) u116 116),(R Z939 u20 20)⟩,⟨(R Z2002 u40 40),Z5579,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2889 88),(R Z6292 u83 83),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3724,Z7131,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R Z7165 u54 54),(R u65 Z25 65)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),(R Z4708 u126 126),(R (R Z7849 u54 54) u116 116),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨(R Z2134 u106 106),Z5621,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,Z6448,Z2968,Z2968⟩⟩,⟨⟨(R u78 Z275 78),Z4030,(R (R (R Z7290 u54 54) u82 82) u116 116),(R u78 Z275 78)⟩,⟨(R Z1393 u83 83),(R Z4882 u126 126),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2273,(R Z5760 u126 126),Z2273,Z2273⟩,⟨(R u127 Z3166 127),(R Z6684 u54 54),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4381,Z7592,(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5020 u76 76) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2479 u40 40),(R (R Z5852 u106 106) u126 126),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3352,(R (R (R (R Z6867 u40 40) u54 54) u68 68) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),Z4546,Z7759,(R u15 Z732 15)⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6108 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z7023,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R Z7198 u82 82),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4741 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2151,(R Z5671 u126 126),Z2151,Z2151⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6544 u40 40) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4072 u76 76),(R Z7357 u83 83),(R u79 Z340 79)⟩,⟨Z1471,(R Z4961 u76 76),Z1471,Z1471⟩,⟨Z2313,Z5783,Z2313,Z2313⟩,⟨(R u63 Z3238 63),(R (R Z6746 u54 54) u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z576,Z4424,Z7626,Z576⟩,⟨Z1750,(R (R Z5038 u76 76) u106 106),Z1750,Z1750⟩,⟨(R u49 Z2524 49),(R Z5956 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z6895,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),(R Z4587 u126 126),Z7782,(R u79 Z750 79)⟩,⟨Z1923,Z5545,Z1923,Z1923⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6192 u82 82),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3645,(R Z7049 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3875,(R (R Z7246 u54 54) u82 82),(R (R Z139 u68 68) u83 83)⟩,⟨Z1285,Z4816,Z1285,Z1285⟩,⟨Z2224,(R Z5716 u126 126),Z2224,Z2224⟩,⟨(R u127 Z3056 127),(R (R Z6603 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,(R Z4116 u76 76),Z7412,Z406⟩,⟨Z1504,(R Z4981 u76 76),Z1504,Z1504⟩,⟨Z2348,Z5807,Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4470,(R (R Z7713 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1788,(R (R Z5055 u76 76) u126 126),Z1788,Z1788⟩,⟨Z2541,(R (R Z6022 u54 54) u68 68),Z2541,Z2541⟩,⟨Z3496,(R Z6927 u83 83),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z793 79),Z4628,(R Z7813 u54 54),(R u79 Z793 79)⟩,⟨Z1970,Z5564,Z1970,Z1970⟩,⟨(R u127 Z2846 127),(R Z6244 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,Z7102,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3974 u76 76),(R (R Z7270 u54 54) u82 82),(R u1 Z213 1)⟩,⟨(R u92 Z1317 92),Z4855,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2249,(R (R Z5737 u106 106) u126 126),Z2249,Z2249⟩,⟨(R u92 Z3107 92),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z455,(R Z4344 u106 106),(R (R (R Z7472 u40 40) u54 54) u104 104),Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5003 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u78 Z2389 78),Z5833,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u127 Z3295 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4512 u126 126),Z7735,(R u78 Z713 78)⟩,⟨Z1821,(R Z5474 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2607 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3553,Z6995,Z3553,Z3553⟩⟩,⟨⟨(R u22 Z1025 22),(R Z4661 u106 106),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u22 Z1025 22)⟩,⟨(R Z2027 u104 104),(R Z5583 u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),Z6320,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3733,(R Z7135 u54 54),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R (R Z7170 u54 54) u116 116),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),Z4716,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2139,(R (R Z5637 u106 106) u126 126),Z2139,Z2139⟩,⟨Z2977,(R (R Z6506 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u78 Z288 78),Z4042,(R Z7297 u83 83),(R u78 Z288 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z4886 u106 106),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2289 u106 106),(R Z5769 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3196,(R Z6713 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z525 15),Z4398,(R Z7602 u116 116),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5024 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2501 u104 104),Z5858,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3378,(R Z6873 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z736 15),Z4560,(R Z7763 u116 116),(R u15 Z736 15)⟩,⟨Z1892,Z5533,Z1892,Z1892⟩,⟨(R u113 Z2733 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R Z7032 u54 54),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7217 u82 82),(R u65 Z66 65)⟩,⟨Z1235,(R Z4745 u76 76),Z1235,Z1235⟩,⟨Z2155,(R Z5690 u106 106),Z2155,Z2155⟩,⟨(R (R Z3016 u106 106) u126 126),Z6551,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4084 u76 76),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u79 Z346 79)⟩,⟨Z1481,(R (R Z4965 u76 76) u126 126),Z1481,Z1481⟩,⟨Z2319,(R Z5787 u126 126),Z2319,Z2319⟩,⟨(R u63 Z3244 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z588 u28 28),Z4436,(R (R Z7690 u40 40) u104 104),(R Z588 u28 28)⟩,⟨(R Z1759 u106 106),(R Z5043 u76 76),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2528 113),(R (R Z5968 u68 68) u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z6907 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z755 79),(R Z4595 u106 106),Z7790,(R u79 Z755 79)⟩,⟨Z1933,(R Z5550 u126 126),Z1933,Z1933⟩,⟨(R u63 Z2811 63),(R Z6204 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3656,(R Z7055 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z159,Z3880,(R Z7252 u82 82),Z159⟩,⟨Z1293,Z4820,Z1293,Z1293⟩,⟨Z2236,Z5720,Z2236,Z2236⟩,⟨(R u127 Z3063 127),Z6628,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4316,Z7440,(R u1 Z415 1)⟩,⟨(R u22 Z1511 22),(R Z4988 u76 76),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2353,(R Z5813 u126 126),Z2353,Z2353⟩,⟨(R u127 Z3263 127),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4480,(R (R Z7717 u40 40) u104 104),(R u79 Z660 79)⟩,⟨Z1798,(R Z5424 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2549 49),Z6032,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z6940,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4636,(R (R Z7819 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1974 u104 104),(R Z5568 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6264 u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,(R (R Z7121 u40 40) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3996,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u65 Z227 65)⟩,⟨(R u92 Z1326 92),(R Z4861 u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2253,Z5743,Z2253,Z2253⟩,⟨(R Z3118 u116 116),(R (R (R Z6648 u40 40) u54 54) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z473,Z4354,(R Z7484 u54 54),Z473⟩,⟨Z1606,(R Z5007 u76 76),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),(R (R Z6846 u54 54) u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u78 Z717 78),Z4522,(R Z7746 u54 54),(R u78 Z717 78)⟩,⟨Z1828,(R Z5489 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2634 113),Z6080,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,(R Z6999 u54 54),Z3566,Z3566⟩⟩,⟨⟨Z1063,(R Z4668 u106 106),(R Z7835 u54 54),Z1063⟩,⟨Z2084,Z5587,Z2084,Z2084⟩,⟨(R u113 Z2940 113),(R Z6338 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3742,(R (R Z7152 u40 40) u104 104),Z3742,Z3742⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34022 ok34022)
