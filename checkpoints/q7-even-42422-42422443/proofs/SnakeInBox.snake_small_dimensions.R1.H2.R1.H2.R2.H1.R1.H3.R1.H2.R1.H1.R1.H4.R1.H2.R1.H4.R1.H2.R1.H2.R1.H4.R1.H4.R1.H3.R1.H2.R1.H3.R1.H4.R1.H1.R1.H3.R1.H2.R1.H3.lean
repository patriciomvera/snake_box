import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s29029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 8117414157133615939724) (lf 123155503644696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 532543) (lf 1004384090159480844) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 8707908114877520871436) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188963496369373188) (lf 3227975) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1351813) (lf 1008892084881096732) (lf 1351813) (lf 1351813)) (node (lf 120410416439435) (lf 882810541734133802) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 120957285662756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143082815497) (lf 3539313) (lf 18143082815497) (lf 18143082815497)) (node (lf 96218744414351) (lf 15033172052) (lf 96218744414351) (lf 96218744414351)) (node (lf 1531274456545656852) (lf 13557555274) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 16712130793) (lf 115461069619256) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026202252887867526) (lf 16912449571) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136281) (lf 8855446067257749012544) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 8117414143935113560072) (lf 794719) (lf 794719)) (lf 2023647))) (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 1319055) (lf 8265006119719660945432) (lf 1319055) (lf 1319055)) (node (lf 17248559293) (lf 1004396185324437524) (lf 17248559293) (lf 17248559293)) (node (lf 16712081641) (lf 8707664924895688933396) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033517067) (lf 3539279) (lf 5033517067) (lf 5033517067)) (node (lf 127005875364007) (lf 131953073193006) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468941) (lf 945860937054306354) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974509) (lf 8707745999584586399782) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 11289668611578869858322) (lf 138554572243056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357961290) (lf 1062972121699680338) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 8117477227315245695044) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302635278472) (lf 7084234350616960499728) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526425) (lf 1080987063388209228) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564941984) (lf 6051198665889813790732) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050873))) (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (node (lf 4362346525) (lf 105563585773596) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 14966489108) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 129752305074196) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143965709) (lf 3490139) (lf 42333143965709) (lf 42333143965709)) (node (lf 1908873) (lf 117660227125306) (lf 1908873) (lf 1908873)) (node (lf 1843407) (lf 891817742196850748) (lf 1843407) (lf 1843407)) (node (lf 16846315699) (lf 7231970447087142141994) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 10469269532) (lf 14161436819) (lf 14161436819)) (node (lf 1466517) (lf 9298023804341949300790) (lf 1466517) (lf 1466517)) (node (lf 1810525) (lf 5460866824533992112136) (lf 1810525) (lf 1810525)) (node (lf 16980599005) (lf 127556905664586) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550627467) (lf 123154966773776) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 8265123247394833252438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 6789149493632830849036) (lf 1892547) (lf 1892547)) (lf 3260675))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 15101075617) (lf 864776895462899740) (lf 15101075617) (lf 15101075617)) (node (lf 1908933) (lf 945860936114782244) (lf 1908933) (lf 1908933)) (node (lf 138554573168874) (lf 8560118002699601379364) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1140973575) (lf 3178857) (lf 1140973575) (lf 1140973575)) (node (lf 1053937981793255562) (lf 688204) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222141603906) (lf 1004423676336767044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 115460666966066) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910035) (lf 1597516) (lf 1677910035) (lf 1677910035)) (node (lf 65424633159703) (lf 1116994970223018042) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 90169080578056) (lf 68725987057693) (lf 68725987057693)) (lf 1007727)) (node (node (lf 85837127663781805736230924) (lf 6715317487938654404632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1423205656265465914) (lf 860280996443275272) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1908965) (lf 103363488743436) (lf 1908965) (lf 1908965)) (lf 3195149)))) (node (node (node (node (lf 548869) (lf 3375389) (lf 548869) (lf 548869)) (node (lf 270359) (lf 6715398552731947221016) (lf 270359) (lf 270359)) (node (lf 1581247) (lf 1004410478438940684) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 7231871355800711905300) (lf 15503777959) (lf 15503777959))) (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 8265105201110486532124) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 12819185706) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 8707664934791293583398) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784712) (lf 3449251) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 1004423676739420234) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615731) (lf 8560280143281303289912) (lf 8389615731) (lf 8389615731))) (node (node (lf 31337759301641) (lf 837769597188259894) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405189058732695576) (lf 113255335444556) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1843423) (lf 8707745983091911983112) (lf 1843423) (lf 1843423)) (lf 9445859000902036996286))) (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 1269903) (lf 1008889885857775640) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 1004406080929234964) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 7305793440084505690132) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3293523) (lf 11476770955) (lf 11476770955)) (node (lf 1515687) (lf 105565330604086) (lf 1515687) (lf 1515687)) (node (lf 1695823) (lf 1062954527366152242) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 8117459196424061763622) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422740499) (lf 3539327) (lf 3422740499) (lf 3422740499)) (node (lf 12550856883) (lf 837765193840148526) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825607806998102042) (lf 15570108479) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 129755526299716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378251) (lf 7084252365015470014480) (lf 1946378251) (lf 1946378251)) (node (lf 16711622809) (lf 1135039055815114828) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 7305577262904345001996) (lf 942183) (lf 942183)) (lf 17249018097))) (node (node (node (lf 13221568645) (lf 3227955) (lf 13221568645) (lf 13221568645)) (node (lf 6509830169) (lf 117658213859356) (lf 6509830169) (lf 6509830169)) (node (lf 12027736546106338197510) (lf 1044940126843371540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 7231871364596804927524) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 3375457) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 58827831894059) (lf 136351925076026) (lf 58827831894059) (lf 58827831894059)) (node (lf 1974497) (lf 1044940129527726140) (lf 1974497) (lf 1974497)) (node (lf 2072819) (lf 8560172049193664806954) (lf 2072819) (lf 2072819))) (node (node (lf 46731190542357) (lf 1008892084880695324) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515669) (lf 927841584434233398) (lf 1515669) (lf 1515669)) (node (lf 53332555816989) (lf 7453115184498247565320) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050861) (lf 120960372670546) (lf 17249050861) (lf 17249050861))) (node (node (lf 1286173) (lf 7084369458605781860368) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 105013293342740) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 7231889365801174908940) (lf 1925283) (lf 1925283)) (lf 3326211))) (node (node (node (lf 11208302727) (lf 3473729) (lf 11208302727) (lf 11208302727)) (node (lf 352291) (lf 9150449837458353291292) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 11006631972) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 8117414159328276348964) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239495) (lf 3178861) (lf 3154239495) (lf 3154239495)) (node (lf 25841409253391) (lf 16107044940) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 1062972120760156228) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 7231970454783723536440) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175955) (lf 1335380) (lf 3691175955) (lf 3691175955)) (node (lf 100617327796375) (lf 927847081589702720) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 8560054936911655288840) (lf 68725718491165) (lf 68725718491165)) (lf 909407)) (node (node (lf 121508719730843) (lf 8264843990133075312664) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559227) (lf 891817738707189768) (lf 12953559227) (lf 12953559227)) (node (lf 15906676901) (lf 8560172032700990390284) (lf 15906676901) (lf 15906676901)) (lf 3326221)))) (node (node (node (node (lf 155659) (lf 3490077) (lf 155659) (lf 155659)) (node (lf 221199) (lf 819738700165857304) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 9396019212) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 8560036929110215540756) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268844169) (lf 3342667) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912193109418018) (lf 102266258800686) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 59928551710789) (lf 1044940128319766570) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200706664) (lf 8707691956389057855526) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (node (lf 1974465) (lf 123159932829786) (lf 1974465) (lf 1974465)) (node (lf 999917328870719638) (lf 1062972121162809418) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332411) (lf 111063291478076) (lf 8255332411) (lf 8255332411))) (node (node (lf 84626873552489231146975240) (lf 1116994973108994106) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711622839) (lf 1135020364117164108) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 8560199052099731406856) (lf 1843297) (lf 1843297)) (lf 8658067553))) (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 1564823) (lf 7896134288639582126104) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1004411578487455764) (lf 1663171) (lf 1663171)) (node (lf 8255266891) (lf 8707745989688981749780) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 3424597) (lf 11476885643) (lf 11476885643)) (node (lf 15637880999) (lf 123157516910646) (lf 15637880999) (lf 15637880999)) (node (lf 12322920488879339945998) (lf 1004410481391730744) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 115459861659686) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 9664225296) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 8265069182209072152622) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 15839256684) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889492541) (lf 111063962566726) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6107389979) (lf 100065222246416) (lf 6107389979) (lf 6107389979)) (node (lf 16711622809) (lf 8265105228598277226574) (lf 16711622809) (lf 16711622809)) (node (lf 106994141370981130044981282) (lf 8707529812508821061644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17248821441))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 10805813401) (lf 136349911810076) (lf 10805813401) (lf 10805813401)) (node (lf 15503843527) (lf 1004396186398179364) (lf 15503843527) (lf 15503843527)) (node (lf 13429788193594314408036) (lf 8560054952304818077732) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 702640716170477700) (lf 3490145) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10994736881380117200906) (lf 12885590080) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131956429406352) (lf 909834889686761540) (lf 131956429406352) (lf 131956429406352)) (node (lf 2072805) (lf 127554758180906) (lf 2072805) (lf 2072805))) (node (node (lf 10182981046450943836164) (lf 12482723875) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1351829) (lf 9150666024534118629430) (lf 1351829) (lf 1351829)) (node (lf 68725718605901) (lf 6051198663690790535176) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980484285) (lf 129757136912476) (lf 16980484285) (lf 16980484285))) (node (node (lf 33537050976269) (lf 8265006115321614434320) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 120959097626716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 97865930522636) (lf 1876069) (lf 1876069)) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 1400995) (lf 963856087936237596) (lf 1400995) (lf 1400995)) (node (lf 58829040082955) (lf 1062954526426628132) (lf 58829040082955) (lf 58829040082955)) (node (lf 16175194343) (lf 8117450188125295378468) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3342701) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 117661569302606) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 13288333382) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 107764488110136) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 14631329882) (lf 10268893319) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 1116998268757835840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 8117369107938839773192) (lf 139103053766813) (lf 139103053766813)) (lf 2105583)) (node (node (lf 121508719763613) (lf 100065759117336) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091067) (lf 9127583752) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 8117477196528920117260) (lf 1892455) (lf 1892455)) (lf 3490065)))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1204357) (lf 1204357)) (node (lf 778255) (lf 8264979098121896673304) (lf 778255) (lf 778255)) (node (lf 11806492703664705601568) (lf 860277698713649172) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621361844068098148) (lf 8560054943508725055508) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1812045835) (lf 3408207) (lf 1812045835) (lf 1812045835)) (node (lf 11745419399) (lf 11677630510) (lf 11745419399) (lf 11745419399)) (node (lf 59928551710733) (lf 1004410480989077554) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177961) (lf 8117414160427787976742) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187981) (lf 3506557) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1004423677276291154) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 8707854098070271393852) (lf 16980599019) (lf 16980599019))) (node (node (lf 6789122479188201341064) (lf 123156241842252) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 138546787287116) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695200) (lf 127552476479496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034753))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 9150666008041444212760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940561512599404548) (lf 945860935041040404) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726091) (lf 115458653700116) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3473751) (lf 1155085) (lf 1155085)) (node (lf 1908901) (lf 105565599039546) (lf 1908901) (lf 1908901)) (node (lf 13893197967) (lf 12348809272) (lf 13893197967) (lf 13893197967)) (node (lf 1990835) (lf 129753513033766) (lf 1990835) (lf 1990835))) (node (node (lf 12013723795) (lf 10939990040) (lf 12013723795) (lf 12013723795)) (node (lf 12685041813) (lf 864791189114060854) (lf 12685041813) (lf 12685041813)) (node (lf 8191345281055680184474) (lf 1062970471157170268) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 127556637229126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 113259361976336) (lf 12550643867) (lf 12550643867)) (node (lf 32439015923739) (lf 1008926169741606996) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 7453223273088327909388) (lf 1876163) (lf 1876163)) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3473723) (lf 1543577607) (lf 1543577607)) (node (lf 10805780625) (lf 7084369465202851627036) (lf 10805780625) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 846766896274964516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 6936804524210208047140) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85771370446980) (lf 3195235) (lf 85771370446980) (lf 85771370446980)) (node (lf 129204361715851) (lf 131954281152576) (lf 129204361715851) (lf 129204361715851)) (node (lf 47834460741651) (lf 13154902084) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147479) (lf 107764085456946) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876933) (lf 13087801408) (lf 10268876933) (lf 10268876933)) (node (lf 31339772698647) (lf 7896134307331279798330) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057749) (lf 8117233999950018412552) (lf 68725987057749) (lf 68725987057749)) (lf 1056891)) (node (node (lf 85837127537679366701088780) (lf 8043708236831480463376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311931) (lf 860268901815189512) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 8117396131735627300876) (lf 7315693637) (lf 7315693637)) (lf 3293449))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 13745036271623) (lf 13745036271623)) (node (lf 160535408844834) (lf 7896134290838605381660) (lf 160535408844834) (lf 160535408844834)) (node (lf 99740291179273090748661770) (lf 11140849702) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 111061680865316) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3441009) (lf 13892968591) (lf 13892968591)) (node (lf 16040452267) (lf 136353267253326) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 1044943978019749958) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295481) (lf 108863999754296) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642899) (lf 15033983072) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 8265069192104676802624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 101164197019656) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2056431)) (node (node (lf 121508719730829) (lf 113259898847256) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 1062954524547579912) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798631) (lf 127552744914956) (lf 7986798631) (lf 7986798631)) (lf 3293461))))) (node (node (node (node (node (lf 90117) (lf 3162395) (lf 90117) (lf 90117)) (node (lf 8117414155484147122316) (lf 131951596797976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516155) (lf 860277698176778252) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 6789140490831622602772) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122371432583) (lf 3293511) (lf 84122371432583) (lf 84122371432583)) (node (lf 1876133) (lf 1116978477548601372) (lf 1876133) (lf 1876133)) (node (lf 129206509461643) (lf 1004410480452206634) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 127554355527716) (lf 1974385) (lf 1974385))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 131403384971431) (lf 16107044948) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 13556768842) (lf 1761367) (lf 1761367)) (node (lf 17249018089) (lf 120958627840056) (lf 17249018089) (lf 17249018089))) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 9150593972437638709312) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 8560136001704948105224) (lf 778331) (lf 778331)) (lf 2023615))) (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 1564833) (lf 8855301930079440338968) (lf 1564833) (lf 1564833)) (node (lf 9445602264933595545760) (lf 860285395295158292) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712081641) (lf 101165002326036) (lf 16712081641) (lf 16712081641))) (node (node (lf 80396297311661228071944203) (lf 3162451) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8486322024707295297670) (lf 136351119769646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052438445024641036) (lf 12819251250) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974505) (lf 7453376409769309945894) (lf 1974505) (lf 1974505))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 11289920815357227327522) (lf 138555109113976) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104575551798932480008470554) (lf 14765514844) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 8707773037675025088580) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302635262088) (lf 8264825971336519286800) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711688377) (lf 1117015860944044108) (lf 16711688377) (lf 16711688377)) (node (lf 843877) (lf 6124985642184786214924) (lf 843877) (lf 843877)) (lf 17249050865))) (node (node (node (lf 4630814725) (lf 3506479) (lf 4630814725) (lf 4630814725)) (node (lf 6509830173) (lf 10469605404) (lf 6509830173) (lf 6509830173)) (node (lf 47834057990151) (lf 990896931314827284) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 8560280123490093989908) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143932933) (lf 3539291) (lf 42333143932933) (lf 42333143932933)) (node (lf 1044936279761125512) (lf 119859250413626) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1974479) (lf 909830485197799484) (lf 1974479) (lf 1974479)) (node (lf 16309182643) (lf 103365502009386) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 10940022812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548473) (lf 1008906378532192310) (lf 1548473) (lf 1548473)) (node (lf 53332555817045) (lf 6051162634893771505672) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598973) (lf 129755928952906) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698111115) (lf 131951059927056) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393267) (lf 8855446081551400173658) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 6936723446222775697420) (lf 1892515) (lf 1892515)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (node (lf 8265006124671490523280) (lf 7600923335263932383260) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1613961) (lf 1004418176631062564) (lf 1613961) (lf 1613961)) (node (lf 138554371817700) (lf 8707691955289546227748) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154255887) (lf 3211625) (lf 3154255887) (lf 3154255887)) (node (lf 1053944578863022218) (lf 14362001484) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102157552558725185994768402) (lf 1044942878508122180) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 120958225186866) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910023) (lf 13825761358) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855654) (lf 1135009369000935482) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556749) (lf 8560027915313891016712) (lf 68725718556749) (lf 68725718556749)) (lf 1007711)) (node (node (lf 86322065875085) (lf 6862891440528599253016) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900736126696767516) (lf 860285394489851912) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15638241477) (lf 7453367388276404027404) (lf 15638241477) (lf 15638241477)) (lf 3244301)))) (node (node (node (node (lf 90119) (lf 3391773) (lf 90119) (lf 90119)) (node (lf 270351) (lf 7084333434206809341976) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 1004413776973873164) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 7305658332095684329492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731907717) (lf 3244363) (lf 9731907717) (lf 9731907717)) (node (lf 56628003266567) (lf 8265123215508996046876) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053962173196812426) (lf 11409285162) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792662171752) (lf 6936804525309719674918) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971768328) (lf 3506553) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1974447) (lf 131955757547606) (lf 1974447) (lf 1974447)) (node (lf 118211661586583) (lf 1044946177043005514) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 8707854095871248138296) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143619751945) (lf 1008906383028650038) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 963883575726948428) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 108860778528776) (lf 1827035) (lf 1827035)) (lf 2105473))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 1564827) (lf 1116976278525280280) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 882810540257738772) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 7453367392674450538516) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624254603) (lf 3342675) (lf 13624254603) (lf 13624254603)) (node (lf 1368201) (lf 12214435894) (lf 1368201) (lf 1368201)) (node (lf 61028197556295) (lf 1062972119552196658) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896947) (lf 8707755006783841157158) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422773267) (lf 1335363) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 8855274920576303972398) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 15570821224) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 8560280149878373056580) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 702640712344371216) (lf 3959660571) (lf 3959660571)) (node (lf 12953526425) (lf 963883575726997582) (lf 12953526425) (lf 12953526425)) (node (lf 942187) (lf 7453151215494289850380) (lf 942187) (lf 942187)) (lf 17249018081))) (node (node (node (lf 10000375941) (lf 3277107) (lf 10000375941) (lf 10000375941)) (node (lf 4362346513) (lf 119857237147676) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 1062954525352886292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722712141) (lf 91270471270436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9887797112474035109892) (lf 3408225) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 10994520702000933650442) (lf 138550948364346) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1843345) (lf 1062952873400983612) (lf 1843345) (lf 1843345)) (node (lf 16980582629) (lf 111062083518506) (lf 16980582629) (lf 16980582629))) (node (node (lf 46730922074117) (lf 11678277678) (lf 46730922074117) (lf 46730922074117)) (node (lf 12684927125) (lf 8265069186607118663734) (lf 12684927125) (lf 12684927125)) (node (lf 51133398294605) (lf 76974940848136) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050845) (lf 127557442535506) (lf 17249050845) (lf 17249050845))) (node (node (lf 33537051025429) (lf 819734302119346192) (lf 33537051025429) (lf 33537051025429)) (node (lf 7010609527555859234970) (lf 105014769737770) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 93467883945996) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 417827) (lf 9298023790048298139676) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 14966620196) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 7305793448880598712356) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3195245) (lf 5301985295) (lf 5301985295)) (node (lf 61026049810471) (lf 16643981388) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970954113218) (lf 909835982755938374) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 103366441533496) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659603) (lf 688195) (lf 5838659603) (lf 5838659603)) (node (lf 135801968418983) (lf 105558754033728) (lf 135801968418983) (lf 135801968418983)) (node (lf 105180088500219139439820828) (lf 6936777487219280986120) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 115457138689183988937637950)) (node (node (lf 88521223348365) (lf 9150287705672744402968) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 909832137216704520) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876165) (lf 8707745985290935238668) (lf 1876165) (lf 1876165)) (lf 3375377)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 778267) (lf 8264961083723387158552) (lf 778267) (lf 778267)) (node (lf 11806208975238779568160) (lf 14966423564) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621357445551800420) (lf 8707610881700160389140) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1187977) (lf 3391821) (lf 1187977) (lf 1187977)) (node (lf 10847144907794593103878) (lf 105564793733166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 1062942977796333610) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 7231970444888118886438) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (node (lf 1974417) (lf 131956025983066) (lf 1974417) (lf 1974417)) (node (lf 1108007568553951382) (lf 14094426194) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255266907) (lf 120958896275516) (lf 8255266907) (lf 8255266907))) (node (node (lf 10330320810210796666888) (lf 105564055633984) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953526455) (lf 117653516222540) (lf 12953526455) (lf 12953526455)) (node (lf 1585337444088922204) (lf 8707773004689676255240) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 8658067521))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 1826967) (lf 8265069170114444247064) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 909832138022010900) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 108861583835156) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3359063) (lf 13624369291) (lf 13624369291)) (node (lf 15637733513) (lf 131953610063926) (lf 15637733513) (lf 15637733513)) (node (lf 12322920488879339913230) (lf 945860937456959544) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023667) (lf 8560235097389424853030) (lf 2023667) (lf 2023667))) (node (node (lf 10403094675) (lf 13087408144) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 9150512897748741242926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 15838576735) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 115462009143366) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85232590957988797898440714) (lf 102264245534736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 9298122896727891165262) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 6789140486433576091660) (lf 1892581) (lf 1892581)) (lf 9482761497348356702400))) (node (node (node (lf 13221798021) (lf 3211577) (lf 13221798021) (lf 13221798021)) (node (lf 10805813393) (lf 138548935098396) (lf 10805813393) (lf 10805813393)) (node (lf 13893165191) (lf 860285396368900132) (lf 13893165191) (lf 13893165191)) (node (lf 13429734148749317144652) (lf 6936777502612443775012) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 702640716170477700) (lf 3514795) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884532267569981440010) (lf 117660629778496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1004413780731969604) (lf 1728595) (lf 1728595)) (node (lf 138555110080740) (lf 129753781469226) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10268876947) (lf 12483584058) (lf 10268876947) (lf 10268876947)) (node (lf 846777896962130068) (lf 7600923351756606799930) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 51133398229021) (lf 7231790284410349322248) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980353213) (lf 129757942218856) (lf 16980353213) (lf 16980353213))) (node (node (lf 51129237020685) (lf 9150449830861283524624) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 127556167467103) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 7231952416195958210572) (lf 7315726437) (lf 7315726437)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 1466531) (lf 981870486714155036) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 1062972118612672548) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 8560172045895129923620) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3285391) (lf 13892706443) (lf 13892706443)) (node (lf 11142328850567594819598) (lf 119860592590926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 14966898758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 8117450199120411656248) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 15033172003) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 1135012667535753280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 8560090965708674318344) (lf 139103322218653) (lf 139103322218653)) (lf 2105567)) (node (node (lf 103914386137229) (lf 102264782405656) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 14966390792) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986815079) (lf 8707773006888699510796) (lf 7986815079) (lf 7986815079)) (lf 3522833)))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1335429) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 9150422813661565763608) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 1004392886789505044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016103) (lf 7231925398996240449556) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885787659) (lf 3440975) (lf 2885787659) (lf 2885787659)) (node (lf 15503581351) (lf 117659421818926) (lf 15503581351) (lf 15503581351)) (node (lf 59929625468997) (lf 891817741525762098) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175177961) (lf 8707709970787567370278) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187977) (lf 3539325) (lf 1187977) (lf 1187977)) (node (lf 32439284424723) (lf 136354475212896) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 1044950575089516626) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 108864805060676) (lf 16980599003) (lf 16980599003))) (node (node (lf 720660063086346376) (lf 5756068777307456864272) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622839) (lf 1008923970718318668) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922144) (lf 129751499767816) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8657969249))) (node (node (node (lf 2483134469) (lf 3260715) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 95667980976156) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 1004418175557320724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 8560235087493820203028) (lf 15906726059) (lf 15906726059))) (node (node (lf 42332338626571) (lf 3490135) (lf 42332338626571) (lf 42332338626571)) (node (lf 12416491657) (lf 12482871354) (lf 12416491657) (lf 12416491657)) (node (lf 16040714439) (lf 14966784056) (lf 16040714439) (lf 16040714439)) (node (lf 16577880275) (lf 6936804527508742930474) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 10201096216) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 864791189650931766) (lf 1548467) (lf 1548467)) (node (lf 9224371956933029675162) (lf 1062970465587028060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050138345532) (lf 129755660517446) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698127515) (lf 9664364560) (lf 14698127515) (lf 14698127515)) (node (lf 67623924949035) (lf 1135026961187029076) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 90169349013516) (lf 1876131) (lf 1876131)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 3506491) (lf 2617319431) (lf 2617319431)) (node (lf 12953329817) (lf 819740899189112860) (lf 12953329817) (lf 12953329817)) (node (lf 1630405) (lf 882810541331480612) (lf 1630405) (lf 1630405)) (node (lf 1135039063399416036) (lf 7231952429390097743908) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798148) (lf 3228003) (lf 85771571798148) (lf 85771571798148)) (node (lf 129205167022219) (lf 136352327729216) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026216531) (lf 13154115652) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 108863597101106) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 622627) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 8265069188806141919290) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555767837) (lf 8559955857719852957704) (lf 53332555767837) (lf 53332555767837)) (lf 1056879)) (node (node (lf 85837127663781805736280084) (lf 1008885487811330064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 1004384089891045384) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 8560117989505461846028) (lf 7315693605) (lf 7315693605)) (lf 3326217))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 13745036271621) (lf 13745036271621)) (node (lf 1315106069256880132) (lf 8043708243428550230044) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233316286277107722) (lf 14966636582) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 8560199067492894195748) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11745419407) (lf 138552290541646) (lf 11745419407) (lf 11745419407)) (node (lf 1531274456545771588) (lf 1062958370959122502) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 70926621024313) (lf 111063023042616) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282159239) (lf 16107462768) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 9298086860234290741312) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 8117396129536604045320) (lf 138553297944732) (lf 138553297944732)) (lf 2056415)) (node (node (lf 6936696433977169445004) (lf 10201235480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 1062924286098661384) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 129751768203276) (lf 6912794663) (lf 6912794663)) (lf 3326229))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 8117414157133615890572) (lf 136349643374616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516151) (lf 860288693293219852) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 7231862348601457147924) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907719) (lf 3342663) (lf 9731907719) (lf 9731907719)) (node (lf 1368103) (lf 1134992876326518812) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 891817740988891178) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 129753378816036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 3375481) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 16643981396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 14966931530) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315186360) (lf 127555697705016) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (node (lf 1405158271937331224) (lf 9150666030031676768320) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778327) (lf 7453367386077380771848) (lf 778327) (lf 778327)) (lf 1958111))) (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 1826977) (lf 9298023787849274884120) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 1004400583371014164) (lf 565315) (lf 565315)) (node (lf 1974505) (lf 8560117993903508357140) (lf 1974505) (lf 1974505))) (node (node (lf 9597722763) (lf 3195219) (lf 9597722763) (lf 9597722763)) (node (lf 1368229) (lf 138550143057966) (lf 1368229) (lf 1368229)) (node (lf 12249124504285601153036) (lf 11946156082) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2105585) (lf 7748524314949199642662) (lf 2105585) (lf 2105585))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 7084369475098456277038) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 14764728412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 120959433146436) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 9150269686876188377104) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 1135030259721961548) (lf 1515673) (lf 1515673)) (node (lf 942181) (lf 6567707499954620760076) (lf 942181) (lf 942181)) (lf 17249050849))) (node (node (node (lf 9463472261) (lf 3162419) (lf 9463472261) (lf 9463472261)) (node (lf 2214797329) (lf 113260167282716) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504854511682) (lf 990873288258060308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 8707908119275567382548) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 3277149) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 1695889) (lf 12819333180) (lf 1695889) (lf 1695889)) (node (lf 16980582643) (lf 7453367404769078444074) (lf 16980582643) (lf 16980582643))) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (node (lf 12416491669) (lf 1116992771199696950) (lf 12416491669) (lf 12416491669)) (node (lf 53332555817037) (lf 6789032397843495747592) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067180253) (lf 8707854105766852788298) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 136349106503696) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 9150666047623862812768) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 7231871351402665394188) (lf 1990891) (lf 1990891)) (lf 3293443))) (node (node (node (lf 4765048839) (lf 3408193) (lf 4765048839) (lf 4765048839)) (node (lf 303139) (lf 864776895999770652) (lf 303139) (lf 303139)) (node (lf 1908873) (lf 11006369828) (lf 1908873) (lf 1908873)) (node (lf 138554573168868) (lf 7231970443788607258660) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5301739535) (lf 3309929) (lf 5301739535) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 14630469708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 1062957277017636932) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 127555295051826) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 8265123232001670463546) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995575837) (lf 91268592222216) (lf 51132995575837) (lf 51132995575837)) (lf 974959)) (node (node (lf 121506572230805) (lf 7084252369413516525592) (lf 121506572230805) (lf 121506572230805)) (node (lf 1423205656064114716) (lf 882810539452432392) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1941733) (lf 107761535320076) (lf 1941733) (lf 1941733)) (lf 3260685)))) (node (node (node (node (lf 155655) (lf 3440925) (lf 155655) (lf 155655)) (node (lf 778273) (lf 8264925054926368129048) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 945860934504169484) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 7453232284685629177876) (lf 1908841) (lf 1908841))) (node (node (lf 10268778629) (lf 3260747) (lf 10268778629) (lf 10268778629)) (node (lf 56628540137479) (lf 9298140883638609985564) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 14966669354) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 7231952430489609371686) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956877) (lf 3539321) (lf 9731956877) (lf 9731956877)) (node (lf 16174669969) (lf 136353804124246) (lf 16174669969) (lf 16174669969)) (node (lf 135804116066455) (lf 1062960575552520266) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 107764756545596) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188949) (lf 864793393975787578) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515703) (lf 981897974504865868) (lf 1515703) (lf 1515703)) (node (lf 1827031) (lf 8117459179931387346952) (lf 1827031) (lf 1827031)) (lf 8658067577))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1826971) (lf 1134990677303197720) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 1004410478975811604) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 107762072190996) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3375445) (lf 11476787339) (lf 11476787339)) (node (lf 1908903) (lf 113261912113206) (lf 1908903) (lf 1908903)) (node (lf 43435743043599) (lf 846777891391242296) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332435) (lf 111061815083046) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570256915) (lf 9663963152) (lf 5570256915) (lf 5570256915)) (node (lf 16308953267) (lf 7600923345159537033262) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139091) (lf 15570108511) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019293) (lf 8707854102468317904964) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107144219) (lf 8264843985735028801552) (lf 6107144219) (lf 6107144219)) (node (lf 16711688377) (lf 1008919572671791182) (lf 16711688377) (lf 16711688377)) (node (lf 942147) (lf 81373255860236) (lf 942147) (lf 942147)) (lf 17249018049))) (node (node (node (lf 11074117765) (lf 3326259) (lf 11074117765) (lf 11074117765)) (node (lf 6509830161) (lf 123155772080156) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 1062930883168428052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722662989) (lf 7231889378995314442276) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 86321394720907) (lf 3440993) (lf 86321394720907) (lf 86321394720907)) (node (lf 10994736881380318601250) (lf 12885524544) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1974417) (lf 891820491177246788) (lf 1974417) (lf 1974417)) (node (lf 2072825) (lf 8117477213021594533930) (lf 2072825) (lf 2072825))) (node (node (lf 10182728842672787832836) (lf 13087653934) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548453) (lf 8265105215404137693238) (lf 1548453) (lf 1548453)) (node (lf 68725718605909) (lf 8559919828922833928200) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050813) (lf 129756465823826) (lf 17249050813) (lf 17249050813))) (node (node (lf 33537319477269) (lf 7896026197850478526480) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150620029098) (lf 107764958093380) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 6936777489418304241676) (lf 1990819) (lf 1990819)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 1351843) (lf 927827290380402716) (lf 1351843) (lf 1351843)) (node (lf 58829174317131) (lf 1004423674189283364) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449731119) (lf 7453367401470543560740) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3244397) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810447) (lf 16912449612) (lf 61026049810447) (lf 61026049810447)) (node (lf 981902380672499858) (lf 945864786217418822) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 8707709980683172020280) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 14362632278) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418967) (lf 1008911876090331200) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218715) (lf 7231925392399170682888) (lf 139103322218715) (lf 139103322218715)) (lf 2105595)) (node (node (lf 121506840682645) (lf 9297861658262689251352) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472891) (lf 945860934235734024) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876133) (lf 108861046964236) (lf 1876133) (lf 1876133)) (lf 3440913)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 188431) (lf 8855256894083166552088) (lf 188431) (lf 188431)) (node (lf 11806492703664705601592) (lf 1044940126306500620) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621361843598311524) (lf 7231889370199221420052) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1253513) (lf 3490125) (lf 1253513) (lf 1253513)) (node (lf 10847144912192639614982) (lf 11677564974) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625469003) (lf 1062972119015325738) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194349) (lf 7305757421183091310630) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 16174817425) (lf 136354072559706) (lf 16174817425) (lf 16174817425)) (node (lf 1108007568553853078) (lf 14093639762) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 127555966140476) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 107215269232704) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288719513) (lf 119852807913548) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457348640) (lf 115457848393736) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 8658034801))) (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (node (lf 1564815) (lf 9298086838244058185752) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 909808494965243924) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 111060607123476) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3408215) (lf 13624500363) (lf 13624500363)) (node (lf 1515685) (lf 136351656640566) (lf 1515685) (lf 1515685)) (node (lf 13893198023) (lf 12348547128) (lf 13893198023) (lf 13893198023)) (node (lf 2056435) (lf 120957419880486) (lf 2056435) (lf 2056435))) (node (node (lf 12013707411) (lf 837759150552727568) (lf 12013707411) (lf 12013707411)) (node (lf 12416606357) (lf 9150593962542034059310) (lf 12416606357) (lf 12416606357)) (node (lf 138003407855819) (lf 15839518828) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227553884) (lf 8560235114981610897478) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361555) (lf 105562780467216) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 8265123242996786741326) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 7231862344203410636812) (lf 1925349) (lf 1925349)) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953329821) (lf 783712102170083356) (lf 12953329821) (lf 12953329821)) (node (lf 15503909063) (lf 1004400584444756004) (lf 15503909063) (lf 15503909063)) (node (lf 13429788191944845590604) (lf 7231925407792333471780) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 79174300680324) (lf 3539297) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816082649227) (lf 119859653066816) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 945863686705791044) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 6936804531906789441586) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 12482797626) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 864793388674187322) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 7453151213295266594824) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104127525053) (lf 8707908158857985982556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569877) (lf 1116971880478769168) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 129755190755423) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 7453313345080875483148) (lf 7047258181) (lf 7047258181)) (lf 3227913))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351717) (lf 1008892084881031196) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918146) (lf 1004410480183771174) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 8707745998485074772004) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3375473) (lf 11745222791) (lf 11745222791)) (node (lf 11745452199) (lf 123159127523406) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 990900782491205702) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 8560172056890246201400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 15033720928) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 927847081992372288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295962) (lf 8707664918298619166728) (lf 138553499295962) (lf 138553499295962)) (lf 2105535)) (node (node (lf 121506572181645) (lf 105563317338136) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 990896930509520904) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 115458116829196) (lf 7047274567) (lf 7047274567)) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1597573) (lf 1597573)) (node (lf 1319067) (lf 9297996766251510611992) (lf 1319067) (lf 1319067)) (node (lf 12953559225) (lf 1004393986301149204) (lf 12953559225) (lf 12953559225)) (node (lf 1908967) (lf 97866467393556) (lf 1908967) (lf 1908967))) (node (node (lf 5033271307) (lf 3457359) (lf 5033271307) (lf 5033271307)) (node (lf 12282290311) (lf 119858445107246) (lf 12282290311) (lf 12282290311)) (node (lf 51132458639373) (lf 909824987639660594) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952557) (lf 107763280150566) (lf 17248952557) (lf 17248952557))) (node (node (lf 1319057) (lf 3359103) (lf 1319057) (lf 1319057)) (node (lf 63225878470707) (lf 138553498501216) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626206978123) (lf 1062964973599031378) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 8560181070686570725444) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635278484) (lf 83572547584016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297241) (lf 1008926169741606988) (lf 136901614297241) (lf 136901614297241)) (node (lf 17248821469) (lf 8560280116893024223240) (lf 17248821469) (lf 17248821469)) (lf 8657969217))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 2214830105) (lf 100066027552796) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115943859833552900) (lf 12819005460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 120956211920916) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932939) (lf 3359067) (lf 42333143932939) (lf 42333143932939)) (node (lf 1515657) (lf 113262180548666) (lf 1515657) (lf 1515657)) (node (lf 13893165199) (lf 1044940129259290680) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 7231952432688632627242) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 13087473688) (lf 12013756563) (lf 12013756563)) (node (lf 12013838485) (lf 8265006136212335362102) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029609626) (lf 1062977068226936936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025498287898684) (lf 115462277578826) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12550627475) (lf 117657408552976) (lf 12550627475) (lf 12550627475)) (node (lf 67623924883483) (lf 1080987063388209236) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925351) (lf 8560027917512914272268) (lf 1925351) (lf 1925351)) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3178813) (lf 4764803079) (lf 4764803079)) (node (lf 15100813465) (lf 9150404801462079504412) (lf 15100813465) (lf 15100813465)) (node (lf 1908935) (lf 1004410480049553444) (lf 1908935) (lf 1908935)) (node (lf 1135039063399416036) (lf 101166076067876) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 837765199679471754) (lf 138551351017536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 14966882372) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896983) (lf 8707755013380910923826) (lf 7986896983) (lf 7986896983))) (node (node (lf 702645114753925252) (lf 1335372) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424633258023) (lf 981886979388637242) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057741) (lf 8707529810309797806088) (lf 68725987057741) (lf 68725987057741)) (lf 1056863)) (node (node (lf 85837127663781805736280076) (lf 8265123208911926280208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 860277697908342792) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 8707691942095406694412) (lf 6778560549) (lf 6778560549)) (lf 3457291))) (node (node (node (lf 9739988966106397196292) (lf 3162439) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1315106069256880132) (lf 8265069172313467502620) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 1062972118746890278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 8707773020082839044132) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 14362001492) (lf 16040452263) (lf 16040452263)) (node (lf 12544200348022960848916) (lf 1062972120894373958) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1693423836756623464) (lf 8117477220718175928376) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14429642887) (lf 16107724912) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558553) (lf 1116998268757901376) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553499295900) (lf 8707691939896383438856) (lf 138553499295900) (lf 138553499295900)) (lf 2056383)) (node (node (lf 8117288054694580748428) (lf 117657945423896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671898730652) (lf 1062972116733624328) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040927463) (lf 8560280119092047478796) (lf 16040927463) (lf 16040927463)) (lf 3375385))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 270363) (lf 138548666662936) (lf 270363) (lf 270363)) (node (lf 516143) (lf 882810539720867852) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 90169885884436) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268778631) (lf 3162443) (lf 10268778631) (lf 10268778631)) (node (lf 30239724199943) (lf 8043744272225569259548) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 909820589593149482) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 8707908128071660404772) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784716) (lf 3424633) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581231) (lf 16912449620) (lf 1581231) (lf 1581231)) (node (lf 12618104422856248573974) (lf 990902975072010314) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 129754720993336) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301653) (lf 16913031292) (lf 31337759301653) (lf 31337759301653)) (node (lf 1405189058732695606) (lf 9298276011418640646208) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778319) (lf 107761266884616) (lf 778319) (lf 778319)) (lf 1958079))) (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 1269911) (lf 927825091357147160) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 1004403881905946644) (lf 581699) (lf 581699)) (node (lf 2040041) (lf 103364025614356) (lf 2040041) (lf 2040041))) (node (node (lf 10403029131) (lf 3277139) (lf 10403029131) (lf 10403029131)) (node (lf 11208532105) (lf 102266795671606) (lf 11208532105) (lf 11208532105)) (node (lf 12249124504285601103884) (lf 1044940128856637490) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1990771) (lf 108862791794726) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 819750794793762862) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 14967079004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 127556503011396) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378259) (lf 85771570872336) (lf 1946378259) (lf 1946378259)) (node (lf 2039993) (lf 1117024657037197388) (lf 2039993) (lf 2039993)) (node (lf 876647) (lf 7231790286609372577804) (lf 876647) (lf 876647)) (lf 17249050817))) (node (node (node (lf 10000343173) (lf 3195187) (lf 10000343173) (lf 10000343173)) (node (lf 4362346521) (lf 10469670940) (lf 4362346521) (lf 4362346521)) (node (lf 12027664488512300269574) (lf 1004423673115541524) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234301610) (lf 6936723459416915230756) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747488267) (lf 131953878499386) (lf 32438747488267) (lf 32438747488267)) (node (lf 16175079631) (lf 12617244732) (lf 16175079631) (lf 16175079631)) (node (lf 2040051) (lf 107763548586026) (lf 2040051) (lf 2040051))) (node (node (lf 46730922074131) (lf 13087506460) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515685) (lf 1135007169977614390) (lf 1515685) (lf 1515685)) (node (lf 68725987057755) (lf 7231754255613330292744) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180221) (lf 8707908148962381332554) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618171440365453450) (lf 138548129792016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 122605479125012) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 91268860657676) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9597689991) (lf 9597689991)) (node (lf 319523) (lf 8265006121918684200988) (lf 319523) (lf 319523)) (node (lf 127556637982856) (lf 12819136548) (lf 127556637982856) (lf 127556637982856)) (node (lf 1957999) (lf 103365099356196) (lf 1957999) (lf 1957999))) (node (node (lf 3154239499) (lf 3342697) (lf 3154239499) (lf 3154239499)) (node (lf 1433647) (lf 15033172044) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 1062957271447494724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 129754318340146) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 688163) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 9150566947541339553850) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 93467615510536) (lf 68725718556701) (lf 68725718556701)) (lf 974943)) (node (node (lf 121506572230797) (lf 7600761203478323494936) (lf 121506572230797) (lf 121506572230797)) (node (lf 1423205656265465884) (lf 1004410478170505224) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15906676933) (lf 8117450174931155845132) (lf 15906676933) (lf 15906676933)) (lf 3293453)))) (node (node (node (node (lf 548871) (lf 3473693) (lf 548871) (lf 548871)) (node (lf 221207) (lf 6863008534118911098904) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 12818939916) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 91269397528596) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1122437) (lf 3293515) (lf 1122437) (lf 1122437)) (node (lf 10846928735012479320070) (lf 100067235512366) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458688581) (lf 1004423674591936554) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723048) (lf 101166210285606) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187983) (lf 3187075) (lf 1187983) (lf 1187983)) (node (lf 1581201) (lf 138552827412566) (lf 1581201) (lf 1581201)) (node (lf 1108007568553951430) (lf 1062960569982378058) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255332443) (lf 108864268189756) (lf 8255332443) (lf 8255332443))) (node (node (lf 31337759285257) (lf 963872585778118714) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 1008919572671742028) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 111059801817096) (lf 1827023) (lf 1827023)) (lf 8658067569))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 1237135) (lf 927825091759816728) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 891817739512496148) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 8560172037099036901396) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 12416508041) (lf 12214501430) (lf 12416508041) (lf 12416508041)) (node (lf 12322848423038629232654) (lf 882810542673657912) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8255332403) (lf 8117477210822571278374) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 10939924496) (lf 5570453523) (lf 5570453523)) (node (lf 16308986035) (lf 864786791604420654) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439131) (lf 15571083368) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 8707908145663846449220) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959644179) (lf 95667175669776) (lf 3959644179) (lf 3959644179)) (node (lf 136902151184537) (lf 8043744299713359953998) (lf 136902151184537) (lf 136902151184537)) (node (lf 942115) (lf 8559955859918876213260) (lf 942115) (lf 942115)) (lf 17248952513))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 6510092321) (lf 131951865233436) (lf 6510092321) (lf 6510092321)) (node (lf 14430101703) (lf 1062972117538930708) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930637) (lf 93469494558756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720901) (lf 3473761) (lf 86321394720901) (lf 86321394720901)) (node (lf 10994736874783047434250) (lf 113262583201856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16175079569) (lf 1004411581708681284) (lf 16175079569) (lf 16175079569)) (node (lf 2040037) (lf 8560235099588448108586) (lf 2040037) (lf 2040037))) (node (node (lf 10182981044251920580612) (lf 12215148598) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548437) (lf 9150593966940080570422) (lf 1548437) (lf 1548437)) (node (lf 51133398294557) (lf 8707493781512778776584) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980484317) (lf 127558113624156) (lf 16980484317) (lf 16980484317))) (node (node (lf 51129505521677) (lf 9150404794865009737744) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 1564767) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 7231925394598193938444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 1368227) (lf 85767544733724) (lf 1368227) (lf 1368227)) (node (lf 43435877294091) (lf 1044940127917113380) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194347) (lf 107763145932836) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 3309933) (lf 9731956871) (lf 9731956871)) (node (lf 11142112669538808283150) (lf 13825114190) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089988771729391762) (lf 13289119814) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 7453367412465659838520) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 14631067738) (lf 10268893331) (lf 10268893331)) (node (lf 135801968320663) (lf 1080969471202000960) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 97865662087176) (lf 123709890977949) (lf 123709890977949)) (lf 2105591)) (node (node (lf 121506840682637) (lf 95667712540696) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107357) (lf 12818907144) (lf 12685107357) (lf 12685107357)) (node (lf 15369543845) (lf 111060070252556) (lf 15369543845) (lf 15369543845)) (lf 3457297)))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1138821) (lf 1138821)) (node (lf 778263) (lf 7084387477402337886232) (lf 778263) (lf 778263)) (node (lf 96718788228421268288241696) (lf 1062972117002059788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621361844068098150) (lf 93468420816916) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1138699) (lf 3359055) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 113261375242286) (lf 12282355879) (lf 12282355879)) (node (lf 51132458688525) (lf 882810542271004722) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974511) (lf 103365233573926) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 131954281660560) (lf 138553095848026) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 14966997074) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 129754989428796) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 5637767203) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136902151184567) (lf 123151745450060) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 120955406614536) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034785))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (node (lf 1826959) (lf 9150593950447406153752) (lf 1826959) (lf 1826959)) (node (lf 11953868503918561476612) (lf 1004413777510744084) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16846266603) (lf 8707773011286746021908) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1351817) (lf 138550679928886) (lf 1351817) (lf 1351817)) (node (lf 16040714443) (lf 12819300408) (lf 16040714443) (lf 16040714443)) (node (lf 1990867) (lf 127554489745446) (lf 1990867) (lf 1990867))) (node (node (lf 14161191059) (lf 10200834072) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 837769591886659638) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675210) (lf 1044956072647655516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227422780) (lf 120959567364166) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361547) (lf 9664299024) (lf 10537361547) (lf 10537361547)) (node (lf 67624059232299) (lf 9150593980134220103758) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990885) (lf 7305649320498383061004) (lf 1990885) (lf 1990885)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 15100813469) (lf 9297942725255005323292) (lf 15100813469) (lf 15100813469)) (node (lf 14430036103) (lf 860288694903832612) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091627) (lf 97867541135396) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85771571798154) (lf 3162467) (lf 85771571798154) (lf 85771571798154)) (node (lf 129205167055019) (lf 123158187999296) (lf 129205167055019) (lf 129205167055019)) (node (lf 63227757764691) (lf 1004418178778546244) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147507) (lf 8560136024794692288562) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537345173) (lf 12886237248) (lf 10537345173) (lf 10537345173)) (node (lf 31339772796967) (lf 927843783054819386) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767885) (lf 81372987424776) (lf 53332555767885) (lf 53332555767885)) (lf 9445872513899808129212)) (node (node (lf 51131384569869) (lf 7896134284241535614992) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 860264503768612872) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 101164465455116) (lf 7047258149) (lf 7047258149)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 160531180961796) (lf 1134992876326453276) (lf 160531180961796) (lf 160531180961796)) (node (lf 99739700883462732043010058) (lf 12819152934) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 108862657576996) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3408241) (lf 13892706439) (lf 13892706439)) (node (lf 11745452175) (lf 131955220676686) (lf 11745452175) (lf 11745452175)) (node (lf 46734814781461) (lf 1004423676470984774) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 8707746009480191049784) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 15033172035) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 7896134310629814681664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160135155868) (lf 7231952413996934955016) (lf 123160135155868) (lf 123160135155868)) (lf 2056439)) (node (node (lf 121508719730837) (lf 10201169944) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980123837) (lf 1044940126038065160) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 120955675049996) (lf 7047274535) (lf 7047274535)) (lf 3277077)))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 1319063) (lf 864774696439644184) (lf 1319063) (lf 1319063)) (node (lf 12953559201) (lf 860280997248581652) (lf 12953559201) (lf 12953559201)) (node (lf 1908965) (lf 8560090972305744085012) (lf 1908965) (lf 1908965))) (node (node (lf 2885902347) (lf 3490127) (lf 2885902347) (lf 2885902347)) (node (lf 15503646887) (lf 123156980039726) (lf 15503646887) (lf 15503646887)) (node (lf 59928551661581) (lf 1004413779524010034) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952557) (lf 8560172046994641551398) (lf 17248952557) (lf 17248952557))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 63225878437907) (lf 136355548954736) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398212635) (lf 1062964968028889170) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 111063828348996) (lf 16846315739) (lf 16846315739))) (node (node (lf 828746454143238280) (lf 6715299469142098378768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581241) (lf 1135026961187029068) (lf 1581241) (lf 1581241)) (node (lf 15101304993) (lf 8707908112678497615880) (lf 15101304993) (lf 15101304993)) (lf 8657838145))) (node (node (node (lf 2483200005) (lf 3359023) (lf 2483200005) (lf 2483200005)) (node (lf 2214830097) (lf 102265050841116) (lf 2214830097) (lf 2214830097)) (node (lf 125357547602052) (lf 9932890132) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 127553281785876) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626565) (lf 3391835) (lf 42332338626565) (lf 42332338626565)) (node (lf 1908921) (lf 12482936890) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 1062972119954849848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 101166478721066) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 837759151089598488) (lf 14161240211) (lf 14161240211)) (node (lf 1466533) (lf 8855301946572114755638) (lf 1466533) (lf 1466533)) (node (lf 9224371956382669815962) (lf 1062977062656868447) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599021) (lf 120959835799626) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111123) (lf 119856431841296) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 1135030259721961556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 8707601870102859120652) (lf 1990887) (lf 1990887)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 3277117) (lf 2617368583) (lf 2617368583)) (node (lf 12953329809) (lf 837755298235498524) (lf 12953329809) (lf 12953329809)) (node (lf 1630345) (lf 891817740586237988) (lf 1630345) (lf 1630345)) (node (lf 131957302051044) (lf 8117396144929766834212) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1140973579) (lf 3342691) (lf 1140973579) (lf 1140973579)) (node (lf 1053944579064422562) (lf 13825065036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757748243) (lf 990899682979577924) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896951) (lf 111062620389426) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 622659) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 1008908577555513402) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555702301) (lf 7231862342004387381256) (lf 53332555702301) (lf 53332555702301)) (lf 1007735)) (node (node (lf 85837127663780156267462668) (lf 85772107743256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1423172670715281436) (lf 1004392885984198664) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15906709733) (lf 7231970430594467725324) (lf 15906709733) (lf 15906709733)) (lf 3178765))) (node (node (node (lf 1188959098322862084) (lf 3211591) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1315106069256880132) (lf 981870486714220572) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314800843) (lf 1004406082405629994) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 115459727441956) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 3506545) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040452239) (lf 14630469716) (lf 16040452239) (lf 16040452239)) (node (lf 1531274456545771540) (lf 1004418179181199434) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1693423836756623416) (lf 8707773031077955321912) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14429905047) (lf 16644333688) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 1135012667535818816) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 103363220307976) (lf 1826911) (lf 1826911)) (lf 2023663)) (node (node (lf 8117414157133615939732) (lf 119856968712216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 860268902083624972) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 8707854071681992327180) (lf 16577798375) (lf 16577798375)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p29029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2324467891f11fa205441f891d0fde23ec7f982f3020e0424346868f058a17dc02d809b006218bc2e982d1107a20e446389030f8a236c41780130b620a540b486df04361dac0d2870707a13fce335840701c60bc27f8c915122e23da7f7c793082d16662c0879b0b313fb621c864f0c253fae2ed862f04d2026c13f82cf1f02207a3fac8450fe93fa6217858f0b1a11627f3c0a1059d2116487884483472b9c3278b1c833f067c10f81a29fcb05042794365880a0d927f1c7d310e53ede2008fb69fc300dc21c4fdf885e01b407c84589fbb02ac2434fdb837606dc2434fd98b1a199401681b504713f5e48f883e9fab16042cc81d91fa7232c405c91710153f4612d8fcf82ea06827e6c68f1f973ea444b4fc98e321c5c2e740db8c7a1a0206bc0d7002e036a7e3c0ab09113f163208489090a009c38f85ce9f8708440834fc18e3615c43ab4fbf8156122a7dec5df1f7718e432f4fb990d6234646988d09f6f093c20d4fb5809600240164fb382e6096c1ca81a0840b19bc3c44203840608741024f8b8b623e2c32a427d8bae09f27d8c5fb00ca112a7d7c27b1f5b01fc7d1c8210fa724443e94fa1823203527cdc60d08cd3e6643e8822916722cc48f87fc9f233e944384f8f8d421d543304f8b91d2243c46b427984ca09e213fc265007609fa7bec0450f6d3de631786529ce310e432a88ed90ea21f648188ec8f6f044406a45d18bca3c1c43e87b70bda39742f58ef1008609942e8827c90fb17b472e85eb1de2010c21285e51e0e174443e84390bda39742f58ef1008617443e3c8790f8e39ae413827a90fb124424f8efb0156375a3dbc8270f8e21e440f87b710fa17b472e85eb1de2010c21285e11e0a17442dc85b51cd6388c21c84910936127c77d8f031bae07d402580d3022635e424484a9096a3be42fa805d089139ae41387c710f217b472e85eb1de2010c21285d11cd63bec24884389cd717ac77885b90b6a39c4735848a9ce317b472e85eb1de2010c21285d1087539ae27b84f91e0614ac7804e65854a3a3a72ac6f302fe0dd2726c81f04f5221e443890f10e13926443890f103d36de379817f0a25238e121821b0b2e205448f88c890bb20943fbc8f30fed2126443890f0fbd20d638087030f111efe40088d312151eee38d853a87c702a40684133886204ca169c62d092a1952099c645016a1222098c7250799002609981310471001e06e80fd01ca038c6db80091f1e001c738842d005e10fc01a85e71d09001e7c78e71006e00d4019802f000e00140018c5d18b6381473a86a101b6035433081e303d607cc05480ab0e5608e47328e4d1cda18cc7c58e730bca197c2de85c50c6e18d43a487891c920d041548e551cb60ed47bc8f7d05a61eec41a883911c61edc3df885d10920f8c19383210b4a0dfc30a4e49806e00d462d80771c920c147d683171cd60b0c1d683930a1a1bd27c5c037006a0ab422e8e491f5a39aa738cf97005e00dc06a80a901b600cc1a88c2b1c6217a435086610cbe0ad415283fb0c6a0c1418b87a704aa108a419c61510573e84415400981c6039407e80091f1d20b62c7867f097d0026004802f1f0500264168037006a00cc702802f01b603540fa80a9015639c47268e6d092a3e6c7c58008905b20cc7cb882c801300240018f90905b0d4401b8033005e03540548e15105a3e627cec173071e0662416cfa3105a1eec41b8f9a90673e5c01b803306a23e723e5c7cb10653eb60048007000217ec14984491f5720c4441c8c711053e7615c8e2e9f1f3e3c7ce4f879f0e20d27d4c91f11e93e9e48788869f4b1edc43e4fa3800e00042fb82929f1f00bc7ca8f8e9f43243c4704f81921e20d26dbc0fd03923e046db4f9f8bce10fa444c87f111136de6db8f9d806200d46dd4db7839203f47c08db69f37001c001862f059d3e661528e08914f18bc3168ec48f871f0c4534f898bea11226dbcdb71f123e5e0178f958bde3e327c9c7bb11c53e2601b8031054a3712425c7c3109521fe3dd887e9b6f072407180e501fa00bc004800700023e242fb829310621f1c44184491f26036c01b8035006236d422d8db69f2707247c48f810bee00240008007052620c43e3888308923e3c018803306a2116c6d44f918c5a11e27c7c037006200cc1a88da69f1300bc7c780db1f113e3e01780db006200cc15c83511b5d3e36216843e9f17223c41e4f89806e00d40188db508c236f27c3c90f11d13e16488882c9f0710b42f5843e9f0300bc06d488f8f8e223a7bfc7950dfd3df64238837000e001400183270b560b4a7bdc90f10553de62d485a7000e0014001832705a63dde4248f75920620e27b9c10b1ee3233c7b7c8fd0fdd19960bc817d0059198633285b50cc13db60bd817700593dae0b8816f00593da638d81bb0a751f3e07181088833100420c47cd8cd61e6c2c180e3049a166446488cf0f9e1f3445e87ef11f6149c08384990d190c06137830105b93d9e77884f51e013bf610f822704013bbe7778ef309263bf2777c497093a3bba7b2c1b70376122a77fcf651dfe127c7774f658932124c77b4f6383ca07b411c4f61844208a4100427b84ca09ea7afc06b00de08e27aec04f087d3d6e7ad8f5d006200d46d04f5d9eb6354401d8d409eb700cc01c803f1a853d667ac8dfb093a3d427acc49f093637da7abc24f082d) (ReplayFast.packedGroup 6 0x3eba490c583204d165e3cb8596923f160c81a491d89323cb248bc49f1ff9245601b8df2840b1c641024911880e4022487c4011fdd24262128ff6920710947f048fd8c663f9a469c4271f1109f6132827c918f10c47e2432184d60c8213bc26504ed106e200841a85e3101c17842cd84d20b32168c26905a10b3e13482ce88fb10a423e48c184961f3a222c4270889112e213844a86cf10141b3429584ce0a52148c26705210a4e1338292851f099c14742f3880e0bca177c40705dd11e6214847886c710141b142cb84d20b2a193c26b064d0c8e135832290df10047ab44178802105a20ac4010829104e20084128873109421c443d884a10f2223c427088d11262138448889b109c22644e188561382273c42b09cd138e21584e28a47160c29145278b06149a258c587096114862c18520900f21bc403486d90de21b23f9c86f0fe5086e469821a9023234c408489591a6225244fc8d3113d218646988c08fe3234c3f8480191a62002009c861002520a643088288fd321843f447db90c21f6a426c86110991f1646387c48fcf231c3f348a9918e22a2051c8fd014523ee47e88fa913b23f444e484191fa2102458c909116122de48488b691e7245c48a48bf922e22fa457c917115d224e48b889291af247c46b4803923e200a45ec91f1179225e48f889690af247c42b484f923e213a3e4c8f30f91231647988c490bf23cc42f485591e621523eec9030fb9222e481888a8fc7240c3f148539222214a40dc90f103506ce48781b28f6b243c3da48a3921e228a3b5c9250ed5237e494876a91bb24843b548db924e1daa46cc9230ed5235e48e876a8b63236c2d8481d91b216c240dc8d70b61206646f85b0902f23742d8421b9036086a40ac8190435201e40e821a900b205c10d4803902a086a0d9c80303651f7640281b28f93201c0d940a38fba028a009c7c900251f163e280128f831f0400947bd8f7a004a3dcc7b900251ed63da8012a0b701447c643bf88060efa1e0c403078114a62c185288a4b160c29245058b0a1412283c5850a0d12be2c384ae8967161c2594477885211da23dc42908f511d6214847489cb10ac27250598b02165a2c9c5810b2516562c085949f3f10b47cf41c38b16070a820c24f208140ce2059032a01f1024807501d8b1240727aec42d1eb910fe216843ea023102c8085019886640627d4c3a11f51415e12685989f6f1e7c7db4ff98c663fe27edc4311fb53f762188fdc9fcb1b0c7f24fbf88623efa82ac5db04fd3f1e2188fc69f63109c7d84131881604c27b4c5711ed10c162078304897f163c25f42dd84e20b72170c27105c10b7e13882de8a6f162c29b448d88621232243c431090d1216218848486e710341b94377881a0dda1bcc40d06f113ae21984ea87a7102c1e943cd88160f321e5c40b07950a8e13782a285c709c41714301815a0c02279c43309e513b621984ec8a2f163428b45158b1a1452289c58d0a250dc6206837086eb10341ba433384e60cca172c27105c911662178458891310c4244448b8862122a278c43309e1143e2c6850e8a23163428844238812108a2d0c5890b4114fe2c5853e8a77162c29d45398b1614e229ec58b0a793d962188f64a08f10bc8235043873a410a303c4330c0d400e13890029b6f16346db4e55881a3952829c0511f051fd609283250fea0542828c195209f23343ffc9090ffd14be2978238a09b156481b504b808210ea45dc8d31175214648488508f7709740d041c383861eea824c06900e6119a823c0730c121162822c2730e3a1c5c19940f581ea03c4016443b884a10ea821c40d0dd205cc1ba50418b021e7c2cb503f87ae40fa277c43309dd40fe2ad9036a07b09041eb903b8356076a104c7970b0a40d426a88bd117e247c48b88c9116a165c1048504a0731e5c2ad8d83048623540ed881390de204a81bc24f205140d60d8871509aa1492819c71d0799166e2c0859aa06319c433785cea05f10340b98370a05b16043cb85970dfa40ae46689079212241a6c1c5810486156c2cb4d5b9b0635340e88d5a8ff71094020814f0ff610ea277c6c309dd40968128a5089df050427750298b021e7c2cb8fb90831409e0d684d50a45409656d83d71591408e02583e2a043162412e87a50b410f3e20583cea03f08741138198a03b09742d0443f80a610fa80dcb7d04a2089c0ff5019826e13c280bc333005a0b540e083d08c0f162c2c684ea8c07181c3018788864b09ac192501589ee361a5bec25103312a0e5418b6107ae2df2809c433026e13ba808c71d079d08163d18204a01f1e9c211500d886613ba7b1c5f500ba185404088e50fb3231c3ec47818f061e047b1500b84b206827d4c40904b60fdc211483f9f5220fa804c0e305e50f4620583d0a00f102c38e83d0a00b06e410050038c8a02d41714dff8baa18526f8c67d0cf2173a21bc425086d37ae134809b05a112ee23384bb08b1379e6eb818f1b59378e6f18deb1bce12446ff4deb9bc637c42478dea9be7175421d4df1892a378e6f98df10936378a800c7770eda1c127ffc78f0e6d3cb624b84931e593ff601e8ff69ff70874113819a9ff309a405082d09fef176421e4879918e21e27fac21d044e06823fcc8c70ff11fee43d88610ff520e620487b104c2108a3f7c7a70ead1b7e126879b0b0219ac20380e30766)) (q (ReplayFast.packedGroup 6 0x28ac5b8cb4506fa0e045b8402f805e31da4cfc5d7219a09f221fc99f06fe2682024cfa511a500be8e6840b081a103c21f8f8d002a005c00c802f00a2012402782a30b7a16fc2f8861d05ca303c3c182310a2a4034205840d066633bc2138ca118922f6460c8c1f184630e42eb805d04ca026c09790c299433224213809b19422fba454c8a9104d3286633805d08161034199826523a23e943da844b024e0494281900d1941474640f9178a39f1f1441351cd881a103c8e5c60900e60a8a8e4c5bd003e0a8a8e3c01f01a5471620784090d42046418b51c3808617748e0c27b104e21e421c51bf808617748dec7c7087946ee4148278a37343cc0ed51b78bc6416a8dac09d104e1f9c06551b3896a04ca8d8d0af04f546be2fa8444a35b14ac7df51ab813a032a8d4c3d707ba2d8a8d3c69b0cc146962958574a34718e42f28662a3430e9450b519f8bd63d72592c3db1571282e206840f08122c941c08a0aa33b0fec520519b8d6e1b4a8ccc40b081a465e0a086c30665462643e86549eef46240644b85800600141688f77064d2cfe5c28381167d4656207840923271a8c18b51918816103c8c34ab595b60df455a50b98816103c85c518f8136032a8c6c3b5231718bc6f551898fc6208a8c3c0a905b946162fa805d0895460e01f814f2303217413d517f8bea37fa8bec6b7203145ee335868ca12b100c38688d68d831e7412590948d7b1b0435e5179807e09da8bbc25d02ea16843b78514a2eb1b6437e517381d643428b8c49f1c5944b612680e5225a166a8b7c0811f473e8c13d516d849206543ff88cd0b3545ae0e287270a7503b607680ef005941d683a841aa2d306ac38683bea2cf095c2d050ed8f3e225c87651658f3e436a8b1c24d21e145860b386d90a09246e2b483db1235457e7b6802d06560dd28aec6690d193ed605482711f69456e0d18b18a2b30e040b291578db60d9a8aac1d503ae36b228bc17f0a2d454e36c86fe9e8b06d40fd4f219bc62474790849f1e8904ee09f813b047145467a18dfb09263ca28a7c64f16454536503864f14053d667ac8f24a29715742af8557150945261d08198a28f06e41f781faa28b1c2c2a68ffea287102c0dc8238a28306e41e8513f84aa44f61cf900ea2770a5c182512582da449289cc0a90c760b8286ec3f321b941be127906ea1231c5484851378372404289ac24b1fe61e747eb8863083543be11f878f018243ba870c8d721c1423611f87f110224232738c0c1047e39c4899cf71020d43968728106a15b093485681089fc316040b38fe10b3544c602d8294a25f090c738511da23a076a896c4b122572274467512982fe1452893c1750a293fb63c88feca24b1b841b25123900e2282890c173033201dc084511f9026077288ec81110b5446e1428910923706ac386891b03b944663ff88049fab016c2fb8fd4a22f204c39b511582ea3d5a889c1ad0a4944467c9881ca19312cc25885f5219211ea887c1af077d44363f4887aa2170b4402d91098f8a20f2883cf9310e53e7e0278f9ea20b1ffc433841aa20705cc0ce5101837615bc10050ff8626198287ec8b7119942fe85f84b0a1f705240ec50f9917e232a87bd0751f6d43d620c81dd21e7204443550f181ca041a857d0af087543be32790c0a1db23242cd4fd9819e3f621e0c1ab078143ae0da81b700590f061ed83c0a1d307fc873c6b7202543967b78814a1c722fc44c50e191ea1a3286fc3ab107143760dc9006a1b709342cd47cd83621c543e650d98ede1ddc3ab50d78f4a1c743ab50d58dd61e22869c46b21a319b425846bd8d7a1e22867c66d05e1433630a90cb9f262082864c88f102d431e39283d0a18b1c6c2b68756a1871ed472650c181c619ac7d7508b87ba422a85fd017020d427611f8e7107b6427285ec0e3020d42ee3c89058a0530f7481443c18e1a0f0285cc63b05bd42de3c984190e7242d647988648fc33e4c3f05061a0c21a32849c66b212542ce7c988eaa1271e7484950b184224252857c82910f542b67b8859aa1573f5c3f550a98e2a11ac29350a7882e417c0cb50a581d612ca814c2410ac240a2851c7270a7d42860a48194a13f1b840b68506a13b1c342b08791119623cc39b509b82e60dd2835c66920d542660719094a12f012c0695095883241d408343318e4206f419883d2a12741e4480868c92371ce4409c81312353ff60ee8ffd020d42460d88526a11f05cc1bb508d9f860772845c793083142260dd853ca10f19a425850858e16149a841c5db2103415483fcf990ca941f67eb82f0a0f70714393853c8d2305240ed468b8d221d6c3455079848241de3ce8418a0eb1fc44355073849e1e7c20c907190d623442cd506f8f3e1062836c8d1108541ae07284b0a0d323ec347506781560362832c1dd1fa64162480c86d1201418e3da8870a0c3409c2cd505f900221aa82ec1ad0e1613542925035a0b2409e46888fe91871fcc4615017912e1faa804c66d05e53ff67b7880e9fef1f0c43b4fef845e06827f6d0590e7223cc4654fe7a0ae3dc40844fe1900623227eac7c5102d3dce7b990569f8b086c46d4faf820e1a347c4c7f312013d5e22785149e5b03940844e718f22158482c46df88161b7a6f9c5d31fd924a6139901691c716044714927884a39c23e6c5450f99082636c8208924b090c7ea4923806a) (ReplayFast.packedGroup 6 0x6406a47b786821edc08c8bfe8f6f00bc60280fd17ca010c3db919904f6209c3ec8cc917ae301c27b811117d9301e017804301fa09ec41387d919921fe46034bf7823e2fda603c04302224664205840d17da049c6534bd7805e010c07e827b104e1f646648c1505822f5a602c119066e30125f2c3410f6e338c6038c2b232a03f401f802f066e32bc13d88270fb233240888be49993016c0c7807c94130dfc1c18a0885cb102c20782e49983010c8d84cbd8c9e3eba648c05b01011ede1a087b697b309143ca90c08f6f09d4205840d19222ffc35c83330032009419b8cbd0f6e2f6265ec02f0c1a32ce142807705853246648804304fa209c43c91991966303427b843a9967010c017827d233232f45fb8019004a0cdc65987b717da016c5ee4cbd904e1fe4205840d024e13dc653c15103921ae41998019004a04640694c9184f2301c207840910423e4c6488be5197a1a0c6534cbd805e32a62fb8612994f044418b4c9b8816103c31d82e4992301dc3068275005e0a1419b82c2990b3e6432942d3819615541694c77876a2e12637c5f50c252226444847898b74634624c83d0fce463a617c6b7201930661be89b0805f31dc156802e97ef102c2068be0805f31dc152802e97d7220c40b42af806e21ec43987db1f2602041c08dfe82270e041c18aa880d30b7c8e482dc805f00bc03481130bae175462d411399c617746374069805e31dc0898c6700d2338c5f582ae97eb21444024beb855231da157ccbd0086473467c827b103e209c7c0887905562fdc02e8bdd0872312415785e50d9a0d041a78ca7199242e43318c910c720ed47fc8d0a855f0abc60c8d36855f12748e28c1480d331dc0178c6702260abc37b85e50d9a01a4021827b10423e4c5f586189173227445c406998ee47340178ccd0bea01a44108f930c262fae341866080d31034207827b006a2f94331806923b50abe63382af141746ec47342af98ee00bc8e682af199a17d43098c77005e319c08985e50d06112c364874f0cbe4734666842704ca1df4205822b081a103c2de86390c760a8c668853d1902015c0108069014213c41998be504f2335464b8035103e11be09787b48897179436985c50cb50abe63b802f18ce044c8e6804304f6209c412887910be10ec21c82af217232142258c2f06820d3c60c8c9b198233d41da85650ac60f92225c5e509ee13e46768cf50d6e2faa157cc77005e319c021811304f6209c43c84390876207c7d2842504ca103420785f50f8e184c3418a0b028a13dc27c8ca906f60abc225805700ba0a8c5fa85b30b7a1d3c32d444b8f2a112422586690db2454c48588bb113e141410a816b096211bc3e24ca98f2a1a0c63b802f022619241188223081a103c62f82a300ae01a4224844b033219a436c868d11f223d445b8fd70a0a458410a816d05e6282262fc5b30b7a197a505cc77005e044c63387c70bea010c13d882710f210e43ec881f1f4a192450582ab18322fd424e91c517ad282e3ca805d17c601fc224844b030609143348c5f18e20e0c5054c7182ce454c630c7bf0329317e8bd883f1221315e341861298a718e47e34c198bca1d3c36985c50cc52fe62f28beb8e9e1b4a3e3c0430f8e09ea5f1c05d01012f7601f818f22dd1f1e4108f9322fd053e325881a8227102c20687c70226053c5ee802117c31ae41994bdd829e4734205840d081e0a8c2df8333026a2f746668c5b18560cdc13c803f195e209c3ec82ab17ca01740c7808097bb102c206840f054616fc1998135233247345f18bdd18be33b45f08c2e97c731c468e8c4b17c3010c13e84f7215d2f76205840d081e0a8c2df8333026a009408f85f10b7a46645f08c6118320cdc27b87fb18ae063c5ee4be1884a0994021827d103e209c41088d31f4a21e47c991c1087610e43098beb0c9612248e9881b0952135c222414fa39a325c64d8c531952010c13e88d305562f8a089c40b081a338c6378d3d194e109402191990d720ccc1a08d1b066e006408f8025189232f427b827b104e1fe443c8151029e245c0e4818f182a034c0898bf68f8f2f846718c6f1a7a010c1558bf717f2305424f87c697f3010c5fc8d0b09221f1e3e3890285cb02a41724bf9a39a33e402e8043081a103c677827b002a207c1518fa517f133be05591cd19f2017402182a904f632f441387d910f201fc040890301fa063c24d80d3189207d469b4bf98b7a17c47e384a908912fa604d80c897c333bc85f8be105562f925f0cbe105562fe25f0d1c117d6475c5f4862f17c12fa68e08beb17d21a9c35891d297d70aac5f551d38086103420782ab17da09ec41388790872126c24f8bf523ba2f5a5f4c043084a2fa413591d310312fa68e6840d081e17c42fa82a300d22fa28e0c491008647025f0c2ab17c142fe6778bdd85562f72677d0bf239a33ba85fd0bf18cd477629580ab09e2122c01091db8b7a0a8a469c037104e21e4481849f0922234a85fccd923b642fc48151db806a17d402e840f081221ec43987db1f2601fc30980fd0d060c5a85fc0351a62127c248827d11a717d402e881f104e20847d287d91f26234c040807f0c2609140728685217d476640f827ca3af102c20791d58c8a02d417251d3905209f2017c5eb005d474601a827ca19b444430a50c3a196184a650c62f1035308e31984789457))) (q (q (ReplayFast.packedGroup 6 0x30ae24986071a3216342c58ae509aa2b8a169cd090ef6476c2ea8c2b238a0b4a8dec5890b16153c8de51c5807a175424b809d0b12162c21c887b0fd2474c8de80ca85a7125c30380b905a647146904c2b89ea30aa8edc4970c0e162c66b851b15c9474e24b809d0c0e146c2a78cd70baa473601e80cb0fd2472643d8438a0c31e6c83051c58b120894116858b172a2e5c2a38549173247145374d098c0e33fc6848cd309ea127457051c58ea208028e0c2f5054546f62ad8b9ca377175c13f42d3894200f421e887110f621d47d387e910fa0b4a67bc5f11fd233da886c3b51ff10b4e04e862d08f602741694909a31e443448451b18b16163c7ee51a18dfa241c46c4cefa33e1624112822d0b16414c677519580ca17ec22447c18f861f028c0c74f20d145fe2f3905aa213124c21e50f5883a0ff2867c58d0b16163c2438485004a171427950bf8b16163c246c0b50c8a1232858c82920a942be2c4858b0aed41fe3958578a0d316242c58574a033162c2c78487090a005c2da8f8c9fcb010c8de4f9986ea0ddc196829f0b9d39ae07590ce9a7b090c68d90589a7307d406b4d378f3a19a41258d0b083534763cd90571a37409c3474d0d8fc61ef2685d06910d133e685a873699db16342c58cec99eb0d4460046078d6e181a677c1fb0aed33b609b84ec886710cc7f24ce58b16163c671c6390909337e3d2857322cd33562b480c1047e1e3c1ee90b121e9334639381c507a1285e1ee83db142d33062c085590b2e40ac37f4c9b87e2404264bc7a90e0932061cc83769897441c3094c438276403261cc065052530ce3f38e6a9857134c2a085370a36125c5ca4c1f8a362e525eac63b0cc52f4e31d865e97a31a8432f415183a205425e6c63909112f2e322848a8193027424c80c8979310ac09680990f692e162ba81bb0af92d8e17a82e096c317dc02d8292966f02743168b3696bf17d402e844888f318b423c4b5d8bee44c25aac5f50c29286e50d827a96773e143dc4b37893211e2597c49f0871145e3798516965300ec01a8d46958704bc19384e504f5004656185a504f2207c7c0884500212b0e1918b851096209413b4a1b9f0a2082486c6b70a564062008c323064216ac00882d08f931e6420b890d0dfd028e0518cd889cb211440f40a38146319c2728c0e8e63422c401886289cb139418e46afa0fe09ea272c4e5187907e60fc83e089cb13e41f081f91a4511c612090f487c3046406b43df8d363ef218ec5dd198105468c0815083ab04bc0ea42e58bba30520eac6b109c9028e66280a3181d04ae248862d0ca9028e63387b7014630ac01f8c97179a0d4c0ea83df19ca176c13d881f104e20944118f81108a1fe443e831d10be0dec092802f07fe0ed431782e5064e0c8416682d10e621cbc355835b05d60ba404f88db1652086c11e812a87bf049401f802f04ce102c206840f193632041da91a312aa2a9c5488cd1050e02848848ff883ab30ac205822304561cac1ef8ce519361d3c6408cdf03fe0ed40ea8a3e87bf00fc5e685db04f6207c41288231f02211442f887d05ca0c768c88c8085cb049401783ff076a18bc16682d1064e0f841f283210ca20bac174809f0d561abc3ce81cd06b63f12051c3531946010c2ee827b104621f4412885f103e21147c0882901460b9466a83b5063a0b3416585ab00220c9a18ec3b5084a4714625862f063a0b440088320863b00bc144835d06b60ba417583b51792099c1ff862f05a2206404f86af063a19441f083e50f3a09047e2431d876a0c7423883de8a5318e433144718f2600bc144835d05d60ed47fc8c331792099c20583ff0c5e1ccc39782d11032310c46d809f0d62218461c85290a562b0a18ec40b08120f7455c412b876a217c1ef82470f26106c43588630436235c095809f0e161f22172c0430bba09ec4108f93104a217c41387f9103e21147c0837b005e102c1ff812509ee13e417283b506423fe4193835b06ba16ac2d486a7059a0b44174809f063a0e9c23886d30bc2286c3988b2902920f7c123841b10ce21ac483821b0dfe18545e94b29881610240a683dd2341286e1f28149074a2872238c37b0e560f940a481cd179e286a18ec471074e0c7436944718b6a179469c8d0d235a347218ec37b0e560f940a481cd14362f443a78bd485cb464464440a38bba010c60f8ce304f60494212802f04ce0ffc206840f0812207c41387f910f2054421e81cd0396075459483d716762cbc1ad831d05120a1c40d87b50c5211c407382e501462f2c40a4b29908a0dec017826708160ffc206840f08122cdc5948b55064e0d6c1ae828707ba1ac435787b516c6039c1d38b610f321bfc471890b16be218410d852517a215b45ae4ce3824a0dec2ee8043005e102c2068409076a09ec59b8b55104e0d743fc8151074e07346668b60983f102c8c88c1f076a2afa66ad191183d2436436890c999b1e64664c6ff121a21b420d4a1b805e102c1ff840906b6086c43583a5142e286c657c7990835329e1ee8aca981b102c20483fc980716d42e286d297ff1d4c1a947cb8f9621ea3dbc40b081a1edc19f8c030d720ccc5f6c019004a3e825f2c3db16a91ede3db85dd19b11ede8cc834117ca010c3db8bed181a2ffc27b91b0982b010c13d4c07803e0352602c019004a034a5f6c40b081a1ae41998bd7804a) (ReplayFast.packedGroup 6 0x43460198d5ea19f193c56e486fa0823ee443750c3852e0dda85fc297190142be3f1882ea15b00dc03f8fe39fc6240a854c1b9079d39b648388f89b7336e473684991b6936e624f84911b71426605480d4909b016c5b0884d00fd422e12981fa9897312c21c507f920a1bfa834c0b105c141764d389b307b6271a03ec03500f92b0e3588ac29887181c6214fe184923f82493c5d9124d075604d81d4978f01045e3415180760542660c78d1981234e2ec88d2a097091c87647c78baa1f1a7f4c24b2131311e1218c46985309346144fe5807a44227d4c5d5209504ae2ec812a9f470fdc8ce4f9b84b645227cbc0eb21a53e560d890a89ee7092c85e4f698a9e4172490c54f1241165e2c08596997f177465f4c6382f6318a68cc565237932060b98c809653010c5944d0987b645a267ec3f5227d33de120908a99eb095c8804cef84ba3f3a48ac425122923f613488fc90df1e7c43748a3828a228a670c7a71f51333e2c58f68997f010c21c4ca18baa240a64cc5dd09f23f9264ac09b191f18bc1674c8d8a56122a641c5d5182931f6379912898eb17f42ff878886cb1b6c1b24117a0b244ac25940d3804a006408b81ef01a531ce0dd853a98db089c10f81fc80db01b411c4c63853a0dda257c0e5095d317612980ef047131562fb829280fb3e8c03e4c51848e0652623c54920b1266e120824b048e266a61dc55b1c7930c632280b50ae2122a33bc6770b9d30a6071913320ad309e07286690965309613087b10b41308635c86d2983f02cc299848a983702a41714a878e3a0ca41f883cf044e0dc2538c255084528de1d4819c8a370dfc1be8a36888711cc2138225045a162c2c7860d1836181c60f8c131a2e018401c8145172607f469381d314e2146c68290bf090e339464680971a6a09a425080cb14e629b422187de8a37146c24b8a7294e316242c6858b14e22a1c2a28a88983f467c60d4c1d8556119a60dcc1b055631ea60dc47308823e6a600c1272305014e0298f9497b7430c13d4bc789ee4422578c5f50bee11ca48bc095034121367bd87d08bdb02a41704335866a304a2bfc4f5091e307a26ec03500b645ba19ac5890b1e1a84477430d861a0352153c8a31a5e0cd42bf85ed189e467c61685d50c0e30ec26e858b0b1e3f7461b862d092210ac19f8347184a309c13586b1025e206440b884d10f20c94481835717b60a9c60e45eda33e30b42ea8607187610ac2f684dd0e9e0cfc3308663184a1a0c314826b0d62444430948ef82321342451c3350afe1aa60fa90ae8aff018467a451f849a3dca21ec2690ba6328219ac061044a08b41a88c01069a07fc1f042d38d421982030c2d319ca01820eac1d7019501861698d2f087a075403090bf1842174c80c8c2d007a127c19a40619a5e10f40ea82d3217e30840308c1b188e147c80c8c2c8a3f128431785d3007a249c399834d1851075621e806105a642fc697835118a2147c63681d5203231720eac4a10c5e026c2e98425007a33b463184f5122e21c443d887511461fa443e83410196195462a855503a9147e85f8c512032317424f803d0ba60cd621c862f0136127c01e833489b7441c6ff443d989e01841a88c7280c30b4c69788ef00c2313c26d843d19da348226dc58d0b1e17dc2fa8c7c887b162c2c782650bae136c21e86290909136e01d91d8887b10ac40d86b1068232aa030cc7505a634bc21e851f0b1e16342348bc709ba30ec26d8c1d208e30c404d803b0afe10ac31785d704ca09ec40f88211f023e9440d8f93059e1ab435486130d0a1a1c3b58841113a0bcc8b980610891136e215862f013600ec2eb82650b1a15fc2c5858f04f6207c4108f8110363e4c16786ad0d52184c17482eb0d0e1dac44e90d115e6136c5784c7f80b6248a28fd0cf05a510f663a82d3007634bc2eb858b0b1e433c2438485003e16f42da8fe90a3e09ec31785890b1e209c41187e710fa2fa421e86528a3f127c82d803b0bae0994667851f19ae109c726862f10361ac41a08c9898eb0b4c85f88ef1842325463a834f18fe42fc6418a43215e075c6474c838b12162c2508577191d31d60e4803b18ea209c82a4c758fce42fc2c5858f090e121404b85b50196416c24f8c8297bf0c5c154830491df33941694323908a0c8a19ac5890b1632fa169c2d30b1631042c48c75066a341424c8bdf013a18b469785d319c21cac32a88ef0fce032c0e4857699c341a41694cbf90f621d43f4887d019619545fec1c920fd2f7e01d8031007a2ff462e846317bd2ff67cb8ce0866b344404e842919da34846978cbf068a0cd46398cab04ca00ec8dd812f103e2ff43da4c7d99fa411c63e4bfd857a0aa45fe805b18f932fe6768d211a5e16342c78cbf06a20d046398cab04ca00ec8dd812f0d62207c3da8845064a0d5c63e904719fa01741558bfc99c30adc5f34c75a3020b4a615c24f0f3e106c7dc9040972716242c58cef0ea615d226ec58d0b1e17dc2fa8c1d208e30c20e7d1230961031e24e803d039e0404063444389ba110c3da499781ca42b228fc58d0b1e17dc2fa8c75208e333a28ec51f0a3a3f12239c58d0b1e31ec8238cf2887b03f434184d085a734bc62090531a120b4c6708493007a34bc2ea86071a320274214858d0b16163c6158b93172a2e244cb843d09b6137423988710f6a206c02b844319ed)) (q (ReplayFast.packedGroup 6 0x2324467838311f61a3c37c88d713fe1c544f951fda3fa2a7a910c247070649fa891cb1918560e0c501452fa2460d0489b41178ef21dc493d86d10eae132c1898309061e15dc340922115b615dc56c8795098a491c2a08667148204745498ad7157227d4567840701d606ac47181171fc205942208ad30a5e2aa2923d25724a1488618483130ef21dc493d86d10eae132c2bb86810a820c3c812830f099647dc18483130ef21dc493d86d10eae15dc3408541248e0e34910526f87ae2aea910d26f244240dc77583831401491e923926e8a5f1e1c3c2817f0a5e145a937c9df24e22932812d025206e2c6a923d221206e332455846818d921e1c3bc87850ee21dfc6689275038a326c13892490c7e0cdc19f8677003e1a049238c7505854886910926f24e30e0c61544ed8f0e1e1409d84ec969f49dc52749e18706278206cc01b004e0362509d1f724e21e6420c451b8a362d3c1c18a12a4ff1e7420d4b4d8db22d32508c37f070628421b1c6db06c5409e8de90270d1549f612490609877052461d50fb847a43ea93dc313061218d432f84c5249d41c68388fb6a4f34884526527787ae2b1a910c3d7158933263cc86f70db6146c6644f99871a48847cc4a198f3228641c1922ca4eb0e349205271a3ee49c41bd9275248240948379077178949d60898a04a4e71e74346527188361e7458f526f87ae27ca50cc8d11022416450c903d13d149b6217842d08cd47de92b8247048227a252ec70d035647dc39c49eb94ba0df44f54b4f8a362d3a935c49109f549a62a09004a4cf1dc42d0856d1e413c8e113822f016e3daa790c63d096e12126f1c24d24cd24766f18f21123a128424e8f22a4cf03042af9064a4cb019414a46918ace1a42931c21f0b412eee2b485530aca2eea4d4c247047a26a291fc55709fd42ce127859a93a723cc39a4651a1661942081c10320b1273e0a084f09393055c5be49a5865248fc1e7444d80ca113221fc9a5087e0e0c1c089c8934b274c4d2837d139d273636c89cca4c318b47c543e58e660f924f0c9e506fe278292fce07007636b292ec043007e38b27f6c5c30b921a0209bc13702b938c62498e309703193c7f64b518f2e1e645c04a2381de01d250aca1506fe288a59fcb51167d496e03f925980ba016c7535257849e090c12489e4a2bf318c8af524f8b66493a92ac023003e005414e8f6d00e9494e2fb8ea6a4a3288411e8a66897712ec3008466a49f16d43404b4d8db62d325b3c1ad03562d9a926c5d9215948ae2e0922aa48f1e1c3bc87850ee2491a85ac2412169492e05380a50471492631f82e0816302c411c52478c060a8a922c4f71229490e36c8912a4830ca464d923f844e0dd291ec015003e036291dc02502b948ce1c09232a4731e342ae9058a46f0e0c487437982be0de291ac63f05bd48ce3c6823d0292487a850c23d21410f8e02683e2a1530fbc19790a8a073052481c436586ca213c83f523181c62a5a917c5bf0b8a1a02916c23d041e105a487c149048e0f742b3890f041f219c43587ff1022083a90fc1650db63182891c1b9243d41a61e69069079d20168918804a45348a41bc51f98ace47e2915c5c70d01487e3bc83ef2282487c0fd5229844e0f4a913c2491981489631a865ca44706e41f78329079d4886137827306e5487e31f85ec841f083c0ca4913a12a1c341ed89130e6d48762c28f690e16237645f88dca23b159c68483db0356447233dc6350cbd19de33d8676a4370cbc1e75219949e0f7459052178f1a1bfa827c55b029216548278192956f0df455b50b58aca1e5432783dd0e7a42d420b52159e0e3bc424f8dd6865b0e3414b832ca4270a5c1cd9128a423012c0ae4ab587621dc43bf920e865b0cb41b9411382262ad2907c6270e0924f649c893d0b9d25e64ba89790b9d48360f380d8a0a309240a490511b05482e2af9058a2e339048b88daca4031e449005209837607f2903c70d0e6d481607d8238a407090c4d452018aba164a8ffc5570ab22bb28efc4a11bc944ae28a91df0a1d2b5656b8acf159a2b5412491ef22563e5a8fecaf515ce2b1458891fb9f2a438c7cb51f98e6e47de40981daa3eb0f7452641df8292077a8f9c38d23d947c62b890889a1b34340654c6198c21bfa8f7c7970b3547b61948e54a3d705fc1bc51e982da14128f3cb1b07022ac28f2cfb11871478e3c8855920b12d461c1837d16a147861bf8b1e90df15841ee886ea3bf05e427851dd8652326a8edc3291936089c1bc51d982ca0d923dcc07f0a6f1f4c3dc41bf8a7a14dc0df900ca3a71b6428351c78f36166a8e2c165032946f63cd8592a37715b429e436790a20d9a8cec5f5133d460e583855d15c1446688c81949dff3bfc6ee8dd3092237528b4ca93070627ba226c5fb089945260e281bd09e144fe50d8c389f5b00d48e8805d1f591efe0cb87bf0dfd44a60bf83769e8f0df455941039ee2040a61cc5fb187139267a38e0109263cba619cf531bf2127c7934207807630cc5f441e19c9211ea0efc1df040e0782892c3192249083e10781daa24721441b24001800210e2853c247214d39f673a8dbf092639f2415c05b2159184e2fb8b611056184a3eec6db19811ef63ee87bca2231b6c0b28fc4a2131e5c883c2490b35440600a91c6a1db12444814fb19062220c7d850d3893212c24f8c37f13e1) (ReplayFast.packedGroup 6 0xa540078063262e2062094c5a90bf20c9446d812904350e1e3c9878d070d4c667c0881f20a94c5e3558fc4a62b00e40e880ca990b176c6429054a6272aac566837f15d527c620889f0a623390479484f71e99268e123824b13454c3e3178654a61b29bc5cc8561172d4c2e0558f7c801b17dc1ab861511c23dec4228295001a0c92984c26901361ed2983c49123854c160548f7ca607046484b50cb8bae47448658b549f73436c7dc927ea5b306ec12b856f03fd444e2a6891ea0cb153c8894c6181c643925dbc6e70a1d22d645f88b48e470e8c3914b79881e19f43c44b4b8486419210bc5870b0229f431385870b022eb45db858517621d9c10682170eba0524630837b16f230fc5a583411ca943ce02292d898c30524630405180a205725bcc37b07020df48798bb716f24c0637387ad0e0943ce1c090f2a5ff05d497ec25103354bee19f83cea23f447c39b52f98bd61b4a97bc5e50cb54bd638f85cf08fe14f2979c38b10714bbe0e290a309de4bba978c1c525df1c9c1e752ed875e096c2114ce79a3e13dc673511787ba445a7abc6e71ead4bae2dd85cd0da5445e2b391170d214ba62f086d2a1e7189c5db4417a1e6105a973c4552255428e0e290a28e470fdc211471f8e3e1c8c2e752e5803600ac0ae523b802e48ea375c5ff0dd6173a971c31301ad4b862c385811759000e2c3858300054b7e01e92d5110e10e234ac6950f1111f62c38583014218cc23e52dd8d863292010c02102b94b6e055804b01a911de05580d4800722047d2888b10e211dc0018438a5ab161c2c192d4a5b302ac01652d79f4a111a23ac5870b0618b423a51af8b0e16148d752d5813a11da969c04109ee10dc7fbcff7259d4b460e9856aa59f160c2c2812709c54b367d29184a597017422352c987021852963cf81013e0b440d787b4a58b1ac4192500b89ea46fa041c08320154b0e316847aa58300c403f52bf910a4a6e41491d0855f17dc02d8871055e3dec89850fd8cd2156c69e4507a38e43f4283432381d64a6a008c35704ee004440f85ab064520160918121024a201295ec40d0dd21e225e5c0b517953d7e00d802701a91afe7af82a28d771afc35d8788a577127465052b98d6a1acc3c452b784964aba804c70b0a9a1cd265dc0eb201132de65d8cb7047141c63cf9070916705240ca88b30a091b8e37286e30b9d4ad63d683a3255541d61259074a11f0e7484752b38c42325a958c0c910922cda83ad07502114abe36c8ccca55b241c37f51d382ce474a955c3f514e1417e82f927ea5531c6c38b87770d9644ac22a8fc8a1b71e6c86d47bd81321ef2953c481097d4a963ca90db119a233c48388fb0dfa1d943474fb787063eda951c6e70a2945061f791409213127c48452a18c0a1e2294fc26f06094a768018304a5130aa4944517584961062736c66b1cda45d241fc66b0d1a20fc179529b8cda45cc94282f2a533241c3f65297a0ea041a94ac1730331217601f827b10ba0532949c6b709d54a4633492509cdb39b4347528f8c821212946c3f725170e7c41c52898556066284dc399213541c61279070a50f39ac8b99285913e210a941c4431a5d30062ee84f7180149b6132805b239f473c13b4d3d8f3634f290fc21109612d4e5c2908b0af91a4e5318b5307b62dea104c5430411179e34985e6a427177490f49eb8e3a27aa4d4c24513512d463ca8b50a3771c6c8dd432d8dda0cb28f8c6e9242547661c091d8a14b19b485250a98e4242a289bc71b23e144a6379912887e70fcc89b451d8b0614726f9c4251be5073e2c381ce897749b425d4b15962a471a940cf251bee124c79f527b8c7a1212937cacd24de290a93ccf0d2386399a93bc44f18f949d62a9855f177140d63cd90350d192406480927ea4e70ca48195271829248b292bd27915ad49464809076a49f2b446158b00920324049394c238142308a924c3b5147d491e5a78ad8979b2b4452383d7157d070e0e18bcc84bf097c915c3f7201d179e2f3867a8ff7049c27b87faa43f17642ea8e86a3fb175c2ed85dd1e5d47de36886c9206128661eb8a18a0f3016c83c51238bb6174c74143038606492283cc5db12454106703818f1cb9273e7b581a08d871b0c4e74d53807e354a81cc5db04f540961bf8c2a9fdb47dc9234d0b870628a22fec11313e9045e08d85fd0d9a0c24189811707f6094c1d28157203e04640fd4117822e131491545fd8d9a17f258ac79b1a351a063ce8d0b20f117f6189830924f61de43b884c52456045c04883a50bfa1d5c1a7819e8bfb0c2418984c52456045c12c8091074a132c08c924f0aee1a0491a85fc95ab127c28045fd9f9e3fb4927922b0342067c0b8815920b612ec79185fd01b51a061f886808a9315245ca4a19835611c2509c26d050200b208bc10f022d27c608989f1140927ae1f883d0822f046c08b49e18702487a297c9e113d5045e189830f0996045c1ea83f107f614bc56b83f107aa2862297c77f23ee284c43588d10a5e2b543cf859a95ab2b9c5268565160128664fa8fa315a22b6c55c81ab207114be3bf8a1310d647dc8129037149a280458081491431045e265831306120c3c93d87790ee2199c3ab8541022e094c7e0852f098a2c5456d8a9315aa27d258ad1231636410446488bd15922be458a8f9515d5448e2008799224647f42c090411856)))) (q (q (q (ReplayFast.packedGroup 6 0x47ba29ec6d902ce19a407284b111721412298c7351fe21a22294c6f323d5136e26d8ca087ff14ac36143e59892462a1c3c25b25290c861738320869701742158fa50f6a137c8c2434780ba17d421580310ba609a404d862f103a205c43f87c509b246121a2c6090552395415141dd83ba127c76c432196be3eac5b0428b816a19141704231815e12e4243422b8a624a3a111c53303ca15da0eec1dd20a638720eec22300323e342f185b5004a0774029849904563b92111c2310932128414581dd00a600e472b8ee104ca10ac093822308b6474476d805d1f5a207c05d87b485173b7c0e58ee28463077402985c50b6e3e3400b8230846b4afc5af42318932088c115c45b1db6395c76f8489257e12a45af422388c23b920eec4631add075635b81cb8a5613c20d9c25d02e60e6448b41518dd2423a095c55b1855028e0b28bf523b1027e11f80c1218101960d583db03b9018e3d692ec80bf02ac7d04011a33e07ea007c0111946003c66c840b081a1ae4199801380323e0a008c00f19b2004c63385ef20b6003c66c919f187a00446628c0f03a2088c11581fb0026319c0178231046a10341a38cb706ae28f2009c00f19b2102c207801319120b7400b8f8280270044662802f04ce2f3c118840b046a0ffc111822b081a103c20483b512aa2ae45488aa705d20bac1ad835d06ae0a1c65b82bd074a0afc1d38bef13e634ac5648035048e09f43cc881f0836219c43588630ffe086c46b8195013e4b1c0e581230e2606ca008c34f068608c411a8775044608ac2068783081232dc0ce920f0bf9003e008834d00c6328c02f8c3d002602e40078d31217232242058223045633140fd81d12491018e19f801080bf003c6988011217232241a58cc5067a328c1da802f0462102c11a8223045610341a2812a802700441a8800f1a62004485c8c89086a1edc6518013198a0ed40178231081608d4111822b081a30f41a38cb7033a0d5c507818f2655004e1a68011886a0044009834f0145004e633800f1a62004485c8c890bba010c13d882710f21f9c40f8fa71f02026c0098ca3084a00bc133834f187a04943da806500be018c3198fe509263fe447e8c23178e11ec8c783bb05d612cc871906480c71d442f285291a01004663380131946010c2ee800f1a623314008815100c609ec40f88451f02026c1da82d115863fe42d58d131a020c9c35b852b023e13c2008cc670026328c662800f1a62010c21a802f046208d4111822b081e303c051913919120ed40088349196d05466918c67008617743be822b093a09ec8058c99104e344c61e87e722fa075429e91d71911018e85c8c888027466468984350f6e17741a08c3d17ee13dc19d81511989003e21a800f19460cfc8cc87b70682319c689849f187a13dc8df400f80263224007883b1096018c633834d198a0ed40178231046a088c1158351068e30f465b812506ae0c82031c00f1f02207c2ec8c14801f004c644800f18ce018c0178231081608d4111822b081a0ed415a812b954e0d5c65b400f801e02e40098c890bb210d413a8043014609ec412885f025607240f981f5198a348c1da83e48257004c64485d9008609ec411887d001e02e421a82750146012c145812b20ce3402145c34f198a0ed43998ac31ff2348c689890d1a01003e0098c89181e0a2c633828d198a026c01e849f0c5e17645e7802f046208d41ff8223045639347c0918b192a0ee41dd82eb20aa420441387e701960d0c65b8357001d0a3698c918c8517303c01e849f00263224145834d198a07441a88c3c8517316c031c34d1989004e009803d2322303a009c013198a103c20591d51a0212442ec80632322303c145835118cd0a2e04e862d20aa420440f88271f4e1f9c23d80cb0a320f6c8be8ac31a25018e0098cc5081e102c8ea8d01187a04948c884910bb210940178267181e02740e880cb0fbe1f9c3da882700b609ec5f782b718cd004e207840b23aa340424885d9084a00bc133840d2322303c01e809d069e30f40928013181a1d4c69181d309f2295452d8fe5050e418a009c40f08164754680802f2322303c1a78c3d002612445e78231046a0ffc111822b03920d0c65b8357164e0d5c092809d007a124431685d9084a099c06587df0fca1fa44228fa710361ed43fb885511e20c8423d8b370e1e1aac031805f029a04ac0d8866d031a0e1c7e24013881e102c8ea834f187a04948c88c0f1a0212440178013051a0a2c5934013881e102c8ea8d01013a00f424885d9084a00bc133801323912c9e206840f164d4cae15b8beea1ab163486a4cbd8d7a0cca51cc78f1979082e286845882172cfc51c4105820a082c0855329880a05944035327844e0f3a457d0590a0222bc4655325842a041a90dc72124354c8e38e87eea0fb082c83e88f4a5b706ec89b857103fe4b6c10040b185ba02b40585321871644a298fc397263b1ba4382531b8cd626563cd8d1b21b5264e4ca8993005944161239104a58b04bc96244e5825e139496249f18bae09e22fec9f10bf94c5e7788f0109ee388a94fd14f163d3de65668aeb070627da59dc271253d206631187a907361c122fcc6e906e916a61958370864b43ac0fd4207812a067a094cb3b0525003e01d8277103e3e0464a82e90c5e176c411887d108a3dec4148267040e3de411f878f0252) (ReplayFast.packedGroup 6 0xb9c4bd83170f360e4c6f1894f06b623d4841883e91eb0e4c4a781910f4e1e6c4a5866b01c6160413982712066254c20385cd0b7617242e1924911ea05941ac893d07563b5247ac79b0b02200c10d88c911ea216c82b868d077e150432487070ead0d6e4a580e3080e09cc1378dc31b9a0d6c8724c47a47206444a5830f062224bc4a1897512f63fcc335879b10863f5c46888f520ae311c346854112de192438d87eea47325d41398271032240cc4ab8943244e4826902895c9d17252c495c2e7062d1056831886686c3218c7eb886b080e038c125891106c2086a0c8d2c504e609b44ab89830f2648e40c88943048233dc43288f3082a0d4c0a2920912de46644a9870d035647e44b4441599ee219c3c9837b1255064696289832472255c3c9819106f61054433892b871a0e9c4a7906312fd064698c8953258a260c91c89570f2624ac4a5827304da09bc1388353028a055c49c92eb048e211c20c894f10ce0df40b287ff1daa39647458ebb03220c6c163926d806a49b298cc27304e2171a91cc95704e609c491c83dd079606e44a152ed84e609bc1cd8846a47348e44ab43798daa0de2964c6d911ad31de3588c7715854b1694092ea872709cc1378393257f0dcc1b8876f2523087c211498b8a52262a944c25b201d4a0695a827304da0e8c03192e506a549c60ba92a2a4cb23ec7b7826d04de19a4796868f00ee1834161524987760d6c1ae8fc4981f0f54607524381ca41d291cc3d912a5489e4a183d712a52cee125927e9297252c4ae830b1675487e1178304a427092c9484b3b86122cec2e485bb0cbe3d7c01384890b76006c7c685b8a41f0f648ba4b3b81f219fc59d52098aaa2592902c55f206d47f60ab83a506a547be6628ce125c946660e291988eb309cc13883f120651cf633c83048e771cf43ac873aa2cb0e2c9554d018eee1dbc1f48d01079d43e687c9164a3d70f3c1e586430bd9425e0fa80ab212d47662fb85d70c294726372860a99f31e4c67c8414924f00dc49351b98486090411f89d0a33309cc138872707a5040e121855f0182040a29cc53f0a721c6c2be505f848e417c62851918aae30aa8a8c06304b60ce49444ee18dc23b82899c0dd097d430633590c0a1572304855891090a7214c41050f99ee22302876c6e921c71eac90750c1850a0bca398c401035a1cc285cc6e906ed423e1f58a7086cb1e5c36d816506c924ce01b8932a10b0fb418b4fe58db63f92840c6db06fe1bfa832c8cd20c7241c6dc503b9dde3762805c39f14e13fe612289e09fe30dec9554fe58702489a7f1c585248514de29b808091bb1b6446e891e9ed3091c93f4ee58f320e0c9384ee189aa47a276fc499020d39f612492388f5f1ebc9554e75913e2184235921f210937be1ed903a9bcb2d7c8e94db98db61bfa4e9c9d31195344e3d585a099b30ec41034c23a37245d24c3c0c11851259638587930e6d25861a78eea908f1ba41b9402986ae00a496245cb9ef63932014c8471f0a393200ec01d056e00a22e3c1b907951706093885c89cf16142c184e6870b101420083848b734544218c5c11e3e12646f2442fa502308c78f84971bc910b679e84f71c6900a621785b9003a00a4216843105ca209c43c8cbf1efa17044b291508b8312444c345b9886239e400e802912c23df466c442f885a39bc00e842d085e175c1608f26885f10b400e842f05563a72217c42d085e3c6c2fd801d0b9616e42e385c104f20b0415e8095103e20847938ef1127a3dec7c992c91c9933662498dba9847123c24e8dee930f127c6f7497d8c5a1244329497186520dcc1b88777264d25963508db892b30abc65048198dd220624a6c5d921d9251e6c38d8f0922366a476c5d90ca623b448149339fc6020200ec42f085a119c30686a312fa172c2dc80290b8e10b42e0801d0862197c4b08947184625644b2879d0cd21a3c47f88d10fe2227c8598979099603544999151049603940838499210d251e4b085b90b8e197c4be85cb085a1704218894d0cd6251c265811912f224743cd854119b1251e4a689610b72171c32f897d0b9600a421685c1003a10c406a8933123a454498d8d1312f2261c260857312e2251a726c5fb24c936e62dc85c70cbd35be0ab819e9a6315148fd4d2b849a041a691c24d2266416239cc5410e71346e2b082430f223da487c90589a27193c4b049718ada10c44b2897112c211ac0608dee9a03087421145938f2e164a66ccd1b0b25331612a83f9201d2566183895899470e8c41c4c998cd24182644c0e50926127c8438fcb22b9319e3da816b09b2141262dc1750a2131261268109187b3dbc46790da8a3f030428f4c238cfe10bc21880f9097d3056113821f03fd20b607c882c981f09440ab81fe981b0ca42fc41b5836a05540ff4bf784aa0fd40ff4bf58c9e40d25f7c25122852f3e6dc8e7c978f09449044b278ace29d255cc39123d929fe2f2865e946f05d451b4a5b8a8a157c2ab8a7e8c6b18d431b878894ab492c9024a0f9cde39fc27b8e06922f1adc27840af815a02bc32348f18efe1dc438248b9a3fa484c73a85d31ce5212e36286cb0b9d20ee3d6931e8fcb181437384588f6f30841a9477d808210e23bac03d0e2717542fb8c4a8e1f05fc22c46ab8d560d441a68e268d57399c1a78e068d131d3c97b45ef82ea1b9c28945e3849a)) (q (ReplayFast.packedGroup 6 0xe944b1c0951add008e137807d07aa00ac0118027003624bc4b184c7062225d44c99073133125d64ab807d07aa253c4ba496392c625ea4c3c7931fd1258e03e896312860fd47454963929643bc4ae494f8aba40da495c78f0c9e45ea42cc7df231d20fe0718c4686c3193c480435f8abe261a137c35f04de01f41fa894286bf252c3988683125509be497883f0e620d844b189830f1e161c4a9870d035608fc4a580e3039219ac203807d04e609bc87a926510b220543b58d0902be0d7c1b8894e907f1cc441f895707ee01f241fc94b01c601f41ea883f0d8125be0b281670c310d864a5873106c21a0c03e82e7210a260a1b0c92f0e56072403e83e906c11cc6398831112f51cc673a897500fa0f54839895686c301f41fe91991296038c20385bb0b9225bc4a1898312c6255c2c1870b035a08fc67b866d0f261cc4431815f11ae1b541b0898b129d39d6264897a80db01c40364e5381824232723c1c50e4e45ac27783ce9be3094480f81fa9b9b09541fc81bb199e15c487440f781ee00b26e1c215032d35ae1c791029a631d4c35b91492021311e1268fe6861b02a489c830d17a52fae5f584488aa315443348e74981f09948e74bf58aba2fd230ccfb11c99185e30c85a30c2d180630092a0981b3eac61c484b855a0c1200ec01d1095297600e90f2946f007497a471f803a1c7a375c01d0dd50c9600e8324942700747ec49cf803a43aa4d1c01d25511b8e00e86e2932300744e7498f803a47da4c6c01d1e45262e00e8f9893130074509497f803a49524b6c01d22bd19de00e867681db00740764969803a3ed249fc01d1be124f600e9030925300744944939803a3f2249ac01d1ed923d600e8f6a8ccb0074332402d803a00b22e7c01d0b9d23662b78c248e470d3c51b469187ee260a2d4c6210dce325a2b9c24b0835154e3c9920e868b01cc1a2452f89264b7a294c24f1f710bb612482ec87230e4460645278f3e42ca105c60504150e1e1ca8386810705c404144cf8f5a1c8a238c24f134505de0bb85a8882b0fc493940f5803a0b9c4a580f487771014888439387b629721bcc23d209d0d9e208852e86b708f434842ed8aae16520c8c56524e903461b3886680fb0d6c068807d098e25d44ae831112ae0e4c81b407d832201f42e48027091244dc1ad8379129625744b1896f1a6225d412b8573099e1a847af82ec8727155c4b4435b86b601f41c982530b76172432f895d02320bb21c9c19100fa15cc2a0839301a2255c81b897487270c3c1ad437984e609c40c8903312a503464ae85c90b760de4341865f04e609c40c8903312a601f4068825312960e4c17685410ae225bc8fd84c512c50e4e08c80d086f325ec18980d085db080c1008f6520a62472068c379125e0e4c1dd85830362092c4a580e3080e09cc13780d105da24e44bf87990706106c435821b02ca059c4a7852912d90eee1c9892f049606441ad807d0b9a09cc01580270b9209bc4b79137199e15c40dd8489181e257449c82ed12fe25a480683832322131c664898a87270e4c4ab437984e609c40c8903306f20bb44c8437984e609c40c8903306f2034449f439386220d6a1bcc35b04e609c40c8903306f21e64188898c86f30eec1398271032240cc49a835b06f20e4c4c443bb80fa09cc138819120660dec1c18cc513190e4e1398271032240cc1378529131e09143d1807d22ca4abc4c6437984e609c40c89033126a09141ad83810622263420a841a86b7064403e8cfd1d150c561c1907085db1b340c842e9a2120e0483240d180fa09cc13691fc80fb250c174892f01a20ba403e827304e206448198957244e09041398271032240cc4a981ab12ba252c2dd85c90626197c4bd82eb0f3a41dc4b7886b0e2a154c430852708e23e5406192b121250ba603e928b05d2132403e42eb8f4a4312174c94b01b303f449540d1a51601f2048c66b24a101f6623897500fa16044a1824304e609c40c8903312a606ac4a58407244e0ed41db895719c24a0449c897f0f2e02441bd838b129e1b6c83180a305da2362048c19104e609b48f7835280fb25d42c08943048609cc13881912066254c0d58c471296101c136826f00fa391c72982eb05d202444bd879b2492253c1c9835a812309cc13881912066254c1368e530776252c1378e4705d20bac048894f247216044a5840704e609bc3cf906f10d6218c10d837911ad02464a582e905d6160420392c480fb25d44a1824304e609c40c8903312a606ac62380d100fa024418a85bb0b9209bc00d80d912ba197c7c68dc31d36127c749459984861662048c9432412255a03ec0fd0b0209cc13881912066254c4a584070b9a16ec2e485c305d60ba447a894f050e0c3c4ab879f20de4924435821b02ca0d6449e8ed501220afc6b58ed70bae01f247ac94b05d20c3c1adc27304de14a44b685811296101c2e685bb0b92170c4ab906f10d6086c0af816706e20e6449e40d192ea250c121827304e2064481989530356311c013801b125e03441ad88f521ca20fc6e650e592960bac49780e30b02101c1dd90e5129e4b16924879f24730c444ab50e58b02252c203827304de14a44b6831112ae1e7c83792ed10c64b244bf48f58036009c068892f128609bc6e1883f818225721adc94b125e038c4ba8581048609cc13881912066254c0d582c90e56) (ReplayFast.packedGroup 6 0x190c1e34d118c8e32c2682c6e5054531ee00f8c7a878f0f1c16f4d018c06403267fc3fb01ad33ce2d9858c99db094c0fe41bf837e13aa674ccb106690f0e3bb83c306e933963d0858a8e7723cc39d4c75a1aa1bbc2e74b4196822e1a22ac4550c152e0e0269098967b2cf463a8b8299bb09244d0469f8aba1a7a198c33107a6335e39285ce8e4f0cc41e9872709d5334e20786011fbd30de61b8d9a9887379c6a54b398c06310a4ccc999167132f67188e36996f369c6d884911b552ce61c08b3899631bc437685ce8c83190419a4cab85ce252c16b85c8993f18ec2e74c7b804a060263bce6f1c0e13e474043c5878a08e263ac381144130b66168d7e98d7045c9124c5d84a207ea62bc1b91895313e61b8f06989702a48f582dc96832d041c08a2498830d4466c4c37831e3902616c18f1c4d305e6b3818f1c2d304e053920c83ff08a411081fe981707bc0f382389813013c84c4c078bee3a525f9c7490b1d2fbe25f84d097d3013c06a4be78baa312a5c9c60701a92de631187a92002206420b82a2968b273c11c4135826a00b208ac115021a08e259fcb3f1b7e174c6de4b3f8bae176c7004143845208bc0a14b17936a26c41bf89c4942b02dc016410b967e285408542b19bb20ac478541e18c5a0782578cbe926121f7a539c3d9147d29be6d98e5f03a6380a52ac1c113c706f4016499986fa0e0c5a245898b1248f24c1ccd10d851a5619483e90d2925ee3d2856d0b4125b62b382ba92d3159c39d419d84ba05d40ce48a387d2437a439c0f50609217617a828a80df12d4823406b80de01ac11c44f38a3213ca41ad12909dd1fde8e5839b1ca91f6e12a81b907d607ea3ebc38d12d91e2624484870c8214ea3b9c6e70e091bee8208d6080db176c13c4033806601b2300c0330c011a4601986908d7f00cc52a4635806618d235ec03317dd02c601980b08d7700cc65e46a980662de2303c0332495180e01986ba8b1f00cc95c458d80661afa2c5c033257916260198c5c8af300cc63a447380661af2221c033228510ce0198968827700cc09d42058066081220bc0330c050e160198834801300cc004433580661e2211cc03304710aee3c68736846f06ac386911e846705244f0422d84820f5c20b903c844b0eac66240619cae0d5c7254033870a00cc11b8233044a08b422f846519e634bc57885d50c0e345c03087fb09ee3ea443888731ef63e4c941843318d60aec65b8dff07023932030c3351a4e310403086a9182510ce18e838593c63372158d05500763dda0d4c5fb103500ce5f98033066a349c2c4858b0352278c66e8577230207d44cc41a9866a349c5c983351a4e181c0d480330b120894116858b19ba17748e185750aee1d3c3a981c903f646c4537818f08662172019c03318d506a60d48bf3006631ac2c4858f05620e142218d2f0d461342221c5dd0b12163c57891d110423e4c62b84d0870b16242c78cdd12f6118469784d123a2175c341835990423e4c63742b197e600cc63580fd056233744bd84611f5a34ba158c0fd17e600cc635858d0b1e10d42ee8c7f18f6411c1588466864f1ac419342a7806a267a0d4c237046608941168cb681cf18742e7403380660ae46974033856a18341538a731306089411982b50c1a228c0cc82a714e62c5c303803300a6335a019c4430c1a0a9c0c78473006602043e88f7b16ba0d5c3eb87f7066a349c2c4858b024e053407381c90ba615e43a7833f1955039e093842b031e110c239803304ce2bc419a8d270ee61624112858b01021f443eb87db1ef61ed43fb885511ce2d745b080e7029a0e1430a835906fe07240d486fb0af2238c3a9842314412c5e15a860d054e29cc0298be694e7110c3038bf3046e08cc112822d196e345c157924488670494093843309223482537cc2d186e12446274a17885249824f1c3351726349a4cccc131a6a264e24f91c29307014c658497987022f8a2e5c5cb103d25761da8c7692af04bc93644338b1a162c64f843319fd23be01f899e8a8f2c1c2a38afe8aff15642a18b16866b0cd42bf88ee8ef70df45a1457f8a820894116857f13050cd619a85890b16255c4ae8b9c8aff15043bd87730b16163c1fd875719da338c8bf8cdd1a2e15fc682495d974a15345cb495792ae15642a18b9e92af2e642a38b9491df0cd42c589570a9323bc2ad854891df29cc2a18a6e899b17142db865e866b13344778d05092e0cd2266c4cd11df33944ae44cd899a16242c788ef12f113362c5858f099a12144c98d0488e7016c02e847293271a8424a8d3493070fec0ff497b99e6116c66e44cd8d4213323c2c015180d13363c2877b12ba191c4bc84cd12f634442478ce892f7126c24a8cd2899b013c266909892f325e460b84971a2125e62508495181525762c5858f1fba40644ae8ce9094230224aec49b093a305a4abc5890b16255c5408a750a962a2a4abc5890b1634640c88b9692a71574615492f942e278c1ec89e48eb31b848f4469f9f2a22f446492008d2b0e2c68089a506ea1db494845f98f5a4a442fc46918d3e1a522e6c34d25f5172636786c70b9d16ee4708b5484df0ccc19d8cd0804724bc03e895707f6250c01189570d221d644a981ab00fa0fdc4a5826f05ce0c5c03e83d50b9a16ec2e485c3098e25e43cf8de312b9255e01189828d2301f4348895692eb))) (q (q (ReplayFast.packedGroup 6 0x91462b8e370b2a233c7b7810722c6038c2618a9698af2b5c1be8ab0983330644da43e3a30e315c1f14be7981a282418986cd06220b0c14080d517ce3a2a693c28b0b712f9e0558f108eeb3034341877517ce30363118a08814b02946934a69981a465252ccd771a890d9e1b38a5913ca0e045344f0b8aba274a77bc9b520e22702718c6a3058528263508a089bbb08bc7184dd9936a27141c1899c9ba7374c6ec849d093e3c2a6eccddd09363762504c6250586282418884c30bfa119c19f90c49de7290406089b49d873b0c7868f171afe16bc6f04a099412189434187749a172db46858ba29acf3bfc5324a098c4a2824596c34d05852826312831106163bcc34b80b90586013418980d71706035405584c3165a007c1418a0908ce42cc30285fd06e60ddc19e8c149a23233c2934a098172008c2a08a091a220cfc1b94b879a56458c9184a09887e146c1268a0916673dc42ca4b2d862644a422a8a11087e146c6b38a091ede233c29392010bc62e1a504c24d217a458c5968a0916653bce31282c3009a2f9e189868301aa02ac5f34d678626008c14189390d92359a5f3cf051af23a3c7788f071df600dc2fb849117cd374e77b8ef30942374a301c60309d5440e2c792e8943b3bc48e18e5c925f03ec0044747925e1d1c51283d714393da63a7866081a303447b450f5899643d2394c7291071214e1c4885304f543d626480d719be1982394cf8f1849190e3218728a1e707e46124ee9863a3ba26f3c4bb2136119a210cde708cd0f1e21083c706693fbe1108feea1d716cc82d42d985b20c12874c67f105a03e494e50e58af2173a86acbd30cf60c12862c37300e20dc285bc67f216d1dd690a8e8f1e0a375c3ba8ef09e7f124479f50b781f20c12859c4670986116284dc3350c021bd2010c015004120d66588372878b04646044301906a465a034c421083e0f1c034923506020cd41b783c4a12704e4199508d823242627e5d15d1f96309a842d04708cd420622784d0a0df19ac69e503b8cd641825f2c7ad14e1278e1e683cf05aa278a5e2cb51178910b62168f1e96ff38b471c84f51c79297e81d8a5f17ca2dfa81dd1a914bd2f6e2eb85f717b52a0649f8304832306445404c6b949a06ac56245239cfe1ac472b4331835a148a0f8c22718d507a60f881e9047106f60de83309ddf1dfc688413d805a04e609c813c9bab1eac98e4cbd9dde40ec837848f1ba932de65b8cbd0932127c715465d8bca18d439f865c991b18f424241cb991a17140e54f899f124572320d22f0b1d18f631e8640a0df3bbc6e94fb180863ec2832c761216d33a62068ce89bef37dc0e88e3ca09f267c79346ef807a1bba7d8c03b007e369a542cfb113e9123624691d494cb2bac28ac9f7159a0c5457341798a2a143c0bc81d4891b4bc42464a5f94be2a141ec8a64a09b19ac93e50419e4a470c7404393847a05242b383929fd317943a486350cbd1bb61b986ed0da5360e92f80391b7531ae10f81fa846708f4119436587020d92484c78d13c116be24f85ae864b01f419248b3847a22ca425c55f1fd11c861898c6a8bf31e64840426f8d7209ba2dbc67f109516d601e8908865f1c8419743978f2e360a105c3970bf101c6038820a891714ac2da848b004a16dc278503d811e022404980230059105e1428416984708fc61150318f1e14c2094c267025123b63c991168b5f18bc47640a3880a028a1a5c5af0695406613492c6900b101440248b382ce22ca69ec55f1a79263e03e898ea01b2b9c8388acc91df17dc4774d7d9fbe3fa45404d678626008c6b34a6196e615845304b3d9cba0c74778451b8a362cf23bdc77b145104f609e8238865f0cbc1e640ed80fa03b26bbcd77093e35f27f4c5650ad22efa788cf111e2e12447864fe79b76126473c46658b8a190c4f683348a2719942894d939e9e3a0479b8fad1b2d359e49e8d66943f092450f4d499b2635242488d4e9b27127c2498d929fbf16448a58fde94ef155c53b4fdfa61a29de2ac855b14ed29ae2ae855f14d5274e3c889d320b13f665008b1b07062b5a63aced71df90fc663a8334838b1e8c1f8871d0eae0cdc0e28c9a9edb3db44fa4fc98f461d5a7b5cf6b15ad02ce05984869daf0334067802c94273b5c4fa417d82fa284a7dcc2410835329e1eb8ca69f6b41c458d4fb1a0e228027d5c247255d3e663bc87569eef281c2ae89f69edb281c1ec89f29ed747d458e4f6587b22b127afc15502b600b2791c7990f262c8a76bca0707ba277a375c7770dd53b560ac815300593a6e573907315993a563c68aec9b63273c6d84e938cde19c42e44417805e105a745caed159a2b9c8268ae09ceb09244fa4e37a3fe460a2a6c54d162138c611380b71269380e2f28da0972f0ca484d4a5b8a922e745cb854f14e9152652d85489b43163c36946ef8082368222ac6ef08a9379e038817508b136fe2de84589b6329541fe45bf8b6616fc36941c5838a15da63dc2dd18f602c26d5cd9b1ea63a147d68f3a96e305d437a49ed8bfe1bd23a3c92f13d918de3a386370cc528ae3738180942328ac4cc8a11143d26664cc8b709acf191c2e74d358bbe197a697c3d30e42335a693c0ab097d164e46885929803063c6004d21891e3d0a375c6470dd534463bb8d10878b0f140584d198c72263268bc6350cb9284e0668a12878f) (ReplayFast.packedGroup 6 0x4ec0ea4de78ade459a6bbc0871fe933ce01a916e95870a941f14a5b9bea2b0c6e8425984b2494c79c45e78bce17941cf86a117a647a22f3c5e50c76132490685e717a6296c3d2874f19e5296e1d18a5b1849351666f920c99e733cc2d042e98f2e0ba2679c22117bd33765b08d86977708fc06081d8942b422c5c28202840342949428e6a82ab1e5c50a40ed84a608040aa815b01d92c9659291551bed2c967138de103a63c4a50ac79b163d125624a8f1e8a2b145457542bb85761d7c90b4515810614524c6ca4d20e629024abcdc71a9631fc6dd47b99f6a2b6a2fdca4f0aca2c0a2a5c54b1776291a239d21915b10f2623983c9066914e65928adc8563109c02e87b884b317d42fd8eb6834317dc14a41919aee3bba0b7c3f31a8903b60fb80ed1429036e5718abb15d62b94573820915c1020e4ba800f023604641d2819f19e646dc67983a505720ab41878259061206840b9816f1f9e3fd40cf8083062603f426584c50c3e18743138c2f02b20d3c03e8cdd1322025c06d828b0a7206442bb891d26260ac206dc19f069e01f40ac816f185e05cc1a08ff5079626348318e5f01b6231c90a8d010aae255c2be874b0d92379c19a4cf3874a0964184819f02b206840b98ff5098a33cc1a8842099e709640298cf31f1935266a4920e9c23384475984f71d3d29de53b8f2a9eab1cfc3a4909a9e572c742b38a4c85c3300c1704f098bd22f4a017c285005e4a5480f858c9cbf2f3472f4d2f867634ba740c37f159d397e580907315a10cbe2be916a826304c41974e25893646fa690c49b1a41337603e85e519b938068388a408843108474082c28a6714cc0594dfd85ba0b7c6dfc01f1b7d376e6ed8de91c02126c6fe4ddb9bb63cbc24e8f549bb7128424f8f2a8cbb1ddc3b6865c9a333c2471281d31bb533ce67982c292bb18bc4ae432f865e173a66ec65f17a63462158c2b11cbd11c62388cdc93a311c491c824513a1273636d89cca47311c466e8a20a4631e442cd522f955230ac5585227848a318254bcf2d0212440454b521f949a2c741ed8ac49aeb384c24f8da29ae335d424d8d70a41f36246c284991a8d445e06b81ef172518ee15e863a9bcf27b46f3463b85a61b243a7873f0e921794350839f05520afc18b863b2272435231dc023127e103c907863b222d483e19a85cf0c0a119a66ec24d19b948362648660a41319fc268510181c603ac4dc46f182ae15f2354c6f10d51418e9378e9a9337266c4f240b79fea3fbc05b4bb18b0216142c38bb09dc7105c15147358f1a1cd2740c60908cd255e7a48eb51dc63a046cb842b12ad303e3d5870482870c140a1887294173c0c6eb849d1de124be2eb8a0b0c29057691d892f02b9301605d8079181d162697685c889df16243c241bda2023012015c02b037904fe277813e9ffb1eac3b942d981e20b622dbc0f90b6d04d61398134993f09c464f4fab87063eaa67fc38120c52fae11f8ffc8dd7109c5f546658efe1baa31fc63f0cc923b612388ec8e4f0c4c67f413f827e1c9a03ac45d00e92cc63348b30a40715845805201a076326454b51ff952641c454f51fd85360c128fdd0c3045e44ea8fbc66915f114a65208a4d149e14a44d351f5818226ea8f7c82d062d14362868238a3d72f5c06b90dd066547a618b82a9222d249649282111a45475614b8316a39f1344227882ca3630a5c89447838ede1e0a8d4c4d108ba12fa774cee91cb146661269202a32f4124151518f9962262a8c3c37306e21dbc931518388ce130422c51819bba0dc221fc43f01820d9a210c4210341457e23082c2a297394c435514988b631f25cfc54f173d450e22d8bee8f7f027409445138db605943df4137a47604dc2894c058046301452e51398442168288fc761206942be12a83249aa31e543464a6b8f2e1bfa165c3b50595152601b80411aa106462a4911f032129865358a60a10b42bc8c74cf9845208840fd4ce38982421207bc0f301ed2a3609c86ba8387070c6714a5b8e9e112a50ac1ed03ca08e225ec3d919f1114e22984bd096a28522a5c5630aca152c54641918a92064452d51118ede444288fca5b0a9615945455117a16e13426becd7d261944463bb877f07e131862038c6089d713ac91786028f071ddc3bf878307e1260e4c19196a18b41b465d43cd86522e5c3bb83cc957b2bec56783d9157942f606b815b03d62e4a35fc1ef03ce1afa859c71f0a7d428e4e080c114990f8e35182c307c63c461a8819e9d8740a45664b279fbe2c9c5d24e8b9ee2178a6bbc47f1961340656b8b1b06fe2ac262bc47f0aed30368388a4c8817102c68090a2968f2abc582837f15a12cb690f90b887c713241f14a09959a0e0c57543e3981a28241f186438c86211a1f1c3e3181a2cb255bcadd156e281a516cb73168e0df45164c1993be0df451e4c07983226725f3cacd06fa2aaa3bdc77b16d925662fa8c068eeb315c50043e38d420f8a321c33f05850f261e4864287c73034504831306221b3418582c305020cfc1a8877507c62f9c6bb8c1918ae091471b8595119e3dbc12284c31a4e063c8b88e3f1c5a25647074d7794263db41018d45a5e215d2693cf2d246204225f3c68317ce315c8398acd1a4e3b0a5f3ca010b8f41cc4fa43e3981a282418986cd06220c2c1618281067e1dd405c8be707c6035c2e38f6d1832)) (q (ReplayFast.packedGroup 6 0xf544279125026103465288a4105ce059c4a186cd0b9218a47828d7900f216ec1d982d71d7e0b3441b8f851f26315406886168b77294c5208a3f07fa0f647754501860e2904275c18306f60e0c60c90ed14a111261858a4e881f13ac18384c9149e250c2248a5101461eac37384eb081e0cd44d18a530996269c2608a45048a060c52091f1183213b61b08a4289d71324527844914a2132c4d384c1148a19a40728587048a1b9c4a28a3b080e13ac520879d21c60dec1cd8573226a490c69b8901147a21ac03c807b0ba618bc0b2889f0436309c80c85ba89d7028c2608a450996269c37387ab1286102461283351486268c529864f0f1e24ac7e588ff08821544287852d1495112622484bb8992293a224c449148213045228a430cd21b2c33f43618cd20d82224c0a308121ec46128a430996130406b839f0e52112451e86f31b6e452419a852d251e16e2224c39f10720c1c51d8407098229143348587148610443ca86db1f460fa45298a3f0c9e1c3487044318f9e28ea18dc28526410bfe53b8a4681471dc43bf894301460bfc527866f0ce21324526831b14a24acc523837b075e00742808c2b14810c6e051831b01060bfc52784c9149a13ac52242ff948e028c04184ed149a035c521825d0d0611243ca831b148a269c3bf84bb05fe499c893844108b610c47e544bb8146290c34184490f2a0c6c5228083134e1dfc52984bb0c9e449c2208fca89db1a0c22480a30636291404184eb934e03941268e8b14d6041a17fca4901460c6c52287870ee2407412e856d24ce290c525846b09aa3cf427582ff09d912ee341844901461dc43338a530a0212ec47c8d510c9e290a280c541203a29da25dc0a30d06112452487950db2241c37e80950c1a454c1bd88b10ce6293410387bb028a05c42808435097519ce34184490f2a028c18d8a450106269c0728a6b1a45028e4ef80a30ce619fe26589a68ce7277c05184c1148a19fc52780e5048a291c33987e114a61e543338945241a290c51c864f191202fc794846300a617ac82d8d9b1d0a39040a38c048fc31fcc4d387e114851fce4ef84cb01451f864ef80a30982291433f8a4f0ce6199c12280e50d96290453988ff1aa219243f0906b1132228445f87f3020e128455a8a4b1f2a28fc1f6928a956b028c7d182ea8fc309843f04a7393be028c33384c1148a19cc33f8a4f0d96290413080e5113e12c43f0c46b12f6292a365c0e5048a0e0c91086c5920221ac3f8889f21a6041a33fc9df0992028a339c9df01461324224ca510c4e293c52887710efe112404189a70e0a0dec1d78a410f3a092c59d886b10d21fc444f88fb0a52020c4d386670982291452180e509623b7c8ae4449949e29443bf894313be028c2658c0f134e19cc5298449148519ce36286cb127e0eb418b4449848a0dec333864f12020eb452043e58c2a45ea051ca4d01463a4c52840a3949a028c6f28a4e814729cc4d390db119e028c7b78a6b22c50c6e25486730982293418d80a3134e020c53989de8637294418d89a701063a4c4ef431b94a2293c3f08ab513bd028e2248245148a19fc51d80e30ce6293c33389451282160418a91091482418498d88c9119e183c7eb8f6f1fe6244469581091106026c317803100b6032c1f287df1ef61ed480c82950636028a224ca450cfe28ec07184c1149a11247458d2a8893277c522867f1476038c3398a4f0cce1dfc12691151492178c98d88cd1192233c30788b71fae3dbc4888109050a016c018808119021f4451e8fa50892427a535c24d1d163cb401880e50f2e160433389451282178c89688c9013a3f5c44b84b30882017453589df062a290444180cb0fbe3dec3da816118ce0e04402916c98cf199c7268307122228ea535c5e3119a22dc04e80310efe25144a091271492291c36c8a6b0196319c3ef4a6b8bc623247eb824d0cce1dfc2ab849914d640d45208a4f20e20dfc33a8a3d1476446c6404e9392863ed47498a4e9f6b1bdc3f089a714e7060c2c887790efe3ed4528830f1482263483883d506f6306436689a514e6294a7dac315061e29023f0c2490f36199c4a2894121b6418446488cf11aa3f5c44b8f6f11f61a3c2e98615147619fc5228997225a309c8b1807b093202745aa87e1019518562e982490b02101c07189111fe634ac084805b0bee18bc018809b0c2a23847bd87b5203244c40b488069bcb0c541888a4094d729ac6144883910630a61888a4e9107220c4ef8a6b81063e645298c290aae291a441d109119a241c44183810db629aa441c39f060e28ec441830f134d220e88488cf1ede0924071810900f234ac51e88fb1192225c7eb88cd116e1e5c8bd866b2636126425882f30c1e0a1414a9129106229244418de498531e5c2c089450306020c12d89a7049a416446488cf1fae23ec18883ab149e0c1c8078a3b07da101c0718c291fe645ec3358a3f188e02fc1798d1d00ee17dc02d8fcf010229243e886d9087a1c4446b4f99934e15743c8824d20b2233c47d892b060e28ea7b3c7970f222c8a53fc63914fd0b4631782d0870b0e1488146ef9f621bba50fca1f16da091c5144a1f849e287a73ac24f1ce93d665569173151d3cae8f38a009d673bc48df8e5c9d3f37dc7ac4e5f9ece3c0a712c7711f3137de6fb91df1e5137de24e849b1bf537d627c8e2483ab) (q (ReplayFast.packedGroup 6 0x2372065d055104e1f9c40f8fa7007618b404e847b2106032c28c8bfc8c2b1e1435f80d68a1f444428745ef804a005c16a88728b77377477783768b17127c926458983a2028a29ecb5518de2d7c8c2853d17c5107618b841d058514160229098843722ec10d8bc90a090d662eb835923a115ce2eb805d19e514a60f983e08a4f0ad415b82a50a03014c1f144ed81363dd43f1887d2316032c1ed930e89d712d423344d99e7e3d4225dd06d1fe512c60838d2b13a11126016829d066510c63358b1488431d2c3a0858f21c9103e265831685330a6418b440d862e0bee17d82c287cb09b418b82a5150105f603e817d1df90f363bf87871fd238921e1c2b7158509fe01d91b504fd0efe33486ca877347d4570439987560c5a1c7c5650abe2c021b2c15b00a90ce68748316865f0a9408c831717ae21ca17fc203164a028a177c74f1c05065e15f82ee8323303c36786e281a3162c51540a38146293425d86830146293406889df012a06cc0cb80d113be028c526825d05fe33bc1038a49036628f40c88a510c4e31042609053084106460518a4d03220d3c41c419181a2277c04189a70322290217fca53149e028c52680d113be020c4d3837b0756290412584c109da29120cbca4701a2277c51e832f07620eac5288a4105fe065c524432f948e03444ef832f19c22902197c0a3149a03444ef8cef149228f425882ff81a2277c04189a7014629343d2837f1676219c45b8ee1203a15b452542ef855a0f8a0cbc0d113be028c52683a519dd06461bf92b6814703444ef8083134e09342c089451282028c527819114a61e4491888cd1192233c46a88b71ede21b40cb8a3d05de28ec0718311148223042b98f730aa60dec1bf8a510f52188c52382ff0ee6292217fc031080a05b43ac909f1dc2200c26c805d0f790bbe0518448832f065c52080d113be020c4d3824d0322294c91888d510da23247eb80a3149e16441cc82ff061628ec0718553147e0f344b882c5050a0bba17fc3d51319065e0518c28832312c406889df0106269c12680a3149e0c445208527119e3dbc1dc8077061628ec838837b0b2226341ea88c91fae0dfc51e86250da21e8c4a180d113be05cc0cb840d0106269c071918f0e3208143ab832f050a32ec1778a45058a06442bb41978cae19648c740a38146294406889df0106269c12691c711921a0c2c88197148214a44c6837f07aa28f417f92a5147e29041bf8a3d06f610047eb879b0b0203444ef8083134e183437c8095067228ec3358ff3076e235a19cc297065f0b0c19f902e85ff03444ef838f0106269c4a289410dbe25c414b8a3a814703444ef8083134e09348e388d510da233c7b788c9117a225c42b88cd116e16440518a3d032e29043668a530aa628fc17f8a490dce49c42208c27222a291217fca470eb23b84269832f1495065e06889df19c203444ef808314a63e6452140a381a2277c04189a7049a028c0b9839d20861ba418c82ff032e096c03187ad07aa162c38383c3147e0efc19c821122410bfe06889df2086028c672871d0e36291c51f8a4b0d86150c48f85ef1491065e52080d113be020c4d38a530aa62e5c51f40d181a22934124836514a61e440cb8a4f09d6269c2188a5105fe0e6c8e383e511aa0c1c14b886d148245d42a983d5081d0bfe0688a4d06ca060c2808a4118320bfc6154501860e0f960688a4d0492065c52784eb134e471c46788fb1ede23247eb88d508620d945298791128a250451d866b07ca4c6a218c0d1149a0d945298791221223344838431147a0e046dc443181a229340cb8a4f09d6269c88488d510da48845208883119e3dbc4648fd704920d541838a3b086219ac7f9891101c64c6c03d8b5d210a041a275c197149e0d9452980d1149a09245218bf50cd60c2451d440f92e228fa1dcc3130772269a0cbc0d1149a065c1888e00832f0344526836514a61e44124859b11aa21b40cb43b9861610c20cbc37b077229443d48313134e0d9452980d1149a09240c183111482065c60c43b9862229041c180d118190d9625880d1149a0d9418a8a4086cb0c4420789a701a229343958249128a2504527879b21b6232446788d51fae3dbc47d8365060e28ec218866b22f6244498d8ff30ba62d7430a862f105e220c8c4436581a2293420789a721b6233c47d8f6f11923f5c46a879b082209242c08945128210140b28fa3060e28ec335917b0dbe038c98d8ff3147e200c30a83b906c9103e18780d1149a0c4c527879b220e2354436840f09631b34528440f948203447db8a4c81a303444d3830f09610346258840f06f620e41ea80d1147613245218a4f184a15043a98a531256193c39d88f6881f103c52484eb14a21b640688a3b01c60914258840702ce161426084c9148a293c334879522a6242c482928b07d2086c7eb88d7147e0ef47f944eb896230942648a4f14860eb441c87290ea6294c3278f068963290427584cb134e12c459d84ba896329040688a3b0996269c071886b10d21fc444f88fb098213247b98a451486293c33484b10f3a12648bd41978f26028c2c584190aa60f5451f897102631c9414f858881a3103c524830714823eac52883a714a2189c2808309134e0c1c5208247081e29240b3894321c6375436a86e5147a1b3c36685c901a2294c03b8793032e16ec85387fd05ae) (ReplayFast.packedGroup 6 0x4834699849f171229b45ab8b91175f0f6c8fc4517921a145c6db89d79822161c2c18585175e2ec42b789d68d131a246994517921a12d428b8c81182216142c084c309822e6c7b4849f1a653226299848902660cec8634c839902304424f849d1a75002e00592d693bb03044ee4c8198ce336a63dcb7109a1275e2c385850996130453c8b8b0182275a638c4c10ade121a287c50f176e300a424d2d5109246aa633cc6700a631a422d8c71110a2da46784c7188c24a6c6964c6788c62fc2629c45b19b5139e358812f09cd2f0e5e18fa898a308ac2ce8334837b034c6814111822206f2455d0b1115511362c38585089930a62628af49833160c2c0849725a12f0e7c891ae84331da42c1820d04321d742c08cdf226e2f0c7d789dc8f834b3c09387c096e3161c2c084c909862bd25b6c03d165f17645974b698b0e16149654475892211d2448c587166e42c444844959a42125479444d989b23c922dac58716d216042608b6c878f3c1c75f8dd70b6a3bc216fc2df078e02c42de85c502e62dc2609c09b013a3b2a606ce5b093e398a605c703203d2ff6125929697e704ec2e447038106008c04680870e052f7e1d68be497a33d742334aaf955e0df44fd4b05866a1c6c582491b8f1e246a357c5db0d5d182e86c860b123d2f260118317127e2f7a5d4c2fd062d19f618b867d23f92e5e7c3930e97270c5c1c691fa9283028c120823f1369003e0078940931b003c4c6491f801e247a069c00f01a52de600790928893003c2244139801e04e230ac00f0c291086007842085df003c177450f801e143a034c00f00d10e16007838482fb003c0be40ed801e03b20eac00f03a92dce0078f548793003c1e44b6f801e445a5a2c00f18f50576007815c951b003c5464603801e180a59cc00f18152c9e0078b92964b003c84d41e9801e07a232ec00f0cb918f6007863c960b003c6464641801e190231fc00f0c7d0fc600783f09587003c6d04ab5801e2fca540c00f16f101ae007806a89df003c2774115801e0452019c00f0065180600786008d23003c3484635801e18d2058c00f01611aee00786ba8c0f003c303458f801e163a2c6c00f0b1915e60078578840b003c1024009801e002219ac00f066908e6007823894ef003c59c45cd801e078c7af81eb0065133e0dc85cc80cb1584121912f1fa601921cec261099d05460b9815120864544374839d2566054404191d48d8b092c33480e50d8a2cea29cc0a3194e14e2539c23d238929ae36486d10b9d273e31387728e07003c1288b448e03273c008401d801e177c38187010c3618d400e8d1694ab472c6db904694a734bc1fe4a5182221a8433080d7260a337c15e82ab21ba117c2688cc50671293e3508f68949b01f43748971134a0a7c36786c719ad0666043819887730ee40514a4b9e1a3c5c4c98e668cff17dc33f4a49810e023452a407588ca01d233ac6752411291e8828c508fdb33fc3f68106948b3e4c65449a98bb613724cdc05305851f2e3e589a91335290e08d82c2948318e4344414d824a053251fc7410e96105a51ec79d1f7128ee1cf926e945712d47e349e39ae235b24efc7470292297a4e8cd7f03a2352a4d3c25503f5268e1208cae934318e45e8498d9826045488b497d97964bc480141a9884e06a24aecafb06462a924a2ceff1a92063c65b494384922c521e3d235078d250606681e3126a0452179c66b05e5247e2e789390c6a1d5a245c45b1e71072e2458f8d002e00640e549018bb6257247ccf41093237e446ecf410922467c79348c18ae21b0a45fc59d0e9615f241bc08306264532311d2ed106d009e013862284d710ac13541e18bb6078245ac5d912f922662ea8c6e8fc3003c85e4433801e10ca377c5590fc101367cf804c832f0b040cb43ed87da4c8a33cc4350ddd03ce07992a688e327442c8847085b319e416c4409849e16447f68083233104de9728136878f10241e3488380fa278a292c525116a458241bc6e90fad20ce3d587051baa34123f9c2111bc51f8612490ba8c3f10143c686db0ed5039e30f80e68f9708f411f824113411ef62f28bd28f770c3c28a440f8e921eec34d840f0c4e177c33d8fbd08ba1ef418784d1097e088491547bd8a2a0c5a207c729081d1eee156869b0bbe19ec5e983090b6e0c1411084d11ed216823d4c0a314ee480c583478793f62b445828fab15f91de65938d7c8e771cec3ce879317511cee5b7878f16e513c65668a9521f22b9a09dd00111e2191a069d1ad0a56171411884f101a604ea392cc390f96240a23bc8291905078624c809d20aa0784316849904fe155484143c386261e12197c05d006a33cc13d892321960d64122881f0f2a31c4966430d808a11da026c04d05a60f842f4830d056a0f0c33d8cc5065d1c66055804d1f410a562fb805b006a09f440f8f7b052a20847c988270fb2175c6ff807f195213743ca8ff88e2b12d4629446f893238d2135c26b08dd1bf682383728d9705ec1b842cd876a0b3235fc5f1054515fe0fa83e08a9b15fc2a68b1c8cff20cc5ae431f8e220c7c887450d85ea0b0a224c50d066904e609c909308920da430346738bfa32f2338c40508022aa209ec27323ae02d409e42d58bde0b54194877f0ef248a2337c6d11961188e2e7893f05b103463bf87770ede005400c80d08a33100c2a787150b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126c68187151a6506f662981d3038634b463481d51a2a06f410641d583aa08361a48c3e83ab0c7427c8d2500060014699874f21fe179a0e9cbf10002117c67841c39902002c15281c3056a34b465c8c790e3201341578d03129a34ca0e1c2b717e106f627b8ff7122900164a6888708e90006220800118ce119c0028c81000234b461f91af06a2221423b8c68800b320400080050016345469691af1786220427c888b000611f49828c8a800300046998001001602e434d8a7f1ed219748d381bd0432035a0dec5870b06160404184c509962ed45199089042d00061608c6719b62fc400085d916d23e9443889030936001468a8003801606f469240018b0e16142ec849108ea000c7d3844710e20002002c00b233e001466d416f8d323da2002c00b000a13dc27a8c3f0afe3492002c00510e23e940b740058b0616140e184e309c200142d2843a8387229443f816f96d211348d78bf118f20acc696400b8386074c005859f03aa345400581d309923da40b78c81182230fc699849f25a50756295823103a9074e0e981c30016161c26084c914fe320c5c441d39902074c27c8d2483a705bc61f41c383860f4c0b78c11190200f42c18581041a341c61a81d309f215ac4628877086d08360e183d318224b5444688c502de32046088d25187e13e460c41c382de320460881c3187e340c24992d5111a1f0c1068d1509ee4b3a106cc111902124c96a8fa710e2002c2b6859d0a5a084c69686a30419084e0b78c3f190217543be420d982217841c292251a66224415c8c6883873044640820d1a06124c0e1420d839208343a9857a841b05bc61f82131821002e2c18581001608345458587176a304426289dd1739084e0e88cc6841b0bbc0058c11041a304411580c11902127c109816f086a16042328f69089231342958ce713b511962c38581185108ae00585870b0229f411584c5135908ae6088c810b02002c53a849f0b0e29f44a485851512084c0b7803d086a109405d822b08923da4227852b189a347c67d8ce70f822f0c02e8d3f08ca2fea115c00b0b02161c2618a7c841b0c4c10642138426020c262800b02de320460885870b0229f45c78a3325c212740a48c448427002c608820d8b0207de8518ae683873044640803d03ed002e0e1816f0ece160c10685850b02002c1018c6d07aa084c6418b9d173606ec5e381fd04aa16d47ab8ba31a161f22109c16f0016080c2c185810bca1d4433186370c7242241e98b9c8017070c263800a83ef2124681400b838605bc64084351822160c2c084c300162e7424f8449189a2f2c649857521ba1d4c5dc8b651996339c1da92dc8017070c26185410392320460887690ec616142c0857103ee11245cd8ba1174a113c0058d0f20621754297400b9822320401e85870b0a1764597852f10e247340058cea83ef15c40e184c30a82160425a852b22b605bc64084350ed21d8c3ae8581189a33ec6738bc3177a14c45df41c382de320421a8c110b0e160c2c08bb503862e3c24f81f70a5615c45d691a319ce31320fbc5870b02160c5da81bb02de33b463d41c38b02161c6408c11171e124c681416f990230442c385810386084c1158493093e0f4c68783410bca1d3c64e857d03ee05bc661853516b62f541da8c868a6b070c11583d318223204249849f1a1e131e3a784c30cc10fc6368867684570bbc109cc110b0e160c115808312ea130410989d914f603045c64213898208ac4ba825d038605143b18587042608343ae84c9089225ec5368b89172247e41ed83d516ae0d0497843d399023044249849d1a0d08ae0e18c810b0e160c26084c908922e341e9907b04563094937834f06a20fc21e9c5871712160c5c68a270ec6084c1a7856d0ade2e441e98a6c889332046088493093e12746878f691a0d0fc68e18c5887a70d2447688390b69070e1e984c1038508ae1a78cf483870f4c0e18341028a0d241a783f105d633d497884490456131c28bc45f19dd131e91d845d1ffa300c244422b87a60d3c1f88cf5045511263b18587042608343ae8585175629e45d98baf16b10fc62c3858315e508ae11581c319060f4c1f88349069e20e41a0858705d64bc42248e55098e28bc5ba8a5f16920df465644c786820d3c97881c307a60bac1158c8307e20d2441c81450ec6161c109820d0eba145c2638a6316f61a4c8fc45178ec6161c109820d0eba279c51a874723f1131e1e9834f0456070c64182eb0b0e2e4411581c319061d8c2c3821311da29b2224c7630b0e084c2c28bab14f22ddc51888ed17650fc62c3858522ee2e2a1e9c22b0386320c177c58115cd070e31c82ef0bca070c35b901322fa0d3c29a807d07e224f433d41c38456070c2618a7e85df17943a4869d0cb5070e31c85e50386198a115c341121a08ac17784c706a20f4c5208d3287a7304468a8c69194a22ac27342ef8456320460885830b0a16041778b9b1782127c23f84c30d110bbe11584b5096e145c486814519023044106875d0b0205e45db8c5b0ede0bbc699849f14522d0c4f08ba2845705141a0890d0456275c28b8587041a1d745db8c5b155a2be44f089f88457275c115853316e2167c2ce83d304623c842244b71990230442c38581171e127c699874f0c722dc497b43d38a6604cc11583d3190230443b18587042608343ae856f0ada) (ReplayFast.packedGroup 6 0x94c1fd808506d60cfc1a0832501160b0c2308054810b0dec0778c6306d60cfc042897f08ba0b0a0bdc1e7019e033476b893509dd04e61fd807d04a606d486c86c9248205ec1bb83750682080c0ff80cf027105ee03e817b18e90a7614e86ca89eb0dec66285fc861b1a8c18644e987ee4bca272c3e91071138e6ab90151b29131e58c907315b1108e5db86b72255001618586a306260e9c3c28a81000a0c3628082c2800b0c4c35086a3074e206464b86e5000a008c1868bf288433dc491843ed8bea36321e3c79917f90606189818101ad0f0e31782cc83031a940c083130f0a130c51580ab1fb60fb42de807108b214243c4830b0c29060618583c308be116c26184c9084203ec188831306f6060497f83c70a8218540bf8422878f4bfc189863b078d060618883130c76060497e8615078d06061c6831317ae1e141d28180884711c43dc8a85245e0ba46648ad681f7108426484c308b6117c1e1831307c6067c82380fb002e02ac188830b14aa142c5b786a1078d03ee18980d70986116c22f83e3208e11748248421033e13241e1831306221a84352830b14aa03ec284850b16720fb41e344218986116c22f831300960d241f180d50626035c82381eb0c0e142c1858a54878f002c53243c38786117426187e5078d0fb631e8a2a878f0e9c64b41c3838626c2199c3d310c50b8e7f38e8485af10942138f1a84e727144d881c31381086674284a11b75082601a8d52840b0dac19a41b78e3e14ec2748a3680db139403641978d8634c20bec4670c02024c233811d021e1314019870f04710436354802681ef0fec02b406785ee0b7202bc6d10d9a337c07b87a300ce05f4460874106820cdc67c81f1198a0cfc08690dd0d7a0ca461885410616065c31282c31dc6005402b8f831172359c5088d49179e2f7465b419788c617f4263410d8d9a1ae407b87a300ce05f419f8337198a0d040f88cf904e624f43a08335118215047e08cdf03920c2c08681970d7600640128f8305ba17f498b83c6832f0dac71886f308e20c2c03b8463098e3f646ec8595119e3dbc08480e315322a745518a9b04122a42086c7031391019e07b80671f9204345eb9044821b019c07b8341182a4364102898a80cf1ae413980f7127a1e8c3a081ef1eba0cdc19a833f021a0db4195836b1672181c1f18067008a00b2086c7a30616065c3c291eb1dc6141416140f7821a1d2c07b410d821a05f61a08202821b1ae4139810d21ba0fb40548b831efa0c5c17a82d70b9e0cdc30e82c2821b436435c8341182a0434054909905ba006417a8333066e0dda086ce2521b21ae419b8cc5172647aa07bc0db1f8203dc3668cdf0a821d041a08337066a331436a831702fa33e4086823b04a206dc171913b060a17f491782850f722d44666821885c71b3419b8cc5062e05f419f827301b6337c61882f505c619bc19582d9207a299428684610b710b8e35c8333004a0b8c2de91cf0de906de366834119f21ae43a0833504e6337c86e922305ae30c43c18b2517dd05f635c833f066e1d0407b827301b62f5c3c2817d23d60ccc49482d7008a1084286417d84e619bc1b5836d05b22ce417b80f9090e3bba086c337198a0c5c19f80f70682337c0fd8cf9228e3d140db8a8d227630c481e91a90a1903de35c877109c6136418b833714e1036e06d873f0e92003c2f287210669036e39f8749001e1d4434880db20160c5a06dc73f0e92003c19a85e50d921362052c083044a0c5a007c5e50d422f4c86e87510e9e003c101905301b614bc8be86b30efe1cfc3a486cd19be02947b08efd0a5a144206dc00f0ea21d3c1298203200a020c29786a10d9a337c53f9053014a1bcc1a48cc50ce60832052d05314fe1d3c21780da801f1a84359875100fa1d3c366842303d6078c02580a5021a0454007817d18be1bd2052c4230096414c35086b30efe1d4403e85e50e7e1d243668cdf09a22f5c06a80f70a5a0292211c1190d4217945e987510e9e30540ff86b30e92108c18b8bc907ca435414b84f488470954211860717d218ea297c6a10bca3eec89b452d99be18ec662831721aa0a5c8408b2489eb1f848f5835289cf337c08c91ef09a1138e1898023127913867c18019185d1366173894b127d0be617c9234898f4c5c92740018002187a10dc00104351256000922688fb0004630447780023f1223ac00121c111960009118889b0004994444980024682223c00110090eee00083ba887700044894437800242521f8c00110290f4e0008802870b000440342ef80021daa159c00111bd0abe00088da8457000446b42198db61bfc485890511a2213c2cd91591441085e0f8875318d9084e36483f0841b1b3453241d584a207f463682291815070e3cb899d049205941c081d5041a23342cb81c3138e084c05190511375084e1fc825525b626fc2a189ba83871b6c0e1420d8db60e043cb92ac83ab26d40e989b510ce3eda0e9c9070bf1070e66089ba837b020c500400b892a1362002c313181202a43c28f7d23820f8a001cd871b2e13e46ab4001800211740014001800233c2001c00119e206f40e981c318a6000c65c8c691a2a300461f8341194a0b9445484e68007070c63486b703a6314c01b800b1a5a349400180051a6617945fc86f705ca267c40f85f11f4e327c23e8c8a8017314c8e1800b091e)) (q (ReplayFast.packedGroup 6 0x3c12024c491143900f60648efb0c1a13d40248f070ba600f47478cb5054a217472e8ebf04ca00d431791d1103e209c4108fa50fb23e4c07d8ef9084e01742fa8fad219615cc1ac8b5f230a14f480c881b048a1a1c34280e50db2059c356847681f73c1c22d84b51de2287490a849b01f6035c0558f0318e21342064c0491e0e18b4214860d09ea01dc2e9803d1d1e0a9472e8265006a032477c84670bea05a46eb91d10932027440f834b103505a602e8e5d006a09940248f070c5a10a405c8c091d7e47440508fad0ae6207c1228f811f4a1ed480c88fd230a05ac23e40c99cba3c1c22d93071de10126024803d1cc90126024804d8d420882024c5d11de2268477d8a1d0d42123c0b4403d8c1a01dc14282c30092032478386a1007a0884778403d80920324783804d1bae1a8465a803d02d33da478140499df6174402489a11e0d012677d82850c1a01dc0248dd70e320b0a094cf0301a6425c98b4049825203fc0808048825300c402d812900fe05a43e840c98c5a0322024c0310ba6016c65a8efb009205a43e8887111c202045978ef108b63be44b7832118de3afc34284270062174c2fb805b04ce026c3178fd50b621bac7ba81cf035e462a0b4cefb0bee3e947bd8b6105ce05a4778845b1df2109c5af843d250d05a6212843d02d1012601880b90c9232d42d580491de248543898685053905a61458ebe8093174c02d845b1df205a43428ca90c262384336804882d3116c77c8cb502d2207c27741698b5a16ac018805b1f4a3dec5af918503422d84943816d2032073a094c03100b601fc2c587d11de23e947bd845b16c23be45af928722e6026c44d88b7095503260d484290ba617dc02d8267196a0eec2d88817103a1f8c445887d10f23e143298ca103421a1477885011bae00c404e8129166e46ac3e280c925860394259823f035a05a41c288a0877706a42e983bb0d0a194c52288ea835312640d48dd6877732d414e8ef108b6140477c81291bad0a762fb84db0776249a0d4c4910a023bc2094c5d304ce32d4018809d093204a414e80eb0cda06a41a588e111d22d541dd865486971a9c02e84271f4a3e9c3da834b230a4b0c08f8f010a0613ca1ddc6d70e121e34115907e8353126404e80310ba6099c2fa805d084e06a42d88fd5103a43347c587d10fbe222c7c2878d17c64b048d592c3034209140d3870b077512ae02e8fa51ef60d2c8c28759034104a604e8499053a12ac256803104ce17d402e84270ba6184c5b091e502521a1c418882f1ef63e140b587d90fce223c43e88e1103a2f8c96091ab258619545aa86dd09be09140d3870b0a3a1492190c133051612a419045018ba23d72049c4f5012635e418980fd08ba0f342308ef91e0e3bc402e81190b16375a27ac1191bae3c140498d79062603f41e68f070ba613d47789215132620ac7328e5c89eb3c140498d79006203f422d8ef900ba01fc3e9882109df47440298e5c899b130462843df9ba60f7c65e42579fb6095c96c8fdd03f5127646e8e448167010c2a44041808200fc86840af918e02cc243927b015e08e223dca03133a27bc98d8a0088eb45a4551445992ea028a219c50321cd0f967af81fc879b198436682210232179432f86391ed210bc06687ba844319843a88f691f3e088214ccb3124a108868bf82fe82df15e43008466819b132411080cd09960f3441c831705563da40b74221819a0af41108755241908862658729019a132418b82ab02df13242f2920d21aa1e9489c40cda41a1d4490687a509961794350865f0c6a13344d090f51a8a1ef40b783cd10723da42d082990442033214cd0210f4a168410e91bb200e20e426082c323aa0a6417f905322fa119c3f285fd197a397c9378ee8879b132c2f34375812a3fd20b7c69b0bbe0dd42658bd31a6a05bc61285a104420c5c156873c86eb1a6c3d2866086df15342a38b008657038c084901722e5031e2ed827e807b027495d887b0fd2031c4388fa71ef6175401e849d0bee016c389882b16ba315426d89330f2a03fc0b286db0cd611d428e863108f50b6e33080db07c10a764448b5e83ff02ac0f2c04f1f4106d61838ee282f7034c98b41398292028a08ac03d006e010c6a1410d8a72070490d85cf05b6431a077caf913f20e0c56740ed849609144fa40cf9caa116430286fc819b17a478483e480af1b341fd8056810b118c8af4057810a008c27a837b198a0334067831723aa0cb40bb80db0da21d043a58057021a0a747af898917fd033e0668085004613d43d1898f019e1d1432b865919d1033e4c787a319be0dec06684f50a823314042847100460c2c368874100ae0cd467480cf06de0c3403b84c31fb237645998a96819f0a741b882a506a61e040578f5e819b0dec66284f5001e021406683170f46263c19a87170d42003c01180570da20dcc14f891e819b003c631830b079a0332007c00f21b1033686191fb043e08bc77e84331829021606d83fb00fa0c4c07e84f506f6331466f81390a82021472a80cd01da0dc40f8814506a23f6408d8a65058618343c380cf15b22c7c18a8a02819f46f481388cd0c9a22c456a8956819b079c06780cd126a0452076c37b09ea04e408b83fb054a0d4c3a0874b03ca0cd41b780ec810b0dec27a813907f601f408b832b02f60214045c7410e960cd2042c37b09ea) (ReplayFast.packedGroup 6 0x259458942bb87060aea1adc16519be2c842b18ae882cb028c0b28b2106b62b641c58ab306fa243c581438b87162c7c0b28b2101460d6c56c8cf710ca23cc5818ab909cd0e2e0b28b2101460d6c56c923716050d6e1cb81651642028c1c5883907aa0fa456381ab09d22acc20a885b10220d6c58144e981460e5c1c5883907d22b1c0d5816516421c341ea823d16060c3c1a7814906b644744e191f91c4620241ab875b060e3f5c1d1c91115410e2e0b28b2101460e2c1d18ab3163e48cc581439796320e5c58144df861e270a20ac4df1ca90e5e05181651642158411e86ef0292233446587ff101637bc56380a302920594590823d0d2a2acc539890906f62c7c3d689ce82cb1b340b24303a3da2aca0b2cb03072e2c6458f80a302920594559838109de1ffc43389a309e105961cb8b190f4a2c7c0b280a3038213a456c83030a9e13cc5894303969e3b920e0c71d23ba476c20a833503820c0a279c17f163e028c1cb8b190f4a059438d83350cce045c4e1838d23620ddc550828512223f5c431928d15b20e0c4d144f1a51a2b621cbcb1f01462c0c2ad8149072e233446588d50ffe202c4368fb715b213bc559838b0d2a097c56389c303562eec57444ef870229ca0b2c0a30de61b9c5598b1f02ca0e042778ad91346219c3ff90a1160513be3798ab30dce028c1fb84ef25162c62277cb1f070205940aa90511605139e0518b210ace2b643c98473240e2b1a26fc31906523424563439195662694563422795b2491c239822723ba137a113c37b0e62089c1c88a0314923fd21c8c38306fa2c7c1c88ab289c30dec8f684df95660dfc3668b1e82b72c843c8824d0b221504574857d0aea2e1482c88cd119e22c47b784e114064ad458f8fe515660fd434a9165158e1dbc3b6870d1e16056c4d380b909be348a0adc24d01fa008c0a2815b115e48fc24f84d322c614fc3eb848115ed13860ab824d0a821e4482c88cf1ede0fd462e80b91a56137e07183071541136e0948ae8883f107c18b44b3a53e2baa258cb03095b2c1c3278ae089570c1c54c449387ee20e2247c34d1071121611f80c106950bc6488910b05e111f63c887f31ce10de61bc8215188d10fe2698cce83ab055c0ea443d88e23bdc3dc91ff01c612c47b788cf10d2178c6578ad68847454c8158596881716346bb82a287cb17144f6863c879b292c6f043bb86260f32063c499018d06660ab8cd882e305c40cc406985ea01a2012c0170049088633c822084cf170c1334067815a019a07bc0db01ed0826021820881971264065415d804205721c4cab516e50a9e09489c48543193c2b1829da0ca49420f4c55d1701073e05182a1173e2e620dbc3f3062603da0dac01b0622034422d8049142231f41cc417989e2073a068d053040d006e8cf84610bd63e3400b801500363ff427080530996008c60786e31baa1eac260900108c601340da80d11a2608743c4813b0a1a0a72068c46120a6014c478801b09821eac7fe8dd50d9a17ac7c680170032167c0bc835308c6067c60780d1099613240db840d03d106de230905300a623c400d84c10f563ff46ea86cd0bd63e3400b80190b3e05e41a98c0f0996008c372857b036e04cc2998a52836f23c420583fc82f31aec6449147081615ea00dc1b702f216a400d417988c206dc22d91490bd63e3400a905300a600fc23186f7009a01240bc82a705860c2435f899e836f11848298053007e118c0cf845b0dee01340db401b88c2414c029803f08c6067c22d86f7009a006c0dbc4e1009205e40db82a79c7e3ce47a98d9900ba448c5ee41b7933e09f48ce85d70b4e20946c58f3b1bda38cc799908310aa063c1c48a29205217020bcc6fb1d0a39dc7418d6122463d8a00dc4610d9a13442f58f8d0036005c00a805308c6414c0cf88f108b61bdc21a91490dce4a8c3b984230a1e089c10f822f0f161eb42699143143e05e40db83e50be2028c3bc82a70ef628b482c88cd11aa22c44368cf709f62daa153cd1914de0a9c6bd41b5836a0b0a1cccaeb15c62b347d589f6804b009405488728697193c48d432181c64c6c86d860d11923f5c86082c2846f1e3411b42f7883241dc5e242a18ace15545ca429d90660b0a133c5b30b7a0a8441a4115822a2ca46af80311b6906fe35b81be807f497c01f8d8284433ec46da80391c0907ae2428dbf090d078e1848a9283af2b6418989b4839f2ba418989b6835f1e643ca8ad8835310fc4cc413580fa408c05481e303d604d40168c4b05ee00220d0c8f1239105ee1f8884105e100763a7801d089505a604183988253030405140fb881246e453340d5898a4802064c6df21b5012606a8e5d007a35e40648f0708c63bc44c980491bad032601e8d7914a2293c6eb803d1af2118c06a85d11416268416080c91df5035601e82b71af103267828ef10baa3c0c72e8eb304fe13e40eb89611c4501267788f07167a2874248849b012604a477d403d807a3c1423080c900923bec055803d1e0a0ab474782b91cba03ec78385db1de22cf450e8c7f093603f406a8f03009605ea024c03d1e0a03ec78382b902d201247784169807a118478240fb807a3c14064869b1f7a024c06b845d0cc2331427340c9807a3c140648dd70ba203ec4d08efb08c23bc42498a1c81f700f478280c91cba375c783846113263bc2064c03d0572))) (q (q (ReplayFast.packedGroup 6 0x97e0a48e2683870eec2f3417183862712046c15704a205c46f8808d064902d60ab92fe815b02b405a84be803b1a8c1dd8627003a112c06d80d6846f27d44ce921313f1007635182bf0c3a0eec011801d08c2189c1dd8023089629ac31c842f081d089e4fb8a0120de27ba112c6f90be6267a0e9c6651dde27b20d8c1091ede0fc20cecaad1d022be20cdc9f105ca45e4717416583561c3423b415b985a3baa0aac0830bf9003e0aa80651406003c56c83a702b6438c3748f4700910296265815a801f137c0078b0b00ca280c0b380a51606052411e815502b60e745908ae90aca328c1f48ac71bde06ac201880907a603942608af682b72ba40528b030aca072458c8165061e056a0cacfd31bdd056e58c8ae9014a2c0c2b280651406052411e81c91386136c2ca88cb119e202c7b78fc31775055657480a5160615940328a03029208f40078b0b02ce2c7c7d58ad902b62c640aa859720a2232c1bd838110162acc34a8ac7035637bc5dd8b2104be270a0adcb1f00ca280c581800f16163eac56c86d9014a052411e816702b622cc0ca84d510022c4c485921716420fdc41c82eb061e179a0adc06514062c0c0078b0b1f562b6457480a50aca08f40e4837b02b620e44e183d507ee0fa426d8b21046e2b1a0adc06514060e0c20a40a58146029458f82bb01462ba4032815b00ae2c840ce80650146056c02b8b21014a2c7c1bd8a0306fa2acc0988ac707b21ba481b90e3163104c61f789710262488a0adc0651406091c0518ae9001e2c2c0b3819b16421e4c0ad841b1632219c4358865116221844798b030ac6291c0a281b1158e0fbc96c8b130e161354804926b0a4106c638684bc8337028c5748cdf16320e5c615415b92a62ba2052c00f1616019450180a50146056c0cd419d8ac62c0a0adc15b16321ec47f8419b8146056c58c88d91626028c0ad8b190f6245945598cdf16421e340078b0b22a6242c45d8ee11605056e0ad8b2103362acc0ce8ad90f4e45920cec06502b62c8402b8ae91406003c5858fb71856219c2a288b7162610fc8b0419b80ca280c0cd8ad91f6e074c433419b80ca056c59080570f2e280c1248ae9001e2c2c6e68b130a8a108a0adc79700ca280c124800f16162ba42ae815b15660e04211415b80ca280c5748e7d11aa21b47db8ad9001e2c2c46688b723a6110446488bd0aba09240b3869522ca2b1c3b8840302b62c4c34f909103622bdc234913307a5056e0078b0b00ca280c5748e7d119a23544368fb715b245943b688b722c2134c3958c731606056c26f416595b240dc1138c2a814b3eac56c406588b22c0c04189c3001e2c2c0e48ae909b6029458c816503362c840ad8d1b08fa019458983d51c8e2b1a052c1c915d217ec04189c3033a0894052808313862ba40e485fb033a089426d84c115ee03945f581ab11462b1a112cb2103922b64239914b19ed06760e480831386136c574823f1606003c585819d1626130457b80e508d6041c4618920833b09744bd419b960633840b2cb1903922b642638227025502961ea90de807b15a4729400f9606003c58c803d1406029461285410106270c4ba80a3047e097467083a11146437c590819d158e0f5439181450e1a37bc58f881312d9029601e8a03014a2c7c93883a90a2d029656c81af014a00f4501897501462c8467b886511e6139c0b2837b06fe0c0a0b2c03d14062b640d780a512ea028c5908cf710ca23cc04189c3047e159c23987370ebe3332052c03d140625d4051825d0106270c0ba897b20422c4c57484db0a8206b450c8ac709c2268c43588110fe22eec082814500ee066a007c1651606003c051855b014a089456c8c2b06f61b3458f9025207e2acc9208ac6844b059401e8ce1140502962ad8165007a280c37986e715662c7c8128ce115b1003e0b2803d1406003c2a08ce115b2029461586f30dce4784559400f82ca00f4501800f044a029601e8a0302ca029456c90bf0d9a2acc58f837f20e1003e2c88165001e0f541fc84c682cb2c840b285591605059659081650636028c01e8a0306f644bc46a886d19ee2b6404a8fd08637028c590803d140621bc56c83a10091059601e8a030106270c126816506f630ac56c83af072a2c7c55987dd1605059601e8a0302ae020c4e1824d02ea2df4581807723c6233c7b7810901ba1c0a01ec03d16320e2c58f831515b20e7c01e8b1907162c7c88488c91fae0c5456c8391138609240b28cc516420c6c5818fe519822acc36a876502fe0ddc8d8828507450c6e01e8b1907162c7c18a8ad9221223247eb8381156646c4550831b24ee2bda18dc31b19750e461c88415861e2b621cbc55716050e4601e8b1907160c5458f438b8c4e1b9c01e8b1907161db43d087ad16422b64263907107aa0f641bd837d07210e2e01e8b1902ca1dcc1bd907105774ad456c403d857600f4373838b075a303a1c5c627007b0aec0b287b10996270c66f8b21163e0e2c3c6824506b60e041cf803c87174594559435b8702144a15dcad9048e059466f8b2116060aec1ec8ac706b62c7c1c18ccd0db647cc559435b82ca337c5908b0305760f6456390a90f26091c37387ab15722ba46f38ab3162644ac1be8441083621ac44f84c109962bdc4e1846b095d0aee0b28cdf16421e4c123841910ce219448388f306b60aec58f87ab1bce) (ReplayFast.packedGroup 6 0x3f402a802d232501d66c38d9b1ac2264c8e1831d1a96124408c8d8f01a6425c271402d85820ab415c845d003a1184173802d1b0e366c6b28d611b16010c2ed913e805b0c2415f82ad00920ae422e801d08c2000c92c802d1c963a7475c85dd2386264c5ee84911b8e383c84b8eac805b0ab422e925905ce0b0415f804905720074230802d006e3dec1498c390b4639dc5ee8e32806f1f4440f80650df639bc01b8080805b0ab422e925906120b9c15f8049057200742308003068200b44188f7b10f2207c0328e6f1d0a2db469c8dba80cb00d417290391e5100b61478c3906ae3b6a001c461003a00b402a82c10d46117415680031afe3a5c78b8f0d1e1e3c4c92c849b0bb242b406c872480070afc024801d005a015403286270d461174156860d00ea015c00190d71fda25c40858367168e146c2ad90fd162a3cdc75a866b14d1000e016801d00ea436415f804900ca015c23080550582189c22e82ad015a0ae4001834106e617f2001c04906a60c0400140ad95a22a0c1c189fa80074c44507800316fe176c92c8bdc805b189c15f86a3055a00b4894805500ca012408580ad0a36118400e845d0c1a2844073811901ae13448c983ef21d1039e1ea90731d3e37dc3a990270c9e2d02016c1cf003a0ae401640ad869e0154032862708ba178415682bf015a44a40d484610996008c06b80e713ee03c42fe83de8353178431380ad08ba337c2658023073903c63a9839c81cf015403282c10c4e0afc62181a9009102b600e86270bc20cec02a82ad057e132c011919300ea1d4c3a687430d92039c8c3863f07ca136432340758bc2189c156805500ca0afc1c580678bfa012202ac075061e008c313845d0bc20e7402a806701e20be40564055869e01d418780230c4e11742f0839d00ea0ae431385e1057e1edc0788055060e0c3c03286a3083e2d1403340f180ea0c1c31385e107d21b4c2e286b50d7241a2056c307061e1a8c15f883909a201d4313845d015a0b8203ac60d057e019431386a3061e0c1c02a83f710720124807823b001e3cac21883a880cf007415c82bf00e9015602a83f700cd01d6078804880cf0afc18786270d460ab4894830700ca183441c83ae80ab178431382ad057e0e2a016c6a3001e189c03282bf0c1a03c4162802d00aa17f47ec82ad00ea11d41848dd908e24a944ca8a0515b62c343b2866920e6059c283806715f101d63cd866b0d1e41f458a406787aa11044b890e880ab00b418386a30c4e0194306830f075d00b6078862700ca0afc2f0805500ce17f401682ad02ee0d3c4b8838b2006337c90890530b720e62033c62700ca0afc2f0883904c20c1c156875307d20e2c5a2402d80aa189c03282bf0bc217f4156802d17fe0e2a016c0650c4e0ab42fe82bf0bc2103c078862700ca17f419482f90bc20afc02a833b083200b419a8741079100b6078862700ca17f419480670bc20afc02a833b08321ae41568177058209c42ff836d09960e8c2cf823908c201d40e3802d03ce0d9202ac62700ca0afc61285fd055a461c19d83410c4e019461285fd055a0afc4b8817701e2015405482fe80ab019c13882dd06120ab4160862700ca0afc2f0845d08c225fc016805501ae015c1c540f18d46189c03282bf0bc20fc420a82e7061216dc4a583070bfa0ab419684d922762e4c11780f103a60dc419d8341090e106617587b6882b0fc435182bf082a0c5c41c87b1184a1d4c35186270bc21b4c2608640882b132c1f8440f8f4a0e2a1f8c6a3001e189c032860d07e20ebc18784751fb219ac73a8b14875f003c23d83a9075e2c6c58487951cd90fc6351800f0c4e019430683090b6e0c1c2388fd91bb22c5495291f6844f11d43358fd91a7a282411343af8cd6250a1d4c9af153e4a9455141cf857e0122032c2b908c20ea40328627057e0dd400e8157010617841d781cf01ae0d3c86f86f11d3d073e0ab81cf069e437c2be9040875f3384032c0650d920ea40ac8153057e0b047f780830046039c156919305b223d403a802c80cb0ea41a782bf0bc20ea4313834106ea055c03281cf8a821b4c8cd86b50a76152c0e740658752189c1d782bf055a40bc160801d03060fc415f83a90c4e0b040ab8083004617840ac86d323361acc2be825d132215ec15f83750c3a1a8c04180230bc21834859848100ca028c4a08eeb099a2c5c0ce93130cce03940948a390d022b721f8cd811d323c644d48e68875f0afc1ba81570bc21b4c90d853887530afc10343a3804e464a1d0c24b049e27021ced19b0a1d01f603e804f0e010e5e31686ae872319a47e6908680830104702438b98421bb21bfc66b0f2a1a3a1bbc34b16020dfc00783770716028c18d84ab0f3627ec20380e315fa25ac4b390db1fc206ac55f83e90dbd0dfe255838b13560d2c4ed800f06fe2b821c5c9bb06ee0e441c543959f123cb21c8c00f17be0fac1fc879b13f6091437b830706362a64203866b01c640ec98d90db0ba62c1c55f8afd1192233c3868fd704563dbc48886e10cfe04221c5cb0106970e74583800f0f1e0d2c1ce8ae1095a130446c8aef15fe154447f915c8697003c1bb89fb0146328c1f4839d160e08f455f8ae107720d2a1bbc45906ee3384583437f86be26ea1bbc00f060e2a644dd90ef15c10c6e31383ad26010c0e36784d8857727144ce8fab1379)) (q (ReplayFast.packedGroup 6 0xabe01185c8853b00748dc429980462972149c02313210a3e011867684f3008c49c4271804624d2136c01d062d098e00e826284bf00744984257803a24b2129c01d1375093e00e89c6847700744e04239803a2672113c01d1369086600e89c4840b00744d84203803a26ca0fec0230b9d07ce00e89ae83df00744dc41eb803a272a0f3c01d13a9078e00e89be83af00744de41d3803a26b20e7c01d09a1071e00e89b680470074011405580aa2b820ded053033d06ee00e804702b9035e0458b05123902b697180ad06f60c2c002831101720e9466f8313087902b60b080ad061a0c2c002831103ea07bc05c80d7147e00ba06bccdf0626015c21e40ad86260c2c002831101ae337c056831301720dec1d2843c815b0c4c39380d7021e035c0568048835f05cc08789c8835339848e18ef48347156454c417d80063ff2056c37b00ae02b480d417b81ee0fca0bcc0030585058e260825682c30af40874135809604d20aac4371191046e4cb80ee821f043c3d7811b012a03562648b1b15ae1e6418980771fb2130c06a411b821e1ebc189811b02aa376402441558626043c08d86830f5e075c0ab825120e235ac58b411b898625d408787af00ee012402b80ef1ece265a08cc24d21ee3cb2087c7af099201dc36686210986325c374897506260124185810e822f096c16f410f88e2301c55b87750842349a07ec4c90d0601dc185831102f103c61958cb30645035656b89c124862bd2062c0c121e102c6203817a80770b9413b89f1007637a2052c30b2395024e1a2904681230ec4068408382c2058c3e240658db60aba030d11f13a5015609c89f6803b019418780b107760184306862702320c2415f82ad057203c404180b10996046c07e851514b2015463f801c8107132c0418313014a089c051406180c20244184830f0996020c0498a6500ca024414284c50996020c18980a501463f6423a80ef0abe43142cc409380c20aa40494061861e0194265811b01060c4c03082c3074e0e3405280a30a2a042c1c781ba80c30ad4048828104da0c2408c830f016201841dd86d1098a132c08d808308ce03140aa8a87225237f42dd80d51d3e299206ac4c5023602c423381eb0e3614cc3a5817c818b0ad402440918d9a018618784cb00ca03147b5806101063fb456b8309012103160328061021e031404184cb1fda035408b8aed0abe40d433583091549045e032808309963fb4030810f018a03547ef90350cd60c2452b40d5814615841ee829c818b020c2658fed14c240d433581e280c30c4c052806501460314030864f1d8501860308065014603140418add15da0c542af914f240a30ac1d383d50a72293455b40c589960c4c8ad406580ca0ad412980b102360354032834300ca0e9c1c683490232080c2a0830f018a01941bd84cb062601848ad84b305d248ba062c065056a094c058811b018a035608b83fb02320d941d382a9071a0d24364821704060c943a0874b1446115c59240c5818a019412981190692451a062c4c5061201941bd84cb0626046405281a323fe4134265808315ae06bc062406581aa020c049805700c2132c041809300ae035408c830900ca285418781a909960c4c2598383014a433c28a41a9898a02c408d862706a20d042338a430fee411a032c0d507aa0c3c041809300ae019206ac313061206f40d4824901aa02920dec30903520c3c2658ad7061e020c04980570996091c04881af1fb204c43ba409189960c4c0528091153d06be7b28b1c8353046418780830126015c0d1c2530996020c18980a513ea2804184824f13de19ac048903507aa49a47b6411d956e193c5f3406589960c4c032410f86260292062cad7018a091c50040c581220a62058c1a9023a043c08c90530346085c11c84c51fb6110c04180570392046c0298f5b08b60eec23080fd035e01246d591231fce09e441382a906121f9c4ab80b1182603120d4c1a30d9a020c08d84cb20a60c3c08c81a300a606a41ea843506260bfc2a08741117e15dc05280a3021606ec0de837b17fe457c08b8204837b028c1ea808309963fb40248a85249e0cdc0a488af25e2495a0ddc5fd245e2a1492782330f7106be18784cb0106299436681a28353068c82984cb035206bc05181bb15c230ec57341bba0a61d4c12f8ae0835f06a40d1830f20a6132c08d80a3035e15043a98e2702b605241bd924e835f014c08c845b0776118408d80fd1b2636ac25082191bf2352c7d68dec8353132c18780830b8e06f20d1c45b077611840d183d5069a06a20d1c11920a6068c265857d05fd068e029811920a6116c1dd84610996068c5a983d503530c3c265811b062603f46d58065814a019474d41a380a6047408c905308b61184265811b01fa07f40dd836f1b2504be23a832301dd042e3ce81af15b503c600188b881cf23e472440d983e60d2441c40ad82ae015a03fc30f06ed01d6097832680cb068c327907315b90186041883713ed01566e08e91093e3a3201bc4290f7d00b635287b28053191439e401d981a36ca001c461003a0b0422e82ad057e012400182b900ea49640168e6f1cee392c74285d9005200dc37d8e071ef624cc3fd8e4d092239fc03083ff1cf100a672583411cae01840148619086639fa016c2c1003a118400182b9055a117403a803524b2019441387d900fe) (ReplayFast.packedGroup 6 0x45cc852896f0c6602840d38494819f07240678a9f163a07dc7b58986819f07243cf902915da2a94094884b06ae348a061c1c909920e84261830b1a4e3dbc4348cf7015a0c2c2618d270fd63f5c34183e1014a132429380050d461a8457a8a9f15ce07dc1958cbb167e353c2368651195102b6467879f20b2157c10740a58992130c1888077012a058405180a5015a02f611d823920520c5412786cd043102b618884c3099201dc04a8161014602941b2830b1a4e3dbc467886919ee02b4366881915f62c7455b8118815b0d9453280d50f3e482a052cacf044e2b5c56680e51ce2040c56e87970d9a2b6a028c3e10b710016028837b014a02e4188830b099200141d283de814b0294028837b0622132480640a58d4637e426186a30d4202940998272814b1a8c35080a508b630ca052c6a301ce12847a786a301ce127c052848b1e39029635180e711f201441bd842703be118c15a81cb1e9634a47418d991da2448c132803520aa0174317809b103e209c4918cf30f6a4064041810101fe049c2324051814a02b435180cf1bf2044409480d101fa122c051823904ae030c05e8d9900920ac40c7811f00a238fa088c0a50d46033c6fc80d10986132407385270d4602b447c8133062203f418682850616414c24c810f09421bec1cd9055103e3e0464a918b06460ecc57a8acf0222015c6154111959e257455e894e821f27e419189ee81cf1a8c3508f5281a30344052c0a5019f02b40c0831e814b03f405686a30d42376c07383e30d46119c06780a481fb02b435186a1021e118c619811104e502b607e8527015a06d435181a9022a36f48e18de883531a8c3508f2f23863a1a08ac311159a0c2c26480ad098606d43518683022a39cc6428a9515be071c1d0862d01e1045608a86a10d4622e434189930872358c43a85af10fa394414588b51cf502b6120830b062202b417083e10a4e06d435180050d4a1a5c57581a9159a0a8c1c181af13ed0a8e15185b315850c7e35183e1021e1a8423381ff04e503ee07d8d6f06c9033e25a806f1b6e117482483ff019d01ae03583a286132cdc6c242f18f3a308a168c56f1c8d0aee30d86e50e0909060da83e2842f19ac0718407049a471c624903b2636074c46488d500f201ec7eb8ff3122218bc04d8217046740640d38858842f11341e98b5d010620c20d3c0e3034d084602d8210834f06ac0d382f0842318bc04d8031010214dc3e887d51f02206c276831f05a1083e2ad8ae083bf0af423340dd81ba31220ecc6d90a0e08540e941c18ac2415c46588f30f22481a0dbc0ad021e27240ab8216835b0e7c113412b86f606dc0958183041e06b2095c1b708220dec0e4823903be0f741eb824f04061b3410c879903b204ac15d87a50de607020ecc219047208cc10241b7874a0dec0db81d90992003a0ecc1c902521594362879d16762ff443584c10422204487d89f8836f0dec8c881c902521044500814903be3dac92b86cd036e2c6c00783c7042a417a0d6c2410aca08e409584c9001e28f4435881110c2225418484c1203a07bc1b0824f0ada078c0d6846b03b2128c27b833086131e943d5824f216a0862095c12b0475083e0e48129074a08e20efc0a30aca0ebc1bd814907ca003c0ef820f0825077e0518565044e0c240ef880f1ede03142618ace87cb028c2b283af06f60f94113830903be203440787ff1ede4c9485043e5814605242b2837b0f3a48b21b6c36d07c910360c488e2838b1b7c82c407f862201fa0dbc1b703890e6e60b8ebe818b08fc062410b8d06042a098c39b026106de35081b685b70b6c02640db81b60fe43d38fc0881300d460240af8c7202ba086c3d502190fce0e489de838b01340e240cd819a01321c4c89d184d01962028064853b090c11f823a83a730f469540fb853a10240e980fa864b01fc56842db83861ca2153c2a715d5013635086610d9a1a8433080db05b63da453f804d064a10bc57080a315ce156c82043258d4217945e9804d0cc219ec16d8a7f0006070c15b8281054a0cfc2338325039e113c1c440918122119a1f6c40701c60e121ddc3ed1b390a3e7a98e851c8223bc75c420984b60eac04a8fce8067460c019846683a7092c0e941bf9c4a0eea059c0b319be0f82059c2bd0166467c36486d106920ad415f80ad0e56070c02081cf09d6119c147845104f207f431483f315c208240df8c770d5e4c42104c6cd0d9208221f9c1c30d9a1b2400582098e960e3459240b3815a0f8466f81cf0da20afc15e844f17a10106059820900810fc627b8eb1232a3cca139c8f91ea5007600e827282f700740bd4135803a04d21f2c01d0cf90e8600e83a082e300740b84237803a08da1a5c01d06950aee00e82ba8047008c53543df803a10f2153c01d054d03ee00e80fa821b008c08640f7803a03da1e4c01d17510eee011860a83ef00740fb42138046084a1dcc01d07710ec60118a52875f00743e543a9803a19d21d1c0231ebd0e7601185cc871f008c48f438b803a47521bbc01d08390db600e840c86cf008c76a41918046064219cc01d06710d9600e847086af00748804335803a2732193c01d20b9057600e815c864b008c8c043178046463a189c01d22850c3e0118452861300747794301803a376217cc01d164d0b8600e878485bf007458b42c5803a301a15cc0231b61)))) (q (q (q (ReplayFast.packedGroup 6 0x15ec1038b45027611a4295847f01464c445078853047a01441278aa501e22bea028c00f0f1e193c55d8a950cd610ea019c05106920144033859f0f4a1d04829805506ea02540b78fcf000600ca02ac05100ce167c1a8834119be00842bf8753107215b48be90530e8201ac36680550a82130403a80470376220c2dc81a680eb1b24368806b02f201d452a800308cd01d6062817880ab293c033405199be019c02880d70ada065c02a83b3066e02cc15f806b056a070c01f827305c6175c13d881f108a296c0728ee700ea3d32072c1dd093201d479e4055866e326c05982bf00d60ad40e1872b15c200fc07284631ff6015471a8e41072e381a072c8b9141e4c4413d882310fa1954316842c81af014403386cd0ada150466f80e502563e0c22d80190982245c57080a3001e2bac5728abb15be1e54334851915c6316c06b412b81ca337c0288343056a28ec93c40e580a2019c059806b038616e4028806701660afc1a1806b0d9a0ad40e1837b0a82337c231845b1eb60b8c0d482730146175c4e8827b103e20847d28f9301ca04a41dc812b0359039613985d71bc237b40e680e51f5906a60e1837b035206bc6fc8b3f065e36a20d7c37b02520a9c101800f01461e5411681ac835335046aa84991ab9035e1cf81a680a3124c033805108c206a2028c20701ae337c033874f00d6014402a40d780ce124c00180d70353014c23186c90da201ac3a782c3018a02ba06bc6cd1c46019c06b8cdf00d61d3c1f08cb681af124c1038f7880cf06a403380cd0da21e943ab82790d92436471282eb25161b3466f84c1203a0f8406b92e7073106a603380cd0da21e943ab82790d924a2c230845b035206fa033c343204206bc03383f70d9a17f419d9186835f019c66f81af07c2282c2308463133506be02a834f1c45019e3d281af203a1b341fb8066835f0fdc08841a9853602ba038ccaf24fe01c20d3cae113ee028c0a48acd24de3b9403881e716ce0bc20ccd1cb021d06061fd80f706a5031626c8a3f05ea03120b4cbe31f5a0914072d19d16be461463780e50db23dfc94c8106810f067c0ac8292803f005400f80870525058617380ae829f0844179413d848e106c43387ff1b8641d2002c00506d904c60028324825f00141a54127800a12c2007c005001d048600282f6823f00140b44119800a0f2208ac0050e750446002838a821f00141bb4103800a0ce207ec0050625039e002929e815f00141364085800a2caa038c005174d01ae3a9807125160014073806b00e215b41188bcb060a09b2038c005015e01c40e784b9096a000c03580e70ea6021413690e9060a4044618833705860254047808904c604f2042c39f000a1d4c807821f015e01ac00182c300ee1d2c5389289010a073c25a86cd0a8203f402482d7060e003c05180cf0da20c5c00e851f1e5502be00281cf00060adc02984ea80e300143a9821d039e307c03584b90052001489e826c80d700143a58741082e008c03880f719be073c24182a500d60aa45ff406b844607b403540718e961d0420b802301fa040c2cf856d01ce022c36882ad0e961d0420b8023090e02bc00b80711f063072081c74b0e82105c01184c101fb001462b81ce81cf001425b8f210ada073a06ac2650bea174c8e88359029e207a068c64f0252093a067c005001e2b9c54a81c712b6085c4fb40c584f2191c0fe40c3800a073a05fc27106e102f674a8aea816b038408440ad849e080c1ec8226814b1ea4844836e814336b42378e40805f163c97c400589860c2c18884c9005e2b3c549822715ae2b3412680a113ea001446782ed15a10286188802f09922b5c261830b014a1a9435180a1074a0c32050c227049a2b345498acf050a0aa405e832319762b6c421879711a21fc482c8497170d00be05284c909860c2c35286a3014202d4838837b061a0a1405e80ad04a2055c01781b70b7d02b61d080a3017e07cc0f78cbb108202b205fc0a3074202b47b78841170e04a456f8cbb152902f60a882bb037a465a05ac0a1030613241d08401014a130c18586a115ea08ec4b98a9f12ee2b9c07280bd018621ac43187f1113e3f5c06290f11e5a45cc8528cbb014602fc05d849900b62f8c0cc825102ae02d429b87d116363e747208b4d1612048410d40bd89922b9c1858a9f0476130c57a80a506220dec18682851976210c3f880c5014606640d78d00814313241d084c306160c4405080a3017a2bd411d8a9f15ce001443480c300ae3f643ba8b1d0262154c56240c38742106c657879316361b3458e40058d06149c00286a11ede22748788f2d22e6429424c83591d0902f605080a3014a130c1858d111082227405e81f303de32ec142830d06f6071c8b984691f2e078c89b8953049d02f66888f6f09860c2c5c3879f09920e8405284c306160c4405e80bf20e20dec18682850186126424b905911923f5c0678475197603ba067c6830a4e001435086f70c2e239c414827d1d09030e052837b061a0a14261830b062204bc087837d209620647ac40bd8142029434184c30616001456f8a9513ee19b418a861711ca1f9c05e811921560dec142830c817b00c482591ab22e5028626483a109860c2c18880bd0186033c05080ad1ede2e1c060820c8143072457a8973153e25dc57381f7140219b4062807b0fd63f5c44b8cbb1cd6) (ReplayFast.packedGroup 6 0xe6003801f00021e6c3358209080e00e44a88ac112aa080c56490db01c609340e986d911922fd481d822b0e5a021201cc0070122025410483ab0072028c71b870d0f3619ac02d824d037a08142c9806480b727240af879b0cd62fd485d88c911aa3f5c21b809901c6074c0d7883f07da09a4164895f00b5026619a821880731c343cd809504860f6c0f481ab07b615841218407225e2d2c46488cb11aa215c4058d090782076c0a2812500723e6c0af83d307da03a412f8af0812302541d5825b02e63e744e4814501461ea4897824303290006335809504120eac00081731392028c3d48b1d16362b14584878f1fc500061048ac5163a08ec55880e30e1a1e3c3358407163625cc4bb8b09169a019400088bb10c2227c42088fb05e63fcc4958b0105120a1c1648449213e1d6416391130c22135c86486ea810b038c33590571a3a20fc46485d30c1e3f5c42b814f1fe5007e042803d04c20eac10481b3012a20e4103848f003e043c67190eb0815007e04883ab10720f5404a8261003e081c00387b109820d5c80e854112ea0f84051800f007e18340e280b70f2a0dfc23488ff0722394c0f74091823e20e401f81a7022d021601f8033000e101c4fb89750982028c1ab800f15da071c57580bd041206cc3358ae315561b640b68055034e2aea003c007015e069c04c4007815e038400340818c4e0544620809503320242003c0dd015e2a7c040800717be028c18d8a9902f62a6c68d8a9c810302bc05a8a9f01020212070c3e9013102160428b3481bf1c347ff40dd815e0266548809913de03740078aa503e625d405184851529037667089ee8133026455280dd00662a7a06ec085013202d63668aa48133026405a8a9f256a001a05ac0a3152202640078a9f07b607040f94099801e077c54c878f15220e4c3d8839f2556028a03dc0b501ba042403c807b03120e1404c8d0d025a13fa06ec21501fe064a05ac18f028e052c0848105016a037a042caa3015e0206040800715490206670809f03e6020467e8ce10f2e028c00781d90d2a2a4420181ab1532436c465880b0ab643ec1bc80ff081902061cf8048800f07cc55180af010a068c00783ab030609343c880dd03be436c8308c99119a232c4678761116e23cc7b788fb0d16075405c8d2b020a038403b8007010227243e881751f4a2a3c54d8b5f213d075604681d507aa1ce206ec15702e60e1c03b80dd0e05068e4f7800f0f22442446688cf120e23ec0d181ed0d1a1d947bf41ed801e077e3278a948347003c88488c90f22068c0ec92a50d2a1a1437c84371521068e88488cf11f6232c47987910d1a1d840d18734810b028c0578085154615841268791001e415c46588d111e6077c54883e90d2a2a3c36d8a99205a07b403086850e5e01920f6c00f228a2a74668828b04124bba0efc5610f221c341ed8736810b077c0428a9107b60702042d09d0109077e34a81de83b307644f741df93de2a8c0ecc2e9151d073e7b681cd8aa60df455340cf92be033a098caaf026107164ba803311462b2400782191646028c0dfc48515d506f658d824d043106ee007824f15ba2c8c1df8afa837304442fe41b781c631220dacbe106a5037e06f8d0c835f12ec86d41ad815e0b9c50d8b60835300b456141a787d24a2a0cbc23f047a08e20bdccd105164bba0b7c6c7060504be1d2809e80b314dc02c805d0a0d04ae06b87da808b01140128fa0816f02dc1b340fd867e082a034c0af07d201a2078cfa107c2029c5fb40d9986e3c1a052c3e1009609541a483f514e20364807876d0ee20c1c052822f05f102960258fa1009a07d40ab80ab014a42248be8f49085603f400580ce81af0fa41cf80c587c20c1c0dc908f0eda0f442f68bdf180605ec1f0409f93ee00f600780d7007a027c50089f5007e281204fc0c50472027c01980f0813f035c500403d81ae00f40198a00807b027c01e80c5047203c60518cd5140d027e06b864f140200cc503403d8f2a08e406280d7007a04ac4f4809f01e104ae01982d30472031409483e11bf500f6062823901ae27945108033144a284c01e891912d227ea078c3071419036e3d58de6818b035c11c8a0100660b4c503864f018a281401f87ab015e27d407689fb05420f547b683a7215205f418189fd05a2180c4ff84d51e99031606d86f701ae28040198a070c9e08e494589f501da03c47b680c506c213044fc40c586f603142fe40f1898208da06dc0d7140200cc503823907aa0fd44fa80ed054227ea06bc239049a035c5038f770c9e018206bc0d700ae036c4fa919113f5036e1838239126e24ec06b824d0f3627bc3358bf5140e02bc1fc80db13fe15143e681c513e5039698581ff09d5035e2c8823902520f84072864f140e028c1af855f0b3227bc46588930d9a281406b8469094610d4026806b1d3d03962c8823907c204a402680a30abe16644658893094e129421a84690b71035e2c882390252030c126882d0882113c0ec89fc818b04444b840758006400202dc91100b6026c018823280cf470c7944055847e059201fc3ad091e00fa028c4050dc2487201fc7b1075a0c1c41c90ed007e189c80082c303323b8c00a8f8308cd00fe13087b1075a0b0461288391f1e118c45c81f9069e00fc097804905760abc1f492b50e0a1b5487683070a8205f437b84110066)) (q (ReplayFast.packedGroup 6 0xdec154807100323c347938ed90116074414682e7018e3b1c78f9287091a2d7c25a8f1a8033011c13a8009008240e440f8f7b057e0aa41cf8de900323712038c5db0022389c70d8da71c5e0a34038832f1c2a0b9c1008e29166e38ac25a848c80e32d847048d75194101767738ed3221a3d0a023d19f06920024023846100ba070c6cf83431afe35340088d73051a35a46ad80c712fa364202ec009008e070c6cd834900ba002402383a7073e02140388499017a363a038c0850686017402385d7074e0e7c05e80091aae363c4e8827e80bb00246a5804788c2070c0238f53006a11841a1804704ee207c7c08f150022176c03880b7013a23e424581dd039601748c68923017609ac4be8ece817b17ac7c1806b002e300c24484b7098206a204ec349008e11841a18f15016e00d413b88230bb613b441387e70022118478a8ed11c7e4c5404e897d1e8102de2308df880e30d240424047869201c48e8881f1ef6175c154839f038602dc6fd845b008d02de008807123a220847c988270fb2207c2eb8035055202dc0ee8499010a116c7d2925924b602ec135853d1e62072c79940b786f6116c8e888211f26209c3ec881f1f4a175c01a81691bd902161a182fe80e300d41548461071a0e941d3839f06f62b344fb845b048e01c412c8867133e241c2fc8aaa80fb116c7194047808e00647098eab024a109c2b984091f59011e4108f93103e3dec0e1837b002238847448edd16ba2d842138573046a3eb45aa824501d6111c204401d884e035200cc16116c100560ee8da4802705840454011866e09d4042833b0026005400880af08c20024161850d05360d040ff8f9f08c2060435c85eb03fa04ec6014011873e03140528a7104aa1dbc008807d0d7208a46318b78802b0f84009c33706760214230800904ea0b0c1a085eb002a03dc3db8be5015e044428690012282004c0da401584ea0214230800905860d0419d819f002a0c1c2868297016e1b3404282ff1f060064137857a802b00241a0819f010a0cec00380af2516011c00e827508c2002416187ad20023b8c00a8f82808f0b6c94580090682067c04285eb04ea1184161836b06d20a7c41d831718421e9c13c87ef0092011c31e8c3702b6310c06585891c6902de0dc8048803b007402440b59e46106a00ec00f001209d4795832100390216001808481173a7466e8f26810b0cdc1a0827500120214286833b05860a5c0458983033e09d400482c3052e0bf414d850d060e033498b85fd00ea0abc0228647013313ac061408b8682021413a800905860a5c183819f13f601240988112810b02141cf80ae810b0d0404281c906760024001819b104a217c0578411107202641f38009033e003c026809f019e193c06c4085868209d40018085001205e48e58466810b0ca419d82750d7200240038179053e0dac05792f3013202143d386d1071e022c10980c28133056c0184085801e002413a83270642487a023c00f001209d411c8321140101160be8ce28013025400482bd008a011c042830704c220e41fa84c102b90216042809f057a01dc0248009006602462608f79001e0c0407781bb021603b43278394810b0b0415e8089001200cc1558045008e1bdc0c8803f0d9e4004363834f068216f40578883004e117c1d185391e2a2564497400988c6011413a8009060e02940038091019e030c22f82bd00ee012402682ab010a3a7c2dc8177096e40f4079806b0ae90246052804d0d9a4ad42be87a91d3e4102004c08905560114057845f01860ea407c81030bde40f41d182630011011615e8463012a023c044809f0582033413a80490556117c022809905ca0c748e1881f1f4a024441c90f307ea04e48b84091818612a405a8bed01e226340fc80d7012205fc0da40b58b7245c474f83f100d64692022c45f0556027c16080cd04ea0124057809905ca0c748e1881f10423e947bd8f93016a0b9c12c8045006602dc1c1838105223a9c75c8eb7219e226205bc0e7051d011606183a9095220b485b8045179645c474f852b07e102d637b88f1008a09646ff8c3281333c9c13a88b900ee49747168f1b1e523a7404c827b17b60634343835b0b95026692e8259209d0246617931107e212448b882991c69015636c816700a90236007810b0602046c7ec4085803a3cac0db800e8103101c07181b080cb377c7f58ec080c730cc8e1405b833e310c04f4059860e001a01cc23b19c22b5c3668b1b001e0a1401c80af02222ac46808b3b10ce21441b191570632057c15482ab05ea2724819925680730a1411d8ce115ae092c3668b1b001e0134090886710a202bc08882a905ea0b9c5588d01054a3aec8ab8eed1cb23fac10a86c080630004670809e8003027c000808100c50006007801f000200c458e80590072028a02cc157025500e658d820916121b643c780070cd608245848007080e0fa4580817b243a2c42018c001000e00e41d9800700b2038c12690db03a606bc624903b119218bc6f580311fae20f417987d91921016606b820907560fa412981d7011a05ec0518d1b03c500e61d98981130a093c071824d01924c6c0e981af20760fac2e9862f1bd604a45cb4001800e19ac104801f080e00043cd803915962c3c4c08b23130a093c36c80e3049a436c0e981af189223241638031045601641de816b07a5) (ReplayFast.packedGroup 6 0x241738d611d06392c5b0882f1eea20c443c8e85002600241738e831c962d8441888790752030c01280e503ca39e44a68e6e802700246b08e8507c20d0c0b18e790c5a253473781e5078a025c1678e4e8023002415482b50022392c7428dbb001202bc1738d611d062d84418887916da39bc22d8e7714d212a40614011801200cc15a8f5b025e02bc17383a705520dec7258e831d0a35846328e071b7617dc426810101fe01e45b08185098220bc7ba8c951c9e04cc7f38e79159a00dc05a81230665002e7338009819a002c00980090092004413a817900060074039860907c2258c01a8353026a00f40528017037100d61f08057013e003c29483f5186e044408e401d80060024233919f0017000c066827500260024161800b0092004401a801d0076207c4138fa710f2010c04980c3208e0c1c02280408087002425484b51a9232fc6c483091a8d010667781b8806b0024233801da0a6004c13a800900160124008826506a6067c7ad8277103e209c7c0800f013e007402d8c3707363fac04d918b05ce02bc1fb83f50146065c0d580d112be071c0418080803b004c13a800905861434034401582aa166a005c0cd0006010400a800b003a00f4008834f006a09dc40f8f810096423402e8f16807b012c055839d20cd00760098275001200d400a8277103e3e040bc801d00160d3c020803d0022002413a8ee70b7237ec1e684eb2366024c76982e701360b2a020c003008d00f600e8067001700f401a9039104e21e440f8f81002a002c4a6849b0082012c052908d0afe3e84057809701560b9c6478ecc8083000c13a8013001205e401e801d0022119c020830700850106004801d007a002c4c98035207200541a78275002605e4007864b103e3e0405782e705ea004413a8dd1079a0b346e5400b807a007400a8041009615fc02f800a808309d4009800902f2000c00e803d08ce00440208043868a01bc2dc40418012007400a8275002605e41a780352072207c7c0801105ce0bd4032806d008500f600191c3003a00d481c881f1f4e3e0400a80130022002413a82c3001e013c173850d060e0a5c338804708820d3c038804b00c6017c04b80a7114e323c1e586af1d823b2475e8ec50e5600f4342804108f20e240564071a386007401a9039103e3e0441185db0022019402184ed1d8d01b664a8ec680c70e74981404f84ea004c00482c3002202bc02391cb012613047d980ce808f002400e84668087373c1e18dc880831a1c11282ee807b18ac39786ae803b414c00a40198a1a001a00ac0130012067c00a8c4f007a004c00a8c4f003900560098009033e005400c809e803b00240cf89f68033063c024401782760aba00ac01504ea004c0048179055a38fa00ac0131c4600240cf8275002205e41a98017002a0f8400783fb07ea193c0888ab6802b00548b88016802b467c00b8dad0942004400a80a100fa38f40e5801d0d6238e200bc03504ee209c43c8ca11c5a004c13a80091c46067c008817906a6005c02781f901e2027c0888be6802f09d40098011001205e42f58dad0032006c71e8bff1f06300c8cd86d315c2116c00b8b631c721a9c71983471c2d00662ed8013002236b4711803504ee20847c988270fb2207c7d281e108b638747198fad16aa14f44bc806c8027002400981c31b360d2400c82bf0386004c15482e5103e3dec02080b91ea6010c2ee82751d720a3c5b0807117b5010600c82bf0386004c02383430552010417288270ff2010c2ee84250022018c0428dfb1e2e074475c8ee7029a31fc0928408810b0a54709407198fe2f6426e4041a38600660e180470012004c6c48035073e09d415f82a911723cbc0d68ea080270d2402381c30012006403880b3010a251c0048047003201c4009831d0082034c271404184ea002402380412072207c4138879003201c400980b3057e0e9c1d283431afe022c0428491013a0e7c0088c031f7e4bc41f980ab091212a451588211f26209442f87f91f4a070c4f18d9d1b1a0eec0a687c7088a37cc7d583e6813b011c0048d591aaa034c271831c810b0e341d283a7073e0dec4fb8115159a04f412381eb06b6079a038c013003209d40048047008240e44138879103e3e941d382bf0552021403880b3013a32fc47c80ab01a60c7427b8e111806122451584a9232a3cd204ec013057e02146fa8f4f00e3004c0428df504ea002402380412072209c43c8019055202e44108f93103e3dec1d3831d11a6253403884f70166300c04e80b714563ab205bcea301a63a9204eceaf14563aa2042c01104ea002402380412072209c43c801900260d0c15f81c31c4e021470f808b1c8632fc24e80d31c7624044be8e188117209c43c849b197d021613a8009008e010481c882710f2006400982a9074e234c14a894d1c1638340598c03145501c62ed8b5d16c226a483c8ca911de038c0c586870fd9004e15f82a904ea002402380412072207c7bd839f0025006600c800900e2264c6a5407180320d0c15f82750012011c02082a900e2264c15f903910423e4c412885f104e21e440f8f7b0bb60dec008800904ea371c6fc8de11ba217dc5ae831d12ae13748ec8df306ba09140a48ccd07cd01c64c98daf052a368a00cc0470012361c0088343057e09d40048047008240e44138879103e3e9c7bd8fa50386))) (q (q (ReplayFast.packedGroup 5 0xe44b180a30222058400c8007040e054c0ac814501f60dd42338049168e156c0064011800a02541d282c30232001c016802f000a0e944b1809505861ea4051811102c20064003820702a605640a280fb06ea119c024800d8882003c0858d0105be416449288c90172225c1878c270339001e00283a5040e258c1ba804d00461b3403a8c4106821ea41e785390afa00aa002c011000601240b08007000a06e42fe82c300960a0c140833f00d2009c05f4005809200141528007001a438c3bb86e506a2189c0c88dd502fa1eac066816100a6119c8c1805d05c2027c014894517cd00361b2800505020a9406680070c4e00d436680750c8604c455b87750ab242ec46688c911aa22dc44b886d001a014c233400d956e0b1419f800f02c21104613800d08ae113c0318acf039a27e2006c2c50eea2adc006802520e5001600b80050091005e0038627058605f467186cf013e416c02b40058c4e001c0b0806700e2006403282c501da03343668ab70262003c00287750ab2005c030864f00360262012d0290146133c0e7400d9552427c5694007800e0034019804900ee024404f400d800e01242fe82ab05820334011800712e201241558077011a117c081400782c20adc15582c1011e01240668023000e1b1c36780710dee0224023846311720024373813708aa009c1d140098682439c004801d004a003401e40478d8e01d4066802300920adc0b08353008e050415b813108c6017a003c6cd00e2188c42390b9000e25c4054834103e214e4005401183860afc0084007965a001a038c16f000d007e173801e80630b9c018400185ce0002037c2e702f501b617380ce805300a4003406984ce001a013c027000d019e17d800680cb44ec00340639106001a004c0090a45017e0048a0e80bb334c003405b85ce3b8a02bc0090df5013e00486aa80970cb400340479252001a022c2e705b9010e14d800680830024703403d8012395a01bc0091c9d00ae0048e68804700d404780890556004415b80230d9a0ae4231803b006e00ac1f7845f0206030a015c2ab06760d3c36788f10d9a023c05783fd005632ac22f81a0806f00241a786cf0d9a02bc871817d0dca049c507929301b60ff465583b0804700d41558095015e004401b834f00120adc0478049067617f41aa91b102ee099c05f837106e603d416a82d9043e1dbc3bf913b0046306c53b83fd0442283c0e48e571c0e148c3fa403b80123a1201bc463006b0d3401a402b90e6050c0158455027d00d60048011069e067c37d809e804b0024725401d80123a0a008c39f057a0d24008401380123f9c50b8e7880230ad405782a90022) (ReplayFast.packedGroup 4 0x38c3358407014631ac006847701622c741db83f706a2056a003c00503063cac34a8ac5001e2c6c3ca897312ee091402c80e30cd6101c026803b003a1be400381c919fa0fd458e800b0c9e10dc39787330ffa1fac45682b3020e01ec5804007800a060c7958695158a028c00383f700162c040a4804124760d04022803d076a00da003c00501462c6c0c18f2b0d2a003c3ca921f000e061c0274001800a01640188183009a1bdc03a87ad256a20ec18d807f014605240248001008200ec89180090042016a00bc18300d9004600292ab0ede0fd4071800f0cd60a0495f8c63067a42bc05c8a3900d90036002800f0f2a4c8434a8b0900aa2b12000c005256a028c366800100fe05243d4800f001a436c0d7835f119a09a44588217084a10ac27e400d800a038c95a807f01460a74007866b080e2c74584878f02ce0d3407e8ab10dc201440b28b1100de2b12003c005001e19ac203823b163a2c6c79580e30df21a540b28ac4800b000c0028007074a0adc7884007800a001c4ba825d006605841d28095019a008c7e780870586010c671800b0bd60432003c005074a081c1a88007000a0e941038145012a03ec4b18375009a008c0b082c30032003c051810b002227ac01c800d086a002c5e6855b115d00360028095074a0b0c02680230022)) (q (ReplayFast.packedGroup 3 0x8ec003821902e21a54024820300120a9499081d70db2002c12783f7067e4afa005c005040600c411d8249001e1e6c335801480130014124800f0f36095c01d801d2246183c37c9109002a2324127822b19fa0fdc383871107c21fbc0358012800f0014007823b0f3600c433586cd256a20ec18d807f049e028c10281d70292014402781e307aa01bc1934001800a003c00080590062091407184070092436c0e98c49119202e403b818907a60c840d28017025209541fa835103f500060028001163601640188245030601247958007054a002467e80111639002600293211612059c36c82b70d2a2b140078795048a) (q (ReplayFast.packedGroup 2 0x93c56580e303562fac0608aec80070014000883907ea028c6128541091e01641ea84e5007e007c11e8007000601dc1a780568007003c3c7866b0092000c1bf8d510df2193c21d8aba800f003c10c81bf1591000e00788ff11ee1fc447987cf01be080a000c003000a0164203804d001e19ac01881830002) (ReplayFast.packedGroup 0 0x5073e00140008c250a8220e402c83f507aa139401980a30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29029 : (runProg 6 (evenMask 217) (s29029,get4 s29029 0) p29029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h100 h102 h104 h106 h108 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z721,(R (R Z4948 u22 22) u86 86),Z721,Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6032,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z7034,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3645,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z5174 u106 106),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1912,Z6310,Z1912,Z1912⟩,⟨Z2855,(R (R Z7283 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z364,Z3832,Z364,Z364⟩,⟨Z1167,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1167,Z1167⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z6610 u44 44) u108 108),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u122 Z3099 122),(R (R Z7673 u44 44) u108 108),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z562,(R (R Z4309 u22 22) u86 86),Z562,Z562⟩,⟨Z1404,Z5747,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6835,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z5008,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1647 88),Z6112,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u100 Z2690 100),Z7105,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z961,(R (R Z5324 u22 22) u86 86),Z961,Z961⟩,⟨Z1944,Z6426,Z1944,Z1944⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7360,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1256 u26 26),(R (R Z5416 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2316,Z6668,Z2316,Z2316⟩,⟨(R u127 Z3163 127),Z7744,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4740,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u90 Z1432 90),(R Z5811 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2503 u108 108),Z6884,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z761 15),(R (R Z5077 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R (R Z6152 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z262,Z3739,Z262,Z262⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5357 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6498,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2956 113),Z7434,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4125 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5607,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2348,Z6713,Z2348,Z2348⟩,⟨(R u122 Z3209 122),(R (R Z7809 u44 44) u108 108),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4795 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,Z5853,Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z6920,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z794 79),(R Z5139 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6210,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7235,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3793,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2104,Z6556,Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R (R Z7618 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1361,(R Z5691 u106 106),Z1361,Z1361⟩,⟨Z2364,(R (R Z6759 u44 44) u108 108),Z2364,Z2364⟩,(R u63 Z3238 63)⟩,⟨⟨Z697,Z4908,Z697,Z697⟩,⟨(R (R Z1522 u22 22) u26 26),Z5970,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6987 u44 44) u108 108),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z727 15),Z4953,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6064,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z7058,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3663,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z935,Z5179,Z935,Z935⟩,⟨(R Z1920 u102 102),(R (R Z6330 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2881 u24 24),Z7330,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3861,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5404 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,Z6616,Z2229,Z2229⟩,⟨(R u63 Z3125 63),Z7682,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z573,Z4422,Z573,Z573⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5789 u102 102) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6846,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z748 79),(R Z5025 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6128,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z7128,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5341 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1977,Z6442,Z1977,Z1977⟩,⟨(R u49 Z2926 49),Z7366,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3886,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1262 90),(R Z5447 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2321,(R (R Z6677 u44 44) u108 108),Z2321,Z2321⟩,⟨Z3175,(R (R Z7761 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z620 15),Z4757,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 Z1436 90),(R Z5815 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2515 49),Z6892,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z765 15),(R (R Z5082 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1788 u36 36),Z6158,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z7178,Z2753,Z2753⟩⟩,⟨⟨(R Z270 u22 22),Z3758,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1038,(R (R Z5361 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6522,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z7450,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨Z472,Z4173,Z472,Z472⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5625 u106 106),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2352,Z6723,Z2352,Z2352⟩,⟨(R u122 Z3214 122),(R (R Z7833 u44 44) u108 108),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z671,Z4827,Z671,Z671⟩,⟨Z1491,Z5883,Z1491,Z1491⟩,⟨(R u113 Z2536 113),Z6936,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5146,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R Z6215 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z7244,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3810,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1141,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1141,Z1141⟩,⟨Z2121,Z6564,Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z7633,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1381,(R Z5717 u102 102),Z1381,Z1381⟩,⟨Z2368,Z6790,Z2368,Z2368⟩,(R u63 Z3244 63)⟩,⟨⟨Z707,Z4917,Z707,Z707⟩,⟨(R u90 Z1527 90),Z5994,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2574 113),Z6998,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R Z4982 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,(R (R Z6083 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2658,Z7065,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z184 84),Z3670,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z939 u20 20),(R (R Z5315 u22 22) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1930,Z6338,Z1930,Z1930⟩,⟨(R (R Z2885 u24 24) u40 40),Z7341,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z3868,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5408 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2237 u108 108),Z6624,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3137 63),(R (R Z7707 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z586,Z4506,Z586,Z586⟩,⟨(R u90 Z1424 90),(R Z5795 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,Z6860,Z2454,Z2454⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),Z5030,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6136,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2717 49),Z7135,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1005 84),(R (R Z5348 u22 22) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2001 u40 40),Z6456,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z7383 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3987 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1280,Z5484,Z1280,Z1280⟩,⟨Z2329,(R (R Z6682 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3192,(R (R Z7771 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4786 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u84 Z1440 84),Z5824,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2524 49),Z6899,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z785 79),(R (R Z5086 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1797 100),Z6176,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2775 u22 22),Z7199,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3762,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1048 u22 22),(R (R (R Z5366 u22 22) u86 86) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6538,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u122 (R u90 Z3009 90) 122),(R (R Z7480 u44 44) u108 108),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4265 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z5650,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2356,Z6731,Z2356,Z2356⟩,⟨(R u122 Z3221 122),(R (R Z7844 u44 44) u108 108),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z688,Z4855,Z688,Z688⟩,⟨Z1497,Z5939,Z1497,Z1497⟩,⟨Z2541,(R (R Z6966 u44 44) u108 108),Z2541,Z2541⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1881,Z6226,Z1881,Z1881⟩,⟨(R u127 Z2837 127),Z7253,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),(R (R Z5391 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z6583 u44 44) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4296 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1388,(R Z5723 u102 102),Z1388,Z1388⟩,⟨Z2384,Z6814,Z2384,Z2384⟩,(R u127 Z3250 127)⟩,⟨⟨Z713,(R (R Z4939 u22 22) u86 86),Z713,Z713⟩,⟨(R u90 Z1533 90),(R (R Z6011 u44 44) u108 108),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2594,Z7012,Z2594,Z2594⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z739 15),Z4998,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),Z6102,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7079,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3682,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u84 Z949 84),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1934,Z6412,Z1934,Z1934⟩,⟨(R u104 Z2897 104),Z7349,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3878,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1235,(R (R Z5412 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2295,Z6660,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z7728,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z612,(R Z4606 u102 102),Z612,Z612⟩,⟨(R u84 Z1428 84),(R (R Z5801 u102 102) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2478 u40 40),(R (R Z6875 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),Z5054,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1735 u36 36),Z6146,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3721,Z247,Z247⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5352 u22 22) u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2007 104),(R (R Z6475 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7390 u44 44) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4058 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),(R Z5599 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2343,Z6694,Z2343,Z2343⟩,⟨Z3201,(R (R Z7788 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4791 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1464,(R Z5843 u106 106),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6909,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z789 79),Z5116,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1817,Z6191,Z1817,Z1817⟩,⟨Z2790,Z7227,Z2790,Z2790⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3767,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1065,(R (R Z5370 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2087,(R (R Z6550 u44 44) u108 108),Z2087,Z2087⟩,⟨(R u63 Z3024 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4272 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1349,Z5681,Z1349,Z1349⟩,⟨Z2360,Z6744,Z2360,Z2360⟩,(R u63 Z3232 63)⟩,⟨⟨Z693,Z4878,Z693,Z693⟩,⟨Z1504,Z5958,Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z6978,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3357⟩⟩,⟨⟨⟨Z146,Z3639,Z146,Z146⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5166,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1894,(R (R Z6275 u44 44) u108 108),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R (R Z7267 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3828,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1159 88),(R (R Z5395 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2154,Z6590,Z2154,Z2154⟩,⟨Z3080,(R (R Z7655 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4300 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1393,Z5728,Z1393,Z1393⟩,⟨(R Z2397 u106 106),(R (R Z6824 u44 44) u108 108),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3254 127)⟩,⟨⟨Z717,(R (R Z4944 u22 22) u86 86),Z717,Z717⟩,⟨Z1542,Z6022,Z1542,Z1542⟩,⟨(R u49 Z2609 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z722,(R (R Z4949 u22 22) u86 86),Z722,Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6034,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z7041,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z172,Z3649,Z172,Z172⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z5176 u106 106),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1913,Z6312,Z1913,Z1913⟩,⟨Z2859,(R (R Z7284 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z375 u40 40),Z3854,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1168,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1168,Z1168⟩,⟨Z2189,(R (R Z6611 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u122 Z3108 122),(R (R Z7678 u44 44) u108 108),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z565,(R (R Z4310 u22 22) u86 86),Z565,Z565⟩,⟨Z1413,Z5748,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6836,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z745 79),Z5009,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1655,Z6118,Z1655,Z1655⟩,⟨(R u84 Z2691 84),(R (R Z7113 u44 44) u108 108),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z218,Z3697,Z218,Z218⟩,⟨Z969,(R (R Z5325 u22 22) u86 86),Z969,Z969⟩,⟨(R Z1946 u40 40),(R (R Z6430 u44 44) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7362,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1257 u26 26),(R (R Z5417 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2317,(R (R Z6674 u44 44) u108 108),Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z7746,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4747,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u90 Z1433 90),(R Z5812 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2509 49),Z6885,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1783,Z6154,Z1783,Z1783⟩,⟨(R u113 Z2744 113),Z7167,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z265,Z3741,Z265,Z265⟩,⟨(R u84 Z1020 84),(R (R Z5358 u22 22) u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6503,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2958 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,(R (R Z4126 u22 22) u86 86),Z455,Z455⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5621 u102 102),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2349,Z6714,Z2349,Z2349⟩,⟨(R u122 Z3210 122),(R (R Z7810 u44 44) u108 108),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4796 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1480,Z5863,Z1480,Z1480⟩,⟨(R u113 Z2533 113),Z6921,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z810,Z5140,Z810,Z810⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6212,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7236,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3794,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2105,Z6558,Z2105,Z2105⟩,⟨(R u127 Z3045 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4282 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1363,(R Z5692 u106 106),Z1363,Z1363⟩,⟨Z2365,Z6761,Z2365,Z2365⟩,(R u63 Z3239 63)⟩,⟨⟨Z702,Z4909,Z702,Z702⟩,⟨(R Z1523 u26 26),Z5978,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2570 113),Z6993,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z728 15),Z4955,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6072,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z7059,Z2645,Z2645⟩⟩,⟨⟨(R u84 Z179 84),Z3665,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z936,Z5183,Z936,Z936⟩,⟨(R Z1922 u102 102),(R (R Z6331 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7332,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3863,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5405 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2230,Z6618,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7683,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z576,Z4454,Z576,Z576⟩,⟨(R u90 Z1421 90),(R Z5790 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6851 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z749 79),(R Z5027 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6130,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),Z7129,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1989,Z6444,Z1989,Z1989⟩,⟨(R u49 Z2927 49),Z7368,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z3911 u22 22) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1264 90),Z5451,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2326,(R (R Z6678 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3177,Z7763,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R Z4761 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u84 Z1437 84),(R Z5817 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2518 49),Z6893,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),(R (R Z5083 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),Z6162,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2756,(R (R Z7183 u44 44) u108 108),Z2756,Z2756⟩⟩,⟨⟨(R Z272 u22 22),Z3759,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1044 u22 22),(R (R Z5362 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6527,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u122 Z3002 122),(R (R Z7463 u44 44) u108 108),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z474,(R (R Z4254 u22 22) u86 86),Z474,Z474⟩,⟨(R u90 Z1331 90),Z5628,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2353,(R (R Z6726 u44 44) u108 108),Z2353,Z2353⟩,⟨(R u122 Z3215 122),(R (R Z7834 u44 44) u108 108),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z677,(R Z4829 u102 102),Z677,Z677⟩,⟨Z1494,Z5895,Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5147,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,(R (R Z6216 u44 44) u108 108),Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z7248,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3811,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1142,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1142,Z1142⟩,⟨(R Z2130 u106 106),Z6571,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z7638 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1382,(R (R Z5718 u102 102) u106 106),Z1382,Z1382⟩,⟨Z2370,Z6807,Z2370,Z2370⟩,(R u63 Z3247 63)⟩,⟨⟨Z708,Z4919,Z708,Z708⟩,⟨Z1529,Z5998,Z1529,Z1529⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6999,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z734 15),Z4987,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1627 u24 24),(R (R Z6084 u44 44) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7066,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3672,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z940 u20 20),(R (R Z5316 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z6343,Z1931,Z1931⟩,⟨(R u104 Z2888 104),Z7343,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3873,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5409 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2238 u108 108),(R (R Z6654 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3138 63),(R (R Z7723 u44 44) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4518 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u84 Z1425 84),(R (R Z5796 u102 102) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6861,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),Z5032,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6138,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7140 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3716,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 Z1006 84),(R (R Z5349 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2002 u40 40),Z6470,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7385,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3988 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,Z5486,Z1287,Z1287⟩,⟨Z2330,(R (R Z6683 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3197,(R (R Z7782 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z643,(R (R Z4787 u22 22) u86 86),Z643,Z643⟩,⟨Z1447,Z5827,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6905,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z786 79),(R (R Z5087 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1798 100),Z6182,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2776 u22 22),Z7216,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z295 u102 102),Z3763,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1049,(R (R Z5367 u22 22) u86 86),Z1049,Z1049⟩,⟨Z2083,Z6540,Z2083,Z2083⟩,⟨(R u122 (R Z3012 u106 106) 122),(R (R Z7481 u44 44) u108 108),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4266 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1335 90),Z5655,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2357,Z6738,Z2357,Z2357⟩,⟨(R u122 Z3222 122),(R (R Z7846 u44 44) u108 108),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z689,Z4857,Z689,Z689⟩,⟨Z1499,Z5943,Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6972,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,Z6228,Z1885,Z1885⟩,⟨(R u127 Z2840 127),Z7254,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1154 u24 24),(R (R Z5392 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R (R Z6584 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z7648,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4297 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1389,(R Z5724 u102 102),Z1389,Z1389⟩,⟨Z2390,Z6815,Z2390,Z2390⟩,(R u127 Z3251 127)⟩,⟨⟨Z714,(R (R Z4940 u22 22) u86 86),Z714,Z714⟩,⟨Z1536,(R (R Z6012 u44 44) u108 108),Z1536,Z1536⟩,⟨(R u49 Z2596 49),Z7014,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z741 15),Z5000,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),Z6104,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2682 84),Z7097,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z950 84),(R (R Z5321 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1941,Z6414,Z1941,Z1941⟩,⟨(R u88 Z2898 88),Z7351,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3879,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1247,(R (R Z5413 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2300,Z6662,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4733,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u84 Z1429 84),(R Z5803 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6876 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,(R (R Z5073 u22 22) u86 86),Z758,Z758⟩,⟨(R Z1736 u36 36),Z6148,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2733 113),Z7160,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z251,Z3722,Z251,Z251⟩,⟨(R u84 Z1010 84),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2009 104),(R (R Z6476 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2952 113),Z7423,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4059 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5601 u106 106),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2344,Z6695,Z2344,Z2344⟩,⟨(R Z3202 u58 58),(R (R Z7789 u44 44) u108 108),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1465,(R Z5846 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2529 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z790 79),(R Z5118 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6194,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2800 u102 102),Z7228,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3769,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1069,(R (R Z5371 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2095,(R (R Z6551 u44 44) u108 108),Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R (R Z7600 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1355,Z5683,Z1355,Z1355⟩,⟨Z2361,Z6745,Z2361,Z2361⟩,(R u63 Z3234 63)⟩,⟨⟨Z694,(R Z4885 u106 106),Z694,Z694⟩,⟨Z1510,Z5960,Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z6979,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3359⟩⟩,⟨⟨⟨Z152,Z3641,Z152,Z152⟩,⟨(R (R Z887 u20 20) u22 22),Z5167,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1896,(R (R Z6276 u44 44) u108 108),Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z7269,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z3829,Z349,Z349⟩,⟨(R u88 Z1161 88),(R (R Z5396 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6595,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3089,(R (R Z7662 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4302 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1394,Z5731,Z1394,Z1394⟩,⟨(R (R Z2399 u102 102) u106 106),Z6825,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3255 127)⟩,⟨⟨Z718,(R (R (R Z4945 u22 22) u86 86) u106 106),Z718,Z718⟩,⟨(R u90 Z1545 90),Z6023,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2610 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z723,(R (R Z4950 u22 22) u86 86),Z723,Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6054,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z7043,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3651,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z917,(R Z5177 u106 106),Z917,Z917⟩,⟨(R Z1918 u102 102),Z6314,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,(R (R Z7285 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3858,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1181,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1181,Z1181⟩,⟨(R Z2212 u44 44),(R (R Z6612 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3122 u108 108),(R (R Z7679 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z567,(R (R Z4311 u22 22) u86 86),Z567,Z567⟩,⟨(R (R Z1415 u20 20) u26 26),Z5750,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6840,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z746 79),Z5011,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6120,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z7115,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3699,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5326 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z1948 u40 40),(R (R Z6431 u44 44) u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7364,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),Z5432,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,(R (R Z6675 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R Z7759 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,Z4749,Z618,Z618⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5813 u102 102),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2511 49),Z6888,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z763 15),(R (R Z5080 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1786 u36 36),Z6155,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),Z7170,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3746,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1023,(R (R Z5359 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6514 u44 44) u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u122 Z2992 122),Z7445,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z459,(R (R Z4127 u22 22) u86 86),Z459,Z459⟩,⟨(R u90 Z1328 90),(R Z5623 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2350,Z6719,Z2350,Z2350⟩,⟨Z3211,Z7813,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4797 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,Z5869,Z1481,Z1481⟩,⟨(R u113 Z2534 113),Z6922,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6213 u44 44) u108 108),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7238,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3799,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1075,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1075,Z1075⟩,⟨Z2108,Z6562,Z2108,Z2108⟩,⟨(R u127 Z3049 127),(R (R Z7624 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4284 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,Z5698,Z1364,Z1364⟩,⟨Z2366,(R (R Z6774 u44 44) u108 108),Z2366,Z2366⟩,(R u63 Z3241 63)⟩,⟨⟨Z704,Z4910,Z704,Z704⟩,⟨(R (R Z1525 u22 22) u26 26),Z5990,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z6996 u44 44) u108 108),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z730 15),Z4962,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6078,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z7060,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z181 84),Z3666,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z937,Z5186,Z937,Z937⟩,⟨Z1923,(R (R Z6332 u44 44) u108 108),Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),Z7333,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3864,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1218 88),(R (R Z5406 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2235,Z6622,Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R (R Z7692 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z577,Z4470,Z577,Z577⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5791 u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6852,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z750 79),(R Z5028 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z7132 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5344 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1990,Z6451,Z1990,Z1990⟩,⟨(R u49 Z2929 49),(R (R Z7372 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z3985 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1265 90),Z5456,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2327,(R (R Z6679 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3185,Z7764,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z622 15),Z4764,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u84 Z1438 84),(R Z5819 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2521 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3561,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z767 15),(R (R Z5084 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,Z6163,Z1791,Z1791⟩,⟨Z2765,Z7192,Z2765,Z2765⟩⟩,⟨⟨Z275,Z3760,Z275,Z275⟩,⟨(R Z1045 u22 22),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6534,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u122 (R u90 Z3004 90) 122),Z7464,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4256 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5639,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2354,Z6728,Z2354,Z2354⟩,⟨(R u122 Z3216 122),(R (R Z7835 u44 44) u108 108),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z683,Z4832,Z683,Z683⟩,⟨Z1495,Z5915,Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6960,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5157 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1874,Z6220,Z1874,Z1874⟩,⟨(R u63 Z2826 63),Z7249,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3813,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1145,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1145,Z1145⟩,⟨(R Z2131 u106 106),Z6578,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),Z7641,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4290 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1383,(R Z5721 u102 102),Z1383,Z1383⟩,⟨Z2377,Z6808,Z2377,Z2377⟩,(R u127 Z3248 127)⟩,⟨⟨Z710,Z4920,Z710,Z710⟩,⟨Z1530,Z6006,Z1530,Z1530⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z7004 u44 44) u108 108),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),Z4988,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),Z6090,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7072,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3677,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z941 u20 20),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1932,Z6344,Z1932,Z1932⟩,⟨(R u88 Z2889 88),Z7344,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z393 88),Z3874,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u88 Z1228 88),(R (R Z5410 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2240 u108 108),(R (R Z6655 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7724 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4520 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1426,(R (R Z5797 u102 102) u106 106),Z1426,Z1426⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6869 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z754 79),Z5035,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z6139,Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3718,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5350 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2004 104),(R (R Z6473 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z7388 u44 44) u108 108),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4002,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1317 90),Z5504,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2338,(R (R Z6684 u44 44) u108 108),Z2338,Z2338⟩,⟨(R Z3198 u58 58),Z7784,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4788 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z5828,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6907,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3317⟩⟩,⟨⟨⟨Z87,Z3585,Z87,Z87⟩,⟨(R u79 Z787 79),(R Z5093 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1799 100),Z6184,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2778 u22 22),Z7217,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3764,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1063,(R (R Z5368 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2084,Z6546,Z2084,Z2084⟩,⟨Z3018,Z7567,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4267 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1341,(R Z5656 u106 106),Z1341,Z1341⟩,⟨Z2358,Z6740,Z2358,Z2358⟩,⟨Z3223,Z7849,Z3223,Z3223⟩⟩,⟨⟨Z690,(R Z4874 u102 102),Z690,Z690⟩,⟨Z1500,Z5947,Z1500,Z1500⟩,⟨(R u49 Z2544 49),Z6974,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3353⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨Z864,(R Z5161 u102 102),Z864,Z864⟩,⟨Z1892,Z6256,Z1892,Z1892⟩,⟨(R u127 Z2841 127),Z7255,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 Z1156 88),(R (R Z5393 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,Z6586,Z2141,Z2141⟩,⟨Z3068,Z7649,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4298 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1390,(R Z5725 u106 106),Z1390,Z1390⟩,⟨(R (R Z2395 u102 102) u106 106),Z6816,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u127 Z3252 127)⟩,⟨⟨Z715,(R (R Z4941 u22 22) u86 86),Z715,Z715⟩,⟨(R u90 Z1538 90),Z6014,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2597 49),(R (R Z7022 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),Z5001,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1643 88),Z6108,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R Z7102 u44 44) u108 108),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z951 84),(R (R Z5322 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1942,Z6419,Z1942,Z1942⟩,⟨(R u104 Z2899 104),(R (R Z7357 u44 44) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3880,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1248,(R (R Z5414 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2303,Z6666,Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z7738,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4735 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1430,(R Z5807 u102 102),Z1430,Z1430⟩,⟨(R u104 Z2494 104),Z6878,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z759 15),(R (R Z5075 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1737,(R (R Z6150 u44 44) u108 108),Z1737,Z1737⟩,⟨(R u113 Z2738 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z256,Z3733,Z256,Z256⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5355 u22 22) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2010 104),Z6482,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2953 113),Z7424,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4060 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),Z5604,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2345,Z6702,Z2345,Z2345⟩,⟨(R Z3203 u58 58),(R (R Z7803 u44 44) u108 108),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4793 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1467,(R Z5847 u106 106),Z1467,Z1467⟩,⟨(R u113 Z2530 113),Z6914,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z791 79),Z5125,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6196,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2801 u86 86),(R (R Z7233 u44 44) u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨(R Z1070 u86 86),(R (R Z5372 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,(R (R Z6552 u44 44) u108 108),Z2096,Z2096⟩,⟨(R u63 Z3030 63),Z7603,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1356,(R Z5688 u106 106),Z1356,Z1356⟩,⟨Z2362,Z6746,Z2362,Z2362⟩,(R u63 Z3235 63)⟩,⟨⟨Z695,Z4894,Z695,Z695⟩,⟨Z1516,Z5962,Z1516,Z1516⟩,⟨(R u49 Z2551 49),Z6980,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3366⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3642,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z888 u20 20) u26 26),Z5168,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1897,Z6288,Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z7270,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,⟨(R u88 Z1162 88),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2158 u44 44),Z6596,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3092 u44 44) u58 58),Z7663,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4304 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1400,(R Z5736 u106 106),Z1400,Z1400⟩,⟨(R (R Z2400 u102 102) u106 106),Z6827,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u127 Z3256 127)⟩,⟨⟨Z719,(R (R Z4946 u22 22) u86 86),Z719,Z719⟩,⟨(R Z1550 u86 86),Z6024,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2621 113),Z7031,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z726 15),(R (R Z4951 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6062,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z7048 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3661,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z934,Z5178,Z934,Z934⟩,⟨(R Z1919 u102 102),Z6319,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,Z7290,Z2870,Z2870⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3860,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2214 u44 44),Z6615,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R (R Z7680 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z568,(R (R Z4312 u22 22) u86 86),Z568,Z568⟩,⟨(R (R Z1416 u20 20) u26 26),Z5752,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6843 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z747 79),(R Z5021 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6124,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R (R Z7123 u44 44) u108 108),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z999 84),(R (R Z5340 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1950 u40 40),Z6438,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2912,(R (R Z7365 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),(R Z5434 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,(R (R Z6676 u44 44) u108 108),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4752 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5814 u102 102),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2514 49),Z6891,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z764 15),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1787 u36 36),Z6156,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2750,Z7177,Z2750,Z2750⟩⟩,⟨⟨Z269,Z3756,Z269,Z269⟩,⟨Z1037,(R (R Z5360 u22 22) u86 86),Z1037,Z1037⟩,⟨(R u104 Z2064 104),(R (R Z6515 u44 44) u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R Z7448 u44 44) u108 108),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨Z463,(R (R Z4128 u22 22) u86 86),Z463,Z463⟩,⟨(R u122 (R u90 Z1329 90) 122),(R Z5624 u102 102),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2351,Z6721,Z2351,Z2351⟩,⟨Z3212,Z7815,Z3212,Z3212⟩⟩,⟨⟨Z669,(R (R Z4798 u22 22) u86 86),Z669,Z669⟩,⟨Z1482,Z5882,Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5144,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6214 u44 44) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2806,(R (R Z7243 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z314 15),Z3800,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1129,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1129,Z1129⟩,⟨Z2109,Z6563,Z2109,Z2109⟩,⟨(R u127 Z3050 127),(R (R Z7625 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4285 u22 22) u86 86) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,Z5700,Z1366,Z1366⟩,⟨Z2367,(R (R Z6788 u44 44) u108 108),Z2367,Z2367⟩,(R u63 Z3242 63)⟩,⟨⟨Z706,Z4913,Z706,Z706⟩,⟨(R (R Z1526 u22 22) u26 26),Z5992,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2573 113),Z6997,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3455,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u15 Z731 15),Z4979,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6082 u44 44) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,(R (R Z7063 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3668,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z938 u20 20),(R (R Z5314 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1929,Z6336,Z1929,Z1929⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7338 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3866,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5407 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2236 u108 108),Z6623,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3136 63),(R (R Z7700 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z579,Z4490,Z579,Z579⟩,⟨(R u90 Z1423 90),(R Z5792 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6858 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨(R u79 Z751 79),(R Z5029 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6134,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z7134,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1999 u40 40),Z6454,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2930 49),Z7373,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z3986 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),(R Z5457 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2328,(R (R Z6680 u44 44) u108 108),Z2328,Z2328⟩,⟨Z3186,Z7766,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4784 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1439,Z5823,Z1439,Z1439⟩,⟨(R u49 Z2522 49),Z6898,(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z768 15),(R (R Z5085 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1796 100),Z6164,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2767,(R (R Z7197 u44 44) u108 108),Z2767,Z2767⟩⟩,⟨⟨Z284,Z3761,Z284,Z284⟩,⟨(R Z1046 u22 22),(R (R Z5365 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2076 104),Z6536,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z7476,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4262 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5648,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2355,Z6729,Z2355,Z2355⟩,⟨(R u122 Z3220 122),(R (R Z7843 u44 44) u108 108),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z686,Z4836,Z686,Z686⟩,⟨Z1496,(R (R Z5935 u44 44) u108 108),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6961,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5158 u102 102) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1875,Z6222,Z1875,Z1875⟩,⟨(R u127 Z2834 127),(R (R Z7252 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3816,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1150 u24 24),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z6582 u44 44) u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),Z7644,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4294 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1387,(R Z5722 u102 102),Z1387,Z1387⟩,⟨Z2378,(R (R Z6813 u44 44) u108 108),Z2378,Z2378⟩,(R u127 Z3249 127)⟩,⟨⟨Z712,(R (R Z4937 u22 22) u86 86),Z712,Z712⟩,⟨(R u90 Z1532 90),(R (R Z6010 u44 44) u108 108),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2577 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z737 15),Z4991,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1629,Z6096,Z1629,Z1629⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z7077 u44 44) u108 108),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨Z194,Z3680,Z194,Z194⟩,⟨(R u84 Z948 84),(R (R Z5319 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1933,Z6410,Z1933,Z1933⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7348 u44 44) u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3875,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5411 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2241,(R (R Z6656 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R (R Z7725 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4593 u102 102) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1427,(R (R Z5798 u102 102) u106 106),Z1427,Z1427⟩,⟨(R Z2477 u44 44),(R (R Z6874 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z755 79),Z5052,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1734 u36 36),Z6140,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2731 113),Z7150,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3719,Z244,Z244⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5351 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2006 104),(R (R Z6474 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7389 u44 44) u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4057 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5591 u106 106),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2342,Z6690,Z2342,Z2342⟩,⟨(R Z3200 u58 58),(R (R Z7787 u44 44) u108 108),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1456,Z5833,Z1456,Z1456⟩,⟨(R u113 Z2527 113),Z6908,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R u79 Z788 79),Z5101,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1800 100),Z6186,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2781,(R (R Z7222 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3765,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1064,(R (R Z5369 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2086,Z6548,Z2086,Z2086⟩,⟨(R u63 Z3019 63),Z7585,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4270 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1343,(R Z5672 u102 102),Z1343,Z1343⟩,⟨Z2359,(R (R Z6743 u44 44) u108 108),Z2359,Z2359⟩,Z3227⟩,⟨⟨Z691,Z4877,Z691,Z691⟩,⟨Z1503,Z5954,Z1503,Z1503⟩,⟨(R u49 Z2545 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5164 u102 102),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1893,(R (R Z6274 u44 44) u108 108),Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R (R Z7260 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3827,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1158 88),(R (R Z5394 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2145,Z6588,Z2145,Z2145⟩,⟨Z3071,Z7650,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4299 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1392,Z5726,Z1392,Z1392⟩,⟨(R (R Z2396 u102 102) u106 106),Z6819,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3253 127)⟩,⟨⟨Z716,(R (R (R Z4943 u22 22) u86 86) u102 102),Z716,Z716⟩,⟨(R u90 Z1539 90),Z6018,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2598 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),(R Z5003 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1646 88),Z6110,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z7104,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z952 84),(R (R Z5323 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1943,Z6420,Z1943,Z1943⟩,⟨(R u88 Z2900 88),Z7359,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1254,(R (R Z5415 u22 22) u86 86),Z1254,Z1254⟩,⟨Z2304,Z6667,Z2304,Z2304⟩,⟨(R u127 Z3162 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4738,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5810 u102 102),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u104 Z2495 104),Z6881,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z760 15),(R (R Z5076 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6151 u44 44) u108 108),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2739 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z260,Z3735,Z260,Z260⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2029,Z6488,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4074,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u122 (R u90 Z1323 90) 122),Z5605,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2347,Z6703,Z2347,Z2347⟩,⟨(R u122 Z3208 122),(R (R Z7808 u44 44) u108 108),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4794 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,(R Z5849 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6915,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u79 Z792 79),(R Z5131 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6198,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7234,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3774,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1071 u86 86),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2099,Z6554,Z2099,Z2099⟩,⟨(R u63 Z3031 63),(R (R Z7607 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,(R (R (R Z4279 u22 22) u86 86) u102 102),Z512,Z512⟩,⟨Z1357,(R Z5689 u106 106),Z1357,Z1357⟩,⟨Z2363,Z6754,Z2363,Z2363⟩,(R u63 Z3237 63)⟩,⟨⟨Z696,(R (R Z4905 u22 22) u86 86),Z696,Z696⟩,⟨(R (R Z1521 u22 22) u26 26),Z5964,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2568 113),Z6982,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3644,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5173 u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1911,Z6308,Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R (R Z7278 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,Z3831,Z354,Z354⟩,⟨(R u88 Z1165 88),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6608,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R (R Z3094 u44 44) u58 58),Z7665,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4306 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1401,(R Z5737 u106 106),Z1401,Z1401⟩,⟨Z2401,(R (R Z6834 u44 44) u108 108),Z2401,Z2401⟩,(R u127 Z3257 127)⟩,⟨⟨Z720,(R (R Z4947 u22 22) u86 86),Z720,Z720⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z7032,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29029 ok29029)
