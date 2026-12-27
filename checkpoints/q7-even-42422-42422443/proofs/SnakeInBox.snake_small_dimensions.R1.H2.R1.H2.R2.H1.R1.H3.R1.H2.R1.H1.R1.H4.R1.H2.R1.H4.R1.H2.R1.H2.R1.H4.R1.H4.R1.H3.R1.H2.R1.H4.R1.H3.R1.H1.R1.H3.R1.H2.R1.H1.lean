import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s29549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8707610877302113878028) (lf 90117)) (node (lf 10773348927599102173218) (lf 1135039058432458864) (lf 1062964968028782660) (lf 10773348927599102173218)) (node (lf 40136939708425) (lf 1008916274136809524) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820840) (lf 105014501081126) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 109960357789828) (lf 3375481) (lf 9002812830075578630164) (lf 109960357789828)) (node (lf 61026049810447) (lf 8265105194513416765456) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978770998050958) (lf 1080969471739166784) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 103360468910140) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 123156241842200) (lf 8707773020082839044132) (lf 12013756563)) (node (lf 100617327796375) (lf 1080977167783411736) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 1004384089891045384) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329235005) (lf 1044950569250971730) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386137229) (lf 1135007172595253302) (lf 9002920932959310135346) (lf 103914386137229)) (node (lf 68723570810909) (lf 109955995041832) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 1098983321835044876) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 8560036922513145774088) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3260743) (lf 7453331359479384997900) (lf 1597579)) (node (lf 819750800901554310) (lf 7084252365015470014480) (lf 1098989367538155594) (lf 819750800901554310)) (node (lf 57730333745161) (lf 1135039055815114804) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846266603) (lf 122606955561002) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946263563) (lf 3359103) (lf 945837291514511380) (lf 1946263563)) (node (lf 1466419) (lf 1008892084880637976) (lf 1466419) (lf 1466419)) (node (lf 925793) (lf 981894677983346760) (lf 925793) (lf 925793)) (node (lf 68727597867123) (lf 108858027065412) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 1008913529384468508) (lf 801731997700866086) (lf 12282159251)) (node (lf 66524816023607) (lf 900805692213231644) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 1004411577682149384) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653501) (lf 1062972122370768988) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778267) (lf 1008913531800387648) (lf 1062950674377506872) (lf 778267)) (node (lf 516143) (lf 105561169854504) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1004411578487455764) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 846751501300236296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3293529) (lf 909804096448970764) (lf 10000343173)) (node (lf 1400875) (lf 864770297587728400) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 864793391090106426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 1004411580500721714) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723143) (lf 837759150552727568) (lf 9002758795676143108132) (lf 5301723143)) (node (lf 33538930286643) (lf 109955995041816) (lf 33538930286643) (lf 33538930286643)) (node (lf 16309248211) (lf 9298140911126400680014) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 129749620613188) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378259) (lf 819750800632234030) (lf 9002857875967457067046) (lf 1946378259)) (node (lf 12886417590) (lf 7084387479601361141788) (lf 12886417590) (lf 12886417590)) (node (lf 6510321693) (lf 666609717040283660) (lf 6510321693) (lf 6510321693)) (node (lf 974943) (lf 630578720528236552) (lf 974943) (lf 974943))) (node (node (lf 1826959) (lf 1080973874818842696) (lf 9003056044246666379320) (lf 1826959)) (node (lf 17248559289) (lf 1008926169741606952) (lf 17248559289) (lf 17248559289)) (node (lf 7315693605) (lf 1004403882979688484) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 8707773004689676255240) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 738671707312914452) (lf 13355835527)) (node (lf 15906349227) (lf 8855301925681393827856) (lf 15906349227) (lf 15906349227)) (node (lf 565261) (lf 9298059838636526469184) (lf 565261) (lf 565261)) (node (lf 7584211049) (lf 105015709040696) (lf 7584211049) (lf 7584211049))) (node (node (lf 88520417976457) (lf 95668450738200) (lf 9002839860469435924516) (lf 88520417976457)) (node (lf 33538661720085) (lf 963875879145439256) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 9298167939321234718810) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615707) (lf 1098987173548294214) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 117660831105076) (lf 891806189405896746) (lf 51129237020685)) (node (lf 138001260109979) (lf 900805695434719260) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 122604942295052) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 6789140484234552836104) (lf 1958079) (lf 1958079))) (node (node (lf 12953329809) (lf 117658683899990) (lf 8560280145480326545468) (lf 12953329809)) (node (lf 118211393167559) (lf 864791188308672564) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 122606553071652) (lf 16040927463) (lf 16040927463)) (node (lf 3260715) (lf 6789140486433576091660) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 6936777489418304241676) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 79168327057424) (lf 134148203937860) (lf 125355399856260)) (node (lf 57730333745223) (lf 1080977167783411764) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388489) (lf 1004413778718703654) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3473785) (lf 8560117993903508357140) (lf 2885787659)) (node (lf 16040452267) (lf 8265123208911926280208) (lf 16040452267) (lf 16040452267)) (node (lf 794703) (lf 8043708267617806041160) (lf 794703) (lf 794703)) (node (lf 7718199347) (lf 909830485197799484) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004465171) (lf 13087211544) (lf 8560280132286187012132) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 1080981565829988376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438467608) (lf 1004393985495842824) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792889672658288700) (lf 120959097602136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 963877535123947578) (lf 9003056040948131495986) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 8053489704) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 738671709124853780) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 6936741458422261956616) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3162451) (lf 8707709956493916209164) (lf 1089541)) (node (lf 8486322024707295297670) (lf 9297861653864642740240) (lf 1098993765584666706) (lf 8486322024707295297670)) (node (lf 127556839325832) (lf 8043645207327418089526) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943787) (lf 122606955724842) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 3506559) (lf 9003056024455457079316) (lf 86321394720907)) (node (lf 32439284424723) (lf 100059182333976) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510157841) (lf 9298167929425630068808) (lf 6510157841) (lf 6510157841)) (node (lf 13724936101522781798452) (lf 115461539381316) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429905047) (lf 95668450738216) (lf 9002812839971183280166) (lf 14429905047)) (node (lf 35737953542185) (lf 85769960357916) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191345281055680184474) (lf 1004418174752014344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 1062977070374420584) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319063) (lf 107215269593152) (lf 909828285704781880) (lf 1319063)) (node (lf 1564847) (lf 981894675969933352) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 122605479329812) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 8707709954294892953608) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 8707809035685718540300) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 1008885487811067920) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 614469) (lf 9298059835337991585850) (lf 614469) (lf 614469)) (node (lf 7449927727) (lf 105015306551346) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 6936777502612443775012) (lf 13892722831)) (node (lf 33538661834789) (lf 8053489688) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443482323) (lf 1080977168320561230) (lf 16443482323) (lf 16443482323)) (node (lf 66528440295513) (lf 134155384815684) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537361555) (lf 981880387217866798) (lf 8707773021182350671910) (lf 10537361555)) (node (lf 1531963) (lf 837755300651417628) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 1004392886252634124) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 9002641686692668473352) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 963883580894396494) (lf 945859281344299068) (lf 2214830097)) (node (lf 614467) (lf 1080987063388209192) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 90166329376804) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 8707854069482969071624) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3178861) (lf 8707601874500905631764) (lf 1122313)) (node (lf 1941669) (lf 8043681215233716191248) (lf 1941669) (lf 1941669)) (node (lf 7315628101) (lf 8855365002464456196160) (lf 7315628101) (lf 7315628101)) (node (lf 132507192107241) (lf 1004413779926663224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 720655664502898824) (lf 100066497314840) (lf 8117414159328276348964) (lf 720655664502898824)) (node (lf 93091568025198314593337364) (lf 105561169854488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 1135030259722158176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 990902975072010314) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 138549404860468) (lf 8560118010396182773810) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 8265069172313467502620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 945832893937762316) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 738665111585325064) (lf 8658067569) (lf 8658067569))) (node (node (lf 1335331) (lf 1008926176385433690) (lf 9003056046445689634876) (lf 1335331)) (node (lf 118210990497927) (lf 900822184887795764) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 1044940127917113380) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 7453223273088327909388) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 7453313345080875483148) (lf 1335429)) (node (lf 56628003282983) (lf 963849490866044944) (lf 1099005860212703300) (lf 56628003282983)) (node (lf 7047028805) (lf 1080981565829988404) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542600) (lf 1044957720237375526) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476770955) (lf 3219847) (lf 846758099712180244) (lf 11476770955)) (node (lf 1581231) (lf 9298167898639304491024) (lf 1581231) (lf 1581231)) (node (lf 7583948873) (lf 9298086864632337252424) (lf 7583948873) (lf 7583948873)) (node (lf 16443662515) (lf 105015977639996) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931262867980292) (lf 89620667072540) (lf 9003056033251550101540) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 1080987063388209176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 860288693024784392) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 127550328922200) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414155484147122316) (lf 102265521111098) (lf 8117414170323392626744) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 100063611633704) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 860285395295158292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 9002812823478508863496) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 76971720081420) (lf 4630585349)) (node (lf 31338833174537) (lf 927820693310341136) (lf 1062977062656868440) (lf 31338833174537)) (node (lf 1663051) (lf 8265069186607118663734) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 860288695843356722) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 89619861536784) (lf 6789149506826970382372) (lf 9731940485)) (node (lf 92487031319405306755432466) (lf 117653515862040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 8043744299713359953998) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 6376063044) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 48932092846101) (lf 105564055535656) (lf 8560118003799113007142) (lf 48932092846101)) (node (lf 66524279119913) (lf 864776894657495068) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 1004423672310235144) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 1099008066416705644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269911) (lf 963880284506996808) (lf 990893079266000952) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 1135017065582231592) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 1062972117538930708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 74772696825864) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 8560280119092047478796) (lf 4764803079)) (node (lf 12550758539) (lf 7084369458605781860368) (lf 12550758539) (lf 12550758539)) (node (lf 6241738821) (lf 9298167921729048674362) (lf 6241738821) (lf 6241738821)) (node (lf 16175194319) (lf 1004423675128807474) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 1008895936393117712) (lf 8560090981101837107236) (lf 13892706439)) (node (lf 64324987412517) (lf 963870381587218456) (lf 64324987412517) (lf 64324987412517)) (node (lf 16376365266) (lf 9298140915524447191126) (lf 16376365266) (lf 16376365266)) (node (lf 70926621024345) (lf 108858027212870) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12550627475) (lf 95668451344430) (lf 9003056034351061729318) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 8265006121918684200988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 860285394758287372) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 6789068426640514777096) (lf 2056439) (lf 2056439))) (node (node (lf 4362346521) (lf 1080977171206242382) (lf 1098981670956597308) (lf 4362346521)) (node (lf 1728707) (lf 1135039055815114792) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1004411579561197604) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 6124985642184786214924) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 8560036929110215540756) (lf 40134926082057)) (node (lf 12684927117) (lf 9298059812248247402512) (lf 12684927117) (lf 12684927117)) (node (lf 1695823) (lf 8855401031261475225664) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 990896933730746424) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570207763) (lf 105564055535640) (lf 891802890871013412) (lf 5570207763)) (node (lf 65424633258007) (lf 981894675969933336) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 122607492390962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 1044957722653294666) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 900827140072210486) (lf 7453331380370105925682) (lf 86322065875085)) (node (lf 35738222026781) (lf 8855446047466539712540) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321753) (lf 122604942458892) (lf 6510321753) (lf 6510321753)) (node (lf 8658034785) (lf 9002749773083725561864) (lf 8658034785) (lf 8658034785))) (node (node (lf 417827) (lf 1080987066810892384) (lf 1044943972181000260) (lf 417827)) (node (lf 7896134315035445444742) (lf 1135009369000722484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 1062939679261450276) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 8707601870102859120652) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 8707691942095406694412) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 79172890460176) (lf 8707908146763358076998) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1080987063388209204) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 1099000915765919782) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3441021) (lf 990873288056537108) (lf 11476885643)) (node (lf 1581201) (lf 837755296490422296) (lf 1581201) (lf 1581201)) (node (lf 7583948817) (lf 963880279473832008) (lf 7583948817) (lf 7583948817)) (node (lf 16846315699) (lf 1062972120223285308) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 900827138327379996) (lf 7453250308979743342630) (lf 85771907383428)) (node (lf 31339772813337) (lf 138546787581976) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439179) (lf 105012487815176) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 134153237332056) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270351) (lf 927848738507571264) (lf 909828284765208632) (lf 270351)) (node (lf 1564735) (lf 900825483422728232) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1004406080929234964) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 8117396129536604045320) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 1098955282677530636) (lf 2483200005)) (node (lf 57728185999397) (lf 79172890591248) (lf 9003074078436385194076) (lf 57728185999397)) (node (lf 129207314800843) (lf 1008906380142968886) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 105015306387506) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154255887) (lf 783715955024183312) (lf 747687704002871332) (lf 3154255887)) (node (lf 1089973376620322978) (lf 138546786926616) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12470512453668770955282) (lf 9298122896727891165262) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986798647) (lf 127556167467076) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252196339615170568) (lf 123156241842216) (lf 7453331373773036159014) (lf 84628054252196339615170568)) (node (lf 66524816023577) (lf 1008892084880834588) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369947) (lf 1062972116733624328) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 6789032397843495747592) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 1008916280780783688) (lf 8560280143281303289912) (lf 1237135)) (node (lf 141300197728441) (lf 113257751363624) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 860280998322323492) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 1098953083654275080) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 6125057704176870785044) (lf 10134560903)) (node (lf 1400973) (lf 7600923328666862616592) (lf 1400973) (lf 1400973)) (node (lf 6241738765) (lf 8043681241621995257920) (lf 6241738765) (lf 6241738765)) (node (lf 16040911023) (lf 1098983324385181746) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 107212048367632) (lf 828752497295687716) (lf 1140957193)) (node (lf 64325524332597) (lf 864793387331960856) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587207) (lf 1080981566367072342) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 1044943972181205062) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 102265520603188) (lf 828755795830571050) (lf 14698373275)) (node (lf 103916399648923) (lf 7600959364060951412764) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353181) (lf 860290892316508172) (lf 16980353181) (lf 16980353181)) (node (lf 2023663) (lf 8707529810309797806088) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 1008923977362178134) (lf 8707773033276978577468) (lf 6510092321)) (node (lf 98531217821735768226848834) (lf 8855337970971087274030) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 945860936114782244) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 8559955859918876213260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499207) (lf 3277173) (lf 801722102096216084) (lf 110510650499207)) (node (lf 1062952877562298508) (lf 8855364976076177129488) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131405532717199) (lf 9298140903429819285568) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 1062972119954849848) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 113262784528408) (lf 1062939679261229092) (lf 12013707411)) (node (lf 101717107957911) (lf 1135017065582231576) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 127556167467103) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846119099) (lf 1099000918181838922) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 1080963977066709046) (lf 8707709977384637136946) (lf 88521223348365)) (node (lf 68723570860061) (lf 1134992876326813724) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709958095008) (lf 1044912086343999500) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657838145) (lf 6936723444023752441864) (lf 8657838145) (lf 8657838145))) (node (node (lf 1466531) (lf 1135030262339436640) (lf 990902974870536260) (lf 1466531)) (node (lf 1646665) (lf 1080969471201902644) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 1004396186532397094) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 6936723446222775697420) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 9002758782482003574796) (lf 155653)) (node (lf 10773348921001831055364) (lf 138551552344184) (lf 120952453791812) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 1080973869248479284) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 91265841004582) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 109960827576454) (lf 3408249) (lf 6936804515414115024916) (lf 109960827576454)) (node (lf 11142328850567594852366) (lf 8855401004873196158992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 9298239982621621616704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896979) (lf 122608163520572) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161240211) (lf 123158389325848) (lf 1044925280483475492) (lf 14161240211)) (node (lf 135801968418983) (lf 113257751363608) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769369) (lf 860277697908342792) (lf 66526963769369) (lf 66526963769369)) (node (lf 68726792364093) (lf 1062964968028889170) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572181645) (lf 864793393975787578) (lf 1044932977064869938) (lf 121506572181645)) (node (lf 12953559227) (lf 113254932578344) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 1098955282677751820) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 8707610875103090622472) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335443) (lf 3293511) (lf 7748479264659274694668) (lf 1335443)) (node (lf 1035927981531652258) (lf 7379400270195359711248) (lf 8707854105766852788298) (lf 1035927981531652258)) (node (lf 128106595147913) (lf 138546787582004) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 891817740988891178) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946296333) (lf 3383707) (lf 990873288056700948) (lf 1946296333)) (node (lf 32439284441139) (lf 85769960259608) (lf 32439284441139) (lf 32439284441139)) (node (lf 794641) (lf 9298140907827865796680) (lf 794641) (lf 794641)) (node (lf 68727597867061) (lf 122608834625604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 1080953531236483100) (lf 7453286337776762372134) (lf 14429642899)) (node (lf 31339772715033) (lf 981870486713860124) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 909832137216704520) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224522429) (lf 1098999268176199772) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778263) (lf 1080969474624847936) (lf 1098979471933341752) (lf 778263)) (node (lf 1581247) (lf 1135012667535654952) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 909832138022010900) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 7453331357280361742344) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3342681) (lf 8117477196528920117260) (lf 11074084997)) (node (lf 32438747488267) (lf 900799095143563280) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053955576127045770) (lf 9298023806540972556346) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 1004413779524010034) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 864780748316999696) (lf 6936741473815424745508) (lf 5301985295)) (node (lf 31339638579237) (lf 117653515960344) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 8855446074954330406990) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 129757338239044) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 1044926379994939430) (lf 3959660571)) (node (lf 1515702) (lf 7379535384781250838556) (lf 1515702) (lf 1515702)) (node (lf 68725987057693) (lf 1004384090159480844) (lf 68725987057693) (lf 68725987057693)) (node (lf 909407) (lf 8117197971152999383048) (lf 909407) (lf 909407))) (node (node (lf 8191210140627507527822) (lf 109964249989192) (lf 9003074058645175894072) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 1080983764853276712) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 860290893927120932) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 1044909887320686600) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 738671708655091732) (lf 11208417415)) (node (lf 15906201741) (lf 864770301345923088) (lf 15906201741) (lf 15906201741)) (node (lf 893021) (lf 7896134310629814681664) (lf 893021) (lf 893021)) (node (lf 7584194665) (lf 101161445654584) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731940489) (lf 107214061027352) (lf 846766894463025188) (lf 9731940489)) (node (lf 64325524299813) (lf 981890277923356696) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116164807) (lf 1080983765390327898) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 1099000917913403462) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 123156241842228) (lf 6936804531906789441586) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 9298059818845317169180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 891817738975625228) (lf 778327) (lf 778327)) (node (lf 1827007) (lf 6936714436824497684488) (lf 1827007) (lf 1827007))) (node (node (lf 15100813457) (lf 117660831383638) (lf 8707854098070271393852) (lf 15100813457)) (node (lf 127007486189767) (lf 100063611633716) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577798375) (lf 990896932388569124) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 6936714439023520940044) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 8707664920497642422284) (lf 1106053)) (node (lf 1368103) (lf 819734300642705424) (lf 1044956066809086020) (lf 1368103)) (node (lf 48933166964745) (lf 1135020364117164084) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 1004418176765280294) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5033517067) (lf 3506553) (lf 8707691946493453205524) (lf 5033517067)) (node (lf 11745419407) (lf 8855419019271705673744) (lf 11745419407) (lf 11745419407)) (node (lf 925775) (lf 8265069196502723313736) (lf 925775) (lf 925775)) (node (lf 16577896691) (lf 1004413780195098684) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 138551552344088) (lf 8707854084876131860516) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 117655797940248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495359512) (lf 860280996443275272) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852675792889672121417788) (lf 120952655151192) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 1008908582051905594) (lf 9003074055346641010738) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 138546787024936) (lf 16980091067) (lf 16980091067)) (node (lf 843843) (lf 1004392886789505044) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 8560054936911655288840) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3195219) (lf 891789696731480076) (lf 872488965)) (node (lf 31338833174565) (lf 79168327188496) (lf 1044956066809086040) (lf 31338833174565)) (node (lf 127556839325832) (lf 8265006136212335362102) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846250187) (lf 1062972119015325738) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940491) (lf 3539327) (lf 9003074038853966594068) (lf 9731940491)) (node (lf 63225878470707) (lf 105557411561496) (lf 63225878470707) (lf 63225878470707)) (node (lf 7583899665) (lf 1080973869785677896) (lf 7583899665) (lf 7583899665)) (node (lf 13724936103172250566708) (lf 115455096930372) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 963870385950048390) (lf 10939170856) (lf 6936804525309719674918) (lf 963870385950048390)) (node (lf 35737953542169) (lf 1134992876326158364) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029675162) (lf 74773166751752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 1099005865245966440) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319055) (lf 1135012670153392192) (lf 8707773031077955321912) (lf 1319055)) (node (lf 1581121) (lf 1008916274136809512) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1044940126843371540) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 9002857859474782650376) (lf 3277077) (lf 3277077)))) (node (node (node (lf 738671712145571973) (lf 3539291) (lf 990868890010189836) (lf 738671712145571973)) (node (lf 10994736881380117200906) (lf 1080943082922737680) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 761931) (lf 8265069188806141919290) (lf 761931) (lf 761931)) (node (lf 7449731119) (lf 122607492595762) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 963859940119330832) (lf 801730898189238308) (lf 11745222795)) (node (lf 33538661834773) (lf 864791188308672536) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832787605) (lf 8265123247394833252438) (lf 14832787605) (lf 14832787605)) (node (lf 66528306077785) (lf 909835989198389318) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 1008901984982138926) (lf 1044926379995103270) (lf 10537361547)) (node (lf 33539064487979) (lf 9297996768450533867548) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 860278797688422412) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 6051198663690790535176) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 963883583041880142) (lf 990895278289092668) (lf 4362346525)) (node (lf 680003) (lf 123153356161064) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 122606552907812) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 8707908112678497615880) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 9002749779680795328532) (lf 22541666230281)) (node (lf 1548429) (lf 8265042144118633463824) (lf 1548429) (lf 1548429)) (node (lf 6241689613) (lf 927847084408291392) (lf 6241689613) (lf 6241689613)) (node (lf 16175194349) (lf 1004418177973239864) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 107214597963800) (lf 8560136017098110894116) (lf 1204243)) (node (lf 1499191) (lf 1135012667535654936) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 122606552866852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 1004423676739420234) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 8707691962986127622194) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 8855364982673246896156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1004418175020449804) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 8117306057544056471560) (lf 8658067553) (lf 8658067553))) (node (node (lf 303139) (lf 1080983768276009050) (lf 9003074060844199149628) (lf 303139)) (node (lf 127008023109831) (lf 963872580610506804) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 1044925280483532836) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 7748371178268217606156) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 828739303156154380) (lf 1597573)) (node (lf 30239724199943) (lf 981863889643962384) (lf 1099008059235991620) (lf 30239724199943)) (node (lf 4899512329) (lf 1008926169741606964) (lf 4899512329) (lf 4899512329)) (node (lf 131957033582792) (lf 1062954526560845862) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624254603) (lf 3375485) (lf 8560136008302017871892) (lf 13624254603)) (node (lf 1433745) (lf 1080943083460100112) (lf 1433745) (lf 1433745)) (node (lf 5302198289) (lf 8043744296414825070664) (lf 5302198289) (lf 5302198289)) (node (lf 16577880275) (lf 122608163684412) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931263069331460) (lf 819744752848519196) (lf 9003074047650059616292) (lf 10182836931263069331460)) (node (lf 1515577) (lf 123153356161048) (lf 1515577) (lf 1515577)) (node (lf 104575551798932480008470554) (lf 1004403881100640264) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245757) (lf 129755190755416) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615890572) (lf 107214866939962) (lf 8560136028093227171896) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 864793387331960872) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892581) (lf 1004400583371014164) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 6936804508817045258248) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 990868890010025996) (lf 1409392645)) (node (lf 57728185999399) (lf 963849490866176016) (lf 1099008059235991640) (lf 57728185999399)) (node (lf 6107553867) (lf 927841586850152502) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 1004403883919212594) (lf 8389533805) (lf 8389533805))) (node (node (lf 10537279629) (lf 107212047581200) (lf 6936723459416915230756) (lf 10537279629)) (node (lf 102816619585683) (lf 123151745089560) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470512453668972421186) (lf 8265105228598277226574) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 14965997636) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 109964249595944) (lf 8707691956389057855526) (lf 48932092846089)) (node (lf 66524279119897) (lf 900805692213329948) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321755) (lf 1044940126038065160) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513899808129212) (lf 5460866824533992112136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269903) (lf 981894680869027912) (lf 1044936275599753272) (lf 1269903)) (node (lf 11806492703664705601568) (lf 963883575726948392) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 1098983322371915796) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 990866690986770440) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 8707854071681992327180) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 819734305072136208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315480645) (lf 9298239979323086733370) (lf 7315480645) (lf 7315480645)) (node (lf 16040943823) (lf 1044940128856637490) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 1008913528579162128) (lf 9002812838871671652388) (lf 13892968591)) (node (lf 64324987412501) (lf 981884780365135896) (lf 64324987412501) (lf 64324987412501)) (node (lf 14765670548) (lf 8855446079352376918102) (lf 14765670548) (lf 14765670548)) (node (lf 66527500640313) (lf 122608834773062) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 107214061633582) (lf 9003074048749571244070) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 8855301932278463594524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 1004400582834143244) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 6936642379230459625480) (lf 2056431) (lf 2056431))) (node (node (lf 6509830169) (lf 113262784872526) (lf 7453376421863937851452) (lf 6509830169)) (node (lf 11953940559313576148996) (lf 138546787581992) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 909832139095752740) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 6567707499954620760076) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760533807327459983364) (lf 3539313) (lf 8707610881700160389140) (lf 79791760533807327459983364)) (node (lf 15906349221) (lf 7896134284241535614992) (lf 15906349221) (lf 15906349221)) (node (lf 7449731143) (lf 963875881427320896) (lf 7449731143) (lf 7449731143)) (node (lf 17248952557) (lf 1044940129259290680) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570453523) (lf 107215269134360) (lf 909817289648930852) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1008916274136809496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 105015977697340) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315707) (lf 1062960569982378058) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 981884785264377910) (lf 846774592386596914) (lf 103914386186389)) (node (lf 68723839311931) (lf 1008892086491807772) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 990868890211549196) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 6272640657369000624136) (lf 8658034753) (lf 8658034753))) (node (node (lf 1351843) (lf 1080987068958376032) (lf 1062958370958917700) (lf 1351843)) (node (lf 8486430125394151096454) (lf 900825483422728244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 1062972118612672548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309875) (lf 9002749775282748817420) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 9002839847275296391180) (lf 1597575)) (node (lf 100617059360903) (lf 1134986279256260624) (lf 9003074066341757288518) (lf 100617059360903)) (node (lf 7047159881) (lf 123153356161076) (lf 7047159881) (lf 7047159881)) (node (lf 7315742763) (lf 846770194809847850) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 3473789) (lf 1044916484390289428) (lf 13624369291)) (node (lf 1974465) (lf 864776894657298456) (lf 1974465) (lf 1974465)) (node (lf 794697) (lf 9298122893429356281928) (lf 794697) (lf 794697)) (node (lf 16309182643) (lf 1098983325056270396) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 963877533110681628) (lf 8560054953404329705510) (lf 1237015)) (node (lf 66524279136309) (lf 85765396955164) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 74773166587912) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 134155384815704) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 963875884313002048) (lf 101160975892536) (lf 778273)) (node (lf 532543) (lf 927847081589604392) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 105013293121556) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 8560117987306438590472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 7453376395475658784780) (lf 4630683653)) (node (lf 57727112224777) (lf 1134986279256391696) (lf 9003074085033454960744) (lf 57727112224777)) (node (lf 120410416439435) (lf 7379562422871689527354) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177957) (lf 97862910771250) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154239499) (lf 89619861766160) (lf 8117315080136474017828) (lf 3154239499)) (node (lf 1089971177395601554) (lf 963865983540641816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14698602707) (lf 8265123242996786741326) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 127550328922180) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107210760) (lf 131952334995496) (lf 8117414160427787976742) (lf 84628054252200188107210760)) (node (lf 66524279021593) (lf 1080949679992504348) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241869853) (lf 1098983321566609416) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 6936606350433440595976) (lf 1007735) (lf 1007735))) (node (node (lf 1564823) (lf 1080973869248479267) (lf 8707854095871248138296) (lf 1564823)) (node (lf 12953559201) (lf 1008923970718318632) (lf 12953559201) (lf 12953559201)) (node (lf 7047258149) (lf 860285396368900132) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 891787498916200456) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 6567779561946705330196) (lf 11208302727)) (node (lf 1941675) (lf 7896071233846752313360) (lf 1941675) (lf 1941675)) (node (lf 7315480589) (lf 8265042170506912530496) (lf 7315480589) (lf 7315480589)) (node (lf 16040714415) (lf 1099000916571226162) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 8117396144929766834212) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 1135009369000722456) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1135024762164019286) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 1062958376529264710) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 105564055535668) (lf 8560118005998136262698) (lf 8043618171440365453450)) (node (lf 138001394393267) (lf 8043681221830785957916) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520860) (lf 1004406080392364044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 6125057697579801018376) (lf 2023647) (lf 2023647))) (node (node (lf 10805813393) (lf 1080981569252753494) (lf 8560235109484052758588) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 8265123225404600696878) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 945846088077295652) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 9002677717688710758412) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110510650499205) (lf 3309941) (lf 801722103438393364) (lf 110510650499205)) (node (lf 1433647) (lf 927820696129224720) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 8855446067257749012544) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 1098983324787834936) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 117658683621400) (lf 1098968476817063972) (lf 14161191059)) (node (lf 135802102669491) (lf 963883575726948376) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106505241) (lf 129755190755423) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 115461539430482) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 1080971125167358006) (lf 9002857882564526833714) (lf 103914654638229)) (node (lf 35738221977629) (lf 100059182432296) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564941984) (lf 1044957718492545036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 747672309497905160) (lf 17249050865) (lf 17249050865))) (node (node (lf 1351717) (lf 1135030264486920288) (lf 1044946171204288580) (lf 1351717)) (node (lf 4899528773) (lf 105561169854516) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 1004400584578973734) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408183) (lf 747674508521160716) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 6936741460621285212172) (lf 286725)) (node (lf 88255274414891845003001860) (lf 702640708586242064) (lf 127550328864836) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 1135017065582231604) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 122606687125542) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 109960827576452) (lf 3424633) (lf 828743699860488212) (lf 109960827576452)) (node (lf 11142328850567594819598) (lf 963849493148254224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 1135012667536113728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 891817742196850748) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161436819) (lf 131952334995480) (lf 1062939679261392932) (lf 14161436819)) (node (lf 135801968418967) (lf 981902372551442456) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426767385) (lf 738665112055087112) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852675792889672658419804) (lf 1062972121699680338) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730837) (lf 900827140340645946) (lf 1098976173398622258) (lf 121508719730837)) (node (lf 106115557187741) (lf 123151745187880) (lf 106115557187741) (lf 106115557187741)) (node (lf 827427) (lf 1099000914021089292) (lf 827427) (lf 827427)) (node (lf 17248821441) (lf 9002758780282980319240) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3342663) (lf 8117414146134136815628) (lf 1597587)) (node (lf 1035923583015338118) (lf 7600761199080276983824) (lf 8707908148962381332554) (lf 1035923583015338118)) (node (lf 15570903238) (lf 7379562420672666271798) (lf 15570903238) (lf 15570903238)) (node (lf 15906726059) (lf 1004411579963850794) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946263557) (lf 3441023) (lf 1098959680724205588) (lf 1946263557)) (node (lf 32439150206995) (lf 1134992876326060056) (lf 32439150206995) (lf 32439150206995)) (node (lf 925713) (lf 8855446071655795523656) (lf 925713) (lf 925713)) (node (lf 13724936103172250681444) (lf 111057050353732) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 107212853674012) (lf 801731999043043366) (lf 12282159239)) (node (lf 66524279136297) (lf 1008892084880736284) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 909801897895477256) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527069) (lf 1062977068226936936) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614215221262) (lf 1080971125838446656) (lf 891813887195267128) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 927851479636181032) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1004413777510744084) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 846751502642413576) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 8707773006888699510796) (lf 10000375941)) (node (lf 58827831894059) (lf 927820693310439440) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173196812426) (lf 8265042167208377647162) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 945860937054306354) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 8560054952304818077732) (lf 9731956875)) (node (lf 31339638579221) (lf 123151745187864) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 1008919574282502222) (lf 133605361377491) (lf 133605361377491)) (node (lf 1112522164304265398) (lf 134153237332036) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6107144219) (lf 864786796906020910) (lf 1062940778772856870) (lf 6107144219)) (node (lf 12886417590) (lf 8264979100320919928860) (lf 12886417590) (lf 12886417590)) (node (lf 8389369885) (lf 860277698176778252) (lf 8389369885) (lf 8389369885)) (node (lf 115457138689183988937637950) (lf 8559919828922833928200) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1318945) (lf 1135017068199903304) (lf 891816085010546748) (lf 1318945)) (node (lf 565315) (lf 119854821228584) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1004406082002976804) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 1062924286098604040) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 8117306064141126238228) (lf 13355901063)) (node (lf 1548453) (lf 9298023783451228373008) (lf 1548453) (lf 1548453)) (node (lf 761869) (lf 8043708263219759530048) (lf 761869) (lf 761869)) (node (lf 8657969257) (lf 122607895085112) (lf 8657969257) (lf 8657969257))) (node (node (lf 10805715085) (lf 10939170840) (lf 7453331372673524531236) (lf 10805715085)) (node (lf 64325524299797) (lf 1008911876090232856) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 1080987063925211232) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 111063492919370) (lf 8255332443) (lf 8255332443))) (node (node (lf 85835946946058649289785356) (lf 123158389325876) (lf 828760192534904882) (lf 85835946946058649289785356)) (node (lf 9224227824150620029098) (lf 7896134290838605381660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1004411577950584844) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 738665110243147784) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15101075617) (lf 1135024766928781398) (lf 9003002003250161090620) (lf 15101075617)) (node (lf 113812943986823) (lf 1135007169977434164) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 990882084351082532) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 738667309266403340) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 9002812825677532119052) (lf 1138821)) (node (lf 30239724216359) (lf 864770297587499024) (lf 1062970465587003460) (lf 30239724216359)) (node (lf 57729259986953) (lf 981902372551442484) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582820) (lf 122606687289382) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9597722763) (lf 3539321) (lf 9002839851673342902292) (lf 9597722763)) (node (lf 16040452263) (lf 8855446040869469945872) (lf 16040452263) (lf 16040452263)) (node (lf 647185) (lf 8855365006862502707272) (lf 647185) (lf 647185)) (node (lf 16846332147) (lf 945859282216828988) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182728842672787832836) (lf 89620666974236) (lf 9003001990056021557284) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 1135024762163740696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987383320) (lf 860285394489851912) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 114852675792886373586534460) (lf 122610311200856) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939732) (lf 1008913531397734458) (lf 846777889579302968) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 900819985864507432) (lf 139100906021021) (lf 139100906021021)) (node (lf 843811) (lf 1004393986301149204) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 6789203534629336137736) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 909804095509397516) (lf 1409359877)) (node (lf 22542605918217) (lf 864770297587630096) (lf 1062970465587003480) (lf 22542605918217)) (node (lf 127556839325832) (lf 864791192066850870) (lf 127556839325832) (lf 127556839325832)) (node (lf 15772246187) (lf 1098983323848310826) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246859) (lf 105564055560256) (lf 6272640672762163413028) (lf 10537246859)) (node (lf 92484965266054652776169490) (lf 109955994943512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7584096273) (lf 9298239987019668127816) (lf 7584096273) (lf 7584096273)) (node (lf 16980549875) (lf 122609640030276) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759285257) (lf 100066497314856) (lf 828753595465138214) (lf 31337759285257)) (node (lf 66524816023605) (lf 819740897712701468) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 122604674023432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 1099008064269221996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564833) (lf 963880277192015907) (lf 945857082723811384) (lf 1564833)) (node (lf 11806208975238779568160) (lf 1080973869248479272) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 1062954525352886292) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 891787497708224520) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1044912086343942156) (lf 1105927)) (node (lf 12550791339) (lf 79172890689552) (lf 12550791339) (lf 12550791339)) (node (lf 893003) (lf 8265105217603160948794) (lf 893003) (lf 893003)) (node (lf 16175194347) (lf 990896933328093234) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 963877532305375248) (lf 7453286336677250744356) (lf 13892706443)) (node (lf 64325524299827) (lf 900819985864507416) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443400341) (lf 8855419057754612645974) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 1004413780866187334) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 1008913530592428078) (lf 8560280133385698639910) (lf 12550643867)) (node (lf 32439015923739) (lf 7379562406379015110684) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 1004393985764278284) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 6124985639985762959368) (lf 2105567) (lf 2105567))) (node (node (lf 6509830173) (lf 1008919577168183374) (lf 1044938474622844988) (lf 6509830173)) (node (lf 1630403) (lf 1135030259721961512) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 891817740586237988) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 9003056017858387312648) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 6567788569145960087572) (lf 40133852274697)) (node (lf 1941693) (lf 8855337954478412857360) (lf 1941693) (lf 1941693)) (node (lf 7315431437) (lf 8043744292016778559552) (lf 7315431437) (lf 7315431437)) (node (lf 16175194345) (lf 105015709204536) (lf 16175194345) (lf 16175194345))) (node (node (lf 1543675923) (lf 102265520603160) (lf 8707709969688055742500) (lf 1543675923)) (node (lf 31339772796967) (lf 927851479636181016) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 105014367084580) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 1044946177043005514) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 9002839868166017318962) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 8043744272225569259548) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 105012756414476) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 8560027915313891016712) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 119859854639194) (lf 909835981346619460) (lf 319523)) (node (lf 118211393151111) (lf 1008908577555300404) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 1062939679261188132) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 738667310608580620) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 8117396131735627300876) (lf 1138823)) (node (lf 56628540203047) (lf 1008885487810838544) (lf 8707773038774536716358) (lf 56628540203047)) (node (lf 57730333745221) (lf 1080983764853276724) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033566408) (lf 1062940778773078054) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11476787339) (lf 3391869) (lf 8707709960891962720276) (lf 11476787339)) (node (lf 1974447) (lf 9298239956233342550032) (lf 1974447) (lf 1974447)) (node (lf 7584096335) (lf 8265105225299742343240) (lf 7584096335) (lf 7584096335)) (node (lf 16577880243) (lf 990895278490615868) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 837759151358033948) (lf 6936741474914936373286) (lf 10537312403)) (node (lf 35737953558581) (lf 1135030259721961496) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961242) (lf 860290892048072712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 129749620613208) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270363) (lf 1135009371618508858) (lf 8707709980683172020280) (lf 270363)) (node (lf 16980091037) (lf 1008908577555300392) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1004403881905946644) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 828737102790721544) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 1044912086343778316) (lf 2483134469)) (node (lf 57727112241161) (lf 1008885487810969616) (lf 8707908158857985982556) (lf 57727112241161)) (node (lf 6107521035) (lf 8265105215404137693238) (lf 6107521035) (lf 6107521035)) (node (lf 13429788193594314408036) (lf 860290894866645042) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 734172510832263184) (lf 747687702660694052) (lf 10537246853)) (node (lf 133603213631667) (lf 131948911853592) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470404365078690807826) (lf 8855401038958056620110) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 120952655151172) (lf 8121147479) (lf 8121147479))) (node (node (lf 84626873552489231146975240) (lf 117658683621416) (lf 9002839861568947552294) (lf 84626873552489231146975240)) (node (lf 35737953443865) (lf 927827290380206108) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057755) (lf 1062954524547579912) (lf 68725987057755) (lf 68725987057755)) (node (lf 9335178535360133824700) (lf 6051162634893771505672) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564827) (lf 981894683016511560) (lf 1062950674377670712) (lf 1564827)) (node (lf 11806492703664705568800) (lf 1008919572671741992) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 1099000914557960212) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 1044909887320522760) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 8707908114877520871436) (lf 4765048839)) (node (lf 1400997) (lf 7379535378184181071888) (lf 1400997) (lf 1400997)) (node (lf 5033730061) (lf 1135009369001230394) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 1062954527366152242) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 1080953530431176720) (lf 6936804524210208047140) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 1008906378532012056) (lf 33538930286629) (lf 33538930286629)) (node (lf 16376283284) (lf 1008923972329013334) (lf 16376283284) (lf 16376283284)) (node (lf 113643749955258445950943288) (lf 1004423676470984774) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 1135002774548742190) (lf 6936777505910978658346) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 864776898415689756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101304989) (lf 860288693293219852) (lf 15101304989) (lf 15101304989)) (node (lf 2056415) (lf 666607516205088776) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 981902379597906006) (lf 7748542341442337062972) (lf 4362346513)) (node (lf 1630279) (lf 837765192095268910) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611172) (lf 909817291058266148) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3309861) (lf 6789068428839538032652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3178869) (lf 6789203541226405904404) (lf 79791760605864921497911300)) (node (lf 15906152589) (lf 8043708236831480463376) (lf 15906152589) (lf 15906152589)) (node (lf 131405532717255) (lf 9298122889031309770816) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 1062954527768805432) (lf 17248952553) (lf 17248952553))) (node (node (lf 10134659219) (lf 109955994902552) (lf 90165859614756) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1080973869248479256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 12818571332) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 1062972121162809418) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 1008906383028650038) (lf 8117414167024857743410) (lf 121506572230805)) (node (lf 33539064504349) (lf 9298167905236374257692) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474209) (lf 1004423672578670604) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657969249) (lf 6567788562548890320904) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368227) (lf 123156242038880) (lf 945866977925742660) (lf 1368227)) (node (lf 8486466154191170060422) (lf 927847081589604404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1098983323445657636) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 6272640659568023879692) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 846753700323491852) (lf 1204363)) (node (lf 127005875364007) (lf 702640709391581200) (lf 8707809069770579001418) (lf 127005875364007)) (node (lf 5973286921) (lf 1135030259721961524) (lf 5973286921) (lf 5973286921)) (node (lf 7181262891) (lf 1004406082405629994) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3506557) (lf 1098959680724041748) (lf 13624500363)) (node (lf 1974417) (lf 900805692213133336) (lf 1974417) (lf 1974417)) (node (lf 925769) (lf 8265123239698251857992) (lf 925769) (lf 925769)) (node (lf 9224480056519836713138) (lf 1099000917242314812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 981874339434151964) (lf 8707628905994274553894) (lf 3691192343)) (node (lf 35737953558569) (lf 837755296490520604) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 122604673859592) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 1044956066809110620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221207) (lf 981890282822516800) (lf 990893079265837112) (lf 221207)) (node (lf 516155) (lf 1008911876090232872) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 81370236354580) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 8707691939896383438856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3211609) (lf 8707754992490189996044) (lf 4630814725)) (node (lf 57728185999369) (lf 8264925050528321617936) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314768011) (lf 8265006138411358617658) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980517101) (lf 122607492431922) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301723147) (lf 819744752043212816) (lf 8560036937906308562980) (lf 5301723147)) (node (lf 1089973376418857106) (lf 100059182432280) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16309215443) (lf 8855419053356566134862) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 127558314950724) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107194376) (lf 138549404860456) (lf 8560136018197622521894) (lf 84628054252200188107194376)) (node (lf 12886417590) (lf 85769960456220) (lf 12886417590) (lf 12886417590)) (node (lf 68725718605853) (lf 1099000913752653832) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 630578719186059272) (lf 1007727) (lf 1007727))) (node (node (lf 1826967) (lf 1080973872671359048) (lf 9003002001051137835064) (lf 1826967)) (node (lf 17248559293) (lf 117655797940264) (lf 17248559293) (lf 17248559293)) (node (lf 7852630117) (lf 1004400584444756004) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 8560181037701221892104) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 6789140490831622602772) (lf 13355786375)) (node (lf 12684976293) (lf 8043645186436697161744) (lf 12684976293) (lf 12684976293)) (node (lf 761925) (lf 8855337980866691924032) (lf 761925) (lf 761925)) (node (lf 8855513644349823500462) (lf 860290895269298232) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956877) (lf 107212852920344) (lf 8560118002699601379364) (lf 9731956877)) (node (lf 64325255864357) (lf 900825483422728216) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 8855446081551400173658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615731) (lf 1062958370959122502) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 107215269134388) (lf 8117414162626811232298) (lf 1286173)) (node (lf 102816351084699) (lf 8265042150715703230492) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 105012756250636) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 6272631650169745866760) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 1080981571400237142) (lf 1044938474623008828) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 8855446057362144362542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1004418176631062564) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 6125057699778824273932) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79174032212100) (lf 3342709) (lf 8560090972305744085012) (lf 79174032212100)) (node (lf 25841409253391) (lf 9298086833846011674640) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 1008911877701107776) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 1099000916973879352) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 117660831105048) (lf 891802892078989348) (lf 12013723795)) (node (lf 101717107859607) (lf 981897974504865816) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 134153237332063) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366109) (lf 122609640079442) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 100066497855542) (lf 1098976173398458418) (lf 121506840682645)) (node (lf 68723839311925) (lf 102258474123304) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564941984) (lf 1062926485121916940) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 747672310840082440) (lf 17249050849) (lf 17249050849))) (node (node (lf 29139809902597) (lf 131952335061104) (lf 1062960569982206020) (lf 29139809902597)) (node (lf 48933166964805) (lf 1135012667535654964) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 1004403883113906214) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 7453232280287582666764) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 6789203536828359393292) (lf 155655)) (node (lf 10773348927598900822020) (lf 79167521751056) (lf 129749620555844) (lf 10773348927598900822020)) (node (lf 4899528713) (lf 1008919572671742004) (lf 4899528713) (lf 4899528713)) (node (lf 132506789404873) (lf 1004411579695415334) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 3449251) (lf 828743701202665492) (lf 1138699)) (node (lf 11745452199) (lf 9298122862643030704144) (lf 11745452199) (lf 11745452199)) (node (lf 647241) (lf 7896134315027861192776) (lf 647241) (lf 647241)) (node (lf 8255332403) (lf 1004411581171810364) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 10939727896) (lf 1098968476817227812) (lf 1220629)) (node (lf 135801968320663) (lf 1008923970718318616) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900407449987498056) (lf 1004392885984198664) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 114852675792889672658419772) (lf 1099000918718709842) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730829) (lf 963872585778118714) (lf 9003001997752602951730) (lf 121508719730829)) (node (lf 139101174472891) (lf 131948911951912) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 860277698713649172) (lf 876647) (lf 876647)) (node (lf 1157563658807279808) (lf 6789167505832317108232) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 8560136003903971360780) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 7895909104260166680592) (lf 9003074068540780544074) (lf 1035927981061849222)) (node (lf 13490503816) (lf 7600923349557583544374) (lf 13490503816) (lf 13490503816)) (node (lf 16040943819) (lf 105014769680426) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3473791) (lf 8707908119275567382548) (lf 9887580933094851559428)) (node (lf 63225878454323) (lf 3489988632) (lf 63225878454323) (lf 63225878454323)) (node (lf 7584096329) (lf 1008916275747618888) (lf 7584096329) (lf 7584096329)) (node (lf 13724918087124272316468) (lf 122609103093828) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642887) (lf 1134996726765027356) (lf 8560090982201348735014) (lf 14429642887)) (node (lf 66524279136281) (lf 1080949679992406044) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 945860934235734024) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527037) (lf 1062977062656868447) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319067) (lf 105564055994432) (lf 8707755016679445807160) (lf 1319067)) (node (lf 1564855) (lf 963880277192015912) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1004418175557320724) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 8560136001704948105224) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 9002920912068589207564) (lf 11074117765)) (node (lf 10994736881380318601250) (lf 963849490866274320) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8634058124478159274122) (lf 8855337977568157040698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 1004418177570586674) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956871) (lf 900827137522073616) (lf 6789203550022498926628) (lf 9731956871)) (node (lf 64325255864371) (lf 131948911951896) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056095482002) (lf 9298167932724164952142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393817) (lf 134148203995204) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6107389979) (lf 963865988708352046) (lf 1098969576328691750) (lf 6107389979)) (node (lf 1573049) (lf 8855274910680699322396) (lf 1573049) (lf 1573049)) (node (lf 15101305051) (lf 738667311078342668) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 8707493781512778776584) (lf 2105595) (lf 2105595))) (node (node (lf 2214830105) (lf 1135017070347386952) (lf 909830483788464188) (lf 2214830105)) (node (lf 581699) (lf 1135026961187029032) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 105014366863396) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 8560280116893024223240) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 8560027921910960783380) (lf 13356032135)) (node (lf 1351821) (lf 7600959357463881646096) (lf 1351821) (lf 1351821)) (node (lf 892941) (lf 8265069192104676802624) (lf 892941) (lf 892941)) (node (lf 13577380161132323242088) (lf 1004411580903374904) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715081) (lf 13086654488) (lf 846766895805202468) (lf 10805715081)) (node (lf 64324987297813) (lf 1080969471201902616) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 9298240000213807661152) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 122609103208522) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127537679366701088780) (lf 131952334995508) (lf 828760193877082162) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 8043708243428550230044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 1004413776973873164) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 7305649318299359805448) (lf 8658067577) (lf 8658067577))) (node (node (lf 1008911880453062800) (lf 1008926174237950042) (lf 8707908141265799938108) (lf 1008911880453062800)) (node (lf 127008023060679) (lf 864793387331960884) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1004423674189283364) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 7305649320498383061004) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 828739301813977100) (lf 1204357)) (node (lf 25841275035655) (lf 927820693310210064) (lf 1062977062656868420) (lf 25841275035655)) (node (lf 5973286981) (lf 1008923970718318644) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461640) (lf 1004423674323501094) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3187075) (lf 846758098370002964) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 1008885489422041104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510207049) (lf 927851482454802504) (lf 6510207049) (lf 6510207049)) (node (lf 16443662547) (lf 1004418178241675324) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836929063844724740) (lf 783715955829489692) (lf 8707908128071660404772) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 1008926169741606936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1004400582565707784) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 127556167467096) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615939724) (lf 1080966176089964602) (lf 846777890921480248) (lf 8117414157133615939724)) (node (lf 12953559197) (lf 1008906378532012072) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 860280997248581652) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 8560090965708674318344) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3293523) (lf 945832893065232396) (lf 2483101701)) (node (lf 57727112241189) (lf 900799095143464976) (lf 1098999263142838360) (lf 57727112241189)) (node (lf 15570903176) (lf 8043708257722201391158) (lf 15570903176) (lf 15570903176)) (node (lf 9224444023324234301610) (lf 1099000916034355242) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720901) (lf 123156241842243) (lf 6567788577942053109796) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 113254932480024) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473472877395984) (lf 1135017065582624840) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16980549861) (lf 12818513988) (lf 16980549861) (lf 16980549861))) (node (node (lf 48929945329673) (lf 102265520603176) (lf 828753596807315494) (lf 48929945329673)) (node (lf 31339638497305) (lf 837755296490618908) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956382669815962) (lf 990896930509520904) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 1099008059235991647) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826977) (lf 963880282359513160) (lf 8707809059874974351416) (lf 1826977)) (node (lf 11806492703664705601592) (lf 109959216431144) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1597603) (lf 1062930883168428052) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 909801896486141960) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1062926485121859596) (lf 2617319431)) (node (lf 11745452171) (lf 1134986279256490000) (lf 11745452171) (lf 11745452171)) (node (lf 614413) (lf 9298140900131284402234) (lf 614413) (lf 614413)) (node (lf 16175194343) (lf 990889780932476978) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 981874338628845584) (lf 801730899531415588) (lf 11745222791)) (node (lf 29140480991253) (lf 927841584031383576) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482261) (lf 981902374564741206) (lf 16443482261) (lf 16443482261)) (node (lf 66528305946681) (lf 1004418178912763974) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 1080959579020197934) (lf 8707908129171172032550) (lf 14698127515)) (node (lf 67623924949035) (lf 8043645193033766928412) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 1004396184787566604) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 6567707497755597504520) (lf 2105535) (lf 2105535))) (node (node (lf 2214797329) (lf 1008919579315667022) (lf 1062952873400762428) (lf 2214797329)) (node (lf 1663171) (lf 131949449314344) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 891802892548751396) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9003074032256896827400) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 747678906567671828) (lf 40134926016521)) (node (lf 1941645) (lf 900799098364952592) (lf 1941645) (lf 1941645)) (node (lf 7315628045) (lf 8265105220901695832128) (lf 7315628045) (lf 7315628045)) (node (lf 141303419347177) (lf 122607895248952) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422724115) (lf 107214866432024) (lf 9002857874867945439268) (lf 3422724115)) (node (lf 65424633258023) (lf 963880277192015896) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 122606687084582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 1044946171204460618) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 878307492667850806) (lf 846774591044419634) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 8265105201110486532124) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 76972190007308) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 8707601867903835865096) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 1135026963804553306) (lf 108857557303364) (lf 352291)) (node (lf 8486466157489772093634) (lf 1080966172666970164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 1062954526426628132) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 8560027917512914272268) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 8560117989505461846028) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1080943082922508304) (lf 1044943972181147718) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 119854821228596) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 1062972118746890278) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3416479) (lf 9002857866071852417044) (lf 13624270987)) (node (lf 12953444497) (lf 85765396856856) (lf 12953444497) (lf 12953444497)) (node (lf 6510206993) (lf 8855401035659521736776) (lf 6510206993) (lf 6510206993)) (node (lf 16846315731) (lf 1044940129527726140) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 864780749122306076) (lf 765703200681836582) (lf 10537312389)) (node (lf 31339772813353) (lf 131949449314328) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 1004406080123928584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 129757338239064) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270359) (lf 927847087293972544) (lf 9002857885863061717048) (lf 270359)) (node (lf 1135012671898730652) (lf 1135009369000722472) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 860290892853379092) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 828737104132898824) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 1062926485121695756) (lf 4630618117)) (node (lf 31338833158153) (lf 1080943082922639376) (lf 9003056064037875679324) (lf 31338833158153)) (node (lf 50033081278475) (lf 8265123229802647207990) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177963) (lf 1004406082942500914) (lf 16175177963) (lf 16175177963))) (node (node (lf 702640716170477700) (lf 89619861667856) (lf 7453232293481722200100) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 8053391384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12470512451469747699730) (lf 963883578008715342) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 122610311200836) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210772) (lf 119857706909736) (lf 846767993974652966) (lf 84628054252200188107210772)) (node (lf 66524816023593) (lf 981870486713958428) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 1062924286098661384) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872510601273245884) (lf 6124949611188743929864) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826971) (lf 1008916278633300040) (lf 1098979471933505592) (lf 1826971)) (node (lf 12953559225) (lf 1080977167783411752) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 1004393987374891044) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 1062924286098440200) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9003074034455920082956) (lf 9597689991)) (node (lf 1548459) (lf 7379562399781945344016) (lf 1548459) (lf 1548459)) (node (lf 7315628107) (lf 7600959383852160712768) (lf 7315628107) (lf 7315628107)) (node (lf 16040911055) (lf 1062972119552196658) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 89619862323216) (lf 828752495953510436) (lf 1187857)) (node (lf 33538930286613) (lf 100063611633688) (lf 33538930286613) (lf 33538930286613)) (node (lf 16376365204) (lf 9298167937122211463254) (lf 16376365204) (lf 16376365204)) (node (lf 113643749955258445950812216) (lf 1044943978019749958) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 100066497314868) (lf 9002812842170206535722) (lf 14698111115)) (node (lf 103916399648939) (lf 9298023790048298139676) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 1004403881369075724) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 8559955857719852957704) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 1008923975214694486) (lf 8117477222917199183932) (lf 6509830161)) (node (lf 47834057990151) (lf 864786790262145070) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 1004413778584485924) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 6936642381429482881036) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869319544422404) (lf 3195253) (lf 6936777493816350752788) (lf 79791760605869319544422404)) (node (lf 15906349197) (lf 8265069165716397735952) (lf 15906349197) (lf 15906349197)) (node (lf 113813078204559) (lf 8265123235300205346880) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 1062950674377728056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403094675) (lf 109964249595928) (lf 1044925280483311652) (lf 10403094675)) (node (lf 101717107957927) (lf 109959216431128) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 122609640030271) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250171) (lf 1098989372571549770) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 1008913531129298998) (lf 8560136024794692288562) (lf 121506572230797)) (node (lf 68723570860085) (lf 9298239962830412316700) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668572) (lf 1044940126306500620) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657969217) (lf 6789149491433807593480) (lf 8657969217) (lf 8657969217))) (node (node (lf 1400995) (lf 123158389522528) (lf 111056580591684) (lf 1400995)) (node (lf 8486466157489704943750) (lf 1008911876090232884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 1099000915631702052) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 6789149493632830849036) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 7305757406889440149516) (lf 1335435)) (node (lf 127005875298439) (lf 702640710196887568) (lf 1062960569982320714) (lf 127005875298439)) (node (lf 7047028745) (lf 131949449314356) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 105014769516586) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3539325) (lf 909808494495481876) (lf 1155085)) (node (lf 131954281660560) (lf 963856087935844376) (lf 131954281660560) (lf 131954281660560)) (node (lf 598033) (lf 8855419050058031251528) (lf 598033) (lf 598033)) (node (lf 2007157) (lf 108864469516356) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1008895937198424092) (lf 6936777503711955402790) (lf 5838675991)) (node (lf 35737953558553) (lf 864776894657396764) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 891817738707189768) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 1062970465587028060) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221199) (lf 1008911880586788928) (lf 1044936275599589432) (lf 221199)) (node (lf 516151) (lf 1080969471201902632) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 122605479165972) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 9002839845076273135624) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 7748542315054057996300) (lf 9463472261)) (node (lf 10920940896786378440712) (lf 8855220860888101011472) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1053962173398212802) (lf 8855301948771138011194) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980484325) (lf 891817741525762098) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239495) (lf 878301992559493136) (lf 8707610890496253411364) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 105557411659800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134419) (lf 981897976518230094) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 129755190755396) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 95668450787374) (lf 8707709970787567370278) (lf 1269787)) (node (lf 12886417590) (lf 1134992876326256668) (lf 12886417590) (lf 12886417590)) (node (lf 8389402717) (lf 860268902083624972) (lf 8389402717) (lf 8389402717)) (node (lf 1007711) (lf 7453115184498247565320) (lf 1007711) (lf 1007711))) (node (node (lf 1564815) (lf 1080973869248479299) (lf 8707908139066776682552) (lf 1564815)) (node (lf 12953526433) (lf 1135024762163740712) (lf 12953526433) (lf 12953526433)) (node (lf 7315693637) (lf 860288694903832612) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 909801897425715208) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3539303) (lf 6936714443421567451156) (lf 11208351879)) (node (lf 11476967565) (lf 8265006115321614434320) (lf 11476967565) (lf 11476967565)) (node (lf 892997) (lf 900825486644019264) (lf 892997) (lf 892997)) (node (lf 1974385) (lf 1004406083345154104) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 10939072536) (lf 8707691955289546227748) (lf 9731956873)) (node (lf 64325255864341) (lf 927847081589604376) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 1008926171352268890) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615723) (lf 1062972120894373958) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537050976269) (lf 109964249595956) (lf 8560136020396645777450) (lf 33537050976269)) (node (lf 138001260109995) (lf 8855337961075482624028) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 76972189843468) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 6567779555349635563528) (lf 1958111) (lf 1958111))) (node (node (lf 15100813469) (lf 117655797940259) (lf 1098981670956761148) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 837769590141796404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118569510) (lf 105014367027236) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244331) (lf 6567779557548658819084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900799099506311300) (lf 3252619) (lf 8707664924895688933396) (lf 900799099506311300)) (node (lf 61026049810471) (lf 8043744265628499492880) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 9298167925027583557696) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 105015977476156) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 119859854393368) (lf 909817290588504100) (lf 14161207443)) (node (lf 135802102669479) (lf 1008919572671741976) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 1004379691844468744) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329366077) (lf 1044950575089516626) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682637) (lf 107214598504502) (lf 9002902918560800620594) (lf 121506840682637)) (node (lf 68723839311901) (lf 105557411659816) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668512) (lf 1062972117002059788) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050817) (lf 8117315064743311228936) (lf 17249050817) (lf 17249050817))) (node (node (lf 55528894308389) (lf 131954482544752) (lf 1098989367538040900) (lf 55528894308389)) (node (lf 57729259987013) (lf 963880277192015924) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 1004406082137194534) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506487) (lf 8560036924712169029644) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p29549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc1e14acd959a0c7456e52fb90ca1e6e426879aa5f307d42f3822286d30e941b452f7874a1bbc1b452f5829a063a979c7670d461c22978c5b90c09195632c86550b614bbe26c850aa5db07bc044824a8aff1e042bf52eba5d6481420691eea5d710642009216a5d3141464a52e589fa13dc27d8ca6a5c74b8c972903308a6414a972d2e325ca114481b52e7883216e41e952e588ae4b8e822904308d240b2970c46508c2113c8fc4be3862a4b849718be106722f8a971c31f064e2fea970c31515922af41908abea5bf116422a920c811707bc045824aa5bb1a3c2694819909a206296dc5d30d611eb642687aca5b319d43368764a5af206c3d7c8050f5d4b56234846b1e8d30b62f88c2ca5a71d4c3aa83e108f912062b380c909014b461d1878503ca0f0a967c77f0e654b363b683b08e6f02cc056873700be009a965c5bd005e080a964c3cd0ada15ac1fb52c78f0a4b02962c08b04911fb644787eca58707cc0248208a583159c0f2857ea57f032407452bda57a08dc11890b4a57b44b411690d6a577041426342f3873e0bca95cc78b10294a3e1cd928e844b07d4033828d04494ade17b8c2ca56b024c22052b3829e052c22052b1900e1f9645187e4a55f06b40df80e88f77225c3dd52ad8dd61ba42d852ab8c4e1972954c1f504494a9e0498442985b07d461652a58c56110c21f801f0de216c2951c3a304da0f0a950c5cb0c194a7e37685510e654a760a28516a53719141068284a47f15b4069923ea533024c22252978de2130429552958c5616c2948c80d10a72154429528f83b20ed2940c5670aaa15ea8d6c569074a1be43b241938d36041415d41918322069c0c951a985a603bc08851a58b7608123eec5dd00aa0f7a3cbc22d24961e4e03a87cf0f1722443cb4005800a46cc8cd85c908be46d2002c0051f2e466c20c87dd0f1646a41e485b3234a1f543c9881907a546960028f97234a436411d87dd0b66492a8d2c0051f2e1f743c591a90ba246d4229919a8fbb00c48cd478b8f160f148cd47b18ef61cb23c5c78b23351e3641988a30f611e2e3c5845d23611e2e94891b70fba00147cb8419234a20543c6879710261e2c414928f0a1e146494091ad210e19fc25c800708c2117c80991b5008a060c05b85d101ae436411d8074a51f1f742cc8595088946962d983d28fbb00147cb85b30126404c015919b078a10641e980051f2e024c809802b0b6620643c987d50fba46d42e890d922b308ec92547dd81261f662339012800b00148da8201840209bc809420188c2466a002c005251e466a002d291236e001410090d90fba1f648cd486983d600d410347dd8b36166417382d1210e459c02080f9004d1f663ec87d50f26206410090d9007a0f142d9841107a51f6610090d9007a07ac2d98206840707ac17182068403001494891b70b3616642e88043236a009c33180eb23360f142e891b50b6616642ca846d202609c412f918f22b21bfc30d863510d21e2c414845308d246a48d884450a1e14648d6867f097100161018201236a00148c787d9233600dc13890128fb3080c86c8035202608048da800504d6463a100c5d1252d001694a9159040601748d285d900b644bc0268017000a43648cd803704ce404a002c61b000207b494891b70b66166c2cb822f05c608043e6878b0fb21f743f68219049600141758349057e459a94ac203252a4a5e86c803d23354a56101919b006e097c8094203a52a466c10190d90ba246d4133846d202521ae43f886a8407016c89781ed0b6608bc101529580ba46948cd87d50f2620641e385b307fe0f4a949c6ff0d514a462e7928da51a46d2947c45308da46a40499012a51b117c8cd528b8d8604a41865289882246ca943c03703de171c10146698cde19a43b252858b8a0b9c10352838d8604a427652818a1e14648d683cb0cfe03c425c527f822249f63e987ab90da1eaa3e2c1a5108e225c3e2527b823e1ad409d86d924f31ed442a888a810b1bb42954083810a002c04152778ace15fa938c3cf24e149d62f382fd00c6089a939d26d023149c6316809d088549be37b8364a4db03dc07a81c28d8b139c362523f8cb6120239bc17102f202b40e180f5247d1cd639a87470e6d48fe0fa80b7004e05c40bc923ea4b707e492d52638ada1202411c84d104520763c5881c800b001400182cd24c549ae40e888f10c149a61379104a4cf223c3ee482d876e0d1a3c7c78f105949962ec83dc90c71e34431526386961a0415847f18f1e1fc240fc78d103d1fbe44787d88fbf1fbc43f87de8f4721c43d152618246049c013525f824a0484013525d8dda053c2954c2d80ce089a1d9c39b07652b2e07c82ba862b0c54616833306362b2a616c315185a0c645744315865a0c541958ad6a4b703e434882baa4b306a40d8818ea4af052c0a78444a4ab49548d5846d2331495622d84552341494e23691c6a4a306ac0d9818ea3c746f417190daa04b4094814846b23c5409623684692049493617b8340a49707ac1015249a496492492690ef058645ea927c74f0e8e09441b4524ba4960b6416082d521a5493616382dd21914926924924ba4960b3417190c6a4974384164916ca49343548b182d1232d491e65284a314d9491624d849f090e29da921c32b065a2422920c49d0942122c645523f80c6070a91ec1d90761) (ReplayFast.packedGroup 6 0x53c0c753af83860c0414753ad8f0a15f29d5c149022a06329d4c7490ea21cca9d3c25304f14e963be86ef0e654e8e35d8764a7431bcc1b3939f8d2a1d92141c64b05054e76302939b90c61f3a37bc6f706d14e662a98732a72f07942bdc77d0af54e560a1837102d52e261bf8b88a7271e042be53918eda4e3e1d9938d8e164e2e4368808a7131f5c40d538787624cec09d5385a4be0c3a9c1c6f90a5d05060a08168a70318ec2d8537f816202ac013537d897614ba9bdc045016d4de6385889f8f86227a9bbc6ad0e594dd60a38516a6e70f8c2d8537180b64aa29b7c5e725514db608f813a97131db41d94ac983be155c2be48ab97f6308c3b68b3d03960ecc40687c10f4a15145c48ac9053a2934051806b1156036a960c78125814dae0a7852ca6d317c41fa536783be15e29b2c1b301d14d8e0f18578a6c3051429e935f8dc2145a9aec5310af14d6e0ef85550af14d661f0848326af1d64277535583964d4e3bb83b2a6a3078c93b534f8ef20eca9a6c04304114d2e14e84a1183d4d26376852c90e7203c4395347873a204a9a2c5310aed4d0e0f1857ca683010c942533f866a0eb299ec1e30af54cee3da880ca6730a7452652e78532020a96fc64b05094b362f39302a58b1e3c40b484f90da213a952c8190f8d4a7602492858b9a082293dc05700b2070a932c0090f8d48f62f291a98b9218328d2c651090522ae0cf816a9153194433b48a787c213ba43fc6e110fd22962a185729147041434d82bc914321b43864737808a1cda3cbc02f0f2d225e27e927a8af7159c2bd489588b64b7a448c03125cd223e1cd92cc910f1874962487f8ac24a7243cc3c724c921c601c928484071714101485583d64692426c3cf2549212601d91a8855b07c415643b587360ed2141c3a10505091e0f78246849707bc125424983de09221ecc3c707b10f7e1e383de85eb0e7c17a421983da086210bc1ed042d0a161d08284840b07ac102420783d6081a158c1f1056120461cd923c87630e6c1d843af87360eba1d6c39b075912de1e584b687b70f1c1ed43dd878e0f72259c3cb096512d61e584b48a27158428945178ac2145a3c8c8110f21203e408880e8fd720443f547b790221eda0d2c85503491f0642a87c0900b215442447a590aa1e923dac8550f691f5e40287d68f3b20143ce4009909a0022420c84d108120be426882e90df21c443747e790e21f9a3fbc8870fed20d6443883490db225c44a4847912e211a3fac8970fe9215e4518856908b228c4224833914620ca400c8a310011fe645187f890bf21b443c483f90da20fa3d0c87f0f4120f6448883c904f224441347cb911e1f2a1cec88f073920a644788288e8b229c3a2485d91561d1242dc8a90e892166452874490af22843a245df90be177a2c8c8590b211f2e42b85908f9321742c847c790b616420d2c7c903491e463e581a48f131f1c0d240098f2200221cec78900110d561ce835486a30e741a84353873a0d4a28ac5610a2913762b184dc89c3158c27044df8ac6137a25cc3cb097115ce2af8572a49f07649275321874a4c82042c569010915fe2b3857ea5fb0e8c97e530383ea4c0a986c1f726194bfe1d292fea56f17c495b528f8ef24a3a045c61d01154ace1e792b2a56b0f3c95a52bb8d364aea94cc3cf25314c2e0ef9280a54f0f3c95347dd878e1f7294bc569252d49be1d2926ea4bb154492e428f87520a3a104c1f3041112162b684848a4f15a42934447879e111a220c3cf088110fe1e7843e959707e4565447f8ada11fa23ec56d08f9120e2b6848286170e9c185430f874e0c3a188c3a706210dae1d2836a86cb0e941b24363874a0d8a113c1f5044d088e0fa8222845307d411442b783f20ada15dc1f90575131e1e884c6844307d411043f5879a0fd2278c56b09e113be2b584ee89db15ac2764309874e0c22186c3a706190afe0fc82be857307e415c42bd83f20af2129c1f704a50fde1e683f687e70f341f943ef879a0fba1f8c3cd07e1110e1e78442888b0f3c22244e98ad613a2275c56b09d50f0e1d183c28a5f15a4297452b8ad214aa294c5690a5114b62b4852ca4af0f3c92b45798ace15e22bbc5670aed15f62b3857c819f0f3406745af8b5e4c2a99bc5d325854a0e2b59282832707e40c9528b874e4a2a93ac1f524e94cd6020930502311ece44387b2844b17c4112533380760f4a998c5cb0c1a4cbe2cf86b08fb7221c3ed483790aa20da3fec8870ff94cb60a68188a6570884111800b0b260822994c03b10f71a9c1e9881910f54c9e02d80670855033e03385f107ed032e06780cb004d0f4e1e283d28037168400d92a8a49f157c3bc85728af7154c2bd4c2582aa493a566cc25159a2ab418f8b8c959b0cd45664c2595ba30941918b98a64b072c1b8814302d14c8e2e486108f8720443e1530f83b24c3a990c6ef06c9193e2f386108c9b193c32685b090a32144442c88711094c7e2f3860ca63b016c98dc04100f9411e229846d208d4c663a487510e594b5e1e2803b021e4b5c1e9531787a2135298ac77b0c7a1cba989c56b0d7e0f9c277531195ee01ac537530f8abe1de42b9929107654c361e7862d0b614c2e2d0801b044d0d9e1d28366a613010c02d807ca60f004c00d807ca60b005c03e530380b6089a980c5ef0bd61d92157c1f1055d4bfe3778366a5fb)) (q (ReplayFast.packedGroup 6 0xe9c1d483991c7e395400b82bf0b3e088a72ac3a70752088271fce391aef117c72a4d35874a0e9c1d482b9056e167c00b82289a5f0e941d38e3f286a3b821ccc3991d721a1e6f48f25283e34cc343846d1aed1a1e34384531dd9209604882528d0f512476b840100a200f4a248ed7074e0ea41118687104a1f5c10382c904d63a5a343c59d0bae4a9c238c47107b90e661cc8687283e3462343c6871a4f507c69a468788a6348c3428d270c361a1a693c4531a46515c3448d269a47507c6914d27874e0ea41108223283e00542ce8d27088a14642348d2e9d5f0ffc757545788a60f14a2b81f10b22207ca2483a707520884111941f009a00542ce8d1f1a46110c1ff847110f1515ea2483a70752175c2ec822900b6347a77bd41f1a3d1a1ea0f8d0a873307c4a2483a5074e0ea41cc823b0442088c6e38dcd1bea37bc02680150b3a175c1e2841904a636e430d84531ba6110c2388879103e3bdc2c84399a8920e643438e9f1b9a50c620c8f2d807a3abe9db924a8d0f1a1c6e38def08a6374c2ec83c703e21a146dc861b1d5e1f1c77bc6891bb211a42648de29d5f00c4206881907a51a1e2ec840d00a200bc343924b0f9a1f543e7881d0f36218c1ef80770c0a13f47574cfd805e4e22343c02f078e4e244484685874a0ea4321c62d013a094a1ccc3a507320ea47628ee119fa37d479683c5007a10643218e2d08da114c6c08ef7012650c2321c5d900a207c430d924b0f9a1f543e7881d0f961e6c431887907be1a24343868500ee180c302864309ba1dbc41b885aa7374e6c30154558c361f2aa29c3411c6151462ce8442a89716dc169944a90431e3c410539d8b764e7442a544f89fa140c5404a8f950a286427b8a8e96171364585544d8aca030c0d24a0b94160c84506544b8d0250e2922c08901e6492c00487d495272a4c9228c8b091a29aaa24c3a707523cae2f88067045139ee73d8f2b1e321b347874f2b8da61b3c7954e7b9cda39cc3658e7aa88f0e9c1d492f89ce33c2479186cf1ce1511631192989c03005405b4d4b9c02118422f8d4aa88704cc03b5441a76e081aa1fc5d907b150f628c9298a87701741fa54398d961a9a709c15f0221352e6a5826f1c2550de1d283a7020a1a6c15f47df8c461902001c86b0c690006000800304961f7c15854358d220ae2a19c37117e11e863d087d0a86318b41294b3f882e0f4a597cb31165e0dcc59f542f87fe1764978542d807a500aa15c68901e612daa14c131021d509e0078208a773035c9dc5425874e0e8c19e5423808650862e98208a83f0e9c1d4941d80b6088226ec4fd09b9506e1be888ea83350645f9837317d150661bb837d1875505ea0b9419191612645355419895a1254533541794da323424b8ca4a7134e2492543558dce051c1aa539f8d324e7aa0ac6e30e15504e05181c902d54d0e3c09342a8231ab43578654a81f06c4297540d82b21be4295484f8ed6213aa05c1430dc60d42a04c38b25ed4eb60f293aca80f1b0418854058a8605aa26ec11f0d6a1372a01c5c707a54ce61bc933899b7140c27b8cdaa7cb1adc19386d4991f4f942538495191d500627f850309ea13a457742f5864e047435b82f4a7ff4ffc8df86cf24754ffe36586d323854fde9748b1315e613e458352e9a5ca4ba466a5223a4464fda9fec50109fe2a8a911c50124454fee09484f0a7f3074c09d53f7a7ea32642818aeea7eb13d427b8af6a44713fc2798b0aa3f31ad436b4103a5c622548fc846d244503fe08180ff03852a7e27a8a9ea7e7487c8278455240d4fc625d84e8a7df07441be876d06560ec29f6d3ed151e122453d53ed8946123466253eb8eda1b8429c938ea7d30e940a681c2a783034432893c0a7cf05341b453e59956123c66453e38cb6034c24153e1a7aa49229a7c1d9269d2a4e24484a30936299a30ac615151e128454952ff829a4bfa30ac4a3094a3392309c6130b2618529dac14d27694f7e25d84eca7bb1ecc09a53db8b9e1ac210cc04f04314f6608581c702d14f5e370870aa7ab03e415b53d3825213ba427c573109e1c229e8c4bb0ea214aa9e7c01702311e263c4813aa79b054c0e153cb8f8205a29e4c7470e964f1e29693a18366498a9bcc89f02d54ce60a186e326f205aa3c4c7b30f11306e25d9282828304240a04a4d90c62052455ca4d267222ac9d08a4d183e128c60d53c3832249440c793c901d14e4e03c8026983f077c9c94a4d983e4e8445593c3149a076c25093c6a793010403c8148a78f15e460d53c3a74222ac256936718354e869e193a126714f0e4558c1f0942155460d53a18946306c2aa88aaa6970e949d04c23808249ec0134c1780822cf693d807c915722ac59e8c1726c6306a60bd34b11552cf660b8b3d09424f1a59ecb3d182f307c14e88aa97f7078c2bf4b3d967a4f0c5fd81cb18461db41bf8531094218cc60d938f0dc2305a455c8ab279229349e58c1f0ef6128c2bb8c1aa79712b460d877d0aed4f264558a4d09464f1e2a98c1a915729349e18bfb167a308c1bf84a51156307a9e2c7810aed305e2a38c16a1db44fc11690eca7870a6452684a50536307a99ec77d26794f061f28482a503077c3c09280a77f201428b53bd876605ac9ddc7c110194ee632f829ea76f4e241e94ac98efa2b229dac24d25ed05260a4814b004d4ece08e813aa763) (ReplayFast.packedGroup 6 0x1a9635286330bfd2cb6316844490931764206805107b91fc617b82268fc31bbc39747ad85ee0aea355c6c327f5189601a802f1e790ab607982c905622f5c103421580720d2c077824b0fc2499c3f887cd0562160c10340879a8a352c1568d77010e189410a82c9059e365a10ac5c7007a085410387d510320f4c2078e90842b18942e3803d03e20e9c1d182070faa20641e9821505da0d046b146258b8e00f46c88e3505c2081c3ea87ad103218941e946a98a0a2dca312c1bb074a1d741d1862502c639342648e4509da392407886a917d613ec08746a986f20dc45fe855317ee13fc4554625874e0e8c6f79452842b0e940d681b5074e0e8c35440878b8e00f41d281ad036a0e9c1d182151092021c71a8e59040e1f543e987ad1032217c1e986250d532cb45ef8be1031a15641b98be48c4b1aa471a8d91074618940b1837906e239343558bfd0aa6392427f8bf68c4b36440d681b50746044c3128b31031a15545fb85011c9118961d383a30c491aa60f883a51bc5189618f9452810f171c01e83c5074a0e8c3128db31d3603bc10387cd0faa1f5c3d6881902220f4c0b18f23010e2f9c1bf8bf10aa6126c5f6408782ba2cb41a580871c5918960f883a5074e0ea43548d970c4a2f546c746a98d02171c01e81f1074e0e8c07786a9040e1f343f682af05da0d0472e46a981de1a042e3803d0d52081a424c2150b8e00f46a88d3f1ab2360407782070d021aa63e687d50fa61fb43d6885f056221241bc86a89aef0ab46a28d4b284a171c01e826b1aed37be08981311c9136b62e38d9b807a081a6bbc1f11aa234fc6aa80ef059e08ac1028d770fa935766ec86d6842b08546c882e71cb10ab66a28d4b1aba38e40f88d9b055a0bb4a128e60855b03bc167803904de3afc13582590b8239fc70f820706961f343f682ac97af1fb43e647c983964ef210ac2d1059e36ca109c0f30d1212e2043c1f103da0e941d483a305560dc45eb821504261f241ce8617010e094a6d1c12f00ed189634286251b46114c6d64dd9901e22325eac34b17aa37645ef4c4f989e314429b8b4a9bc70ea45ea8dd9841a2df26e9c7731b9b1b5c446880f0769371e3b983b4965b0e941d383a317be2f841b88b2c9a8b35146e3845f04de37ba6bbc7ad1aed370e2cf85970c2136ee007801d016d36e622f8e749b570f4c6c3d2c5096d35de08781311ad9352e6998d4a9ac7103c7364d4ba86e13541d283a7286934ee33f92929a670e941d393d49a5f0a7430748258d9a1a9a312c3a5075218944124075883e1764028860300ea12641ee4d2780ea4bec30140018696000268fc5d90c0534661d48d1587464abc14f41f19a96511c0f84d0d81ae02da411c03107a64ae403a41f19a96208c0f84d0b903a340e40983d299fb08f4018881b102a1e744318077064e4bc25f4c79d00ed208e0fa83a707524caa0f8c1f1104616ec2dc8dc690473ae42e38de883e307c46a547278b3a1902380c03d288111c693c813684c31c0435441f183e211c41308dc70e4e51246e68de907fe507c68a8d031b0e377c215812f15811c9e6f48df511561b2c6ef447183e20984a2484710e4e3b5c74f83c5007a507c4118d1e8e4f1a1c39383a707462f8c6864727a84a1c9a3cdc05100ed1c9e01e83c71156507c4118d3b0d9a3442238c6870e4e00e40f8826128920f142388ed70f36208e11d82050faa2064448479ba8923bda238c47107fe100441144718d3e1e6c23888231dc208e4a0f94251a2111c6077847125ae04bc787472783e20984a2486870e4e01a45f4840108e236ac0dd875d09de10ac7878bff09b2133477f4be980d21a7c3cd826128923b5c20c8cfd1c4651245f4826d1d092fa61d2834b08562fa267ec2630d0a358c22a8eca8e4f512441187271ded208ea0f8d328e4f1a7c343879b28920e941d383a907fe3b8411c88230442088ca0f80150b3a094c2158d0b06962fa2343c3a707462f8c1a08e60873316943584261a8920e941d18d3507323a7c6e38e390d0e0f1c0f582c9059e0b0c7628e7f1046366c393941f072e3464266818104c200bc0288ea91aba491470f43999a6a0e646dd8cfd284a36fa691c39d0f3e029a68acddf28923734a0f8d0300a200c46f483ff0bb2345440984cd103a376426c83de99fb0e941d182c7058a0b046fa8d871b861c9c1cb81850302378c2358d4487330e643cd82c90586208c1368cfc9a2b51241e9841725d533f601e94491d2e3a141ff83d319fa507c68a4823a83e0e9c1d188231a1b0cf47394823847609b468a479b9a6a51246978e530f3608eca0f8d0c8f3700f475743999a6a0b4416e94251c6107c61cc81f11a6a1a1c69a83a707461e6c6dd82c7067e36fa3cdcd3505a235da343cdc705a238e20f8d44907520e8c0f88e9f1d72371c2ec941f1a320144206823b005e08143ea87cf0f36218c03a93b90c0507c61cc94491c7e1a0434381f11b9a208c11d94309047512476d845328ae348c30d86851c4507c634381f11bde349c238c03d07fe08ec67e83d283e31a1c1ff85d90d0207c41e283a5074e0ea4792941f1a0601441108223002a16741298db90c36114c3e38dd3104611c42214f258d020e941d383a91dc208ec1108223283e515c00a859d0c36094c6854e3f9a6a38fa776c03d1ca93b8601e83ff1cab4edc1024399874a))) (q (q (ReplayFast.packedGroup 6 0x3c3a2c3c5d90bb6161c76b4e41847608126f1c2671b2d161e2ec85db0bea161c7628ee11bc63904787c0491c453bc602d87f09c831b2c2c085891e1d378e36585810b12105499445878bb2176c2c085890bae15ac2b485871d9e0f4495d84cd0d1e3bc477084c700761054075801707a64b5c9648813025e381c6908e410fda378a978c78b0f514bb601c810e9bc7378c98152eb80fa038c6cb45878b02162477084150b0e133c77880f100764b5c1e98813105212dc27e88aaa5d33a1c0678dfea55f1d7c3a686768b0f3b8425885d90bb617d42698107079218146cb858717c1395601e84151ca93c3e01e8f0ea4ff39040678dfa9d9f15ac2b68e0b019e3b3a792c56b0ada0fbc96483f9009a01da761c56b0ada34840678d088b0f15a42b68453256a161a742c56b0ada399c0678dfc9b2f15ac2b68d969c4715ac2b68f249c4315ac2b68d769b6701143aa81b701f23ae4013809106d2060408c4d818ace15ac561cac31c462b12561c4f50a062b0a302c3c904de18126b2c0e32639277e1e48d4313be09bc6d84c4f8ad215b4049844693bf0f246a18d9f0ad215b422992b51b49012613380488d4b10241ff8eb2809301241e48d7b1a8618146bf85b50d4a359499b8d851b6635c4365866313bd1a963028d7f1af615b42b580cf1a9a176c2da84cb1ad60f2c2678d611ae236146c086cb1b66313c43088750d49313e2ed81ed0b6a1f2c30b86191a9e39fc6b349df8bb2132c6b583cb0ad635846b88d8109b217fc4ef8861103a20a400387ca8c2f07bc2da945480931d543a682691d0a09a41e4804904ce35d46bf870304ca356a024c617079201243aa8567035e06dc2b4826704aa09946ba83691a9e063c6ad8c4f0696354c07c8e2105793a5e09b933b0761185e1e482671a8518163028d6087930f246c886169c9b09946cc461788ce185a715c5db0bb23b5a681c2651d39185e6bd86170b723b0a30bcd7b079236c43cf8df31d2e3c1473f8e2b1c9a2f842b4856d087e185c76180371a0607bc93f51598cfe1a9a74bc04919fe38862cb82088f3f0f246bd91591c42119c6d88be10f3e3a5c7824be18ad615b42ed85d917c11e7e2b4856d03d616ec3cf927f0c2e10fa3cfc089006a16ec2b4856d0f3e1f349258f29045e34e470b8041263a035c053815d08824a4e00e8118a4ff0f2c93387cb25da1a2433f83491cae3ae47984e4d87f2393476f84091e2d1e5e02787969c430f248ac8e7f1c5611b471051599b220f22753d39b249521a6171886899fb03e408c4a4d949a0f4a1e4c3c919fa11b422d8ea69e5316ec8ac4ef78b76492a67ec4611d852f8676f80cf1c2d116620c8cfc8793116477b83c917c211541348dd697c309a46e543c98996133c1e48ef908aa3b221e4c4611af616ec0f58be11d4e3ab47708e3d07921a2416888690f9a1f2c30e825b1c412f866bd8755036e394c07c84cf04d2096c13683691e5207ac2dd8be10f9a11847538ec91d5a3b8471083c90cfe491630e87ca97c300d42dd924b248a08e41178e7d17c23862922c0350b76492c4348239045e0b8c15b8e5f05ee37fa794cdcb08aa375a792c5db0bb23c8e6db80cf1ba13c3e20a887a9dff07643bc83b52522493a77bcd9f08aa3692778c56b0ada176c2ec8d8d019e368264ccc990d9a1b2c7374c999e361b4c73e458f8ace15ac65393f51931161e2b5856d0bb6176470480cf1d99001e2c78587000d3b862b5856d0bb6176476dce05019e3a8a76bc56b0ada38340678ed28f3708ec3cd4ed580823b2e02d80809d8b15ac2b68e19019e3b8a67fc56b0ad233fa75fc56b0ada176c2ec8e0f019e3b52434c5bb10d1116622c8ebd9dd6115475b445988b211ac7534eb98d223abe07c82bc9d53221442c4e9f8d1212da6bdcebd1af6112477848978676225a74dc05d25913a5e2b585690ada110421f801d0b4a131a742c2650e6539fe2b4856d013a18b42234c8f8d220af2580cc8f194d03062508b00817b02f4060839c9cb34e2c3834e538ad615a470f4e4d8ad615a42b683ef07e2167400a84469c8b0c441a14e3f8d221ac2141c0c3050538e618782b89c6b20f440a4d7b8ad215b495a8d911af611b47944d9b8eee0eba6b1c5670ad6140c97446059b3618146c88d63099e35d2718c425010118166cd8d711af6361436586049b6715ac2b486790cfe35ac67fc0fb098d18166c085b9078a22ac6d9860510ca20641e98891007a33fc6fa8d489b6736cc6ad82e31a9217449614db39b66355c1398d49045e0b446a68d531c5b0edc9264d9b9a8635ec01d8d810b720f4c40d87d704da356c1348d4905c2366a711c4fd181d387e1e892ba9beb17449a64def85320d1a6f1c2eb055d36ce11c82691a91365e6b280cf1a9936462b4856d1b1f188c21f4d818ad615b41fc841907fe33fc6b28d7780ba0fc2302c5b90ad615b4a178d65019e35342ed860507f210641f8805d19fd358e228846b1acd1c363b5870c9ab3137c20686d89aa31be40ac836895b30dfc1bc8ad89a7f1db4370938e90a3140c29f86d710a215ca5fbc06726d12fc620a85b90da608cc3024bed834e4d92547d44f151d085e02a821697d7179c3f84be5850e4aa2417c5e507e51fce41787f297c30bdc15b4007896e001c1ef4bdf8d96141a5ebc6ed0a4d2f56170815f24fe081a598c6230885) (ReplayFast.packedGroup 6 0x1e742648d3100e7125c0394795820e15ac2b485310a6e134c086868f01d6131a2b8c0910d4a0f542b3856b0bea3acc2b887951a3a10ac0978aef27ea2bca3cac56b0ad21e54756868f098e003c003805b01220f542fa8e308f2b15c475980910d4a0f542b585f509b2508c6e58795084a2ffa2b8ceb301221a9400383d50bea0f244ef8d61099a3ab426c84cf1d6e15c4677c58f085515c62b3856b0ae232523f6cdf3047634e2158c0f100760ac46a48dc50d06384a158c7ed04ba09a412a82b11c6e3a6470e86890c2d0ac6078803b19de1a2416582b102220d2c0af8d4e99df354c2368e56990f1a4415e89af84aa0da2419c83311011b4616d82048b1f00fc2c746838d0636f41708e368d070b3c1658dc48b1f016c25ac0e300f9001e7068e051b2e0244204825d0bea16e46f184b5079201244ef8d4d1b6e07ac0038e0b099a33fc2c74007878e15ac26c89af13620f4c409881d1052001c1ef87cb009a19fc3448e191b6637ea25ac5f51bc616e46cb8091081233bc1e3825d0ace15ac2ae856d07a6204c40d8817102a207441487af10be20fc4318d091c1e381c6b28e0b09b212dc25a89ad190e32541ef86830dca02f40298df908e7102408692ef0da205140e681a508e6216a6b2c56b0ad20f4495d84c91ac9381e2b5856901e203bc7058e1f1bf537e66cb8091081209742b3856b0ada358c2ff8df9190e125464a4df98ace4b92684c0910812365c2b3856b0ad2342464985331929342629885f51bc6024420485b907a6206c3d781071b2e159c2b5856909b2382c1e892bb1bf6135c077868f098e003c00b8e071a12058c6ff8e0925ae0b3c6fc4e0989ee042c6004d0981de043409780811a11381e29881070ace06bc0db8d4d031605845ae84f7021937e61388db69bc700ec01e80491b6d365e04883d50b1535966fd944b1c3133fe70c86cb1c191e5617382e105b60b3c3ca8e191d3a39f47168e5a8f2b0b3c16d8e051cca38f417b86910576003c3ca487d850e0da23cac05b05ee01f411082970679161e2458bb48123313c1e280911d86224440d87af0bea1e543cf80490b0e00b443e810d025e3b5a43ec7950f3e17d40248cff10fa057c6f14cff8f2a09943cfc56b0ada3c8a3cac0911d8608ec2dd856b0ad217d43ca89df0f3e3b3c1e892bb099a49fc7628ed7189e0b4472a479f8796313c0488ec3005e22443cf881a989f15ac2b68eda8f2b1e5476b458781e203bc2c38ecf0d3649fa5f0c02f1e5121f62b5856d25d121ee93e92ec8f2b0244761812f04761e523cfc7d71e511e562b3856b1566186655884f5156d0246048879f1b2d02460488795012218641368e868c3302443cf8d970c323744134879588ce3b7a30cc7950b3e17d42dd86188f3f02443ca859d189e3b34137844d1dbd18663cf858700722f522c3c56b0ad203ac07884c71d9d02462b6856b019e02445f08db6812315b42b580cf1c0a17d42c389df1c420fe42dc803b07a6206c3d7805d01221e542d0859f0ad2186495d84c9098e49fc707800f01d60b3c088816125d518662b6856b019e381430c80e308c2365a30cc5f50b0e277c76780f10ada15ac0678e051c420fe42dc803b07a6206c3eb87950b3a18646cb8bd51bfe095c3af81c10bea37e4147928704723a141db829f04da4aba30ccc4f089238222c6c2e11bfd161e2b6856b019e38142fa81070c0a117c70b40918f2a168c2d0859d04ba15ac2b685f51d8a16dc2c68587019e01747108ed71c0a0fe43658619020e01240488db724fe00f4168887a8c333b142c6856b0ad2277c26a803b257621ec169927e81230f141e4804913be365c6db804101f2313c0f5803d004e38241e98091102649146fc458d8ad615a433f86811d9e4aec93f458797c237440f58ec50b6e1e542cf859d04ba17d42c3858d0792277c6cb8cff189e3b3c76683cb0f96187430c8e2504c63b7a2c6cec517c2374417385b71dae50e443e87d71ac9161e2db88750b0e0b9c2c64d6583d621c42c34be18f2a164c9a647959d363a8c74d87951b2e11542368ecd1b223b7a3cace9b0ad215b495a84491d9917de07894288b1b50e476b458b8bea10922c3ce070bea0f244ef8d651b2d09762fa85d70bb6176412e8ec31d36381c2c389df084a3b522c3c5db0bb2097476185870bae381c2c58e23269a508c2cb8ec505be0b4c742932924fd162e16782db24fe3bc4742425d8bb2176c2eb85f500d238ac210825d047617dc7118049025e162c9648e0708564aa414a8af48b170124083856b0ad2002c00b82090b2e174c26384d484bb38ac2c385d90bb6162c2c685d71e1e49fc5f08e072592013497d802d025e0b2c16780ef1e4a37fc711879504e20e7412e8d97011237e25f0c5db0bb23c3c93f8e2b0842161c2fa93031c460b3c16889df0c0a3b145f084cf1d7e11a477053038ada15ac0678069009204bc2158aac9e1f38ac21080690bb2176c2eb856b0ada17d49818e8502663c3c3698af71d8a1a4499580cf08554cae0de875b1c0e0c3c964801705754c0e71585d90bb64bec09793031d8a1b2c55b53038d22176c2ec92fb0bae4c0c994ce07263b0bdc15d80170fe14c0e715812f005a162c2eb8f250f3a206c98152fb8bea0124711802f0b164bec981c8911dc14bee2c09388a4ff15ac2b6927e9e1f161c2fa82dd05be)) (q (ReplayFast.packedGroup 6 0x4084229901c9bcf379c879845b1fc9379e23684531fd1378e22f84671fc936ce22a90289b57484c913845520ad365e02e83f28fe3165c2c982f70fe2005c15f473783ea1cda1e3c76d078d0ab634482ac842b0b2c10a48258b6e20926c3c5b91ca934ee1728d3a9ae30734a024d65806a492a368c0390da101d62dc807497e3176c5f84d63874251326b0c1cf267d353e1d0929a8c4b00f43124b8986f2502a448c38b2769221e0e58b88878b0f14448487183de221a0f5c1eb10e120463bc88109a9b041c0244d3981924692698c56924b9001e0038e109a133424687899506e2249a687c37306fe2452684c98313560de448b42498112186c1244b3f8b862cfa67fc519088933de0ed93c299e3033423f4cef8d864f4a675c5e10bc61d925f2c5e717c92c062a78b00983f1adc1794bff849a35425eac54b183d2c0625d8aee891f123ca0b4aef829e14aa576c2db05be3dc24f0c5a10b32182a4d6c06507e1124e2498413080e47ba249cfbb07f63ec2247c48f135a124c2558cc2935b123c53b84911519123e25484a7091e29e247ec061038523ee24d849f093a2a32432c86520f60b24831486585c20b2c867485590ca23ec42a84051f6923ee47d88658826219247dc8551f5923d647a918905ce41f247ac2d1059e42a2432c41f080e47c242ac41107f63ef23f6c1f1045e08ac73947c5a73e0af23cdc56d0192070a3cac1d1026d1b960fa83cd0be24ab2364c8fb11fa16c2302c1cb03aa0744502410989ea04222c5c9e109ee27d22b8c55f0ac63352289c2a305d1142632985b088e71d4c93143df8136148422243d98e961d4c39643d78ad24f321e3c5390dc24f5c9f5889d032a4efa158c1dd078505860e681688227072c9ca410d86420c7c58941098ee247e2075c2e705a636f203ac3ff266501ce6c884671e41014e2b4856d0bea15c402983c90c0a01cc6b88f1708a64ad4773407380e617d402989df099a01241e485710b72024435280751aa635ac6a4868901e6136401e8daa80eb01cc2fa805313be133404886050ae20f5421285f50092277c03a80910d4a001c1e38ed5021236f46ee80eb09b21a240798d86821316e401e83d31026206c414879d0f3634a468780bd89b250aa03ac5b901221a9400383c700ea358c76a80bd10ca2064075803d07a503ae4488d06817b16e412e942f0bfe198c3f640758122001c1ea85f519dd01ce04883d50bea15c402989df0c0a1334003925b05ee162c352807308be3c5a039c75f0e9a159c2b685f50cee01cc3698b0080e71d7c3a685f50cee15ac7358e7909b2198c64b40538ae216e404886a5000e0f542fa803b07a6206c3d787d700e601d43e28425017a394c348942300a603ac07881131bba042442a82390f5a39aa029ce530b7200ec1e9881510c6205c41f881b0f5e204c04883d504ba4b5c02982e1021a4bbc2ff8e8f0cc609b4782410d9ca6159c3ad879480a720a440e83c704ba15ac2ae856919d6377426c92ef07b20f7c2848c93135a014a05ec09107aa17d43e2842500ea01cc2b886a50b7200ec1e98817107e206c3d78813021a4b5c05e94230a2502f6086800700b602440f582cf0179043607582b107ad02f66788829103a0f1c12e856b0aba15a408681611c8e136497783d907be14246498053896e1b2405e80530dca11ca0b0c4c905623944007816100fe038c6a9451381221f142b886a50b7200ec1e98813105236f40778513099211746f347c580ea01cc2b885b901221a943e28e4b01de4b5c16794231bc11f1603a800700e6016c2b880910d4a16e401d83d31026499c2b4856d1ca61a44a118efd1bc203c40f592d705b60b847378e9305ee1fc411082bb0572167413d801d06ae111c71488871dcd1e56a008af28a270b3c6ee84d91d3d0f5e07880ef1c8d044e089810d01d603bca1182b11c8e377434882bb05b60bdc73542b18ad615a4088c68f098d01d6003807301220f542b585690bea01d434784c7001e016c718407580e615c404886a50b7200ec1e9881510c6001c03a8efd01e2044412e85ff0c060cec73794231bc2163c4168d7117aa3a4a088c0751dfa03c4039857101220f542fa8425000e016c01d85b90b1e02046b880431bc22f543318e9304da3c5a03ac0730ae20244003807509b2163c2308d6a80eb15c404886a507aa159c2b585f500ea109464a40758d4a16e401d83d3102a218c409881d04ba0f6428184950bfd01ce2b880910d4a16e401d83d310361f5c3d7810707aa17d4215807300ea14c4269856b0ad20f4495d868f098e003c0888d2d1c9650846f082cf1c8104462b4868f0ad6131c075800f07a24aec2b3812f1a1e508468382cf022238245ff407580e601d42648f0d025e34c203ac07301220f542fa842b0ae21a942dc803b07a62054431881b0f3a1ebc409881d0ace15ac03a812f1a5213641eb8c9480eb207401d85b9012234b477e812d1cde01d40038091078e08ec6f0942104ce003c13282b109b71a443d643d787aa09743ad940109ee17fc24a83d880e702441ea85f5085615c435285b900760f4c40d879d0f5e204c2b3856b0ad215b45778af115da2bcc47a83d70f2a33fc03980f127ea3bf2039c3d7078e043405e839d039a051421b84db00e634b226dc55d09b6136467b87c50a2533fe2b38af30ada2bb401d83d31036) (ReplayFast.packedGroup 6 0x44c611d822d2261515e2df85b9221d4406224845f220151562dd85c10b8e483aa29c5eb25513dde1178f76a89f176c117939ca89b51347d38f63045e3de2a26d44d21d608d4859544d845a08ec89e54498b92183aa20cbad09162e92a1ccf9721b208b4897524186e24902a1bcb9d164a0dc45ca5435893612744f85431a25e46cc11a8f96a85f12246465429975e2eac2818aaca83f507c27f8501156d507e55985051795446e5d684a11755431684d84131ead42b68628235047642b2862d0c5045a446aa0bd4171f4e10447d05417883e104c8e64acf86422b3aa05d063025a4362955c47525554fee9fd84a1093a316a920c1430f91309e1938c26987349046524ad596ba044c62249a983a22402086c10d18720ce456a496f92de26a2a02c77707694e2663784fd15c925be9c4833912dd5006281850518b54fee62e849b18f54fde3bb8666a6a704bc84152e38eee199c4399352a52306a40dc80e8953b2d742818a9ca38f17e43334c5198a2117422591c698a3475c22491ca96eb0f342134b4596ea0dcc1bf8b4496eb31441b88b749d9b041426a4c55a7be156a61cc10d18712de62508cc8935326a44844b4996f20dcc1bf8b4896f32de41b88c5491430df44509290912b173c71f475f8a62504a314c7610ebe18a41298ecd012a070a081d2e302062254237846b23f922862a288a09c4b376471241398a0a04e299cc0a326714f765328381148147e603493dc827301b409c4f05823e3c148fc48a58ece140c4524e9789fa3a5a9fac54727594f4e0d4857ca79b154c39853c386ea0ddc5ab47af8f5e219a9dfc03f016d227e1c0889e82df042c0b753bd891a330a9dcc1d1038e28829dac61f0c81458e8419163059e43529cdc63f0b613b7e2508a609c5b38b476f8a630666283276fc32b065a2862716c8ab14820ce45044a53a77630f2528cedf24ed28a635b83211c59282e5148a0b06720c9c5284a2994c6286418f8a5287230e449674a1f94520df41bf8a1e945328a41bd8a4ea72b1dcc3b78a60a48b1d649228508a71f004400f80b69c03002c70053778ea61d2c9bb50d18ea61d64868419586fe06529c4c96f064223aa4d4c9a9063e25fa9c3d1bf202e11b48cf533f991e228c26a4ecd81324cfa63fc5030a0a26da61ec77307612d465a88c3d06f231fa5a1c37316852c26766938716122c429c3c50309fa334a584c4f516114de634882baa6db032423f53698ee21dcc63d536589162da2716c7731c594cfe3148252a66733bc87e52438bd20fba61fc2cb22d92d4e6418b5306f230fa911d19721060b4c8b150fda4464fda4aed22721f923ce479924311560ce447348f392ba26a419988f296970dbc1bd837d16953a5e08f8e96a5d71a44975416f86f64a449dd816e9c97392c250848b18cd0f6635783d8a657072c1bd929127760592994c62708854b6e34892daa607023c04681c29463128c2448a30a5f7002c00680d49c1f383c41c52ed87a21342975d22509a94ba64d0848913314b96094922506214b26366922e8ae71d9c281853f0ae5356619c8d58913f1b8429e8145113d4aee41b880ca55f1ad408f847188e21b6294dc4f9156146d62a791b492df23cc193896ea523072c1bd83b09d3f167c2d2865c826f042c1bd81369ab3047c35a850503a21dcc1bf888f1d3e202c41a88851ab104de0e383b1101620343d987c1026d227e0b4889f25e54a1e19588aaa4f30c34185812525510ad63a98759056a49e41884d5d86724fbc3518d5ca4ff12f4276527d8362021293cc1b106d549760228118833b07d40fc830a826f067409b52558bc21832927c5e10c151e4e017879317c149161f090f28a13195c2844db3a3b236cc8e751b589822bba3ecc7d923693a5e0e8810b06f63a5a913c3d1079a13a2912c1f907a21a6c2d84e058642381287ed26109dd43ce25e84e8a1e312f494150d18a5e06c427850a98dc20514384889f02d1214608f8e9e909f1d9c29f850303a6213c39d8850a09b15449b5502182520c427ddc1d3039e28d2790c771179d23d647a8f211f7644427f8c4f717793fa608581369f7b017423f4fbb85a60b9c8684f67834e14aa714ce29194a1414672479b83b61e6a3c6c78d02753ca60d883109e4b047460f4cc99992122467244df8d6a137a791c86d11053c8647a90669e1f14042818c5e9e1b10248f948a191422022782d27902753bf692a9019201e114c80844b781e212da778c02f17c2103402887929dc304ec93c86d68bbb04a4187400380061f4210bc5dd042d3b7e0d484ee9db706a493b4ecfa44a415422a920e9c5704047154847a46241342369204832f211c4044195828a4de49eb416d82da06540b7413d8072492a09cc13d032e04e20cec19d02d13b366728b1709ee3362761c7731d3d3afe19d8ae69d53018c1134e9f83a24e1a72ac8a30621394687c8ff108aa44026f1cde321f211847f84e4b98f612246344e4189ee325a718c15906d52a3603392a894f329e42448a8c9c5b0ec46ec86d89c570d6415e4e298a02140c6554e258ece1a8c36b4e23801a00540404e1780b601641884e119c22385c7b283fd1ecd385e205841721e1384e27e936c9c233da487a840121f9383e40783b09c17493c94888109c131b349194e07809e208a702c6b70db120be211805d105d37ee75486d89bf3)))) (q (q (q (ReplayFast.packedGroup 6 0x16dc6be83db1e3a00f41338df087b7117478185b71e3e132c6d7803b07b63c522d9cd8308c2117413785b71ae617446b48f1d007a16ca2e8c5b71ade0f6c01d8d408b6709a41378d4687af07ac1eb8ec08b1300d410143d784de357c6c18eb104d209b46e48e8110d20f5c3ea44af8aca15842b1855f19960f8465d43d790822f7a102c5b700720b9c5ef883b108620f440e87d710ee4e04763820528963a84731822f256d07ae20894ba830f16242ff40e18b2a360c070881f0b663b04233844d1abe3a94049943d1d5612cc41888290fae21d40c383d71d7617346e481eb1b3a011405b80e304d6346c9658e8087af360c070881f0b663b042338d5f0b2a1134752943d1d56024c259882910ea061c415882707ae15942af85f50cc6175425780471a1916ce2d9826d1d0217446e485c91d760f5c43487d510823ac45efc5630abe2f7a69bc00d00f934162318ec099db0f84213481f81c23ad42318ec108ca16ce1378d5e81c3360c6bc80e10b661174380c45f1e3d16ce1eb85b30ba211746f2803d1e160f6e2b1855f0d9638d41e940e188c21c046bc8d8307ae166c2cc85950b6615747448ddb1e3a12cc0148031007620ac40f938108be112467685d11b5e3b7467d8d371de6060c1ed80e099db166c2cc85950aba33b46828d891b9e375402e818301c3024c953802701ea03826edc7011d12165474685d11bb650f42248dd49d1b14c42ca845f0892531a71ace350a0d3a266a385d108be35f2380cd790bea360c1eb85950b6607ec01e85d51e3a1184224870105c60b9ca6182771d1250f474647018b661c02a61cd691a83132c6a04d799b060f5c6bc4deb80ba10926bcc45f0b6637ac01e8f1d1af10f6e2b28563009a01741ed8edc9af311746bc52c5a58a0f4a6f5d4c31e4e17446f54d7988c211246bc4f1d87a64b142594d798b2a531c2e48d791e3a3bbca1e8f00a98f3c7c6be8ef3287a3c0aa61c5c90b9a37c21ebc3d729865316208840f1e21530e1eb94c19d7652ee20d8eb09a77010c04040e1807e4a6423b80930a42070c07080b687af0fe42cd85990b2a164c2e494bb19ea3b042338463089a357c75a8ea5012650f495392991d5612cc4148875030e3ac420e84031a363a8401f847700ba50ec05b802724c203841eb41878306061c6ce8d3b1d0112ce33f85610ac612ca95bce3b256e380aa5fc093004d52f60208080a9771724a5cc40f08be3c52a5bc829107550fe046809324c54e062b28563287d3b1e11c86d09b07360c7634f2f8f0222a26c1c46108be360c1378f2e9c0f08b470342af8d120aba22cc5db009e204c22c87ef04312cb631b9380912f073c035889687e70274596406780ce0fcaa5aca2b00da2a9aa59cac100d6290a1f9c5f107e552c6038806f141152be35f84eea95b16742ca8610a957151429c8b6ca9531a5c3498764a94f1aec3b2869709e152962f38226a9471a343458764a9431bbc1b552df822a045c0654e6f80d62c1a061c0c325bd39b67378e6d038549ae405883509be125c68f926b10f1527e3dd880907594cee19a933aa73718e49cd46d98d6a13f436c549d8aa615da453c3e1114e526e0dc8482a67701ac9fc933b251d137e08f84fd09bd526619c928e803f007c22254979aaa39862308e60a92b0e9c1a28be30fda36fa8b3d167236e0b4486c44e589ca01941fa549386fe1f22a48c623088d523e2f68764a9135064a44548d8bf22e1a1f8c1f5051d044626b811109a5018603083f0a91707541d9548998c20dbc624407f80ba01faa43c62b087d52162ac8734a8af181c30492ac9cab04a46779283151a39525c9c0531af52c761b98b1c96ef2c7c5d1837917252d461b98b76968b2d145a84d3b8b7a34ea9dcc5c728ad4da60e793b8a4ff1aec93f52ff8ede4da2792c3271e4943ce35d90f2967f00c459f51b58de246d2826c6ed2099177636185dc951b17c4546438d871a4bfa9d7c3a9275d520e6528c9f0a6e2d7a822d04508be119c226902ca8ff51fca40c45f08ce403aa3fd1a108c24062a3ec44d233151ee00780170101162e8fe858b120d47f68fe890109fa275a8fec50309ea1b22822d045089e11848fe5045a06e112482252e5a5ca4a0aa3cc0110032020232ecbcb177613f455945e18bc21972a3bc3e119dd51d624e8bc89987127424d8487198504ee09d933b075951ce02d9452a8e306c4295546fa26e438c11791cca8cb4184837822f213550a67fd8fe5045e40d22c3d4650942161aa0fd41f2851453619b8b12a177078c95f4f7f9efe42ec11d822d229951b625089a2a8d744ac7c9822d21a94e269c48c7c9fe32e645d783391559186630c85031fe13cde7a282331e6d51a62e692549f073e0c86f94691edd3e0ea35946904563e0aa35cf9d045a44caa34c237046242faa33cfc31efa08bc7b45465976e12245e4546388ce11348204fcb891633127c0cf81229e443c1168fca9f033e047b7822f1f053e0611d8f80a8c33e5c20f91b29eff3dfc7b5822f1f8d517e7f7822d1ffd44d611b822d2269499611890c080ab0154932545d9e6e08bc7a2545b9fde08d47ee50bba21208d485d53b79b5a171c01e93b6a8b3170c8884f81a17e08d48874f5ba17a3ddc7b68f5b04663d827bbcf77047208ac7c04f779eee3e6a85ed459047a08c411b90bca8b344c4858823521b9) (ReplayFast.packedGroup 6 0x135429286f10082131424191a50eb2334c34e84a501f24e4c54044c580821312292c0410a12120c262c0c901a201f2260c78f005208a4070855d0ac6157c1e884c5084e12ec4eb84c30982142423e84830876149428c81ab037e308c26b44c587a21e3c014822903d603842b1855f07c20f8c4eb84c10a1216c421c92630192131443b8423177639bc69284491a3513162b1855f11a22a041f084c50cdd294e0a980268f1f08a46c1855f0aca158c65984bb0f1e1342434c2a3180d1e3e2b2855f0a9a331c2b2855f180e1a8c66244af801a4a4a21ec4bb21e64fc427587510d7e06c493085b1087a14ba014c5650abe00a464584e70abe15940148c8b095e17946b744af8abe15940148c8b1b2e11ca014c229005212ec257466f8a1211f42418439037252bc2d844e789ce3ac41fd8ed089cf100c2078ea089671794a1d8472895f158c2af84ae8053158c2af8029095f21a464a447388e63ac42098d2a88e710742078d1a87db06c40dc84730a5d00a611483db00521d643a98475281e13b2014c229095e06e493180290a3e1342014c229095e06e4931843b02460f6c1f683cd03d6360c2738f0109661e3c40b81eb1b06157c6b78ebb136e170c1e98029004d139e1ed84af09ce15740dd8765045206e4931843b02460fb41f583cd01c2360c2af8a53004e19bc305877b194e32a43518c008cdf15740dd876501c2182c3378a75a9723502529c55f136e1754480866f13ea52e463f8eb0895f0f6c1f583cd045203842af84ed0ea21aec2389263087216c44db8d6f07b60fac070861088e306cc23b852e87b713ac27481b90eb2120a114c55f0ac211c44f385651976158c66589e9045203841ed84af248a526c27543db845211c42b0855f0ac6332c9418c3703d6327466f83db09a926ce2b0855f19be32742b28cbb0ca2493c58785051e211eee0ed92be87b715842af8107161e0c9c1ed4471985e11c425ec5630ac2334425e92c718da4d6ca5587ba88e330bc96382290e7e15942b0819b0e7211c427681a90af249dc29887810aaa26cc6328b6715fa32fc6608cbd06720dfc319938d076126ce238822909da06a493b87810e9606e42748c2f03d603841f083eb24c6182c3ef8f2703d6117c75d4471985e4b1c3a487590aee4d4498592770a6206ac2389263136511c6114874924ee06a427583cd0aee14c498593510d7e1aec3ac8c2f258e03842b0801f0c4626cc1f08471151526ce2b285610342066c39c8c6516ce29d457e8cbf19820ce41bf941327760ec200fc01f0b6111c6308867687b7141423842298ac2158c11483db136630bc66849b384524b1c2b1856107b631b40f58d830e86066c25e8781199a4d6c5b6837f13661bf497149b38ac60f6c2b08229097a4b1c63687bb8ac615849ad8b6d06fe1e04666873f033618cc9c844bda58e158c2b08c6d0aee4d44985853114fe2db41bf84bd0f76202444344bd8342504a1edc4bd01c208a44d98a5307c215942b083db198230be3be949c87b7159425e80e1045226cc52983e10ac24d6c5b392c718ca0dfc1ed81e314ea068439c80a30a8a1f221edc56507c215849ad8b67258e319439f819b0af215fc2bd8531197a330431983da94a7294c2bf860d0849294e9ad92c70aca15840d0819b035206ac0f184ef0e921d642bb949d090614c46608c65197e2bf45b38a7506fe0ce45299412936726cc93b874b0afe167496385650ac215ec3208d4726260f9c0dc8129090630bc6328cc115fa32f418f83450c6639da6a3c59f0b3a15942b085631962131c1f1801d088a11f24d9c5650ac2158c0d481ab262632c41f18657090512f61148d4707a207ac07085650ac2158c6b4874b0f021df45458d79192632244d98c9f194612f424084830c660fac30585b10c463c9a6bcc0e10aca15846b7860b0bca120c24e8cbc9adf07ac6b74d698452351c96380e10ac215dc9a8930b24ee52742988a8b035a35cc6b4865124c6120c24f855d29520f442b08563119e29fc27183eb252a1d926b9c56103421ce462c8ca316b629a41bf80a30f9135a62b28561093e29d2545ca8b1ad2327a545c49f093a2a2a6b7cf11081e3aea6a3c1ab24ee1e042b285611a8e127464480c91ad312945344d478aca158465e8c9f0192127c54542298ac2157c1148c9d093a127c66e829d151135067588ec1083a119c68d803f1abd2f6e064849f151108a62af856113ce159465d856319960f4407084af19de4f8c61b8bdb248a11f424181b9012e0344a5784450452188c5e0820d1c06117c70a4d3b88fa11fc3ac8d0d837213c2294c5270a521d4c9d04cf982b24e0a65bcea508ba3ba25efc44908963ad243bceef08923aea43ad0d108f91bd637886f50b6121a624e849f19a6210e14e8a8090832a042528cd288e31d040cd81a30e7211c241dced907f63aea418c0c9090520ae2b285630abe32cc64a849d093e334c69c8a80904f15742f285ed19f21d9240fc75908ea13c22ffc05d1a751756a1a89b68b67178c35d85b08a0f0a4c5464205880a106c76841eb9b0607ac22f82050ac6157c7588eab08361b2c2d98506840b07ac2ea841b1b06117c070846308ce3ad46af84cb1b3a08146e48047041117560f5845f1d6117462b28563196d16cea5b84b287b70dfc9c843d78c4616c20f5c3d708c207ac1eb85b31b06)) (q (ReplayFast.packedGroup 6 0x11e6384938b18790ee62b18561199e31b466885970b3e00a434f87410e722c1461b83b908f217d436a888d101e4fbc60644798ac61584668819b03464d6c6068b6d27de10bc08591f9101511d6014869f0e82066c39c8dcc8773158c2b08ccd199e324c30585050bf23c421a0c0e1040a1e143be878104e600a4347874b0e9213b494181b924c61694014834117c62a0c94c94811ced08162af82730ac203843a4874b00521a3c2b18ccb040a0f8464e849d19ba19d437e427380521a3c070874704e650342958aef034e06c42bc80290d5a1a443a485630abe49fc66b8b6f181e31342a283811c9e3a541518397186a0ee4186427381c21d1c3a580290d1e0fb421d86910b5a16ac2d285310e36151c267854f04e6306c93f852524c211c6014871b0e9e1d1c3a4855d0abe11d4541866908e21bf465444758abe2a1453a852888e31d3c3a3874900521a7c2ae87390abe18c454186690f061bf45f18c5b16ba228460042738e7e06840cd85630abe335c5b78c0f19aa0e04979889d0f8205ac0b4846108ce38ec7408ec1059e09cc6e443ed88fa11c493142059a1a120a070c02919b20384102868f0d1611d469d83e108f20fb427644798052165c2b0855d0abe327434e86fd0bea26ca23ac029040a1a3c070855d0d3a11d41ed420589c6130401484e30b9e13c423c820501c233642af851907b60f84267854f150a14a65ae8c0102162bca271c0e108f214a466c855d0abe138c25d83db07c2207a294c3d1079e0f3443a44e38a1207ac33786f50b6210e493181bf09c61d9223cc20501c2336401485610abe27a44f384c907b60f841f58c9d0dfa13c4a5685b0840b038466c80290ac215742af847913ce14a410283eb08ea1a742b844f189e200a2102c0e10052081434783da840b158466c855f08f227a44f380e1040a142424181b90a5200a4a57857187ae1c02102c0290ac2157c2e58205084a3272294ccd90abe158423c89e713d2038401484c10a5234ec23e868f0a1114a666c8479098215c42b0855f01c200a434f87410aba066c0d1873907c2327429486ad0d16304c6708cdf161e14146ae833318ee3b841d1841f13661d92294ccd908f213042af856113ce27a4284855f08f233642b080e107c214a22b8ccd90abe158423c80e10ea64b4c294d26317b6327223cc0e108f212ec29444f18b961bf223cc0e119b215c40d9847927a213c22b8c0e119b200a42af878f0ae21d443a9868d09060f84378881f8baa0a7445346f180520f5c378457181c200a42ae84bb0a5606c40da881f294615c4333c5cf0e0115c6070848307c21e3c21c83cf19b2157c2d889b70e024c8c37e40e199b200a42b0855d0ac6157c66589d913ae15c40708cd70d5a1bb43578509278e10e42d8866709060f8c2f68827192a1d942088cf48ccf157c2b18cd913b2275c01480e119ae1abc3568561199615c43768509278e10e42d8855d037e11dc67584251055038666c85630abe199c66986fb094a2a0406480e119b2157c2b185710cce1bec2b08ccb005231be21c87011507173c320489b8abe158c32b849d094a325454083e31061199e66c855f0ac6158466580290cce2dbc3288a83236a210e37d86b08ccf00a466c86fb0ca205743338a830d6115c666c855f0ac61584665854d0a9e335c5b7857110860dfc14d8c6e908700a466c855f0ac61584665854d0a9e15c45b78cd70a621a7c39f81a10e721c2444e87c12826210a333c5630abe2dbc66b85611996157434594a3181e46b41d18381072e33ca2b8ccd90ac6157c2b08ccb0a9a335c01485310d3e1cfc39c8cd30c661c1444d886f177615c43a187390bf6199a66cc57719b2151c61784bc99b3336406b85770a6249dc963930b035206ac67893590a8e30bc6b94cf1893e33662bb80290ac213242a383db26a20f84534808308e530de2b0856318da0ce45824a8b88ce11847604a878d1a1a3c5774a859b5e117c6ce436782b21be41b3416f865605ba259c4e709661bf2541c5cf0b9619da53fc4611af9289e1da8dd90da9148e53584a51949138e3a884e308e113c606481bf037215743b284f1079a0fac23b83e10abe229c26086f489e313c4291847c914f26dc24f88d08e0320ec3804877946a12945e446f18aba20ec37887650a3e1c063808eb48de333d422f8cfa81c3498c37884c10ca24ed4070483b88ba34123c7c65707d6120a102c20510751bf6a6294c087af0f3c2e783d68d3b528c347868b037613b2260c0290b9e08a637880e19de611247604029845200a426080e1005208a43a4869c8de3113422f8ea48d3b151c9ef81a90af114963a58749114d07ae2cf85a307d619ba070c0290452158c07081eb0f0233642528a8503c613162a3857883d700a4260822881c300a4963822903d6360c3a185650342066c39c856301c2318c2a38c2f0aee4d9c65c8afb0f022d9419c8cb506fe0ec440692e30f821bf40b4810709ad03862628029045203842a38c2f25da15dc9b3857927921e040d381ab03c610e43ef92970906158c292849f094a325c4ed93728a4b158c5438a83144e18cc2a28f1e898b00a4114874b0983151c2bb40298f1e00a41148d830ac6157c26084c507c213442a68cd719aa1a8c60744c589821e3c11484c5087633c2262c22901c200a43c784270abe158c1ed89d913ae) (ReplayFast.packedGroup 6 0x3afa25ecb17066a3202259d46327e511e62ce85950c1911ce2d085990c1911c62d1859b0c1910f62d4859b0c810fc62d385990c810fb60fb83f0877333bc54685dc8753176c301432388c21174829427383a2075450a41098a0612a44058885106a1ecc19c84ad0ee2137c08f86d902124cec9fc85b700a249aa114d39b0e5d08160f78089073907b608781eba5e201da02ac1ed00a901ce75b856d00e615a422492b51dd5068e00a8d3680e735d40398ebc83370e3c0c64157875219643b2413583b602cc0c740e18bca0fba014c13501c200a439f85650ac2066c39c8563034632c40f58157198232fc29892c718ca1a7c9ad84c925062d9c13983b882af0384014872504524ad40ab41eb8aca03842b08135258e3194014869f0e7e066c39c93670aee2bf45b387810efa32fc65e84bd1981068e09a84c5026a069c0d181eb040a146426042058052199c0f5c135068211c407085650ac60c8c26281eb035208145b2931316b1081625d8135040a4b1c07080290d3e1cfc2b2819b0e72158c6318cb915f60dfc2a385770ba21e0419c847919690c8e09a802906461a3434785471ece15e21a0c54b26cd0c8e09a80e10aca158c0f5832309762722191c029026a07ac1e884c5034e151c1a08700840b1df42a4857683d713140d381a38a8e14ac3a3857683431524042413581c200a42b285630abe32cc10283ed16d210f423983e7026a17d42b285610abe32ec2b18cb30d3e06840cd873909764a0c6188aff03461ab493f8c07198e33140d8810b07024f9494b888b0a624f2a0d1c55f0aca158c6598561197612ec9418c310bea1a7c39f8739198a4f9444088830ff221b479282a1034605644348c4a8347273c4e686f50a5e14ac98685310a9a0dac6638c4b06f21c220abc1eb14fe3b0209ac0e10aca157c09a8afe82a7055c52941358ac6157c2b280e1196611cc2b08cbb097610f41f483ed16d2273c4e6819b0e7210bc09a815702b2054c6258027008201ec01f84d314ee14c42a68cc703d64ce209ac5630abe15940708cb308e6158465d813524fe12ec10289cf139a10f41f386f5005214ac2a686b0826b157c2b280e10ac632cc2398561197612ec9418c31064608144e789cd087a0f9c37a83e907da2da4014869f0e7e066c0d187390362048c295852f0a6215342178cc700d211d40f5870511321ecc09a810b180d11d601f94be88e7157c2b280e108e510f62b2855f01c210f4239c471191510f610280e10aca15842af8cbb139e2734212842700d2158c6598cef186217d4014869f0e7e066c0d1873915fe0c8c66293e51116220c3da886d026a12ec21e8107007e134c298854d198e07ac382432386462ed2238c0e108e61bf441784e683d7119c0f543ed81c215942b0855f1976153c01480e10aca15842af8cbb150e053c10289cf139a158c65983ed0e020d04136818f24b2076c9898a9287db00a407085650ac2157c65d8a87029e08142b2855f01c2273c4e68561197600a43808bdf068216749538cb686831bd41eb852c840b130401485cf0b2a038495382050052173c54542059afa07ae22f8d5e81c307ac01485cf0b36165407087490966489c292847506821d1c102843b0e021464276928324c22c042678470840b13040f5c0e10e9212cc913852508ea0d04102874b0abe07ac1f685d50b6210e493180c911f6148a1f6c4e301c21d242599227068207ac2928475040a1d2c3a3819b0abe1e0c25d8b0118364f7c1f681b108724c342d881f913ea267c4808c7f136e25d437e836b1a1e17d451444e381c21d242599227068207ac23a82050e961d1c2af84e30ef627e425d85b108720fb2271c0e10e9212cc913834103d6149423a82050e9600a42af85d50b6210e49e492630e36032447d8ca88967158c2af847509c6275c4ec8341040a038425993c9087216c444d8cd30ef6138c10286b1005112ce271856308ea157c4eb89d906820814070874b0e8e00a426483ed087216c427884b3192913c623a80e10e96158c2af83e30906109406486071081138e23a83410052158c2af85cf0e02133c2a78c0f150a2dbc0858b06897b0ce41bf847989c6396461e4475868203843be87810052151c63793c887730dfc23c434181c215841a083b908ea1e043c28c370a4a12f430986fc897b1e142928af10672316223ac55f0ac20d041dc8b0f0abe158419d8bc0877303842b085630abe0ee466584750a4a327223ac3b9068203842b0855f097a11d4670877f0ef631dc2718cdc88eb0d04278888d101e0ee42b0819b0abe157423a8c768abb03842b0855f0f0633742558299151112f61a084f1111221bc1dc80e10e8615840cd87390abe12f48e38cdc897b1dec3c18ce1097a31da278c0290d3e1d0439c86d708361b5225ec88d101e11d6a0d8c1287730ee4070877d09790ee607087810ac20ee423a8525193d11d6070878107f213c427386fd07d6182a1dcc0e10f0a1df41a080290d3e1cfc2b0819b0e72149424e8c5919460ee42e985cf0b9611d42718ec11be23c9c2fd8d8706fa20ec23c44e380521a7c3a0819b0e72198c51343b980520814070877d0d610d061a085610ac6333a1a0c3410ac2157c66f434181c215843c08ce30a4a1274650427384e60ce41908ad284e72b8c1938c28840b038410287850efa1e0413983410771))) (q (q (ReplayFast.packedGroup 6 0x13dc27988f912f623da4c2c5ab0b32169c2d089cb0d9214044d8897b933225be1e6894da60e109a45fc48913ed1fe624589f28a5f0f341e783d123a613648ea44b389660f341e884eb03720f3c9138759090a274c0d48749091249dc4fb44b391e60f341e886ab244e1d2427581a9096606e41e78759090a06c43a8852f0b5600944a6850311fe23e43fc88dd0312133c15d897b11cd1fe628183cd07a213ac0dc83cf244e1d6424288f903621d4429788ff0d66046c45f82f30ff2201c3ff81cd028a358c4b788e2929b23cc4b892270d660f341e886ab0e9213ac0d484b3023622fc17987f9100e1ffc0dc83cf0eb212140d887510a5e240c4f489cf130a24840e3814512de358c4a649858b5600941e78189099e0aec4b2897b886646048b882e3219925c69138749079a0f4476d84ea92df371c5a548bf879a0f4427581a9244e1d2435588eb12fe140c4bb857f26a225ec25288be89670c4c259495f91f212244814933879e0f449928933131233e44ea4933839605140b448f391e6061461448f3a62e16ac2cc87290d61231e0db8764903f05341b1451187f6104490b44b3878625ba00dc4b3103e02cc00d44b3804a004c1e884b30a21207e1e7881f23ee113c81844b38042004c1e88c2909a612cc05b88c705321c9447983472519231e2d585990d6112ce2d583cf09661c949ed484795e22b8a288c11909a9006e98383cd09262dd4606801b1f6243d428889328b5f135439484d28a2308ec2d792048037006c60689a480372dd44d0895f0a22006c1648933047616bc8ee826b04da211a288cb75181a26842888a29047608dc11685af23660bdc8a545af8b32168469788c700d623da00dc5990b4228a411d822d230644943078295003514462d5802505761444499822d0b5e4492288c5ab004a0aec4b8895f079e0f4416182d105920b3c1518bb5130a273484f9087212242841db8511118a428c70587291372271c2aa876d1232114c450498592e2257c1518bb5059e0b2416882c3079e0f444c291b723be488491483b70a2223149178e0b030a26e448c85530396271c3b690a8930b25c44af82a3130a16ac2cc8c0f0d6130a601280130231303e2d580250576004c1c68118981b16640098208934b0f3c87a90ff08aa114c9348fec93430f3c7d88fbf08a611547e2826f1e8126661e683cf26d923161e68999118a4ba46068d39134923164cc89a109462312606c3cd079e303a4ccc3cd079e30344cc8b41134a303e252936d11893036246848b118a2fec4d24b41879a0f3c5a04b4b85262d2a5efc7390e092f6e28189d2976b0f3c1e8898519f226d25b6d45b0476517a381cf811efe1c0ca264b698b5616641e886b109a12d9e0ee839325f92d2e1488b4a96cb009400983d10232134a5a9c4f711b9225e3b785fb112d2d4605186fc96970a545a58999134a12644624473879a11cc2124b4b8cb60f341e780d309092d1e0d881a903192d06328847c965f0b8c8674afd9bce3942578c37f04c12b8e1308b4b28652b4e87d91a305b64272562c8fb22352a2e54582e30e092a2e545906b059a416a545c2cb05ca434a544c71f0e2a1d92543ca870a0a13fc5624a879802140c5604a8587124cb2540c373282929fe20a86868c3f187c310876494eb1174232903094a70ccc5bf4a298b8e3cb2513c3e713a31b0c97249cda14a418c168907a93930b7416a91de936f2d4c4db8b4706fe314a4dbc37116a126ce0c19366873316541cc4901a8aa4ee487c85b521ed229e60c84a31495226e88186cd220d226670492308cbb0e0462146198c321972446c6c306851f863bf87e09117218c1d4488983024972441c4671ff5220646a848d13a121d622f844d23f514662ad851909a921be2468c6690d30f341f390f10b6121062468bb49077010c03e40c581920314221482b88c2405a413c4611fc1208e86e86cb21c1207e224846120811f4e2e38eec8f6b1c94541478d89fa047c3c684de8f43001430691b28f231b0c810478f87c220c23a0c04f0e811d0e12a828e8e8308c4a21451f8c56147c222473f8a3e521a39cc2d105c60b9c83b47058e0a0b3c170917a8e0b425c16490808e030dc49aa46fd82860de40b54681863e4eca13bc23b1de1098e96e86b084c32cbc5a593c31681080e343845f1e2609a422f8f1304da080c6ef8d4b1c9200f42e3845f1e263a44131827704c20d2c15684c91df5098e6ef8d4b1c923a4422f8f13040600f42e38d6d010e098c37e8e2684ef11ac78442039e321184101426184b6389a101cddf08be3c4c6b6820304ee3a42101c45f1e26098c7138d4b1c921a04168803d0b8e080c1a587cd0fa60ab4933885f1df6022c7728623287a098478446fd869613341568efa8deb15ac9d146f1a73e0afa346c5970c811a2e14592a88cdf0e7c08e879081830304588848b15fd030624480c08cd31db40a2853d0f91199e1a3830e8cb31bbc967460b809e16e420c88228bab053c2a8929f04de063a2e8c337251d15762ae905708be40e211fc5fb047d15c62328463206d0abe07982ae8abb118423392128a971d64a39830e8a93188c222452d8a5a403c22490108a5b118422791988a4707dc0f982788647117c19144f18b8e16ec8cf44e78b725162053c035040e1e8405344e38b9211e432044c588ce117c81844c1866e) (ReplayFast.packedGroup 6 0x1fec4a186e30dba25141b98777101221b438386a312a1144e28985ad0b361ac2408c6dd128a4fbc47047fb83f207dc1c4881e8d6f0ca449445138ff62044419890f0d6e0e2c394871d128624fc2be851312951ade419894f0ff61b744a281f903e607dc99088430d6e09e43928719094215f44a548339066210e36e829e90670e5440881f30b5207dc05982790e4a04d492b8c5090231b744a281f903ee0db4990883312851fee4a786dd128a07e40fb81a72942250c3fd894b102220ce1b7893e902324fc408890f03b61ffa408c1f903ee069ca5089430a27144c47047ff895a22e2289c69f0dba25140fc81f506561fe4408880b0f661fdc1798513128e1e444a047fb8dba078c14f47f9821624fa3fac07d28991c160fc859b0b4645dc8bc86710c190d2e7c5834b1f1d1b7614c829b1172253c25692c712951b5e0fc81f30e0a43ba297d14121de08b47d5415982b214ba364c1e326b91ade3bb809f0526243c4a186b706e2050c3e4933d0a8a255235bc94b121e250c355c5412481192e1c28d508b5708d411d90b88b4f1b6441984de85e713dc17945a183061646049937a89271644249459984ae0daa2c8c40f083a100c7d6457386f22ff22b2d139089e3fe2297c1f903ee1be41b545278396072446144fb894622da27cc4a3118513ce25188da8967149445444738b9219021f8c7530e610f4636f86dd0b210f3e377838b26290c8635b83210dad0f363a88730873f36ac82391ff08b640e203ac5b900ea1764952438d870a207a179c11f0f290656197833b115500960e9857280430edca26401b8e8e0f0a009c01b004a004c1e8802109a6041c08c802116d20fc41e683d10d5600842d58025057613441c6869f032a0c4c5b38be2832b11cc1e683d107e213ac0d48021244e1d242be8759079e06e424281950ea2149c08d86b30d560e7c484897f13da22ac4c981d3028e0a8c17987ff0ff6358c3fa89530a260dbc5a5439f88e60f341e883f109d606a401092270e9215f43ac83cf037212140ca85650ea2149c08d86b30d56140c3b888eb11fe239c477839f0dce0a8c60f87fb0ffa1fd442c85130c960dbc5a588e288e70f341e883f109d606a401092270e9215f408d87510d560094009890313ee25dc19384d109a61a7c083925b08e627ec08c8965071a26341518c1f0ff61fd4289836d0e6609bc92c447380420f4426885ab0b32210a1f8c02107e212cc4ec847300422d92259c02116ca0084279847395922da21f8c3f10b5616642d385a10d92140c4f14021804213ec45f84f307e313d44924195939e2f6c47c4021896606545fd802100261fe20cac4fb117e0f3423989e10aa60fc40ca84f913fe280c319892112320ff490c419588e6154c259852f013e14c44e089c7118a18cc0ca89d48a5f11cc29747f98aaa02da297c4fb117e151c4f684f9136906560e58777032914061bf866889f713ec2aa84fb0a020f34259842701664c1a27dc3cd0966008400980b712e213ec280c50111ba23da27dc0e3084d12ce60684b30ff213ec279c8d913ed12ce3fc84f709e623dc3fc88cd09f616642d389330c82242c3fc88cd0b32169c49986410e5614bc39284f309ee12cc47988b30146269416482cd1fe523ce4cc88f292670f3421287f90ce2233248dc41b23e113ee27d87f8919b0f341e888cd123624cc22d894d205d23361e683d11242233422a904909b240f24a6c4d9205524ce1e683cf07a2261248dc46d08a6246a490c3cd07a2480426c91f292330f3420a8f0c89f7246427d491b879a0f3c1e8903b09b240fa48cc3cf09fa13e447b855313120f3448d44fb879a242427d89c30aa6246448dcbfb129924661e7898891bb26e428189c28ff30f3445f92270eb20f3c1e884eb0372121446e891912be1fe44fb84a113fd1fe628187f9139d24664b888be91bb0f3445f922707a213ac0d4874924ee22fc1e692270eb20f3c1e884eb03721214280895f11ba0f341e7850313724114338842491e7122447c48dd93ee12244e9450191ba140428289f691bb240c27f8908918b155448c48bf91e6246c29888bf118a24844f2855311b924862d585990b4e16841bf89610d92042c9f793bb1265234e1bf93d927764fba45fc299117e4b1c4ec48bf8b4e16842cc85ab0d9214044b789b0896712cc45f88d3123623ce2aa88dd93b2268424489ca91a723cc45f88dd0a5e248446c88d3124b13dc48448d393f625941be88c505320a6c46984a513e5248645f88dd121715645a98920919b0f341e783d1119923762aa88dd09fa2492466d21d09b2485245fc8bf12f6233245fc9cd117e233427c84fd13ba26940518553121622cc1bf93510f0a23124eec37b13ab4b1c46249cd917e233446cc4f509fa240a466c8bf096616ac2cc85a70b4223344ec85030d912336466855313c923361e786fb11b223345fd898987e2411246cc8d9168212344e548bf896622fc4f148d9894a277245fc97b117e154c4c488c505360a644ff84a511b126261bf8a0292f723cc297c52f12f626224d2c3d1134a13647f593b7205d26961e6902b276e3f9a4c2d1f509b247b24bdc455079a0f448e484d9238922fe25988bf130a27644e7890309f625ec4dc49a1879a0f3c4d0936d119926862568b4113b9261625988bf130926261e683d1203e13648114985930a)) (q (ReplayFast.packedGroup 6 0x4d14156c887101221b43b6814303e607dc54088c90f91022e1c6800102ba3424045899482cf0a74279408b811605740b3829d02860e344d581f30b3616a40fb8a010eee1f2404f88b282cf044c1c6827b053e24f4077c1f303ea22fca2681f303ee19c4439408b8a62022c4c080ef0a8227e2077c1f903ea15e40d483110e9215da045c38d135624f408981f505d6083418e8345225500061c681f903ee05641b2836310b21b6c3a3813f034e053400089ab127a26044f78927063a072c04580ef055a145a077c84b101e4a3ca0289f90afe2802045c113000224f442c8981041a0e344d5831d03f207dc1b1814d124e04fc0f9808b04f2027c0b3837b089a03ba156c5310a6e15f44fc4167839607d41d6913f101a1f0422b816a8117000449e8859130207e40fb8363029a249c089820d03ea09bc0b3808b1ff1059e000838d135607e40fb8363029a249c1bd89688117166c2d48641053a028c46d4001871a07e40fb8363029a0ebc000891706fa2442000c113071a07e40fb8363029a0ebc33488590f7208340ac834903e607d41bf83810002059c13c80bb011608547ee408b870207d4156808b24ce1f346d68ffa855b0dfc10ac59b0b521904051829d1185022e0fa81f71fea022c7fe416784de03be0ac834903e607d40fb90bf223a02ec8a4808b24ce1f346d69144800305641c6837f133a14f41c0885903f207dc1b1814d0f7203bc0008527053a18cc4d140ef82b207d40fb80bb222e114c88c400183e605640fa8001216a02ec22990b68177004c2d6859b0b52168c00f40018026186c0f981f70c6209e404f8159069216b40fc859b0b5207d42d185c1000244846d687cd24ce022c00f9122800305641c6899d0ac207e40fb8363027e0d9436d83490226000428a884b0f86059c10a803901de02ec103866f10f50006344800105591ee64b6837f122519a6498837f12190ebe1c681130cd20ebc10687b88cd307e40fb8363029a0d9436d885902b207cc4b689730cd2244a1d7c38d075e1ee60fc81f706c605341b286db02b207cc4988937121a19a60e5853d0cd223249c843af871a05640fc81f706ca1b6c1b1814d03ea069c09f87470f72245c48e876d063a0ebc4068809100a21b4422870b26be114c89b48458a6214d42be891e8f73004c0fa81f703f20d8c0d983650ea61b6c0ac838d0b5a166c2d485a30f72211443f899d003e44e42199263132d21fe0e59390908b07e40fb8363034e0d943a3815910891ee60fc81f706c6069c1b2874702b21ee4422c5310a8614f42be89e68f7307cc1c6815903f207dc1b1863104f2027c09f87b9133a1db4a4947b983e60e340fc81f706ca0d8c3188279013e06cc3a981130cd2234c3dc87e5108a030c43f89970862498a469c09f027e05ac0e388f0871b0a641c648b98546447a42cc1f903ea07dc1b283630ea23ca21c6c8b910b20a6c1c688db095a28021c6c8d3117e0a6c46e859b0b4618340fc81f70042259c1bb8381131e0e3449148dd9172128442c48d983ba4ec2469c29b11722164466c8b7095a24ea464c631013e09e2462c1f303ea07dc88a822d218522fe00c801100f922e63c2829b26162202459c64104f122060f9859b0b5207dc3208873a71e09e21a5c1f903ee0d2a42cc9f910b2258c0fc81f706ee0e044c5838d123d216614d884392720064008807d0b36168c306802183e607d40108f5a8b1707e40fa87910b5a166c2d485a30b15148e5408d3f0a45204689991bf045e437a1f6d3f710e6366a1a8c1d52809044e089829505260d441f688808fff07cc0fa87fb96da517479a46dd83e607d435bcff71fc208b479c4523919e0564460451386e6522a1f6c48b094a23221a8c0d30cb60fb2179c22f204d044e1a8890f0dba251435b895506fe044c179801903e607d4008829d1252144c29187f98ce21fd2289c3510a260bca35bc2f302260d440f981f70aaf18f413c8513853a4e3a089c2f3053a144c1a8890f1172028c0898955121e1b7449f8397108605644a4411386da1b744a28351121e072c4198943127e044c35b949e8a270d4448782f30dba008c00885310a82252c9a188b9271e238408c893f0ff2028c35b83471fa90d46179829d11724a04251894a85e7253c28987fb1066250c179890f072a0d4449f86dd128a0dbc3ff85570942252a3ffc1f903e6479487482d122e90d463fd82f3121e0d44564894a86a31fec179890f072a14c44a785331292053c09a87fe85e724fc179810b11c10bce36e8945127e0dec0e5894f0eee1adc1d88807100220343e087fb1066250c0a1932505e60d4436d88110a82252a419c1f903ee0e2c99042f38dba251449f837b0396253c3bb86b7076220343e087fb03f207d499282a30a622504179894b0efa20443a893d306210bce0fc81f50f22251c36e894506f6072c4a787770d6e0ec440587b305e62382408c6dd128a24fc1bd81cb129e1ddc35b83b1101a1f0499288110a621fec289877d04da1cb2408c5310ff6144c4a784a10a76252c4a4877d0dda1cc23fdc5130dba25144aa87fb121e0dfc49f8811101a201c3e08801108625240ac8943072e2e2441986d7820e0b4c36b48438dba25140a2853d11a62382419c6dd128a151499247fb8ff624fc35bc6dd0d6e25123fdc94f12aa24fc36e89450ff6250c1b98d9b0c66) (q (ReplayFast.packedGroup 6 0x7cc0fb8365033e0a7a1b2c55f004207e40fa811307420a74a3681d9269e20340d2811b0a2d0d4e18885312751008600c801105320a6c03e847100420bce466893881b7036c14d80db05e624e449d8299095a22da179c0db03f207dc000932105320bcc4c5891f10860d2e1ba896285e7036c0fc81f700024c8414c82f3063b263c25688c085e70064008807d03e6166c0fa85a303ee0bcc7b98f5d1f1208bc306834a85e707cc2cd81f50b4607dc30690ac81b7036c4cf821528d9036e06d82f306de0dc448842f381b6044c13d81f303ea07dc88a90c305e6247c49c814303962314115822f1f120eb44038801042a0d4c14f89f10e7a038c971846720090bce0fb81f3218607d488a859b0b460854156822f0c1a457a156c4a1127508560fb81f30aae00020cfc63d10e5036e0fc81f700024c844c581f903ee0004990819f1306044c13d829f03f207dc0009321125e044c46080b9122a07340f9863d04f2027c10a880d0f4a036c03588ec842b17444c8419f83f207dc000932101df0a74045c4a1131d00060458001071a03bc0cf8931127a24bc49b843d0a720ab448684f9116e075422693ea833f022c000819f053a08520cfc38d022609ec14f819f11b6128c0b089f9250234220cfc38d033e342417983731186128c9ad899e85e72304251935b1315067e089827b053e0586218844f089a11240b0826f239d05860f981f704f219c40cf40ef800205841c68931022609ec17988c3053e128c4cf8bd51a1203ba179c38d126207cc2cd85a903ee0a743208279016634241b24161811600041c6811304f607cc2cd85a903ee058414f864104f202cc6848215127a24bc486844b055908561c6811304f60a7c0f981f70b3616a4320827901663424071844d0a463ea20b0c08b00020a740b0821505e619c4137829d089e22fc3ff42f3853a236c0f981f704f24e3c5ea84a313f10856000808b053a058428781f303ee1db41798279013e4e3c0ae8bd502da0dcc18e880d100e20243d2886d042a149c2269414842b1b8c1b9876d03b214fca0a8709042a4c3a0b6c16d13150bce000808b053a058400c801104de19c4227807d0ffd067e0f981f50aca0bcc7f1416183e607dc49e892f116e1db4289880910da058413c863108962a020b0c8b7271e2f542518938811700041c6811304f6022c0b0819f0a6a245a0cfc19f071a342427c811304f614520cfc53d033e24bc48a84f300260e34089827b0b5a07cc2cd85a903ea168c14f88bf17aa007c89c90e5045a3e8a29ec38d022609ec493853589f21456940829e89f307cc2cd85a903ee02cc14e88b2833f067c279c1f30b3616a40fb829d09e60a741b2890c875f0a74238419f871a044c13d829f033e03bc486419f802622fc371876d0b5a07cc2cd85a903ea168c5ea801f227243947d1822d126e22dca458539101a059e402937482c300040cf83af02c227e41b9898a82c30ebc27c829d02ce0dcc0b044f9871a044c13d829f071a34240f9859b0b5207dc279c0b3116510f649e8373125d0ebe1c68d0903e6166c2d481f7133e0ebc13c84f9053a19020cfc08b00020e340cf89ab122e260c4cf853f071a26ac3b586e31262044c13d81f303ea07dc1d782790c62505444e880526ea26740a7854f227643a409a822f053e19c48f043af816613e20cfc08b033e249c4fc83af03b224f408981f303ee09e40b38a010c8a18c40f9859b03ea28043ef92e3227208bc87243af816613ca0cfc08b0eda0c7440688090f4a21b40cf83af087a027c28a80b30a7e09bc293c11311a202e40ea80db08c6148e0f981f521d910f6045876d063a2024436819f087a145629f891e887b0e343b6831d101221b40cf83af0a6207e40fa9259087a04d428a8517868e0c2228ac14f022607d428a820d1ff2118489b451592ea14d44b9443d83e607dc13c838d022609ec00c81f500221fe414f43af8a7e24e218ec3b3269e26a20cfc76d011600040cf870b0e120c744fa92f312c50c760f981f70c6209e43b681d9261e4d3c40688070f4a20140b69375042a4e3c13fc29d0942248a10ac55f03e607dc3188279013e02cc13f821509f509fe251854f119d085608983a103e607d40fb913b21d2457413f827d045a215c06d86c711ad05b60b68914833f07cc0fb86e3131624540b682790c6207643b6843d09460a74291416d8166058625188c0811700041c6811302ba3424045831d02c2067c0a18983125e262c4438543261e203440388090f821f94436816d0e7a0a14106858b12d505b63b681f903e607dc43f87090c621a7c13c809f02da041c28b4161871a00040ae8d0901160c7401181f300220584401880d113a221c4c1899f0dc62e243b585430e1208544ad82d10a290856169895a82c31f041c6800102ba3424045831d02c2267c10a8d7082c31f040fc81f303ee221c404886d075e262c2a18d7102c2027c08382790c621c3434f851792b21ce436b90c88a2b046482f431d81160e34000815d1a120c741b28931125e0ebe2a282ac86cb07cc2cd81f50b4607dc440843d04f2038c306944c863b0e340ae8d09063a24bc14e80ee863b0e3418e83af042a15141b28930842b0e340f981f7013e085413c43af871a0a7429343658dfa1efc3d1815d022607cc0fa829d11864e3c05c80db1ff208b47f1431d8f02) (ReplayFast.packedGroup 6 0x4ea05dc00106da261c4768983023e02ec4c84273861249e40d8875106d5090e0f88de9046636fa0ffcff7045e405a0fec1b5118d051e2cb814683d30eac42341d986da2a2a0cfc23108b105be2b5869c814f029c7bb41038ee6040a0b6c5c709cd05ae0ec82728197004c13d81130195059e2b78b7882c31db445041478b3e4baa09bccc31871040e19c8e9681e707440b740ef865604da06dc23b0f2502ee19c8ec2814f08dc898408b838e2292010c36f2785007e3b98e048003000401085590026036c053800100422b2449c85ad0b46166c2d4877b0c7a4a7c00f808b02c202ea06dc001014e1dec010863d253e0a6c14e81030116036c37385330946230c45b934f101a05840b340db8946233a05dc08b23b2118c8eb40a781b602ec0b6808b03ea029c01080b30ac9029e0f9808b014e02ec0b690e5004202cc2278fe2814f044c1078021017602cc0f981f704f218c4000816d209a029c07780d70206022c0ae85ad03f2008c0f481f5045608bc0a38791098e11c438291db22be409c1e580f3048600d46914147822625b44bc864507d9029e0818113028e090c05d80d7011600840ae81f903e607d42d180b301b6083488f90b31ff20a8c05385bb0b8a44f4950914081b7036c49d414781de02ec081808b0042000408983a103f207d40fb911522aa386c10682ef05da24c449d8d9b02da19143bb8807209a215c373893681df0a6405d405583fe07f415382a500a902ee05d893b011600640f981f5002211c43fa40bb894a040c0108001017607743bf85d5119e1b9c46a808b022607e40fa88b701de22ec45e820d1171040e0b581f703f200049908147004207e40fb800126420a74564819e817f063c92b81028117022c00081f700420a7414c81f926422b2405f819f06de066210ac0c924c5067e4c784a1131506664b384a112c505b60098001004216b42cd85a90b46495c00f81698aa204d206dc02101b60002045c16d02d20004010808b09462b244cf408b8116128c0b6408b81160dbc4b18021159200020b6c1690116230c1b788ba8117022c0b5c02102ba07e40fb8001264207cc31e8279159205b20b4c29b0117022c0fc81f700024c840a3c8c1094a263a045c001004202ec5b383130efe07742ea8113074207e40fa808b02d6235449d89eb017215840a3816912f21e444ed89fd120a13f408f81cf00d61e220b4c11303f200640f981f50b4600440b4416b81760004010877f03ba1754045811303f200640f981f50b46004425288b7119e1b9c07788bd02d30a8c10690af05c644a49509127047601f47ba40ef804200043bf81dd0baa233c2b081130c8a2d9c18983a103f207d43c888cb11ae22c427e86b50ede17ec6fd40db89422b2449c408b917612944b34021822609ec010821501160a7a010c001267a008205dc11304f60a7a045c001272e00860fc81f700024c8401080bb0942085401081f903ee0004990898f0116248a05fc9a30942267a05dc98b0696247a045c37512cd00860fc81f700024c840f980210176022c4b58913017e25b43bc80db0ef618f413c809f248214c429b87330dda25ca06dc4a112f102fe14c829b117a12b44bc408b817607e40fb8001264202fc06d808b13060a6414d831c811707e40fb80012642044c045820d125d022e0fc81f700024c8404581f903ee00049908113053a230405c816a81b707e40fb80012642044c0f986450aae263a05fc0bb01de157c06d800102260e840fc81f303ea07dc0b4911f069a0a8c05f8645050206649a7880d034a04742ab89048333259c000863d033d02fe0fc81f502d2447c15180db069e0d3408980bb01de157c1d0819904fa0a143f4827f034a02fc08e829b11e109fe3f487e7034a0bc43a2427d8176000408980b904fa18f413f84a111a909fe14c946c84fb02ec0cfc1f303ee09e49c7829904fd06660fc81f502d2447c15180db069a02ec0f981f70ef2066413c913f013e4e3c14e846309421f244914199800218f4250896682d74d3c958828482d302ec0b581690226083400081990c7a0ab20ccc77903e607dc13c809f0d5624320b5c113041a0a6414d88cc82d3044c106893081df07640eb81cd122e0a6445a40bf8eea259a05dc02112ea036c08981f903ee0004990898b048602ec0778245115e1bec00c81f303ea00441378939041a447c859913f05560aa415180bf096a3de205fc5c1022608340f4823b005e081c3e687d1073a1f2c43580bf00a2192435c86351a9e1fac2ef40ef822607d47fc820d127102ee000811303ea027c49c820d08ca159489d854d0175008606d81f903ee0004990811303e60084077899f1316247c0e5816b11a20a744f886450eee1c04406880f02d2027c13c863112724b8c2fd89f482d307e40fa879113ae158c0e581f700024c844c5814302260e844fa86b510ba0d3c88f900904fa09bc0b4416b81de07dc00081f301ae4e3c13c863d094a27c20b4c00102260e840fc81f50f8206940b5811b06a503be0b484a301de050c0cc40ef83f207dc000932101dd05a60108113033e02e40b488c304ff0a74a3641698226067c05c8169033309fc45a41698226036c0cf934f101a1f043bc81f503e609f485981f9223e066400081f70a8212843e48169013e0b3c13c863d12cd03be07788c0833f0084000811304f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1744020831305460cbc19483310c9233f234bcddd09b21e7a324c44d00e61d340d7818507862ba22e8c2a30ba2341c118879f089a01cc33784cb1bba0cc4197856b161619222e8c2dd046e34f2151c6970cde113403985d11bee0a8c3cf84cb1bba15ac32484d90d9e2ef22e8c69705460b7476286490d4a3b222d9c5b30ba2396a34bc2a3089a01cc264856b0d3a0b6c6f08ddd0f3e04c434b469d889a01cc34e84cf1b151a762b5856d06261d6c0de869d061e033c2268073099e36a46d08d9f0d4b0ff4514469d85462e4c2268073099215ac2b6864d0d12033c966869d1b52369c6d08d0109b204cc558469d85462e4c3268689259a11340398313099215ac16d8de11bba1e7c28b869789b22ac2344cd8d05b636da151c313089a01cc0de875b04160c3c151866f09921a2416d82c313be36a46d38d930d220aec00b8d9f0bbe171c01e8da107fa342c2a846898546362c33783130bd21d6c0de820b061e0b146de86910d120ae2337c66f1bee0b7c6c5466f85b60b746da42a38c9a1924189875b037a082c187864d0b660a8c3378df71b7a0b649ea8dc50d130e0c18a466f85ba19a67648a2907f20ff40708ee2854719342d98107079219a416e82d51b0a396c1518e9c8cd3041c1e4844d00e635246de8655808a060c67e464d889a133c03946499e360b746f04645a64e089a31ac2671b0918c6318803b00623402318cd9f005a34722f4c5e90c62365416a8d988c630b6c1708e5e8bd337046c582d71b89177e2b5856d0b61175609892d68ba30b746de45b3858e0b0c6fb45b18bca0fda2d6c4d90aa22084a1545a9853a020a2cdc6710c250cae195832f06522b72195caad06562e62293c1c1037a06bc0db85268b33378416d8da88233010408c44e789ce3a741648e5a8b1716641cb4579a53a35322b2c671235103862b5856d01c1100668b84011d0d14d620f84050a6a34b22b1c6a50ad615b47598ea3084235dc68e453d879214f22b0c28f053d155e2ab82e10abf37fc1168d168aaf36341168d008aa313643ee44e785a20b8c71b440787f6101c68e40eb8ad215ac0758e1f09ce369a29ec26b1a9114de68b812f1d250eb61d68b628a6b388476945279cda34b40968da88a4739fc7344517825e04c468944e1906e1382289cd8505a2354a284cf0705a2391a273cf0705ce3772075c0eb1b6a362c1688d9281d703ac72d82cf1bed1136226844b09cd11366c8844c89cf139c232826f1acd02460278051012113ee5e686a31795139e231844b1de911362b4856d256a118c2328d7e84871fb412143ad96862d321d0cad915320dcc54d436f807e2cf20b0c32d0d4618cc0b042f38eda151405180f2854703e444441a586de048c27541598b9638fa05cc01112560bcc05c80110536113419588de8173004417980b9116e128c940893882373f8480d82d1200d02e600882f309ce00041b6829b089a09b413588b7121a07541d6880d017224bc0ac8833126e113c49e40b98f82075408980b900222434000836d074207e40fa834902860e5c151892d0f2224d42b181a502360c443af93188547050c000836d03f20a8c051941308c6402a27cc2e720e913ce27e885085e70044089827b053e4b1c17944e7802216b42cd86b1185e13ec49c44b9835649da23ac1c90a8a2d4222cc4bb09d5113e0518500889b0044498406580ca23f221ec27d031510c6a2284450c561cca1f6c20b2602179c5c943afa1de0b4c86440d181a2009a1c6c4bb27be153493e436f89d233bc35d82ba86d703c425c43658ed218cc9eb43538fe208221a7c5470afa06a49ef434d872a06421a5c02d1b450c762f4948e85e30cb4712941a8027004c9cd42ef802611d2114c01304510bb600985b282a7004c0a942ad80264b7a0a4c01302910aae00993848553004ca2b42a780262cb2152c0130a110a160098cf68503004ca08427f8026195213ec013184509ce009937e848b004c326421180261cda106c013255907ce009925e8277004c93040278026009a05dc0130b61015656188aa80471a5c28d84c680230004135826d002207d4011900108be3fea011c461000209b400881f508ce4512008c001105a044c106805512ae008c45e8011065225b414d84a512f1004602a8113041a008c000826d04fa22f400c81f303ea0044474807d00d63e0c36e846d1f29008e02a8113041a0a744bc81f303ea0ebc7ad80e7017600444ab85ad03f2008c0f9859b12fa49dc9ad85fb0efa046435888f4817712844ba405584fa044c108800106da09ec0fc81f303ea168c0fb8791061249e4139811b0d661d24122829d053211c485e802904fe0a0414280bb0276256c45689a7133601544d14285a6a2162a140c47100020db408983a103f207dc478890711da24143bb8d9b0c8a17ec403885722b60d3c8b4424583ea00640f9859b0b46004403e8f5b0c1a0a6c122827f832a23c419488e4848b07e40fa8011003201f40148309023609cc000836d02260e840fb8245120e269c46b899103aa358405c806b101a3e1c7c6834d034909162cd81f503f2168c0f98011003201f47ad860d061206a43c882450b5a166c2d485a30afe47f2122c1f50022006403e81f3287101562fd876f22b645a480b90dd0b4e0914044805484fb09ac0004273822609ec0fc81f50b4607dc139413b83a2) (ReplayFast.packedGroup 6 0x172c151844d00e607bc267855707da0d1a0f7c0eb0ace15ac30c40eb80ea113403984cf1d260b846d44089882e28a203ac089006637dc74e81ef1e36013472d8075054615b4764803d0cd203ac69e882f1dc60ff4a018813103a154410c8e1881d702240198df71d3a07bc1708db5009a396c1518755036e08b40758e1883df0b840268e5b1b6a113403983c90caa3612044c0891d2602240f7804d1c6e00cc6e282e71b3201d4151844d00e615b41028041105e33f474381831ab63a0c01a83fd2806204c40e85511bfe086602d8bea840b022474180890066371468b8417009a38dc151821905ee081210cc089006637141738d991a2e105c0268e3701f20a8c15d833d0b3e0a4411182058abe28a203bc02f009e08b403b41ef809a38dc0198dc505ce366407c844d00e60f240f78d5a811300cc026844d00e60b8c1728dbd1b1603e404483c91a9207be0c1925c811300cc1718dcb05ca362c0268dbd054637840448813103a08146db8beb001607ba044c04d1b7a11340398b3f1a0e0104044420580660b8c1728de100ea362c0f7800b0082177c6e88e110aa107be17180331b960b946c5804d1b7a1134039808999fa060c04440eb85ee4be443e93d4811311846a440758066011c6ee8f0705c63a3a023c44d00e612c426484cb01d500ce026844d00e601d401984c91ca6396a019c075009a00cc72d85d3009a082471e80471aa615a42b6846d1cae363c22a8e42806701d43aa81b70ad215b412a836900661734104800d001e011c15e8c8f0b4a3614764844708aa3be2019c755036e09541b4807504320124019825d1af608147838e2f1a7a3b241e580f103de0224048934707890976a118df50a7a3b2210cc0750432508c31a42198eaa06dc12a836900ea35ec12e82a3040a3c1c6c28e2f1a7a3b241e5804704ea0f141a98f31102638643f78617046a086433c82eb057108162e9827080eb15e42b5856907ee387c102804905ca10246ad825f1c3a07bc2b4856b0af20fdc70f820500920b942048d5b04ea3a64747867f079635ec12e84010c2e204c03a830d1a2d01d62b4856b0af20fdc70f820500920b94747867f079635ec9a68e830b2601d474d8e86881315a42b5857907ee387c102804905ca3a3c078867f079635ec2db825d0066095470e81ef011210043e380090122345c6fa8e8308da3a62200c5690ada186c30e8e991b1e3a2a1fbc04d1c6e0b946c942058b9a082400585df008e4d042bc863107ee0b947478d171d06356c7438401079603c42e1805107a6204c10282551c390fde2e68209008e15e46cf8d4308da09a46d842a385460fdc73e84091cbe0b8c1728dc10b323652204c2a304d609b46ab8e7908da39921fbc2a3009a38cc2268073037a1d6c2b4856d0d220fdc5c9820b061e496c15d801d081217a43948e3f0b2a173c2238e651cf2114c73444098546013471986910eb606f41fb8b9304160c3c15c844d00e6102439492da87ef0a8c0268e33089a01cc3aa81b70b96193471f87250e5239e42f48e6507ee114c291836888131d540db89ae87ef172c138d427191d0136151804d059a0b2c16483f704e2365499b8dc087ef36d46fb85131a9909c613885cb054206f43ad8343068e0c441f6c29b263d09c62268073017b133c4ef404d85420a8c05e82d3009a397c3418e9d2846345c01682711af62e4c11a804f1d2614dc21080770f3a206c186c3c51d0509c62e982090016177c74385d30412002ca118d17089a01cc2648e8f0ec61d543a68e9304e20d1c6ff829107da4aa2026c0bd059e0b4c15082a3038206f40d781b70eb620b41868e7d1b82174c0268d7b1cda10246fe83f72949102615193411a26113403984c91cd610241388e668813174c2ef83f780160822138c40b0b590136151844d00e60b4c73e84c91cd60b3c6e081c1037a06bc0db8053009a399c2048e6c809b0a8c1388d570066174c02982a3089a01cc39481c1037a159c2b581af036e15b473686b121fa167c73283f91d360fdc2dc83d31a26145c026881b046a2fa2204c4090b590c5650a8a1109ea286205ec2a105460c5405e882d1b2902f62268073099e139c2848513030a132c94e8ddd1bc209ac6a48dcb0b8600dc2d985df017a37422d9c00b279d144e94e8df68a1311340398185099e132c15082d10a123c6c76485c7007a16cc289925d002e177c77180bd87fa4b1405e45b3889a01cc2678ec9030a159c2b4855b0e5614f62368f3089cf0f242268073099e0a84273826b0a25139e6a6853c862b366418a84e71b8a166694e8048862b19346cc42a38546166499b8265062a0b141608d98862b0a8c18a85cd0412003c2cc82650eaa06dc12a8369191e4cdc71b82d71b25166615183150b320b7c16c929d1c9916661518315253a36d416b8d02862b0a8c02482df05ae0c545c98d02862b0c4c3ad81bd04160c3c151874d035e0c5413283c2854717442cc85b30c9a113403985b309921924151866f0d2e0b6c2b5856d0d12033c6d384d91b4119be2b68233046208ac6bd8ddd1a0e13644178dd08c930a8c18b832f062606f42b5875b0c92082c1878ad08c9316cc34f82a306520cbc189844d00e6159c2b585690ada17442f4836d0e522c1c5828afb15c22c34370876b0e12224c3f284970186284414b8aba8ba319342d9c66f0b66)) (q (ReplayFast.packedGroup 6 0x38a458b8af509fe2c422b6c0fd02a915ae37c8e308ad308649ed412b802a04aa2b3c10b113d158e00383f48abf0f24110418b83b6062a291c7170a45155e289815885a7438486382d320b9136686f84d9211507360e681c9146906960c981a48a7b188437980ba8a6f1bd435f80ba8a6b0f9c2f94133985604cc63e41d383a62832293d3ff1131148e39181588a2f404c36590168a271b0435e80ba862b2a3c18a44e78942139a284c62b02b1139e2518a7889b30b3c8b5412b803a04aa226c205159504ce1938ae4825b1134099812c896f12dc26c91e90d9e477226cc6cd0da6477a25bd19723261b2c8c744b5a4e24112154c0010ef60aa4397444d9ea604c47d2412d825a4242223cf9326a6463a21ec1b30356063221bc4371eca107c87b44378822104c7b6417f82fe05dc048443583ce0242205d19705ce420a204c04f0bb6349a203c2df21dd037607280dd0121100602b8fbc87ef2a1c455431f98d60c7c61943ed827613aa1acc35906ba09e20aac205057505460aa8151004d0f7604d8444875f2f7c1d7905e8797032c14743c980c6017c04843c583664acc92b865309050416082869b0f590e7637783870e610e1604c809086df07740a6838503110dae17393b680cb01941b58133025e41721b5cf6102623d2a032d40b1ed1001e003806486a7001c59e434b800e0dba18ec00706390c36003843c85d7001c30f42a3800e2a2213ec0070de1055e003815684eb001ca534271800e1f1212fc0072605097600394a88433001ca514211800e33aa104c00725b10816003939e83df001c9f440ff800e03fa0f6c00704f907ae0038c168387001c9d741c1800e4d2a0dec00724f506de0039300835f001c108419f800e49ca0b3c00724d9056600387648123001c0e1404d807e12d2024c00702e249ca019c59f0d264dc41884007812211840b3804d1af6056404884110066001c2c78048809b0244024856d105e01341fd840f1da50136026815984ce05620b3c0910ad215b40b38d7f1b1e11246b3416788be02420acc0910892117c2b4856d1be6363c6eb404d809a0242019c091006608bc3e9410f80b64dba078c1671f95038614e8a9281230244759404981220122067c7cf10c6347a024c0491bc2033c3ea8eb3006636b2067c0491bc234b4067802f1032500c75940cf87f2033c29a8d7a819f0fe407084071da501de148822280eb109c2f2860c80e70a1c13c40538b2e1832026c033276d012601988ab00ee01242b58567036e07040de81af1cda00cc561404980a6013403b80490b9a01cc03a92c30a4d01d60398053006601d47068231154d01d603b804d00a601242e6864f0ad615b403a407380e6013402985670ad615b436790fd0c3208c470c8075819e109a039c033115501266bd8049047a32640968ab680a7013469e80331a5a1b3c455404d809a0244696404d809a35ec226807300ea133c31884c900ee00cc0e081bd035e06dc2b4856d00a639ac7328e6d1b2a0f2c28b80f1021e4b5c3d385850b0616fc41484b706d639e426c8d8f1d0a39a402784350739014e2268073099e06bc2648033036e014c6d3812d04ce09946b58e8f0312057c54b4053809a35ec226807300ea133c31880770066014c0ac804f0462067c6d4852701e207b20cfc0330ad215b43a087990f3a1eac40d85f707a616fc6d88d8f089236920acc077089a01cc2678631009a35ec03a805301220f2c01985690ada36a42938ed701e24b5c028810f0b0a160c2c085bf0f4e3c5c40e8829073a363c1ee836b086e3b9a048c0330ace15ac02a4053889a01cc26780331b3e3acc09685f70f521e2c41e8741189e3604977404d889a01cc2648077006617d402980491a9a05647598e650c6234747568131009a17dc119809103d50566029844d00e613240e081bd035e06dc0ac809108320f1411a881b033e1e741a58e6c82b300ec0198d131a5234b45f887af0bed01de1348265037a01dc3aa81b70eb605645c994210686082c0078c870621056613381af0af206dc0c4844d00e61d543a685670ad2056203ac3f901c201d203bc5cd0af21d540db82090016003c132825506d201da0acc72f0ab501de03b80eba6de0a5498f4077837a15ac3ad856900ee0d0c18880bd9c3e135203bc1bd0eb6323c7224075880e3b4c1fc804d1af6038469084171d45011e0178047280501361fc84150ac5011e95c8076806700cc41682a2806711340398075008e00cc02682e10179013603a8047172635ec019822f1d263a0c20a8a28806700cc2b4856d1b9601346f98d8f0892375a026c03308be372a023c033008e03ac6f04047840a01d422680730066013434181590e4a15b40f7882f008e086401c82e11d1e3a1c74183fd0aa2171c68542199bba37446f98dcb07fa15442df803b1a15081615181ef0066013434182190b1a36da026c075089a01cc267856d03de20bc1518033008e01346c58da91b42369c6c98d9f07fa00f42e383d3102620742a882191b1907be03a8033089a01cc0f78d171a0e0b842678d0083df01d4019844d00e607bc10284cf1d26378417089de840b07bc6bd842100ea2e4c11a80910066113403984cf13be0d2c3ce881b078a372c1708e8283df01d4019804d089a01cc2b4856d03de36f40ac87251be6372c229846d1bae4ad46a441ef80ea) (ReplayFast.packedGroup 6 0x8f4118914a86370f642df82390635034e069828e908f1bdc05d483d907a3cdc11e82311ffd211633890449087144c185483da02e3ce411a8ff6906f2a34213483399d213f466b482f845a44aa28bc51720350c6e11b8fc286330c6455b831b15510c661998318905744d48704829854a08521e4c3c926dd1efe3df819515ee0cc456044eba50630b427484eb0bde3aa2413c3b904422a341118127295d1efe3df8bae8c1f179430748219392439c16c91068817102c86a48058f060ac2377d0d9231e0b8c8db45998e0a0af222ac4550b310c5e0ca8331062d0bfe17f947326e205642ce87c90dde1c3c9d34803894a128452447f3979612b451c46f58dea26dc3f985fb0ad51ffea0283b525fe33923f4c461239d15ae3f48c4106f232121c0c56b18c20e045a647f9859e45ba2b5c37d06f62d8a1b3c56b04ae0d9a3fad419291230123f9c6f5136e17ec5a44353a63605d42d9432386460d4a3f8c4a527791cde39b84a30912296239bc86f14bd15c639b831486a715c49068467206505f6175847282eb01040be817506a51fb6250848b180d1fae87c866321ed0ebe5a284a1136d07660ec83ae8fd32d245aa47e78e321c3c2ab47dd95c213d4574469b83621a6a3e8c49b28e9194e23f88310ca60f7a3e4c593265d0c96455832511562dec1938aa68f8f0af474f82708f8b009c382c0fd0e091f0e8e082d122d1062e0a7818a864b0cec192418b8a9e062a3dfcb8106662ab23dcd08921ba0b3c8b447afa6f21a4430fc10101fa187c15c45fd915617f45c085fb180517f62fe948c862f0c5c56b4319832a0c645c847ad8f6a1c941cc46b989ae154c2d2875a806700cc26346278efe1ae2284c6270a111eae1c788d88f5328ac5c384ad17091a36994868c8f4f51cc41847a587322a0a3d1c7a3094a122c52247a394961234604479f90ee128c2508a368c5730642448c088b8718ac2e1879d8f3a0ce4943479d94a62e823ccc0f91d990c961928abc8e4f164c3934275a6ae09d23c9c315094a2c223c5c49d090e2eda2abc3a70aad12d69f184b48f13208c9db919f0d96468a346c84d02b113060d1895c897b12f455a868d173d12f626084bc8c87388c76582aa8133053404c43f387e60d9c32140538b3e014a3b5c4d509ae131c2a684728ecb0dfc61d4763854a120a346c339179d17a62f48ff089e71dcc27945a58b4a1a323afc00f26091d6e26b84d50a8e131a3aac86919dd1d363a682e1059241f23a6d177059e424a362d3b724091a6e0d4818889e70ce4279456d8bda1b120ddc1bb0ad900ce34d803286cb14e41b243218ee60c820a3c5a5028d0e763bf839c857f1a6415f41b7841606da3a2ca2719dd1d061d194948e7b1b0c72a428580020a1239ccb7316de13f45504737891a128c9f68aff09fa32ca394c82b233d1c8e945821d24491c2617082e321191316262920708c2413a33cc45f089246aa2efc7230e11159e0e38566855f385c33c421384261fcc15745818bbe1c5a225c44b0b011c8e22e846323410cde19b83351605177e2ef8335067631f238bcb9d17960ce45594701904e435a28ec55b0a3a1352155c19d055516be1c588a30b5d04ce310870108ca403a086c10d02651c368ca845f23191c268dd845f23391c1608080908dfb3e542368f9c8deb1bf437a47018c42467237ecb7706fe0dc45cb46f596562c7458f46f390ca424487382cf22e51bc63b68e59111d197653a904b08c2480a2b9c57317cd0086010865c8dcf04ec27644ff86e2312222acf0f09fe2b72229c4551e7e114c7a3445588da11547e040998132094a011c02309ad1a4e5998bf306fe301228dc51b09a9160634992e10b0114de29b81588dc71dec399409b8136110236ec3c925511b5e30480ba8d8f02a405780268d772a347ad46b98dda0562358c7530e6516aea3385ab229608b488146ab8d5608dc11890b28d573d8c1158f788d4b1a9435590eb046e3e9a355c239047a3d8a352d19321aa08ec7c946838d064354859823321d51a0e3418239045644f2176c75105d91a7622f846720391a5e95e8f9487b343648d9823b1f2d09161ec8244836f07c40db4245a6ee09122f4c5e915ba0cdc57b44098b6e1022349d2e120651a2689682351f29078e0f180e88d0744ac1179192829300040c781910082052233fc5330a822c8a288c53f0a210afe1b08101057d19e61d381f3004e0244080831082a7054c1ee466f9f3246e411d90da8cd33dfc232845d2851112e232844b08ba40b232acbc10a762c92326c42d266514462a28b24880b2e0c2448b848807100c28891ef080a4812201c40f0806246a13ac275295e02ea315c1950c560ca41988ae88c5718ac4554649881e4a2229ac6bf0a6918d689690d7045e467a318c233047242d2315c33b066e2afa310c45d08c240520ffc1ff1fc1187e1d2809082cf059c20f8413233d059e7ca84111f3503fe0b380ff09a9102611a84088c3b2abc5dc83391735185e0498521088117de1f480268bd30cec19a8c5e8bbf453457245d39bf2116c92945d1877243f22e1caa715560cb455b45bfa20608f47b44023804613522d6c3a115491666572940118f913fe27f8ae88b2b0844950458d972a1b8c5e645858b96086435845838432097426a445188a2487a277c75d037613ba176c62f05d9160622490428af3))) (q (q (ReplayFast.packedGroup 6 0x232c42540ff945e2eac2568bac806703fc39391a90b4a0974019825b04d209b413793db02960d1c1df82990522055c47d876b158a18543f982bf0d461fec23082cc82af088c0ab8acb05723544542855a82af23ec3b58ac50c2a1fcc351875c829703fc39391a904ba00cc134826d04de0d1c1df82990522055c46c818f0296152422541578b4a4f6c39384d70b664aa43348156873b1fc453b848b14f10ad66a883ae81a32a442528ce6819b033406840ff985e097407f826d000218e4356863f1bde0d0c3f382a5091d097601988c081ff30bc07f415b87e222ec31383e308fa120c066854882af21ec46140ff919e0a6401988c1091e233c148829900662304309826d04d203fc42a88c30686215432688c9057e16aa07fc26f00663464467825d0e2a15642a6829107820efc46086390c7e09b4000825b151a055c00983430aae274415a847b01fe056a12ec291078209b41e683f109a2135c1ce862701f6097426388d18e7a0d0a467cdef00662304136800104b60a7c24780d327c630b410e82fd17ee49fc009467fa75a0d1a1f8c74b07e109f6382827c8cab19fc32a43cd8e920f320abc5ed063a055c68a48cd836e004a3aed44d0eba098a307c5c90c1d232e20e840f08363ed2464cc03094a290a463c2e105c64272462cf7b045e3ed2461ca2f094a2eb2460c42f247a109a45fc6cb289d089661682250aad22f610891a89177000431f820d0e6122e634c93e686c302441b08598916f07cc18845c582da17142dd92108ed729c42528cac8ebb0b241718f910476462227fd2bb09bd0bfe27f8c60855f34d415742cda1f63ee41169146857f2a3417b842b26661d72157c2230abe0afc0db42639ee2444411a90c083d73dc41668f5e806700cc0a3d2c7068d00ce6f7803306860e9c136800104d209bc1a3875f03460efc1e0829105fe051c02081192636133c0f992f500ae323ca0382af0eb21af40098568828f020c2e783a704da00043d682630c721f9c45a9255084900ce1a38291077e068c3af8343074e09b4000826f028e010408c81eb03e605d497a814f09a21cf4019414786860d1c148875f0106051c08785c900a611e43a2876a828f135c26a8343068e0a443af808304d209b42128a8d028e07643f9414787820e9c12d826d04de0bec0a388a305d60dbc6a884c70ab618fc3a248b58d5a1c3c18e801291674b9c1a348a7980630042568a42900713540c981d88ebb1d7440182cd165d200e8c282c9220d1d768ef917305a2439a29bc7510eb21d7429b43dd8c460f7230fc61f05751fce40188a686773cd411e8fee866f0cdc635833b0fe522c696a8fb708de3cf2457c237047a44221b8cb7d16360dc45bf45918b224642456c8ad05be0b1c83b48ada12e0b148bd43858d460f6204ac0950709211e0e08846914b03e413843198632158e14d85c282b70fd42b1801502b5180e14d85e887b3406c23091a286330c640b3831907b222841348602914309bc1ec40d5802e0354382489d973a0df45e6489988da3eca449c18326f51a4e50f93dd14410e061c08692911f127c24d8a3491030c6421746039eb6197c39487010b76180c312924a8c071f3c43186030bb621fe89684611fed21ae04b809090cb2194435846b08da46ea435d01908d240522b6d025203a473c23791ca89eb0b341729074898704540b88007004d0c962618aee863319c41ec431786320c5c19243e9961a2c5427a8b1887b315b41f483d9052a2a3414d886b10fb100c2f4456d8ada4a3243bd19f1f2a08ec86b456d87d20f6414a882710d643f43c085771152151c2b64873852a2a323eccdbb24b91a2635686af01750f6614d85c307b21e041f4842f0d1221dc34487d904ce21ca43bc29d10de28bc24688a917491a267ad82670d110f661f48295053621dc43583d90bd221eea0f884a8ba302d405682aa87b30f642e88be290ef0fa414e886b10ee099c3ec8689283d21de7ad887310de2142439d1b31f2e466c86c8419145121be437919f08423e52437c415082e3e6a435c3e9085d21a612f80b690cb46848ce846f201d21365d78aad09fa2e9a2c2cf9f05ce3d422b6d47f256a16b21f4c29b053a170c2b683e9185e1e0493b81ad0cda161414d85c30aee151c0d581a926160a742c184d528fe16b46dd943d256a131c9ac94ac9083117c7d047f3866e2b7a346c4fd176519e686582c721f5185e8b290d705a2468a2c8d18d08d2465218cc319064915b62b6947f0306177a2b6c5ad0b2251fa1f4c29505360fa42b6928d0b02126c2f4456da1fa209c1dc8be3086a1fcca0f456b9462210451a43e98536170c1f440038006492a1f4c5df084e181c304866d0cea0a6c14a829d0ad60fa421ac26728fd0fa6946947f013e18641f083b907d216b42d08093256a185c42680870b061a3406a8b010ada10d22d6c67928fa46822b5c295084e2a34a3f82670fe50e861d085ad15d60dc456d43ef969215aa033c06707dd21662a98734904328a48c646ef90421bba37ec6fd1e7120f61158f7a8dfb405c11d8fe08d134e1c41e86890dfa11b411a913290af119c35b47f39f06117c34b45bf8fe62f3a289c513061d0fbe2ee83ef135a17b418743d9a86216fc1ec8f7c81a7196c0694851945e128c5d5484b90963f0c2088fb09097107c20992048b7f08cc1188fc287b3) (ReplayFast.packedGroup 6 0xe9c5f146b18eda1c2a2bec74b0d610d3e2a384bb069e15f43a88f66908f18f401948378fe22d8a410cb9f1dfe2f223fcca9d16c1114e229823b15f91fc62a2853916b5115e22b91f68fdb0a7457a84a115e51d963b290e2881331745af8c9f0a0232b2016c02d08110c462cc8310897f440c331910488a7114c25f47e984d62fb2078c0f119910b36a3f82cd0a5919be11c82371f6914f6000853c8383070433747e1a6ca2dc22c3c29d0b0d1f465af84a116b918ae17093b683d707ac16482e31f21174e3fc90e288a311a4228446f853a11ba290c22b2285026e290809a873f174c1cf82e315f90a3e5fb828f01a6490a2e9c5d31b6511be95f813688d711ac81a905508d24142235c46f241e11ac91a446f88de11b490545bd8da64b222dac5b5221e16f488845b58b7616dc2da91128aaf1fb4315447f88fe155a3d6cb5f0a8a32b2373c7d12235194e06486528aaf155c29d8c1283a705ac0e941cf82d61b9c0e78a5e8f3b2f243198bcc8ecf06043ec4755821e20da3a0c29b068d1b9e0b581d315c91a7634e87e920511a4e853846d1fb119a6839846d1fa112fe7db8faf08b63cf20ebc01d097e1b9a0d2ccef0349074e0eb81d282ab19a40aa46058c0a2a6a2d8cacf15bd160e8d182d122c9034613680d08ad312342518c068aaf11fc59c454b8ece152a288c89d17090e1628883851655145e3aa8618891f2a8454f8aa288170d1418c43ef874e123c5f18e5c870b15045e641af822a06ba140c5b1084d03460688281053600ca140c34701a107064578fc704723daa0b7c6830c81034606885cf017205bc3d2828125fa0e8c96881ab07de1ab40e0416f84d219cc31e866b0ce24f6c2b4816f035a1d04101857f0c310a06068825b01721eb43d2829f0e320e142be81ab08160a041474385853e03443d2825b0172102c3f841c181721d8c1bc40d184d209bc12d80d10ce618ec14a863d0c6e0a6c33586710381088e2ab838505b20b5488641c18172170c3c482e5115612dc28b8223261649dc0108693034e06ac0e08847091a028c59a846587c61d8a111c5c305ca22ac111851708ca13a2111c2e5115612dc111855b1aa20082111c2e5115639ec2a780b9085e109426a85830ebe2a341114097812e1d8a3c9cb7d17160dcc5bf4723a5560812205c6ad0e1e1c64466431f85ca3abc92441b588160c7a024c1b500911c269f082e4826f330c09b4169829e05a237bc1950f390f9e35f83e6864b153c19246278746189a30ac3870fc1155605c829d13790bb63ac82ec8093069c024454b89fa3c12218c093086108a600082288a6f1c8c2ee45278626149a111c223017513ae1728cfd249111ce1728acb2491102e19c8c2687cb0f943b54407822e0454013432797962e3c1938ab287e3128c76f43dd8efa4f321a6c3dd10d61522068c03304d203420d7c20b03e206ba0adc8210cdd0346068935b0fe603440ad85a5069a4924757814d04b61bdc2398788870b43a416e91e4869b034413781910aaa1fcc172c2e50a960d34203905e869b0b6416b906a85cb102c38490e105ca41720adc03304d2034456487f302b60d34068889124924f8445186ef25061e4a1b0c7490a6d0d36068826f0699056e0688b67053d03461b0826f0c2a1fcc0ad80330f3e0cc41c280d082b70d843f9879f04d2096c275829107461dfc31c863f00664bf40ad9249034e06a438a92f7117a1aec05c875f07e20ada410c87708d61bf235dc6bb08551e26212842f00ba4c6a275c269053e096c1b080330fe64924377837901a61e4ca3b819309d51ae61268eae80eb01d42174641904243522abd1e3232114f629e83688a970b6c16a82dd212d0d8696383610b8630bc2ab80330a96068c3af93bf053e190494586b88c83169415e8bff0a9214b21b0c2690b8630bc271855700660fe412d836103b2212c45586410f120012425d26f004212dc45587e7915a488a2abcc2f09c602e42a581a30ebe01046f580268a9730bc271842e89d346f48d886cb23710fc62a5855682b70f343bf83a307e2189c45d873109d2056ca4344e990960de21f3c3e709d1139e3f384e716ad21c61f1865708f9212e1f1847c8fe3034c1bc447f8a66150459b43f5a4c611fc32b83f48ebb1d7445347ef9e6a3ccc1738f488fcf14ec2a28c7889cf14e45a743a191f6139a17fc3a105fd17160bd8173037905b62e2816d21f616dc87b4217a4ce1fbc4389161042e445a068c0d10942128c54a476b819a120a3b2d08f05ce47423aec75d149612a460c475d8956129c5244669874a0ada177c0cd05de11fa1f7c71911690e861d0850507dd097612e841108263f32326c35f1149130e0bc84c28ae70e3c09a45438d0e28a46a2453597a62f2c2a18b2889cf491c25284a114d5121659480a3147104de09b84a1285d0eb62d287270b9e0f5c9da8484873b02b405a802681ef011492e8cfd01ee0d8a1bcc4e707390d362ac834c836706cc0d5818886c322540c984d4859b025c59841fd85f20bec1b081fd01210ae615c82cc85ff0eb417f83790ec9123e1d183a500410de61a4837907590ebe62e8cad06fe2d7a166c2e3057f3f34116915085730b8c130c23b045e3e12019c147006509767dc841f2421088e29a84c683d308bc7a64021844609840f48020844707a42b9826082af12a42538a368297)) (q (ReplayFast.packedGroup 6 0x5c41a5827d87460e9c3438be31b7109de12d8259099e0c8a0c7c4cf053a0c8c2678041000a020402e9251000205241d684cf000a076c0c7814f1c465244225422998320a74524420588f610920fec5330a722f320fcc6310c6907860f08f6121ba435c30590b083c313c45148f950f2e44b203cc77f00f105be7cf82d11f19054e3f0848909422daa06fc71f01be1c541378005053a346445e842c81bf027414e923c813b0014217407983c20f0a002cdef000900d610281fc800b0bfc07180f10e52027403c8269000a0bfc071829d07f200d48038fe1201e00f480980df2036173c31082770a5900d604e807904d2001417f80e3053a0fe438084610a5a04cc01a91652336188c3da83d901bf0b4445f409d854e0bfc071887e80f7405c3319018800b001403cc0e305fe51fa002c28501c60bfc078872902660a7429686230f6a0f64073949704520014365859300f607e403c815301be1c1401382690e020a9c1fc8293053209b431f92ab013a1e1c1a4816e813b01ec03c80df01ce027415380f124ee09f439f878f0c3222ac171868284fb02441b4827d02b108a614e86230f6a1f7c149826d0e2a1c7c18e8723045102760fc8685013a1f121a4c29926a230941a44361991e0b921a4c29d26b64cf437a415182a24bda17fc2990b850a9e1498a8d050b03c421242778e4a1f7a0d6c74905f60552067c78124ee06b40d492c7053a02e4067863b0c6e0d8413a927f054e17c404186670815033e617878124ee069c98592c70ce20a7413b826d04b609a40418363019e21341c086a5068a0bdca2642778ce21e04617930b258e033c17f829d109a020c1368269068e1a92067c671053a020c0a5403989162aba001c5c121a6000c89480392312033c7c8841f009e208c80680d901b5033e01c9189019e106c8c240cf8b82434c067803d22f9033e2e090d3007246240019129045e176c2dd8ea70b8200e48c4866323160e54067824984da4922067c39522da000c89480392312176c2e090d3045e210c9ce40398072035c8be85c121a6000c89482491f22104c2e38e06807300e4067917c849345f401c80f1019d01fe078842300fd033e22e844908c2461c8c085a12019011e338860e807300e40238f9101e2108c0414047a2fa000c89485c121a642042098047025e461201cc0390ce21dd201cd17f22fa170486990810072000c89485c707f60f4c40d87d7049245b413b822d1f2203c41ca80cf231509de01c85c707a6206c3eb813c849308ac36840cf8b82434c84080390b8e0f4c4099267000644a451493b7045607648b6826b076e403414f82570bed000e06780032312179c14a82930eea091e06894488007000c2e090d304ee3e4411d80cf05261084123918b04da03449248b80848f09dc7c880cf050e455c13d85c121a62f843e692670522000c11d861b0492091c806834904d645ec9248793050a0dc2001c5c121a609dc7c8823b005e033c143915704f60a541488be100661f348c592670c360924123900d04d645ec3318b9f06e6000a13bc0cf0b820a54149840d23160e5413680d1249217f2067c5652312033c13b8f91151a45fc27a85c121a60e54136916d249208e455385d717020ffc8be45d781a20a6437b4277819e15948c485c121a6175c5f087cd103a09dc24c884889eb198c8c540cf8aca46242e090d309ea3e4406785d7951a45fa27ac5652312170486984f522da08e42dd93710b1e175c8068d650f9e218c30088438da6461227ac565231217048698a8d22fe033c7c88395231610362c784f4819f16ec11d8be1081a033a2b2c565201a208e1378775a316117c8be45658bce119c2b2918a8ed719b43b5424984f60a1c12445f784f609261249156884310848c245c184d2462c13384f588ce40321cac8b31bde0342024c5b300ae002c0248179037905260a480e90ab2177a142c0e90b8105a627a8c3f211905265b385c281d303a4142863d072a2b24711808304de076c0b48549026e10040a440e9959218f414283a103b602cc1ca855924a203a20a4c55902910a1606880b3072a156414244059eb610120ebc95d03ae17da0b5c16b0769158612c85608edf0a549b74677918e1d9232ec29d0c9e020c18c461f8ef619da2e0c3952909000e2e080028a4b450485982d1223d0c1641186d30d9e444213ec30504f907f60fe861e8973165c2c9931c896b12d425c431183de0c4228bc1d109fa1ad419c8dd289730f8429284b9090512d61f0874b0eb22942084c10929310f9e6528eff18b90a5e14b87751e410a5e5e4876f17950a06140842e81e303c4211829d0c2503c614b80f101c637bca3f42a39106451214bc0f101c60a742e484e30aca495401985e3025704cca4b82a281e3038c078812b0b920a74271856524aa0a642f1886b0cb904ae07885c9053a037c14c826d0002184c029847909c62f8c3b1933d0a2e0a7406083351c9503c607380df01c60c8c82280f1052e043c2e58313053a184c029847908e2212c30692550ec60f7c22184c90bc60f9c39f809102560564421871b1c7d0a5e2e5904506460c4c14e827b052e4f8c25a8113013611e45f19255263e070c42140f181e24b1c2e140f1853a038c262855d0d9e037c078848328d2378c16e88aa81e3038c262855d0d9e0a74078484b8746212a435c2a31097) (ReplayFast.packedGroup 6 0x328a2e2c2e105c6013a2e0c88f10a116fe135873484070b7410145bb80a6004a18ec211063a10aa271c4e301a115de3be87250aed138e271809c807300e455a44e389c64d4406844e38ce21df427142ed85da25722d8d08508c23f54137845f211516be38c815889df0d5c167445784ca13ba01ec26d05c900de22b87c8806300dc018803d1e6916162d7833f0b0916be7b08aed1e95063e24b818e8b4f03a49d445998e221c6c0ac45958a8e4f122b2c1c706663fa22afc53f1781150e4138f5a837f01140df433f85b60cfa291c77d27310ace00e82b304a510de1c58eb90b5d07867ad81e080db01b421b82e1282d09fe1a38148822709ec089827e89ef4e243ee84f70a0631ca014c02910b91456014885a88af1c74389815888a312842aa441f8fea207c1c04035806a0762205c5cb043202ea1a7c34f0e921d1c20f43c384221842151c45108ae481a04cc0992682102a04cc09904d60a8a17fc38f053d0a8e6f1822b0487090c151409988160bfc1898515100a07741e184790e92148c13c832302ea0262291c3130ba20c5a28ac2ff0a2a38b4251858088170c4c20582650a4309ac177440b88160c4c40285c288170bfc14f831303ba0e3c1e1874905fe068c18b82ab061e17442054515a58e1452284c1ef08d113e643a8ece8313435c23690de8133095c12c8099031113d63a9851f24c513be968829e85df0bbc0fc42d3a75217cc17542cf85a613bc02782cf000513be16884f883ff13bc0ff41f983f218d2121c46108be40020fcc1f9048513be27a822b04723ffa177c4ef05de13d4236910f046642fa27acfef04663f72277c81108da07fa177c22b04723ffc236914e810f021c17742fd810e0bf2175c08705d5130e043879a8957021c2e24311810e0c4201ac08700690d4e04383528953021c36e434d810e0d32244c08710d108d6043823488f7021c2ca417f810e05fa0bec08702f911a6043859882eb021c0ba444d810e1c12225c0870a1111260438522887f021c2af40dd810e0372003c087000d0d2e043834a863b021c18e430d810e0c320cfc087033d09c6043827084bf021c12f4219810e0862108c087042107b604381ec837b021c0de4159810e0562048c087012110a606882788233046499a800528f5089637282248843021c3bd86ed0421107e9ef84bb28e10b0e16182db20f9104e16d909a867f0b7402740d5810e1f1c00e80d4812b021c04a8252841307443404137951a514c41840e181c204da0fbc1a3277d055e04380f9035a07dc210815705f2025419f841f0412184c02984791d5e0d7c1ae815903da024420985e08413021c336864d04110cfe6f786750782014c35c829e82af055c1e0833e88430efc1a3441f810e093414488a4882711ec21341579596055c336805288230ce461e440d8d121cd2205c0410d3506de2e781f50d22225405d870f0e3206da1ffd08f07f70fec22f909487f70fec1378fd687f7118484742c185aa0b0416b905a860b0c1444d90d884fb1e2ca2041b58ff24ff43548aa0831f06d42d88b02821304249b48604810f509413e884b010e212c7304087810e063c6aa43ef97e21054526427d84d2509413e43c9a88e0f221f5c7110e3606da1f2c0e301e218d423081fe875b2a343d343a780b63b54002931a874b0a7455a43a38e860a7a1cac1dd03110e1e2128373808601742ff807d800a01f2036d0c5083e01b21b8c00501010d2603a85cd085d0bf617e855e864f2a349b7842885d702ec10682eb0e650bbe0d881a903721c1417c92f7056d055e699844c82a300040a84049831e012200cc01902ad0a9e0028426852f001467641ad8eb206b202fc05f0d15074e1c38658839f073c2b781d2851f03c40414285a51e1ffa13ac03f05dd08d602284c2844b07d411241c989de09d20abc00b07c9025e2228097087d04260e381c90396283207fc6ab28d5036e002829d026d01b67ab84111ea9019603287710ee6316a032cca70ef2317a017c2350cae498c0d5847d07d617942f8821510e248fc01785ab02ae43f2017c02f0cae498c0d5847d07d60f5410a8871247e055c032831307aa01b45568a2f174e2ebc5d5810905362e62036c0db01fe0a3c142841f00da169c3b88a34851f281c2548ab2850b3eec3c640ff947212a45e540db946612a45dd406586260a5c06d85bf01fe2acc5dd8bc90bf2169a017c2350cae498c0dc847d07d617942f8821510e2168c2ce85930a263d6c147802f10de2132017cf5b051e0a140328f97236600bc897428f97c60a6c96380db064d0a165568a0728c212ac5f1829b1569090e29090f6846b195c10a88710105055e2bf92c7053d036e0ab80fe809f427406d909d04de013a09dc13b1c81036e22f90aa809f11847ed402f883e16ec0178235009e036c77b87cf094a222a101c2c3000501865fb80d300c20a3a0f8c125061106fe0498026831f1d3c3ab826f031e09ac3978267074a0e9c1d18687284a1c245f183ef115639d40c184691ce1063e133818f284a090c1d383a3013e2f8c739820314fe150a0c7c3a707460cfc0c780f101ae080c0f8809f0d0e35140df884b1a2106fe2e384170f2d063e0df94250ebe22240c741bfa84a07c41058761037e0e8c18c8560831f01140c782779c0201f20c7c27701c6063a13bc277266e020c068827902f2)))) (q (q (q (ReplayFast.packedGroup 6 0x50342c6870709f62e1208fc36d026902162988085070a4d8c0428139165614e408f8b22827302142a2853b178e047e0428385023e28742528595164d047e04283850a6215145c593ad15722e8c287843b02060572042cc2f08a2047c29884850caa021409c836d04da2e740e686ed127214c40ae87170ee60ec440588850f3e1dec12287b102b21a7c35986d50bea157a09ccc2f08a212142988655010a1bb409c86e30f3d04e606885c0823f12142288c2f0a6219540428a3501462acc5c2811f281a2e541ba8b850dda047c295815d066604fc08581cd146a05943de87b3027212545d5411f823e2e12042c2990109047e55984bb1776047c0ae84ef0c3220e43db8564810b2acc0e3818f04b60a745e48b9d0eee2acc0ae8581010a1b9c0028464810b2e74042940909de50dc707418f9566071c2728587000a16040ae8b9d15660a7437689390192063c142880b106a13bc5eb852b08721fa420644ef896212ec26e8bba89cb0a74373449581a20e42242c451185e2c92228c541090a0a74228448589422c9a232c26f17d911462518a1c88772f1c1a78bbe884f0f041a34197910e065c9b0423597c60d1407a4183916210ea056c181000202b40468235008a05e40c193ab019a05c41a589b3084e0382056c17902e20604000804501220d0c05681f288773d0c44c8fc888675194170946e85fb4ffc29380f482d306c417e4121824205a20c7c593031d108621b8e3e8823173498f401983a2104200bc01700310d8e9f3814d0d320d8a095c12b28fd101e32e8612850b0eac14243258406160a0c7c59f08c90436505818f02190c3627782e482ab055418185d6858f0b1c16f905a858b16c4162823904664162162d067045641c20c5c04f00060b1416740078ade108414e8007093615043e8400788420a740c5856f01c203242198531029e14cc21d800710621d4c19280b30619062e2b7943508a1001e219856f01c214c421080c90a6610ec0a784c303b6001c0c586ed1a620c9427285a30909062e2b780e10a6210cc21080c90a66076c0a7800708760a7420394350315101e298856f01c210cc21080c90a6612542034533a4c61d4c9b5440783b6053c00380e10876062e20380b30315125629f89c4890b1b1c186c1db061a1eea210c4330ade038429883a1090a1bb432893c7092a10e405c8689084218f42af44958ef618f43964485894614fc24d8a708867126c25184a10a6629a414e8c9e87b306a40dc8468852f0edc08dc11b04060f647f9415d82ba12542198bcb02ba07942bf84a5179d05760ae8433179612146178296890b10cc9ad8bca82bb0574594843325022f2a0aec53517a60a740ae8485174210cc5e585010b2a2f1229ac433185e2f2a24ac299147110ce21984a3147110ce14e84a1179d0d966f7814881d3052407486190ab20d1c1a182910b5d0a5e14b8bcf17a62ca41b284a514710d965d0837f110e2024436936306ca151c5e24297979e2f4c5d08b2906fe2f2c29a84ad14724c3ca0f8619092a0a5c5dc4127886652cc5c04123800a03249ac8123024e02220dec1bd00f916be0e9873c8b1703a4a42455f848a187a089c11328a5143613d937083ef038c0fb448784f64dba22ac5b105c24652227c2db05aa0ffa1fdc2db05aa0fea20dc2df05ba41a21f7c5b907dd105e13c842926450f661638fde8787181c36b4371849a09e2018c72f0a3100ae01886251eca00ac7f242118b9a08443064367a1fa03d218ac3ff22c60b6c16290c8810312e498f407d80fa0202183c0432612016c1b842d99eb6507a139c70f0b5d089e0fd86ab105e3e4a100c29104a610a203cc72b00f2170c0dfc27301be154c07a827302921cac03c81bf0402089c3928455036a0fdc1bd84b719561284653427381a2089c2a983a0848f0f643658728844f1cac38a872526290806338871f0e2a084439580010b7506fe38f871507f205ec2e483c282f703d4324841b233d04a63a487510eb24f9c138412185b20b5c02740f584024a32044c2732521018e07a817b0bce018c113812102524dbc14a80530eb649d4031808926de0a542f38227025217d402a87a082f7172c03180ea82df09aca3f40f580c6179c9b78293052a091c0fa81a9037249d407a817b02de3bf20bdc045073a067a0b7c0f500c607d40df927500c6179c9b78293052a091ca3f40898bce018c113830124ea04840b78089060e05ec9504307859e2224924417b80c61dba044d27500c64dbc044816f1fc2179c1498295048e06220b7c0630b9a03aa044c0630112172c0754089a4ea179c0318227060207ec16783a7011204849248889036206a49b78129060e0a3494e861702de49248b3829105260a5420b942d102e20fc227817b253a185c8b384172492041c224858b072e1d1c1b3927702122c2418a806b095a123c5878b15113e1432227d249030a05ea044c0630bce089c18092750b06179c031822706024a7493a83a702de02248b3417b84da21920b9c17302f602421a7c547069d10cea5894b48697038c1a543c7890e0f1c62b848d14ad0f1e2278a6714d229c4511850108660dfc23383c6889f12345ac8c89089e3242243c49f090e29ec52c8a73141e29f46ac8a2483fb07f42af8bc68bb70adc45c82ba8baf05641ad8270806b00d417245c78b8e14ec41b45c78fe2) (ReplayFast.packedGroup 6 0x8ce00292e701ce03c403e805d08060f6c114c8310bd21d2c93b836680f304cc03c947e83ff001402183730c861d6441841cfa39a07fc23081ce83ff473422f91e683e712dc45541cf84de409a0bac3610455009614d85c30b52033c13f8295053a1d7c122829b0346197c012817502e22192012c56b0e6e073c0a493ed0466371c41383b9101a07fc42981f30ad22824012822884ff4d041c341ff83fe0adc15d937907120c341b141ff845603a426c826b03da119c0ff4245853616a414e80b9019e4f042e1875f073a51fa0f9cc1d1816125c52741cd819e22a407041a38f024c2c2d481cd019e0a740d193bf048a41120e6c781019e22a4211857f035646920e4d41f04fe03d20bcc1cd0ab505c60bc81710695063e0f68424823f1df408f410fa7ea0794087857b1959043e64f8785021e4c2c5af410f9956300c2b38af4819f04b4338810f00660a6c0c780cf080617a407a418f8ce619ac019829d017218dc31d8671021e0384241818f037207240f9418f8806043e09686370c7600cc087829d053619c413480831eb6063c2e180f481a303441d0422b862a0b042d882e10596431a0fec45f220211746f1910b0b4241a2006c01d001a07f20f9c60306cd03961158f8481bb039406e81f3087d04de0788299116609a41b9887d28fd016e02d92a9026e5142176c3590121062e2e1818a859f167c2f38e38858f0be43d742bf87d2336c41942af82ba141494d42a388a613e2142c2f7077e0f04157412b896e04aca0b8af684ff160425385e884e709cc541402d805a1bf213ad2651055093e056925c848706247f042198bbe16b42a6844083db07b401885cb00ea184a0fec24f079507c600a800d00f907b60f68845053a02e433a866d043207f41e1862d089607b404b88810c0e19c414a829b0eaa09d45f186c3098a090c13f81f1061220ec0d48de324ee08ac30c427f8b961084a11841684eb025c0f6867128fd09162ca844083db07f404b888108460a743af81a3017219c42e593bf007e01342b1928104b21dac02c80f503da116495a82ec846715c407a41fd812e172c2034097812e07f49608346812f37bc41685cb0e824cc4029860d24aa11e42f185e50002025a0fec5cb006201d43a0861283db0a742b8409786f24f8c14f847d0c4e025a0f3c45f1f29062e02a80f480a301442f38295151a4dc4249405180a21d0418c405187f216a2014c18b1c2601443b6839b0db2137c28b86b50b6e347c2ec86a110c2218c40e87cb07a221e4323802883ab0a7c1db8278839b146c28e851926f9033e09680ce80671d0401941c7877e079a0cdc24d01a5063e067941e82ff1e0c454410f951a30b45fb8537250503be071803f0981032e13d83b8806303bc01f8031258e03c43af81a300fa0a7c06580b700b205fc9b340ef81e2068c0779045051e108c01892c701e20a7c9f18479088503be07880d10c2500c607883790742108c9f1810f0062063c07780d104861e7c11593411bc5063e01880f106f20e8421193e3021e00fc1bc80b90f3e1d7c0d1807d04de03349df8059013205fc2ef403181e20de41d0842301720d1c3af83bf006209d4700834b078a1002018c347077e03c40d1875f105a109c1d0812d0172411419184790a3e0f7c23d81ed072a00c2077c0d128fd006607780190f3d03be077935b164d03be6178bd1170e006451b92c7173e0bcc55a4019831e03bc9b18bc9038e0eac25e8019104103be0cd8b27074a074429881cd17921de40e380ef170d07362a9854717a22f0c1bf81970a02116c9f541c7874a140c0ae419b82ba066c1b28bd083370e9419c8b870d460df4427935b1791063e14c8b9e831b001c987418b83a213fc6e3417d8016005410d82aa82cb12f42508580825b0274068407f808201f425585b2809f013c03f828f247501fe096911300fe013c11c88b3238501fe09691132426157401f8a29246610541fe923b00fe486a096c04f051e013c183915311660592027c04f025a444a0b2d23b05fa470c119815c825b099c2ae404f825a013c8e1412d825a0cfc1fc93b7242504b690980050346157422e88932471013e2ae882d009a013c05685b2809f47ac90983f90c56013a095c12d088d037e1468f2a813b02746f7829d01be178c8d440df853a037c14c817d09c61e1a06fc26f0c72037c13685c9053a49540b282990b8604aa0b2c0010e92178c20583cc824332ac19c8c5c823b0a742bc402d867608e411b8f44803f0ce408e801f0642082417a802d0f29047e39781bf0e6103a6167818b05ba0b1a05fc1210fcd021615f8262803314c40428019023e0e4c5b3813503ba1dfc564884707221bac05f80e908620a8a08fc08504fe00662988165275a02140b2811f0a7e006429881fd170a0634559833302b906360a781dd033606343d580ad0ece20143ce826f232906365c2836d06ee23645ca82590c9505960428019023e14fc0b281fd173a28d40ea8b85031a1cec36d8b0102ba1864178418d82ca047c29f8511170a2e7400c8a3503aa118c27d87170de105969ad8084827313f41a380f4823f02149ad8019023d04d60ee814f11b202b40c6411f9476128c5e64019853a1b2400c8bcd09422f4200cc6c903fa0214298853f029e15cc14e8bc90ed22acc3ce814f173a047c0ae80191016202441a886d09de)) (q (ReplayFast.packedGroup 6 0x41d141ff800215820fac043116d078e000835283c300043c441db80020fc20e8c0010eb907360008488839700041d041c980024efa066c043019906d600087f2833b00043ec419980024c420c6c00106f105ee02183ec82df00043d4416b80021e8a0b2c0010ebd054e000879e829f00042d0414380024dea009c0430025050602182ac8277000450f413780024e5209ac0011c59048e00092fa82430004700411d80860a92087c0011b75042e021820c816f000405b410380020a7a07dc001142d03ce0008a4081e3000452140e78002291a072c0011411009e021802681c7000450e40e1800228b205dc043017503760008a3c81b7000452c40d78002286a064c00114ad031e0008a70818b000453040c38002292a060c00114dd02e60008a148167000450c40b1800228ea057c001144102ae0008a048153000451f40a580022832051c00114b502860008a5e813f0004531409d8002299203cc0011425019e0008a5c8087000405c40118a9e04d2000cdef00010016870823b2381000614c800500860a7414c8005093a000424d8b1107f200449fd404381ea103c03c4005800a000414e8164800b019c0218005013a02cc000829d0bbe09ac12c855b056a1c32033c0050b86019a04dc5cd0c19022686b82e72345019e04e947e80ab11c423c931f0a25010e2e1800500020a7407a80430332155c091805480870524002809d00020a7402180c102a6042c2d884af0431010e00280f502920274000829d054e0f8402184f716121c341bd84a10e71010e002809d02dd00e63578074800b000414e800527f600e414e8001000e1ddc05987d10fda027c2508c010a524cac07985b1028a050c298925d193a311407d940c80730a749fd87ed00230cd437340058bd20044149829d0002001c1b3829d0c260004002854303910086136947e802317a4134947e80030004021803904ca4b44002801103c600841664043800a099c85d40398002001414e83488023099c000c001000a141c14980110eaa10b2008c29300020a7430980430526000400881f5016202ac06e826f0532141c2f493630ca6026c2d64021853a17a425e8491066e1872008c001000a078c02f859d05320a742e180c5267a1c9c77e400180020a645f193510e92067404440018002001406b806680030084008829d01420db400080b1015600640ae861308f24d449b180f50e921d2c2a381d725321204245868d007102860108011053a184c1fc826b0c81008600281e321760b32008c01126c64cf49a882990e924d6c2a380a101122f8c0104089800a0c2c187812501fa0222010c0051eb60a74309812d01fe11e414c8021184a11142d640a1800a3d6c14e861304d6028485d81e3018e0a02050c00505320a4c1dc8be31eb60a74309812d1f0609ac42b40839eb607b40418f9f01ca3dc2041d13504e90196002808280b700ec1f740519f4221047d4846104de3cea014d1c305a245aa004c02905360022014c1ed00b50026004855300b60144067826b055217a403283cf00520024298809f053a02840b5880d0f822b5477f81b52482128c52a40a198b6128c52b405b80b600fc014829d04ed016e21780090aa6016a045c329065a057202dc77b039900a62ac80098012033c2df4009819e09ac2be81ed0c3d001e0458029000e002462e80a115ea006419a811d00b50286002800903b602cc237408b853200a61d080098052043c62e935b0011007e0e58501032e0dfc22d8d3e800f001c00f8029985e32b200fc01f00523174004c00915e900a60878006803f4d6c003c00709463292003ca6d0532317400f8cad267a001a00fca6d18062bd4004814f06fa0d040ed8af5000a155465280e108de063426180af015204ea003cca5023a0a642f4800707cd00260e8876d0df60eac1d783b3101a214c5af808b16be002428083ab0df610240e8876d075e0ecc4038801101622143fe88350f66203c4dd89bf069e151c64b8cab024213cc014810309ba13f403584b1003e50341098b89188d002606481d1013e1db437d83ab075e0ecc404886d100e1f9440687c116be26ec4df84670f5a028c05080a50d62505453686df000a0a4c85d8bd9191a09f414180c3041e092c3f18c0302820022064c1d10eda1bec1d583af076620344298b5f011732940458caa80f3001407a841d1f29019e0b381e080b7520c1f34043951a100a002c0f1008600149738def046a05ea021c00525ce37bc071804301e201a414e85e900b600645568b990eee07441da880b0f66019c5c68209048e0572033c05b000a37bc97385e90526038c14e827d28fe01e41d687270bba08a202dc0051bde4b9c2f481f10526038c033805b0a59019e06480051bde4b9c2f480e307ca07fc03340c9800a37bc97385e90526038ca0e813707c9010e0718def0086019e06d806703e24d8c2a384410a59019e14c800501e217a45f180670805010e6f7800501ce0a4c97382450466002c020804301920854a3f8235800a0a742f4849d0979085614e86230f6a134a064c3ad0192001410a83f50e960ee493b8234848b0014a3c868f048a09cc2e783d7105109ce264832284530014a1d8228848b1a3c002947903e2032414e85930b3a195c3b1882919fe17b41398322846b00145f1823507ca507a114c00525ce039c07884030451) (ReplayFast.packedGroup 6 0xfc04680d104ce009c00e86ed0a9a4ea4967838d068e170c0c581250b6203d4122812f091e058c2c84027804a072a00ec00d008a00fc0468267003a009400a803905c90076012800d008a003c046801d0b2e1abc26a84c7004e0d14a3b818c804f023406886150522234200ec025001a00fc03a4015804a06d2006c02704b200542ac812102a2043c075800d011a099c01784cf0d5e1ab40f68c8f0456007408e81130809007638d871101a2166405d86bf063a0072017c025004e00542ac808d04ce13ac0da402780ee00542ac808d04b2009c006802f03da00940fe402f804a023413381d90369009e0e3808703990056012800d011a034413387350afa4ea435786ad03da00541a3834305221dfc0e983bf041a009c10780ad009e09c422680d508ee00ba027c02504ce1e4400e83e30319009e1a18347077e0a44027821f04be009c9d580b6803b009487e86f3024e17f47e14015804a00340a4808d01a21cd40f6825904ce042c00a801d011e024c25781512692323c115847f038205ba085c149016d0036006877f027a15642c585a702e210f45a382b103ba1ab42c783110685003612c808d001a156409e400d804a040c068857d0b1e00341e581ff016e06ac9d5408d84de154c1338859274a0234007803f008a323c33f810b035615ea046c8590aa64e945648267021e02dc0ce8c8f011a07c433f810b804a21640f685230dd61abc2a9857d0efa4b4411585c303fe0494112842b024d02ee085862f0175000e164800282ab005410d8252819f033c7c0414f867e106c88940cf8dfe02161318261010900963a08025019e158ca3f413b83d60142080c10108d5009609d803f0e82009409ec1f1016d03f66f5804c815b02b467e80fc82771d0445040eb812602da004c125027604f4068947f051e00c407a80d1234200240f6826b01d6468c8c686ff057d04f609d8125034600c209dc12502560194096813b0b1e51fa09dd19f025a468433183f921ae13c489681f90752119c433900f0fae04f42d685df029e16c2095c269086904960f380131f39047e1e482aa8203060c11e813281e708ec8a14017802e2fe425280f2802f03cc00b849f17e5005e0798017091a2fd207ec4af03e9007e29d801e80ef02b40ce404f835205a2023c04f1f9d00f627e92ae80570a340aa4013825a004c134802b019e01dc019826d24920742015c02b019e138c309402b825a09a407e8033019e00ac023806507ee0c6c0b7402b805600f207ec269006601dc0098248805704b4032812d04d201dc0b680330026033c148825b04de09b4015924903e622ac2fe8305040e1f5440c80fd083e17a45c081bf02b503f612e885500c24a2c5f180f5233e2cfc7cd40df808e034203bc0770aee034203bc0cf0f4900f60678102802709a4080811f002600f415d8077025a037a03bc59f00ed037e009803301fa047c009803d05761a542cb859f056e064c06781a509da3cac06f81b103760a1c29e87210f0d047e0808013007a0aec2cf8033025a019499182d9062e03d2080c013007a0aec9bc8699008e2f8c06780330b4a09b408f40fd97c60d9a01ec03d0b9e1e6201ec0d1020200740098193019e00f42a481a10fbd011e0f28124807b04b4032803d0926011c0a5403d80660344963812d00262b34137852c802704b406880330b3600f40f281df01fa05fc032825b04da033c00985a5034e1e6415e8d5106d205ec09d81790996052c1c0812a8277171c2739417093e04ea0bdc1df03ca06ac94184d109aa12bc27a82288027034407e817f04da004c37483dc8027034407e803d03ca033c0bd801282ff1a449ed81b70b3a004a01ec0d1024a00f4348857b27b504960198785254500f6092803300ca166c06785c3007a049c2fe8f9a824b034407e8301019e15ec39385a5024a017c284412581f2033c068857b0b4a0af439385c301fa0c0492e85b3255209b402f828d17fe0d3409284cb24c64a0c1144125806604ca07ec0d10066166c06785dd043a05fc2d2827304461d243c2830f024a03f412594bd0eb509ce067817f0b4a00cc2ee80d10b36069c0d481e5061e1d44125947b057a096c136836884973d6c2e180f5055e2132111d27701a105fe068857b006606a418786bd02fd087606886910aee4f6a0bfc6c1002505ee10e810282f3088c45584e90b7a48dc367922a81a3033c068410d867e2b4c16f906081b7122c06d40eb852a209c18c80eb034607b4012817904e903ae14a83b9002e033c07581a303e2108c020829b02f6043426585de81d70a544138318802f033c07582770ca212cc0bf8f2f002e092c212804d06e621cc13982ef0c3109ce0678f2f04e603d213bc0eb019e05fc1a340eb8e8203aa13ac1ed09ad03ae30480cf0ca2005c07581a3009a0a6c139947e81d703ac18c42738b02128c09a424b8ca2005c18c8295064d091e57c8bb100d6031a122c245048e436c16b90e8848f0b8416d9190848b426483283fb0b61083e2be820e846b0b2483c41fd885e072a0ebc49f093a030a000c00103f9034600080d08087010c0eb41278002049a077c04301dd075600081d4838f00040e3410d80020432100c001040108ce0008456845300041e3421980860e7210ac0010851084e00082fe841f010c16940d580020352084c0010211083602182ea8413))) (q (q (ReplayFast.packedGroup 6 0x493404440a1820a1352044d14705ce41ba03fc03b1eaa0b9c7dc406983f6005419f85b105ce0224230901a807f00ec0fd803e80cb07ec33b405783f60b0c3dc403b803201a40fd80150076015c04f85c5067e1d94416807c80af027c0f6803b002a01a402b807d0472104a02bc1ed007600540b281fb105a016426d805705c2174a02bc23507fd00ee00a806502ca015c03481fb00fe0db416a82e1059201f41a38427077e027c2e281ed014200ec0d68041191e0854048c06506be0d740ac8091040a0a2409181bc807700ec3a640a180ca04b40b284db1fa611b483f409f80ca00c40f0407f80ca04b402b809f00fe078c2b6409f802a0194096805700d200c404f807d04720b6c349409f80ca04b402b882d0d39015e032804d00ba063c02b405983f610ca02bc09f00d20194069826b02ca0d1c02683bf00b2015c0fb817103de07ec00a933f03b1027e032831304d6163c0188239039e0b540fd83f9276e07e200cc127258e027c050815d024e4d6c01c80190162038c0b08014814330bc093404f8522013a04fc4a50031023e2568b1280f7049406c807a810f4b1c093404f810e129407d92c7009d021e07d92c701ba1284043404f8946013a03cc6ef0029018e8339071045a3d5a01ec703099e023a01dc22f20d900de0968053002a4a740f6803700761d4c031818503020e3c01e4063a7ce0c7a01dd29d03da045400a8053007611cc9248279025206bc2e8403b822e04540b1838f02820f2c2e1806302e500de08b929d0076095c01b403b80a63abc56583570076053415881dd0e920934128811e804b00941328078813b178c1ec82ce811f033ca26408d8bf6066203ac2590432176c094817c80e306640ae406fa036470c23691a280cf0fe403281030295011e0378071002d01160238f5905ce3dba01fc66f10ed00f61a385c3026500e609e8039011a1294050403b849a03ea01cc0390076127425280c8807700e4003849f016d00e69ad803b007230bc09684b500ea139c0528109007e129409a80af013e0274051811300ce005c2fd863309fa00f437086d9209e057c791870a807f011401f812f0272023a03ac075287e196c07d4075821e12d40a181c9085e01d402985cb0eb501ae087801524ba02f40ec403b8076030a01cc34f007100ee25280da80734d6c0848c2f025a029401d8547015a00e405480ab094a005a01cc0a5016e04bc0228039007e01ac2a540ad807602cc05680388167029405480ad8d460052055c0ab094a028a055c633112e13f40578545245902a6575809d112e31d2052c019094a0382049c07301f5020630b83250cf101e605f8014806f492400a4029840600a2017c5eb0bde00da012c0e90029006e00d8368803f0b9400a401781aa005c61780d7258e009403c802f0156007c052402581aa005c01780ab004a035c00a80d50a8e4eb40528161016500966178024805f03549ad8016804b035400bc4a10171005600a80e7002d005601280a901ca02b400a8c2f010203441bf80ed1016203441a87c10a8a504c23a813f028a031401786f90a8e0d3c29580930962137445540ed802a30bc04080e501a20dfc3b6948b015902a601280a8815b009405640e7a58e0052072d35b0029034e004812480fb04940048064804b22ac00a92c7094a009407380e5026a04e2012c015094a009409b84b501e1012613f8064808306e4163403b813e12940474001801209fc0968001021a117c0a74001884a0f54020827f025a0c1400483f9000243d483087eb026202ea000c001009216d401d845f222500ee01d83d3102a218c40b883f10be456435380d30cf619f425f86630cc219942ea81311bda145407684e10a15012687b845f221d010600483f900820cfc02486cf0da64edc9084049867e012411c86cd0fa64822024c33f0d890106004833f115500260248041025a01f407a800904d61152004c009009103d6096947e80fb01a40bc404984fe01247f0804d00ba05ba024c27f025a0622020c06902f20102004c3f900d24edc004404181ea01a4004827f025a0fe486f942d102620740248041074e01f4266913300ba46bc2a891a680930fe40348009025a09fc86f942d10361f5c8e1804100fa01fc8ca80490b1240620bcc45f001105be01884248187030c24680b681a70b7c41286cd030d031e57c80c7180a0cbc5d840c7818e001c0b78c6106a2201c400880b0fb605e45d88247093232446578345112e08fc64d820b183603ec0cd80d30f22328c624824105420d520b7c16f258e32a20bcc065048e04920b7c0c7095a001a012c02503ad026e012809a80ab009402a4007804a001a018c025006105b601281d48033009400c416b804a08420b4c0250465058e012821282b700942084153804a08220a8c0250bc105260129254827b00940ed4075804a01d209bc02502d504be01284bc80a700940294127804a054a090c02508f1047601294688227009409b410b804a1832081c0250c2503ee012810281d700943c340d5804a03ea068c025167503160128bee8187009463440bb804a2c5a05bc025018902b601280c2815300945634093804a3042047c025190102360128c7a810f00940544081804a3082027c02517b901160128ae6807f00946384039804a320a017c025182900760128080801b09ac00680b5008a) (ReplayFast.packedGroup 6 0x24012800b003e1734942809b04aa003c04e82bb00aa06c40d4801a801700141358020801300540008009253a002a004c00103da0024002801f004a17340ad8053250a04740078153057606e402a400b800a04b4013803308be00e2004c265002a0014096826b00390016000803100020d1c0029285001e056c1e0816b0b9a4a74090809706861d140114005800a00540008347076e013c04b812d00ee09e40ab803f073d001600a8347076e000404b81d900a604841df83c1009e0d0c17c82fb000a096412f800d0f324cfc0058d51016a0022005c4d50086015a004c4d700d64b1c62a4005800204b413c804b0016013402280cd06be01040ac4001825a004c0008005085e00ac004804f00320e9c0234005800210bc0968005074e00640f8804902860bba000c013005a00ac21780010012012400a812d010e059401782c505ae1484014402f8092143401787c907d6074c0ba40579c3e3544451402d809e004a015c12d000900a601583ff039e00a402d802c802704b4009405184f605a2026c27b0565011e13d8098808b09ec04a404184f6054201ec27b0951000e00190588077000c86040398006435a01ac00321b900ce00190de805b000c859402b8006439a014c00321c5004e21780130b860022013c08b0071007600180390116090a009c0050023051c0134005885e00541a38005013e0edc0b28011077e004c026834b00ba05dc088888d01dd004e1db81f100920dbc34d81b3032215641e083bf076e0a4413c82010c520e6401a4005885e046421780fd085e0d1c1e083bf076e012400a801302da0074002816500824de417d8091191d00760b2804903b2200c17d933f05f20242009c291068d002e1768468800b000c1f98afc8007004c00a8003000a07ec00581ed249209ac014400b803200540018005008a002c1358033005a073a005c00300760054022802b007a133c0804003802a0064002803b03f620b400e807704f2011c04b8121000604ec1168525050e2f942f392750126017c97c800b02aa0efc0f7819e808f07ec00e807704f2001401d804705220fcc1514047803a07ec03b80fb00e6018c01d81fb1f0211b43fd401d800a2f7c00e809704761d32016c2370059011601d82390476049201fc27b07e500f600281fb01d207b402b40338076014416a8124805300140fd811b005211b4040402d859245a2015c00504061f0a00ec0050076014417082c91e9d000e00282e30005001600a800503da00f401581fb0206014c0168287003a007c01b831f01ee0852016c01900560014009801503da07ec016803301f2055c1278278806700ec0fd85c507fe0b9c297402d807607ec11382e301050016002803d0522006400a8033007a00ac01d81fb067a0bdca2682e1057200b407c8eb9049e0dc2016c03b03f60182002c03d005607ec148802d01f2004c0028eb9049a09e403a925c800b005401c803b03f6022c09280190d4a0b8c002403d807e00cc0fd804501f200f40ab824f02d900f601f804501f206b407d828507820054019802b03f6011c02c8eb924b6093c00c816d06be056401d81fb0b56133c266803d0afa4eb494182be80c7018c11680f280c700ec462405980760ae400c4045807e03ec1428015005600ec0fd804503da1714032806707fe28a41b5852e808b00fc07d8285002a00ac01d81fb008a011c170805914520186031823b03d1016602c8018808f00ec0fd944d003101160158015007607ec036403f8056011401d81fb01f600fc968801900c2011c18d4061806e040a023c03b03f6150c35d90fc808b00ac01d81fb008a03ec968806103da0064023831a80c3011401580fb25a2037c01d81fb00f201840298acb1d5e0ee430a85b300320afc9b78f8301061bfc113406183f601e49688047807607ec2d98019014e1aec546933304410116015803f83f6007c0f6802d8076005422781250b620b848c681cf083207ec3528640805720b401680f9007600ac1de838305220e3c75782710b3e165c0a480190b664aa4053402b805a09ac01c802b24b62b2c9ea859f0b2e0e2c01f810b03f600ec3228044807f0054009803b1b8600fc0458007018e01bc351807b018100ae07d8039005a095c1358015002603e4030805301163abc715838b008e0a2c146802b038603ac2ba8132808f00ec0fd8019008e1adc034c46d1f05018601d842f005a01a426692830d2238ac75c835b099e14ac01d8389086e1a7c00a801303f6240407d827b007209ac3128257020e0db4150806110aa001c063877700e20a2c14681c3038a0ecc40587f706560ba2038c03b03f63d6c9258a2916422ea43e68217032d01a601d842f007600b401f826b002a004c01c808b00de049407d806905160a34180830302e601fc1c580c70d4601c203fc8a3072e11242684069807607ec022cf5b003100fe00a803b04ba0b740b3402d905a09ac02281ed007607ec00c802d08c200fa022c26b0089011e01d81fb0d2e4af441e404580fe01a400a8033076e011c1fc8045145208b49268084808f01a403f80150066011c00c8045045a021425c864e810b19a417384612005011e023806900fe00540198045145208ec11680a1007607ec042836b20e1011e034807f002a00cc00c8047008b00ec0fd804508da1fba03fc06900320edc00a807f045a)) (q (ReplayFast.packedGroup 2 0x2f9404180ff0dfe3e0a005c009009e000c00a8005000200dc94e8053025a0e0c1358eaf052e020400c85b3090e01a2001c0150012001400c800b0662065405d8017009e000c028808e8007001400a8001001600640128009009e014c00f858507060eec7158231013a00f400182df0075002e002800100a6) (q (ReplayFast.packedGroup 1 0xd2001c01100030004018800103da000c00a8005000200dc94e8053001204b4027800b25a249243778473063e006407c80cb0c2a49742d982bf04f2) (ReplayFast.packedGroup 0 0x14001812b0002019c3df40058006000403387bf000e040c00c807d011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29549 : (runProg 6 (evenMask 217) (s29549,get4 s29549 0) p29549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h76 h84 h86 h88 h90 h98 h104 h106 h108 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z6930,(R u1 Z4 1)⟩,⟨(R Z886 u22 22),Z4726,(R Z7757 u98 98),(R Z886 u22 22)⟩,⟨Z1822,(R Z5547 u90 90),Z1822,Z1822⟩,⟨Z2669,(R Z6254 u98 98),Z2669,Z2669⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3858,Z7106,(R (R Z191 u76 76) u84 84)⟩,⟨Z1145,Z4890,Z1145,Z1145⟩,⟨(R Z2027 u104 104),(R Z5750 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6495 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4106 u76 76),Z7270,(R u65 Z449 65)⟩,⟨Z1381,(R Z5033 u76 76),Z1381,Z1381⟩,⟨Z2260,Z5960,Z2260,Z2260⟩,⟨Z3196,Z6663,Z3196,Z3196⟩⟩,⟨⟨Z714,Z4466,Z7611,Z714⟩,⟨Z1519,(R (R Z5225 u84 84) u90 90),Z1519,Z1519⟩,⟨(R u49 Z2509 49),Z6098,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),Z6776,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,Z6984,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4757,(R Z7811 u108 108),(R Z964 u84 84)⟩,⟨Z1838,(R Z5585 u90 90),Z1838,Z1838⟩,⟨(R u113 Z2731 113),(R Z6312 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3880,(R Z7158 u108 108),(R u38 Z256 38)⟩,⟨Z1235,(R Z4917 u76 76),Z1235,Z1235⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5781 u124 124),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z2966,(R Z6535 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z550 79),Z4176,(R Z7322 u98 98),(R u79 Z550 79)⟩,⟨Z1401,(R Z5063 u84 84),Z1401,Z1401⟩,⟨Z2330,Z5996,Z2330,Z2330⟩,⟨Z3218,Z6696,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z734 15),Z4540,(R Z7650 u98 98),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5266 u84 84) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6136,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R Z6829 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3730,(R Z7011 u108 108),(R u65 Z63 65)⟩,⟨Z1023,(R Z4815 u90 90),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z5661 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2800 u102 102),Z6416,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z4002,Z7187,(R u15 Z318 15)⟩,⟨Z1289,(R (R Z4969 u76 76) u90 90),Z1289,Z1289⟩,⟨(R u106 Z2115 106),Z5831,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),(R Z6563 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4318,Z7352,(R u15 Z619 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5127,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u38 Z2363 38),Z6031,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3242 63),(R Z6726 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4580,Z7686,(R u79 Z755 79)⟩,⟨(R u88 Z1650 88),(R Z5303 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2548 49),Z6188,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,Z6861,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R Z7043 u98 98),(R u65 Z127 65)⟩,⟨(R u86 Z1111 86),Z4856,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5716,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u40 Z2865 40),(R Z6454 u98 98),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z390,(R Z4062 u76 76),Z7237,Z390⟩,⟨Z1305,(R Z5006 u76 76),Z1305,Z1305⟩,⟨Z2215,Z5865,Z2215,Z2215⟩,⟨(R u63 Z3127 63),Z6598,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,(R Z4400 u90 90),(R Z7444 u98 98),Z689⟩,⟨Z1492,(R Z5155 u124 124),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6064 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z6752,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4686 u124 124),Z7727,(R u79 Z792 79)⟩,⟨Z1796,(R Z5510 u90 90),Z1796,Z1796⟩,⟨(R u113 Z2621 113),(R Z6216 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3522,Z6905,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z6960,(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4737 u76 76) u90 90),(R (R Z7762 u98 98) u108 108),(R (R Z914 u84 84) u90 90)⟩,⟨Z1826,(R Z5563 u90 90),Z1826,Z1826⟩,⟨Z2685,Z6264,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z200 1),Z3862,Z7115,(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),Z4894,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5763,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u49 Z2932 49),Z6503,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z465,(R (R Z4116 u76 76) u124 124),Z7287,Z465⟩,⟨Z1388,(R Z5044 u76 76),Z1388,Z1388⟩,⟨(R Z2264 u42 42),Z5968,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3200,(R Z6674 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z718,Z4492,Z7631,Z718⟩,⟨(R u86 Z1534 86),(R (R (R Z5233 u84 84) u90 90) u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2515 49),Z6103,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z6782,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3697,Z6990,Z35⟩,⟨Z969,Z4767,(R Z7836 u108 108),Z969⟩,⟨(R (R Z1867 u98 98) u104 104),Z5603,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2739 113),(R Z6332 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z3885,Z7171,Z275⟩,⟨Z1247,(R (R Z4924 u76 76) u84 84),Z1247,Z1247⟩,⟨(R u40 Z2048 40),Z5785,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2990 u42 42),(R Z6546 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4194 u84 84),Z7331,(R u79 Z557 79)⟩,⟨Z1405,(R (R Z5071 u84 84) u124 124),Z1405,Z1405⟩,⟨Z2343,Z6008,Z2343,Z2343⟩,⟨Z3222,Z6704,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z743 79),(R Z4548 u124 124),(R Z7662 u108 108),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5272 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6152 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3413,Z6837,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,Z7025,(R u65 Z69 65)⟩,⟨(R Z1046 u22 22),(R Z4822 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5671,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u63 Z2824 63),(R Z6430 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4018,Z7216,(R u79 Z335 79)⟩,⟨Z1293,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1293,Z1293⟩,⟨(R u106 Z2168 106),(R Z5835 u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3079,(R Z6568 u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z645 79),Z4350,Z7375,(R u79 Z645 79)⟩,⟨Z1447,(R Z5136 u124 124),Z1447,Z1447⟩,⟨Z2377,Z6036,Z2377,Z2377⟩,⟨(R u127 Z3249 127),Z6730,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4626,(R Z7691 u98 98),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),(R Z6195 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,Z6879,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z7051,Z141⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4863,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u38 Z1941 38),Z5729,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2886,Z6464,Z2886,Z2886⟩⟩,⟨⟨(R Z401 u104 104),(R Z4070 u76 76),Z7244,(R Z401 u104 104)⟩,⟨Z1311,(R (R Z5010 u76 76) u124 124),Z1311,Z1311⟩,⟨(R Z2236 u108 108),(R Z5871 u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),Z6615,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,(R Z4418 u90 90),Z7575,Z694⟩,⟨Z1497,Z5168,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6079,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6759 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z811,Z4696,Z7731,Z811⟩,⟨Z1800,(R Z5522 u90 90),Z1800,Z1800⟩,⟨(R u113 Z2632 113),Z6222,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,Z6909,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z6974,(R u65 Z22 65)⟩,⟨Z924,(R Z4745 u76 76),(R Z7767 u98 98),Z924⟩,⟨(R u40 Z1830 40),(R Z5574 u90 90),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2697 u84 84) u124 124),Z6284,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R Z7123 u108 108),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4900,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 Z2036 40),Z5767,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2947 113),(R Z6514 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4134 u90 90),Z7291,(R Z484 u42 42)⟩,⟨Z1393,(R Z5051 u76 76),Z1393,Z1393⟩,⟨Z2300,Z5982,Z2300,Z2300⟩,⟨Z3209,(R Z6679 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z722,(R Z4506 u124 124),Z7639,Z722⟩,⟨(R u86 Z1541 86),(R (R Z5245 u84 84) u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2524 49),Z6118,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z6817,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,(R (R Z6996 u98 98) u108 108),(R u1 Z39 1)⟩,⟨Z978,(R Z4776 u84 84),(R Z7846 u108 108),Z978⟩,⟨Z1871,Z5628,Z1871,Z1871⟩,⟨Z2753,Z6402,Z2753,Z2753⟩⟩,⟨⟨(R u86 Z285 86),(R Z3974 u76 76),Z7176,(R u86 Z285 86)⟩,⟨Z1260,(R (R Z4931 u76 76) u84 84),Z1260,Z1260⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6551 u98 98) u108 108),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z581,(R Z4210 u84 84),Z7340,Z581⟩,⟨Z1409,(R Z5104 u90 90),Z1409,Z1409⟩,⟨Z2348,Z6016,Z2348,Z2348⟩,⟨Z3226,Z6712,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z747 79),Z4568,(R Z7678 u108 108),(R u79 Z747 79)⟩,⟨Z1629,(R Z5276 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2540 113),Z6164,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R (R Z6843 u98 98) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z7031,(R u1 Z92 1)⟩,⟨(R u86 Z1057 86),Z4827,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z1929 38),Z5704,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2840 127),Z6436,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4034,Z7224,(R u79 Z344 79)⟩,⟨Z1297,(R Z4985 u76 76),Z1297,Z1297⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5856,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3088,(R Z6583 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z656 79),(R Z4362 u124 124),Z7396,(R u79 Z656 79)⟩,⟨Z1470,Z5144,Z1470,Z1470⟩,⟨Z2384,Z6050,Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z6736,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4638,(R Z7696 u98 98),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),Z6200,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3491,Z6885,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z161,Z3830,Z7065,Z161⟩,⟨(R u86 Z1119 86),Z4867,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,⟨(R u88 Z2898 88),Z6478,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4078 u76 76),(R Z7248 u98 98),(R u1 Z415 1)⟩,⟨Z1357,(R Z5016 u76 76),Z1357,Z1357⟩,⟨Z2241,Z5902,Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z6620,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,Z4432,Z7580,Z702⟩,⟨Z1503,Z5187,Z1503,Z1503⟩,⟨(R u40 Z2465 40),(R Z6084 u108 108),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3270 63),Z6763,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4710,(R Z7738 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1813,(R Z5531 u90 90),Z1813,Z1813⟩,⟨(R u113 Z2636 113),Z6227,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,Z6915,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z6980,(R u65 Z26 65)⟩,⟨Z941,(R (R Z4749 u76 76) u124 124),Z7794,Z941⟩,⟨Z1834,(R Z5581 u90 90),Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6292,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R Z7133 u98 98),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4909 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 Z2040 40),(R Z5777 u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2956 113),Z6528,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4152,Z7299,(R (R Z506 u76 76) u90 90)⟩,⟨Z1397,(R (R Z5056 u76 76) u124 124),Z1397,Z1397⟩,⟨Z2326,(R Z5990 u98 98),Z2326,Z2326⟩,⟨Z3214,(R Z6686 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z728 15),Z4524,(R Z7644 u98 98),(R u15 Z728 15)⟩,⟨Z1553,(R Z5258 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2528 113),Z6128,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,Z6825,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R Z7000 u98 98),(R u1 Z43 1)⟩,⟨Z985,(R (R Z4782 u84 84) u124 124),Z7851,Z985⟩,⟨Z1911,(R Z5648 u124 124),Z1911,Z1911⟩,⟨(R u86 Z2788 86),(R Z6410 u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3990,(R Z7183 u108 108),(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),(R (R Z4936 u76 76) u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2108 u42 42),Z5827,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3036 63),(R Z6558 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z589,(R Z4238 u84 84),Z7345,Z589⟩,⟨Z1413,(R Z5111 u90 90),Z1413,Z1413⟩,⟨(R u38 Z2356 38),Z6024,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3235 63),Z6719,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4576,Z7682,(R u79 Z751 79)⟩,⟨Z1645,(R (R Z5290 u84 84) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2544 49),Z6174,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z6847 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,Z7037,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4851,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u38 Z1933 38),Z5712,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2850 127),Z6446,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4044 u124 124),(R Z7233 u108 108),(R u40 Z366 40)⟩,⟨Z1301,(R Z4991 u76 76),Z1301,Z1301⟩,⟨Z2191,(R Z5860 u124 124),Z2191,Z2191⟩,⟨Z3096,Z6591,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),(R Z4374 u90 90),(R Z7429 u108 108),(R u79 Z660 79)⟩,⟨Z1479,Z5149,Z1479,Z1479⟩,⟨(R u106 Z2393 106),Z6058,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3257 127),Z6746,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4680,Z7710,(R u15 Z768 15)⟩,⟨Z1786,Z5470,Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z6210,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z6898,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,Z3847,(R Z7097 u98 98),Z174⟩,⟨(R u86 Z1127 86),Z4880,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2019,Z5746,Z2019,Z2019⟩,⟨Z2912,Z6488,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),(R Z4092 u76 76),(R Z7255 u98 98),(R u65 Z440 65)⟩,⟨Z1370,(R Z5020 u76 76),Z1370,Z1370⟩,⟨Z2250,Z5943,Z2250,Z2250⟩,⟨(R u127 Z3166 127),Z6628,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,Z4458,Z7586,Z708⟩,⟨Z1510,(R Z5192 u124 124),Z1510,Z1510⟩,⟨(R (R Z2502 u104 104) u108 108),Z6091,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3274 63),Z6768,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4718,(R Z7744 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1818,(R Z5539 u90 90),Z1818,Z1818⟩,⟨Z2664,Z6236,Z2664,Z2664⟩,⟨Z3572,Z6921,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z6931,(R u1 Z5 1)⟩,⟨(R Z887 u22 22),(R Z4732 u124 124),(R (R Z7759 u98 98) u108 108),(R Z887 u22 22)⟩,⟨(R u40 Z1823 40),(R Z5548 u90 90),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2670,(R Z6255 u98 98),Z2670,Z2670⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3859,Z7107,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),Z4891,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2028 u104 104),Z5751,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2926 49),(R Z6496 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4108 u76 76),(R Z7284 u108 108),(R u65 Z450 65)⟩,⟨Z1382,(R (R Z5034 u76 76) u124 124),Z1382,Z1382⟩,⟨Z2261,Z5962,Z2261,Z2261⟩,⟨Z3197,Z6667,Z3197,Z3197⟩⟩,⟨⟨Z715,Z4470,(R Z7624 u108 108),Z715⟩,⟨(R u86 Z1528 86),(R (R Z5227 u84 84) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2511 49),Z6099,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),Z6777,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z6986,(R u65 Z31 65)⟩,⟨(R Z965 u84 84),Z4758,Z7813,(R Z965 u84 84)⟩,⟨Z1854,(R (R Z5586 u90 90) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2732 113),Z6314,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3881,(R Z7163 u108 108),(R u38 Z262 38)⟩,⟨Z1236,(R (R Z4919 u76 76) u124 124),Z1236,Z1236⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5782,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2978,(R Z6536 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),Z4178,Z7324,(R u79 Z551 79)⟩,⟨Z1402,(R Z5068 u84 84),Z1402,Z1402⟩,⟨Z2338,Z5998,Z2338,Z2338⟩,⟨Z3219,Z6698,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z737 15),Z4542,(R Z7651 u98 98),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5267 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6138,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z6831,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3732,Z7012,(R u65 Z64 65)⟩,⟨Z1037,(R Z4816 u90 90),Z1037,Z1037⟩,⟨(R Z1920 u102 102),Z5662,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z6420,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4006,Z7191,(R u15 Z320 15)⟩,⟨Z1290,(R (R Z4973 u76 76) u90 90),Z1290,Z1290⟩,⟨(R u106 Z2116 106),Z5832,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),(R Z6564 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4322,(R Z7359 u98 98),(R u15 Z621 15)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z5128,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2364,Z6032,Z2364,Z2364⟩,⟨(R u63 Z3244 63),Z6727,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4584 u124 124),Z7687,(R u79 Z757 79)⟩,⟨Z1655,(R Z5304 u84 84),Z1655,Z1655⟩,⟨(R u49 Z2549 49),Z6190,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z6875 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R Z7048 u108 108),(R u65 Z128 65)⟩,⟨(R u86 Z1112 86),(R Z4857 u124 124),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5726,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u40 Z2871 40),(R Z6455 u98 98),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4064 u76 76),(R Z7238 u98 98),(R u88 Z391 88)⟩,⟨Z1306,(R Z5007 u76 76),Z1306,Z1306⟩,⟨Z2229,(R Z5866 u124 124),Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z6600,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,(R Z4406 u90 90),Z7567,Z690⟩,⟨Z1494,Z5156,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6066,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3262 127),Z6753,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4688 u124 124),Z7728,(R u79 Z793 79)⟩,⟨Z1797,(R (R Z5519 u90 90) u124 124),Z1797,Z1797⟩,⟨(R u113 Z2622 113),Z6218,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,Z6906,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z6969,(R u65 Z19 65)⟩,⟨Z917,(R Z4738 u76 76),(R Z7763 u98 98),Z917⟩,⟨Z1827,(R Z5565 u90 90),Z1827,Z1827⟩,⟨(R Z2694 u124 124),Z6272,(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,Z7116,(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z4895,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5764,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2940 113),Z6504,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,(R Z4120 u76 76),Z7288,Z471⟩,⟨Z1389,(R (R Z5045 u76 76) u124 124),Z1389,Z1389⟩,⟨(R Z2266 u42 42),Z5970,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3201,(R Z6675 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z719,Z4498,Z7632,Z719⟩,⟨(R u86 Z1535 86),(R (R Z5234 u84 84) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2516 49),Z6104,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,Z6790,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,(R Z6992 u98 98),(R u1 Z36 1)⟩,⟨Z972,(R (R Z4770 u84 84) u90 90),(R Z7843 u108 108),Z972⟩,⟨(R (R Z1868 u98 98) u108 108),Z5604,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u113 Z2743 113),Z6344,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3886,Z7172,(R u86 Z276 86)⟩,⟨Z1248,(R (R Z4926 u76 76) u84 84),Z1248,Z1248⟩,⟨(R u40 Z2049 40),(R Z5786 u124 124),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z2991 u42 42),(R Z6547 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4198 u84 84) u90 90),Z7332,(R Z562 u76 76)⟩,⟨Z1406,(R Z5072 u84 84),Z1406,Z1406⟩,⟨Z2344,(R Z6011 u108 108),Z2344,Z2344⟩,⟨Z3223,Z6706,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z744 79),Z4550,Z7665,(R u79 Z744 79)⟩,⟨Z1606,(R Z5273 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z6158,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,Z6838,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3741,(R Z7027 u108 108),(R Z87 u98 98)⟩,⟨(R Z1048 u22 22),(R Z4823 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5683,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u63 Z2826 63),(R Z6432 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4026,(R Z7217 u98 98),(R u79 Z340 79)⟩,⟨Z1294,(R Z4980 u76 76),Z1294,Z1294⟩,⟨(R u106 Z2169 106),Z5853,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3085,Z6570,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),Z4354,(R Z7389 u108 108),(R u79 Z646 79)⟩,⟨Z1452,Z5137,Z1452,Z1452⟩,⟨Z2378,Z6038,Z2378,Z2378⟩,⟨(R u127 Z3250 127),Z6731,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4628,(R Z7693 u98 98),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5308 u84 84) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6196 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,Z6881,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3813,Z7052,Z158⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4864,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u38 Z1942 38),(R Z5730 u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u88 Z2889 88),Z6472,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z406,(R Z4072 u76 76),Z7245,Z406⟩,⟨Z1341,(R Z5011 u76 76),Z1341,Z1341⟩,⟨(R Z2237 u108 108),Z5886,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),Z6616,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,Z4422,Z7576,Z695⟩,⟨Z1499,Z5169,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6080,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z6760,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4698,Z7732,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R Z5526 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6223,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,Z6911,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z6977 u108 108),(R u65 Z23 65)⟩,⟨Z934,(R Z4746 u76 76),(R Z7768 u98 98),Z934⟩,⟨(R u40 Z1831 40),(R Z5577 u90 90),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2698 u84 84) u124 124),Z6286,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,Z7125,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4901 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u40 Z2037 40),Z5774,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2952 113),(R Z6516 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z485 u42 42),Z4138,Z7292,(R Z485 u42 42)⟩,⟨Z1394,(R (R Z5052 u76 76) u124 124),Z1394,Z1394⟩,⟨Z2317,Z5984,Z2317,Z2317⟩,⟨Z3210,(R Z6682 u108 108),Z3210,Z3210⟩⟩,⟨⟨Z723,(R Z4508 u124 124),Z7640,Z723⟩,⟨Z1542,(R Z5247 u84 84),Z1542,Z1542⟩,⟨(R u113 Z2525 113),Z6120,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,Z6818,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z6997 u98 98),(R u1 Z40 1)⟩,⟨Z979,(R Z4778 u84 84),(R Z7848 u108 108),Z979⟩,⟨(R u38 Z1873 38),(R Z5630 u124 124),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),Z6404,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u86 Z287 86),(R Z3976 u76 76),Z7177,(R u86 Z287 86)⟩,⟨Z1273,(R (R Z4933 u76 76) u84 84),Z1273,Z1273⟩,⟨(R Z2104 u42 42),Z5824,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,(R (R Z6552 u98 98) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z585,(R Z4216 u84 84),Z7341,Z585⟩,⟨Z1410,(R Z5105 u90 90),Z1410,Z1410⟩,⟨(R u38 Z2350 38),Z6018,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3227,Z6713,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z748 79),Z4570,(R Z7679 u108 108),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),(R Z5286 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,Z6166,Z2541,Z2541⟩,⟨Z3434,(R Z6844 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,Z7032,(R u1 Z103 1)⟩,⟨Z1075,(R Z4836 u124 124),Z1075,Z1075⟩,⟨(R u38 Z1930 38),Z5706,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2846 127),Z6438,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4036,Z7226,(R u79 Z346 79)⟩,⟨Z1298,(R Z4986 u76 76),Z1298,Z1298⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5857,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3091,(R Z6584 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),(R Z4364 u124 124),Z7397,(R u79 Z657 79)⟩,⟨Z1471,Z5145,Z1471,Z1471⟩,⟨(R u106 Z2386 106),Z6052,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3254 127),Z6737,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4644 u124 124),Z7697,(R u15 Z765 15)⟩,⟨(R Z1736 u42 42),(R (R Z5312 u84 84) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2576 113),Z6202,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3493,Z6888,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z163,Z3832,Z7066,Z163⟩,⟨(R u86 Z1120 86),Z4877,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u40 Z1983 40),(R Z5741 u124 124),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u88 Z2900 88),Z6482,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4080 u76 76),(R Z7249 u98 98),(R u1 Z426 1)⟩,⟨Z1364,(R Z5017 u76 76),Z1364,Z1364⟩,⟨Z2247,Z5911,Z2247,Z2247⟩,⟨(R u127 Z3163 127),Z6623,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,Z4450,(R Z7583 u108 108),Z703⟩,⟨Z1504,(R Z5188 u124 124),Z1504,Z1504⟩,⟨Z2477,Z6087,Z2477,Z2477⟩,⟨(R u63 Z3271 63),Z6764,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4712,(R Z7739 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1814,(R Z5532 u90 90),Z1814,Z1814⟩,⟨Z2645,Z6228,Z2645,Z2645⟩,⟨Z3560,Z6916,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,Z6981,(R u65 Z27 65)⟩,⟨Z960,(R Z4750 u76 76),Z7796,Z960⟩,⟨(R u40 Z1835 40),(R (R Z5582 u90 90) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2707 49),Z6307,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3877,(R Z7134 u98 98),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4910 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5778,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u113 Z2958 113),Z6530,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4168,Z7304,Z512⟩,⟨Z1398,(R (R Z5059 u84 84) u90 90),Z1398,Z1398⟩,⟨Z2327,(R Z5991 u98 98),Z2327,Z2327⟩,⟨Z3215,(R Z6688 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),Z4530,(R (R Z7647 u98 98) u108 108),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5260 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6130 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z6826,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,Z7001,(R u1 Z44 1)⟩,⟨Z986,(R Z4783 u84 84),Z7852,Z986⟩,⟨Z1912,Z5653,Z1912,Z1912⟩,⟨(R u86 Z2792 86),(R Z6411 u98 98),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3994 u90 90),Z7184,(R u15 Z314 15)⟩,⟨(R Z1285 u90 90),(R Z4960 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2110 106),Z5828,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),(R Z6559 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z590,(R Z4242 u84 84),Z7349,Z590⟩,⟨Z1414,(R Z5112 u90 90),Z1414,Z1414⟩,⟨(R u38 Z2357 38),Z6026,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3237 63),Z6720,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4577,Z7683,(R u79 Z752 79)⟩,⟨(R u88 Z1646 88),(R Z5299 u84 84),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2545 49),Z6182,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R Z6851 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7040,(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4853,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u38 Z1934 38),Z5713,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2852 127),Z6448,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4046,Z7234,(R Z374 u24 24)⟩,⟨Z1302,(R Z5001 u76 76),Z1302,Z1302⟩,⟨Z2198,(R Z5862 u124 124),Z2198,Z2198⟩,⟨Z3124,Z6594,Z3124,Z3124⟩⟩,⟨⟨Z669,(R Z4378 u90 90),Z7431,Z669⟩,⟨Z1480,Z5152,Z1480,Z1480⟩,⟨(R Z2398 u102 102),Z6060,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3258 127),Z6748,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4682,Z7720,(R u79 Z786 79)⟩,⟨Z1787,Z5499,Z1787,Z1787⟩,⟨(R u49 Z2598 49),Z6211,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3510,Z6900,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z180,Z3848,(R Z7102 u108 108),Z180⟩,⟨Z1129,(R Z4881 u124 124),Z1129,Z1129⟩,⟨Z2022,Z5747,Z2022,Z2022⟩,⟨(R u49 Z2914 49),Z6490,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4098 u76 76),(R Z7256 u98 98),(R u65 Z441 65)⟩,⟨Z1371,(R Z5030 u76 76),Z1371,Z1371⟩,⟨Z2251,Z5947,Z2251,Z2251⟩,⟨Z3177,(R Z6654 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z709,Z4460,Z7587,Z709⟩,⟨Z1512,(R (R Z5222 u84 84) u90 90),Z1512,Z1512⟩,⟨(R Z2503 u108 108),Z6092,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3292 127),(R Z6769 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z864,Z4720,(R Z7745 u98 98),Z864⟩,⟨(R u40 Z1819 40),(R (R Z5540 u90 90) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2665,Z6244,Z2665,Z2665⟩,⟨Z3574,(R Z6922 u98 98),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z6935,(R u1 Z6 1)⟩,⟨Z888,(R Z4733 u76 76),(R (R Z7760 u98 98) u108 108),Z888⟩,⟨(R u40 Z1824 40),(R Z5550 u90 90),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2671,(R Z6256 u98 98),Z2671,Z2671⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3860,(R Z7108 u98 98),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R Z4892 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,(R Z5752 u124 124),Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z6498,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4110 u76 76),(R Z7285 u108 108),(R u65 Z452 65)⟩,⟨Z1383,(R Z5042 u76 76),Z1383,Z1383⟩,⟨Z2262,Z5963,Z2262,Z2262⟩,⟨Z3198,Z6668,Z3198,Z3198⟩⟩,⟨⟨Z716,Z4476,(R Z7626 u108 108),Z716⟩,⟨Z1529,(R (R Z5231 u84 84) u90 90),Z1529,Z1529⟩,⟨(R u49 Z2513 49),Z6100,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3300 127),Z6778,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z6988,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z4760,Z7815,(R Z966 u84 84)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5598,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2733 113),Z6316,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3883,(R Z7166 u108 108),(R u38 Z265 38)⟩,⟨Z1241,(R Z4920 u76 76),Z1241,Z1241⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5783,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R Z2986 u42 42),(R Z6539 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4184 u124 124),(R Z7327 u108 108),(R u79 Z555 79)⟩,⟨Z1403,(R Z5069 u84 84),Z1403,Z1403⟩,⟨Z2339,Z5999,Z2339,Z2339⟩,⟨Z3220,Z6702,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z741 15),Z4544,(R Z7655 u108 108),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5269 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6140,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z6834 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7014,(R u65 Z66 65)⟩,⟨Z1038,(R Z4818 u90 90),Z1038,Z1038⟩,⟨(R Z1922 u102 102),Z5668,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6426,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4008,Z7199,(R u79 Z328 79)⟩,⟨Z1291,(R (R Z4975 u76 76) u90 90),Z1291,Z1291⟩,⟨Z2121,(R Z5833 u124 124),Z2121,Z2121⟩,⟨(R Z3068 u124 124),(R Z6566 u98 98),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4326,(R Z7360 u98 98),(R u15 Z622 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5134,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u38 Z2368 38),Z6034,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3247 63),Z6728,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z758,Z4586,(R Z7688 u98 98),Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5305 u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6192,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R Z6876 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z7049,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),Z4858,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5727,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u40 Z2876 40),(R Z6456 u98 98),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4066 u76 76) u90 90),Z7240,(R u88 Z393 88)⟩,⟨Z1307,(R Z5008 u76 76),Z1307,Z1307⟩,⟨Z2230,(R Z5869 u124 124),Z2230,Z2230⟩,⟨(R u63 Z3136 63),(R Z6610 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z692,(R Z4408 u90 90),(R Z7568 u98 98),Z692⟩,⟨Z1495,Z5166,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6068,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6754 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4692,Z7729,(R u79 Z794 79)⟩,⟨Z1798,(R Z5520 u90 90),Z1798,Z1798⟩,⟨(R u113 Z2623 113),Z6219,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R Z6907 u98 98),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z6970,(R u65 Z20 65)⟩,⟨Z922,(R Z4740 u76 76),(R Z7764 u98 98),Z922⟩,⟨Z1828,(R Z5572 u90 90),Z1828,Z1828⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6276 u108 108),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,Z7117,(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),Z4898,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5765,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u113 Z2943 113),Z6511,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4122 u84 84),Z7289,(R Z481 u42 42)⟩,⟨Z1390,(R Z5046 u76 76),Z1390,Z1390⟩,⟨(R Z2268 u42 42),Z5978,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3203,(R Z6676 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z720,Z4500,(R Z7633 u98 98),Z720⟩,⟨Z1536,(R Z5237 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2517 49),Z6108,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,Z6806,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,(R Z6993 u98 98),(R u1 Z37 1)⟩,⟨Z973,(R Z4773 u84 84),(R Z7844 u108 108),Z973⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5606 u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),Z6346,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3931,Z7173,(R u86 Z281 86)⟩,⟨Z1256,(R (R Z4927 u76 76) u84 84),Z1256,Z1256⟩,⟨(R u40 Z2050 40),Z5787,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z2997 106),(R Z6548 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z579,(R Z4202 u84 84),(R Z7333 u98 98),Z579⟩,⟨Z1407,(R Z5102 u90 90),Z1407,Z1407⟩,⟨Z2345,(R Z6012 u108 108),Z2345,Z2345⟩,⟨Z3224,Z6710,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z745 79),Z4565,(R Z7673 u108 108),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R Z5274 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),Z6162,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z6839 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7028 u108 108),Z88⟩,⟨(R u86 Z1051 86),(R (R Z4824 u90 90) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5694,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2834 127),Z6434,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4028,Z7219,(R u79 Z341 79)⟩,⟨Z1295,(R Z4981 u76 76),Z1295,Z1295⟩,⟨(R u106 Z2172 106),Z5854,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,Z6572,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4356,Z7392,(R u79 Z647 79)⟩,⟨Z1464,Z5138,Z1464,Z1464⟩,⟨(R u106 Z2380 106),Z6040,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),Z6732,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4634,(R Z7694 u98 98),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2571 113),Z6198,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3488,Z6882,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3823,Z7055,Z159⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4865,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u38 Z1943 38),Z5738,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u88 Z2892 88),(R Z6474 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4074 u76 76),Z7246,(R u1 Z408 1)⟩,⟨Z1343,(R Z5013 u76 76),Z1343,Z1343⟩,⟨(R Z2238 u108 108),Z5887,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),Z6618,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z696,Z4426,Z7577,Z696⟩,⟨Z1500,Z5178,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6082 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z6761,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4704 u124 124),(R Z7733 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,(R Z5528 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6225,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z6912 u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z6978,(R u65 Z24 65)⟩,⟨Z935,(R Z4747 u76 76),Z7774,Z935⟩,⟨Z1832,(R Z5578 u90 90),Z1832,Z1832⟩,⟨(R (R Z2699 u84 84) u124 124),Z6287,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,Z7126,(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4902,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2038 40),Z5775,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2953 113),Z6519,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4142,Z7296,(R u106 Z492 106)⟩,⟨Z1395,(R Z5053 u76 76),Z1395,Z1395⟩,⟨Z2318,Z5986,Z2318,Z2318⟩,⟨Z3211,(R Z6683 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z726 15),Z4510,Z7641,(R u15 Z726 15)⟩,⟨(R u86 Z1546 86),(R Z5254 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2526 113),Z6124,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R Z6819 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z6998 u98 98),(R u1 Z41 1)⟩,⟨Z980,(R Z4780 u84 84),Z7849,Z980⟩,⟨(R u38 Z1880 38),Z5639,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2775 u22 22),Z6406,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z290 86),Z3978,(R Z7178 u98 98),(R u86 Z290 86)⟩,⟨Z1274,(R (R Z4934 u76 76) u84 84),Z1274,Z1274⟩,⟨(R Z2105 u42 42),Z5825,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6555 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z586,(R Z4230 u84 84),Z7342,Z586⟩,⟨Z1411,(R Z5107 u90 90),Z1411,Z1411⟩,⟨Z2351,Z6022,Z2351,Z2351⟩,⟨Z3228,Z6714,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z749 79),Z4572,(R Z7680 u108 108),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),(R Z5288 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2542 49),Z6168,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z6845 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7034,(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4839,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u38 Z1931 38),(R Z5707 u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2847 127),Z6442,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z4038,Z7227,Z349⟩,⟨Z1299,(R Z4987 u76 76),Z1299,Z1299⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5858 u124 124),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3093,Z6588,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),Z4366,Z7412,(R u79 Z658 79)⟩,⟨Z1473,(R Z5146 u124 124),Z1473,Z1473⟩,⟨(R u106 Z2387 106),Z6054,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3255 127),(R Z6738 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4676,Z7706,(R u15 Z766 15)⟩,⟨Z1765,(R Z5419 u90 90),Z1765,Z1765⟩,⟨(R Z2593 u98 98),Z6203,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3495,Z6889,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3842,Z7095,Z164⟩,⟨(R u86 Z1121 86),Z4878,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2015,Z5742,Z2015,Z2015⟩,⟨(R u88 Z2903 88),Z6486,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4081 u76 76),(R (R Z7252 u98 98) u108 108),(R u65 Z434 65)⟩,⟨Z1366,(R Z5018 u76 76),Z1366,Z1366⟩,⟨Z2248,(R Z5915 u98 98),Z2248,Z2248⟩,⟨(R u127 Z3164 127),Z6624,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,Z4454,Z7584,Z704⟩,⟨Z1506,Z5189,Z1506,Z1506⟩,⟨Z2496,Z6088,Z2496,Z2496⟩,⟨(R u63 Z3272 63),Z6766,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4714 u124 124),(R Z7742 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,(R Z5534 u90 90),Z1815,Z1815⟩,⟨Z2647,Z6230,Z2647,Z2647⟩,⟨Z3564,Z6917,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R Z6982 u98 98),(R u65 Z28 65)⟩,⟨Z961,(R Z4751 u84 84),Z7806,Z961⟩,⟨(R u40 Z1836 40),(R Z5583 u90 90),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2719 49),Z6308,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R Z7136 u98 98),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4911 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5779,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2961,Z6532,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z518 15),Z4170,Z7305,(R u15 Z518 15)⟩,⟨Z1399,(R Z5061 u84 84),Z1399,Z1399⟩,⟨Z2328,(R Z5992 u98 98),Z2328,Z2328⟩,⟨Z3216,Z6691,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z731 15),Z4534,(R Z7648 u98 98),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5264 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6131 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z6827,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3726,Z7007,(R u1 Z45 1)⟩,⟨Z990,Z4809,Z990,Z990⟩,⟨Z1917,Z5659,Z1917,Z1917⟩,⟨(R u86 Z2794 86),(R Z6412 u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3998,Z7185,(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),(R (R Z4966 u76 76) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2112 106),Z5829,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),(R Z6560 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z591,(R Z4250 u84 84),Z7350,Z591⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5113 u90 90) u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2358,Z6028,Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z6721 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4578,Z7684,(R u79 Z753 79)⟩,⟨(R u88 Z1647 88),(R (R Z5301 u84 84) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2546 49),Z6184,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,Z6853,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,Z7041,(R u65 Z118 65)⟩,⟨(R u86 Z1107 86),Z4854,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5714,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2855,Z6450,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z382 88),(R Z4052 u76 76),Z7235,(R u88 Z382 88)⟩,⟨Z1303,(R Z5002 u76 76),Z1303,Z1303⟩,⟨Z2212,Z5863,Z2212,Z2212⟩,⟨(R u63 Z3125 63),Z6595,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,(R Z4380 u90 90),Z7440,Z671⟩,⟨Z1490,Z5153,Z1490,Z1490⟩,⟨Z2401,(R Z6062 u98 98),Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z6749,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4684,(R Z7724 u108 108),(R u79 Z787 79)⟩,⟨Z1788,Z5503,Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6212,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,Z6901,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3849,Z7104,(R (R Z188 u76 76) u84 84)⟩,⟨Z1141,Z4882,Z1141,Z1141⟩,⟨(R Z2024 u104 104),(R Z5748 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),Z6492,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4100 u76 76),(R Z7260 u108 108),(R u65 Z446 65)⟩,⟨Z1375,(R Z5031 u76 76),Z1375,Z1375⟩,⟨Z2252,Z5951,Z2252,Z2252⟩,⟨Z3194,(R Z6656 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z710,(R Z4462 u124 124),(R Z7596 u98 98),Z710⟩,⟨Z1513,(R (R Z5223 u84 84) u90 90),Z1513,Z1513⟩,⟨(R Z2504 u104 104),Z6095,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),(R Z6774 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z878,(R Z4722 u124 124),(R Z7746 u98 98),Z878⟩,⟨Z1820,(R Z5541 u90 90),Z1820,Z1820⟩,⟨Z2667,Z6248,Z2667,Z2667⟩,⟨Z3575,Z6924,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z6959,(R u1 Z9 1)⟩,⟨(R Z889 u22 22),(R (R Z4734 u76 76) u84 84),(R (R Z7761 u98 98) u108 108),(R Z889 u22 22)⟩,⟨(R u40 Z1825 40),(R Z5562 u90 90),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2679,Z6260,Z2679,Z2679⟩⟩,⟨⟨Z194,Z3861,(R Z7113 u108 108),Z194⟩,⟨(R u88 Z1156 88),Z4893,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5762,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u49 Z2930 49),Z6500,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,(R (R Z4114 u76 76) u124 124),(R Z7286 u108 108),Z459⟩,⟨Z1387,(R Z5043 u76 76),Z1387,Z1387⟩,⟨(R Z2263 u42 42),Z5964,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3199,Z6672,Z3199,Z3199⟩⟩,⟨⟨Z717,Z4490,Z7629,Z717⟩,⟨Z1530,(R (R Z5232 u84 84) u90 90),Z1530,Z1530⟩,⟨(R u49 Z2514 49),Z6102,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3316 u124 124),Z6781,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z6989,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z4762,Z7817,(R Z967 u84 84)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5600,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2738 113),(R Z6330 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3884,Z7170,(R Z268 u22 22)⟩,⟨Z1242,(R (R (R Z4923 u76 76) u84 84) u90 90),Z1242,Z1242⟩,⟨(R u40 Z2047 40),(R Z5784 u124 124),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2989 u42 42),(R Z6540 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4186,Z7329,(R u79 Z556 79)⟩,⟨Z1404,(R Z5070 u84 84),Z1404,Z1404⟩,⟨Z2342,Z6006,Z2342,Z2342⟩,⟨Z3221,Z6703,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z742 79),(R Z4546 u124 124),Z7658,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5271 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6148,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z6836,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z7015,(R u65 Z67 65)⟩,⟨(R Z1045 u22 22),(R Z4820 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1923,Z5669,Z1923,Z1923⟩,⟨(R u63 Z2820 63),Z6428,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4012,Z7215,(R u79 Z331 79)⟩,⟨Z1292,(R (R Z4976 u76 76) u90 90),Z1292,Z1292⟩,⟨Z2135,Z5834,Z2135,Z2135⟩,⟨Z3074,(R Z6567 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u15 Z634 15),Z4346,(R Z7361 u98 98),(R u15 Z634 15)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z5135,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u106 Z2375 106),Z6035,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3248 127),Z6729,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4588,(R Z7689 u98 98),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6194 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,Z6878,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,Z7050,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4860,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5728,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R Z2881 u24 24),Z6460,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4068 u76 76) u90 90),(R Z7243 u108 108),(R u88 Z396 88)⟩,⟨Z1308,(R Z5009 u76 76),Z1308,Z1308⟩,⟨Z2235,Z5870,Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z6612 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z693,(R Z4410 u90 90),(R Z7573 u108 108),Z693⟩,⟨Z1496,Z5167,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6072,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z6755,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4694,Z7730,(R Z810 u76 76)⟩,⟨Z1799,(R Z5521 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2624 113),Z6220,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,Z6908,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z6972 u98 98),(R u65 Z21 65)⟩,⟨Z923,(R Z4743 u76 76),(R Z7766 u98 98),Z923⟩,⟨(R u40 Z1829 40),(R Z5573 u90 90),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2696 u84 84),Z6280,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R Z7118 u98 98),(R u65 Z225 65)⟩,⟨Z1181,(R Z4899 u124 124),Z1181,Z1181⟩,⟨(R u40 Z2035 40),(R Z5766 u124 124),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2946 113),Z6512,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4130,Z7290,(R Z483 u42 42)⟩,⟨Z1392,(R Z5047 u76 76),Z1392,Z1392⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨Z3208,(R Z6678 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z721,Z4502,(R Z7638 u108 108),Z721⟩,⟨(R u86 Z1540 86),(R Z5243 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2518 49),Z6110,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z6815,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3704,(R Z6995 u98 98),(R u1 Z38 1)⟩,⟨Z974,(R Z4774 u84 84),(R Z7845 u108 108),Z974⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5627,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2750,Z6348,Z2750,Z2750⟩⟩,⟨⟨Z284,Z3959,Z7175,Z284⟩,⟨Z1259,(R (R Z4929 u76 76) u84 84),Z1259,Z1259⟩,⟨(R u40 Z2055 40),(R Z5788 u124 124),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u106 Z3008 106),(R (R Z6550 u98 98) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z580,(R Z4206 u84 84),(R Z7338 u108 108),Z580⟩,⟨Z1408,(R Z5103 u90 90),Z1408,Z1408⟩,⟨Z2347,Z6014,Z2347,Z2347⟩,⟨Z3225,Z6711,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z746 79),Z4566,Z7676,(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),(R (R Z5275 u84 84) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2539 113),Z6163,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3420,(R Z6840 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7029 u108 108),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R Z4825 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5701,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2837 127),Z6435,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4030,(R Z7222 u108 108),(R u79 Z343 79)⟩,⟨Z1296,(R Z4983 u76 76),Z1296,Z1296⟩,⟨(R u106 Z2181 106),(R Z5855 u124 124),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3087,Z6580,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),Z4358,Z7395,(R u79 Z648 79)⟩,⟨Z1465,Z5143,Z1465,Z1465⟩,⟨(R u106 Z2381 106),Z6044,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3252 127),Z6735,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4636,(R Z7695 u98 98),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5310 u84 84) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z6199,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z6883,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,Z3829,(R Z7058 u98 98),Z160⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4866 u124 124),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u38 Z1944 38),Z5739,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2896,(R Z6476 u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z414 1),(R Z4076 u76 76),Z7247,(R u1 Z414 1)⟩,⟨Z1356,(R Z5015 u76 76),Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z5890,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),Z6619,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,Z4428,(R Z7578 u98 98),Z697⟩,⟨Z1501,Z5179,Z1501,Z1501⟩,⟨Z2454,(R Z6083 u108 108),Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z6762,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4706,(R (R Z7736 u98 98) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1812,(R Z5529 u90 90),Z1812,Z1812⟩,⟨(R u113 Z2635 113),Z6226,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,Z6914,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z6979,(R u65 Z25 65)⟩,⟨Z940,(R Z4748 u76 76),(R Z7788 u108 108),Z940⟩,⟨Z1833,(R (R Z5579 u90 90) u124 124),Z1833,Z1833⟩,⟨Z2700,Z6288,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3875,Z7127,(R u65 Z233 65)⟩,⟨(R u88 Z1216 88),(R (R Z4907 u76 76) u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z2039 40),Z5776,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2955 113),Z6522,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4146,(R Z7297 u98 98),(R u106 Z503 106)⟩,⟨Z1396,(R (R Z5054 u76 76) u124 124),Z1396,Z1396⟩,⟨Z2319,Z5988,Z2319,Z2319⟩,⟨Z3213,(R Z6684 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z727 15),Z4522,Z7642,(R u15 Z727 15)⟩,⟨(R Z1549 u90 90),(R Z5257 u84 84),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2527 113),Z6126,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z6824 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R Z6999 u98 98),(R u1 Z42 1)⟩,⟨Z984,(R Z4781 u84 84),Z7850,Z984⟩,⟨Z1886,Z5643,Z1886,Z1886⟩,⟨(R u86 Z2783 86),Z6408,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3982 u84 84),Z7180,(R Z295 u102 102)⟩,⟨(R Z1282 u90 90),(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2107 u42 42),(R Z5826 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6556 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z588,(R Z4234 u84 84),(R Z7343 u98 98),Z588⟩,⟨Z1412,(R Z5110 u90 90),Z1412,Z1412⟩,⟨Z2352,Z6023,Z2352,Z2352⟩,⟨Z3229,Z6715,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z750 79),Z4574,(R Z7681 u108 108),(R u79 Z750 79)⟩,⟨(R u88 Z1643 88),(R Z5289 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2543 49),Z6172,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R Z6846 u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,Z7036,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4849,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u38 Z1932 38),Z5709,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2849 127),Z6444,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,(R Z4042 u124 124),(R Z7228 u98 98),Z353⟩,⟨Z1300,(R (R Z4989 u76 76) u124 124),Z1300,Z1300⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5859,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3094,Z6590,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),(R Z4370 u90 90),Z7422,(R u79 Z659 79)⟩,⟨Z1478,Z5147,Z1478,Z1478⟩,⟨Z2390,Z6056,Z2390,Z2390⟩,⟨(R u127 Z3256 127),Z6745,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4678,Z7708,(R u15 Z767 15)⟩,⟨Z1783,(R Z5420 u90 90),Z1783,Z1783⟩,⟨Z2594,Z6204,Z2594,Z2594⟩,⟨Z3496,Z6890,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z165,Z3843,Z7096,Z165⟩,⟨(R u86 Z1122 86),Z4879,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2016,Z5743,Z2016,Z2016⟩,⟨(R Z2906 u104 104),Z6487,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4084 u76 76),(R Z7254 u98 98),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z5019 u76 76) u124 124),Z1369,Z1369⟩,⟨Z2249,Z5930,Z2249,Z2249⟩,⟨(R u127 Z3165 127),Z6626,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z706,Z4456,Z7585,Z706⟩,⟨Z1507,Z5191,Z1507,Z1507⟩,⟨(R (R Z2501 u104 104) u108 108),Z6090,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),Z6767,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4716 u124 124),(R (R Z7743 u98 98) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z5538 u90 90),Z1817,Z1817⟩,⟨Z2654,Z6232,Z2654,Z2654⟩,⟨Z3566,Z6920,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,Z6983,(R u65 Z29 65)⟩,⟨Z963,(R Z4754 u90 90),(R Z7810 u108 108),Z963⟩,⟨(R u40 Z1837 40),(R (R Z5584 u90 90) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2727 113),(R Z6310 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z247,Z3879,(R Z7147 u108 108),Z247⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4915 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5780,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z2965,(R Z6534 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),Z4174,Z7321,(R u15 Z519 15)⟩,⟨Z1400,(R Z5062 u84 84),Z1400,Z1400⟩,⟨Z2329,Z5994,Z2329,Z2329⟩,⟨Z3217,Z6695,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z732 15),Z4538,(R Z7649 u98 98),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5265 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6132 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,Z6828,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,Z7010,(R u65 Z62 65)⟩,⟨(R Z995 u24 24),Z4810,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1918 u102 102),Z5660,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2797 86),Z6414,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z317 15),Z4000,Z7186,(R u15 Z317 15)⟩,⟨Z1287,(R (R Z4968 u76 76) u90 90),Z1287,Z1287⟩,⟨(R u106 Z2113 106),(R Z5830 u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),(R Z6562 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R Z4314 u90 90),Z7351,Z618⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5114 u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u38 Z2362 38),Z6030,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3239 63),Z6723,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4579,Z7685,(R u79 Z754 79)⟩,⟨(R u88 Z1649 88),(R Z5302 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2547 49),Z6186,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3455,(R Z6858 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,Z7042,(R u65 Z126 65)⟩,⟨(R u86 Z1108 86),Z4855,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5715 u124 124),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2859,Z6452,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4054 u76 76) u84 84),Z7236,(R u88 Z385 88)⟩,⟨Z1304,(R Z5004 u76 76),Z1304,Z1304⟩,⟨Z2214,(R Z5864 u124 124),Z2214,Z2214⟩,⟨(R u63 Z3126 63),Z6596,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z688,(R Z4384 u90 90),Z7441,Z688⟩,⟨Z1491,Z5154,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6063 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z6751,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4685 u124 124),(R Z7726 u108 108),(R u79 Z788 79)⟩,⟨Z1789,(R Z5509 u90 90),Z1789,Z1789⟩,⟨Z2619,(R Z6214 u108 108),Z2619,Z2619⟩,⟨Z3521,Z6904,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3854,Z7105,(R Z190 u84 84)⟩,⟨Z1142,Z4889,Z1142,Z1142⟩,⟨(R Z2025 u104 104),Z5749,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6494 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4104 u76 76),(R Z7267 u108 108),(R u65 Z447 65)⟩,⟨Z1376,(R Z5032 u76 76),Z1376,Z1376⟩,⟨Z2259,Z5956,Z2259,Z2259⟩,⟨Z3195,Z6662,Z3195,Z3195⟩⟩,⟨⟨Z712,(R Z4464 u124 124),Z7604,Z712⟩,⟨Z1516,(R (R Z5224 u84 84) u90 90),Z1516,Z1516⟩,⟨(R (R Z2505 u104 104) u108 108),Z6096,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3294 127),Z6775,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z879,(R Z4724 u124 124),(R Z7747 u98 98),Z879⟩,⟨Z1821,(R Z5545 u90 90),Z1821,Z1821⟩,⟨Z2668,Z6252,Z2668,Z2668⟩,⟨Z3578,Z6929,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29549 ok29549)
