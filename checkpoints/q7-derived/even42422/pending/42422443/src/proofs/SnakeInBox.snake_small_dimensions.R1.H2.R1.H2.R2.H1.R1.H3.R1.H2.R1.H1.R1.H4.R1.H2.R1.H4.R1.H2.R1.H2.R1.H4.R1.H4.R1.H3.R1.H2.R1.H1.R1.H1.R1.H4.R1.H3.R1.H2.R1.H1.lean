import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s19926 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136353804124246) (lf 90117) (lf 90117)) (node (lf 9224227823600260169882) (lf 846767993437683750) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16577798375) (lf 3408193)) (node (node (lf 1243039678521843716) (lf 1004403883113906214) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 5973352517) (lf 990895278289027120) (lf 5973352517) (lf 5973352517)) (lf 62129722695761) (lf 1277980)) (node (node (lf 6912663591) (lf 1044940129259290680) (lf 6912663591) (lf 6912663591)) (node (lf 64327135158293) (lf 8707800054874742849596) (lf 64327135158293) (lf 64327135158293)) (lf 2039929) (lf 117659287601196)) (node (node (lf 1071961176664260774) (lf 1099008066416705644) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 51133398294557) (lf 2105591) (lf 1736788))) (node (node (node (lf 10403029131) (lf 9150566961834990714964) (lf 10403029131) (lf 10403029131)) (node (lf 139101174472861) (lf 8560235097389424853030) (lf 139101174472861) (lf 139101174472861)) (lf 1117024664621465828) (lf 3162451)) (node (node (lf 3959660571) (lf 1004410480452206634) (lf 3959660571) (lf 3959660571)) (node (lf 1695823) (lf 114355115524144) (lf 1695823) (lf 1695823)) (lf 1153054011731804368) (lf 131951865233436)) (node (node (lf 32438747504683) (lf 990899682979577924) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704470319253) (lf 945863679793578052) (lf 134704470319253) (lf 134704470319253)) (lf 1153058410315284712) (lf 8855446056262632734764)) (node (node (lf 133603213631667) (lf 1044912086343614476) (lf 133603213631667) (lf 133603213631667)) (lf 1826911) (lf 8658067521) (lf 123159932829786))) (node (node (node (lf 11611119757) (lf 122604942458892) (lf 11611119757) (lf 11611119757)) (node (lf 1581121) (lf 8707691958588081111082) (lf 1581121) (lf 1581121)) (lf 9224444023324234301610) (lf 3285391)) (node (node (lf 51131384569869) (lf 108864469516336) (lf 51131384569869) (lf 51131384569869)) (node (lf 16174948559) (lf 1099005860212703280) (lf 16174948559) (lf 16174948559)) (lf 2007157) (lf 9150368781461153497132)) (node (node (lf 1053944578930204810) (lf 1099000917913403462) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 118211661586583) (lf 1044949469739286608) (lf 118211661586583) (lf 118211661586583)) (lf 16846250171) (lf 8265006131814288850990)) (node (node (lf 135801968418983) (lf 936825694213242892) (lf 135801968418983) (lf 135801968418983)) (lf 140752589668560) (lf 17248821441) (lf 113262583201856))) (node (node (node (lf 3422724115) (lf 936853735786283028) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 846774590507466800) (lf 1630279) (lf 1630279)) (lf 1135037413930598572) (lf 3391869)) (node (node (lf 1269911) (lf 1004411580500721714) (lf 1269911) (lf 1269911)) (node (lf 133605361377491) (lf 945857082723811384) (lf 133605361377491) (lf 133605361377491)) (lf 1117027414004498644) (lf 8264961094718503436332)) (node (node (lf 7315234829) (lf 1004423677276291154) (lf 7315234829) (lf 7315234829)) (lf 51133398278219) (lf 141304224653533) (lf 105565330604086)) (node (node (lf 33539064487979) (lf 8117414150532183326740) (lf 33539064487979) (lf 33539064487979)) (lf 7315693637) (lf 3359007) (lf 116562057658446)))) (node (node (node (node (lf 1196170) (lf 136354072559706) (lf 1196170) (lf 1196170)) (node (lf 68723839311931) (lf 6936804525309719674918) (lf 68723839311931) (lf 68723839311931)) (lf 16040911015) (lf 3178821)) (node (node (lf 116558702747794) (lf 1004411579695415334) (lf 116558702747794) (lf 116558702747794)) (node (lf 1477237858288402502) (lf 891820483057057840) (lf 1477237858288402502) (lf 1477237858288402502)) (lf 111225898279995991730552880) (lf 131951865233436)) (node (node (lf 12215238823) (lf 1004413780195098684) (lf 12215238823) (lf 12215238823)) (node (lf 64327403610181) (lf 1044938474623008828) (lf 64327403610181) (lf 64327403610181)) (lf 66527500640313) (lf 136350985551916)) (node (node (lf 35737416622125) (lf 6936741460621285212172) (lf 35737416622125) (lf 35737416622125)) (lf 68725987057693) (lf 2056439) (lf 1966192))) (node (node (node (lf 13624270987) (lf 122609103093823) (lf 13624270987) (lf 13624270987)) (node (lf 1135012671898730652) (lf 8560280133385698639910) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 136355549880548) (lf 3318163)) (node (node (lf 12550643867) (lf 105014769680426) (lf 12550643867) (lf 12550643867)) (node (lf 131405666967751) (lf 1098992666072973360) (lf 131405666967751) (lf 131405666967751)) (lf 7852679219) (lf 8043735265026314502172)) (node (node (lf 10994736881380184383498) (lf 1062972120760156228) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 134704470204565) (lf 990899676335767620) (lf 134704470204565) (lf 134704470204565)) (lf 1153058410315186360) (lf 100067235512366)) (node (node (lf 133053122240658) (lf 8560117989505461846028) (lf 133053122240658) (lf 133053122240658)) (lf 1843423) (lf 8657969249) (lf 105565330604086))) (node (node (node (lf 1171595) (lf 1062954524816015372) (lf 1171595) (lf 1171595)) (node (lf 96718788228421268019740704) (lf 8560136020396645777450) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 13429788191944845590572) (lf 3482023)) (node (node (lf 121508719730843) (lf 114362027737136) (lf 121508719730843) (lf 121508719730843)) (node (lf 50033618231379) (lf 7231970454783723536440) (lf 50033618231379) (lf 50033618231379)) (lf 13724936101522781798484) (lf 105564659515436)) (node (node (lf 33538393350187) (lf 122609103208522) (lf 33538393350187) (lf 33538393350187)) (node (lf 9076798001593970114710) (lf 1098993765584666706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366109) (lf 123156980039726)) (node (node (lf 9076653868811560468630) (lf 8560280119092047478796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892581) (lf 3252619) (lf 131954281152576))) (node (node (node (lf 10403094675) (lf 122605479329812) (lf 10403094675) (lf 10403094675)) (node (lf 127008023109831) (lf 1044932977064558640) (lf 127008023109831) (lf 127008023109831)) (lf 7449731119) (lf 3539327)) (node (node (lf 1237135) (lf 105015306551346) (lf 1237135) (lf 1237135)) (node (lf 1089988771796639890) (lf 1098979471933505592) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 8121147447) (lf 7822257251347178405932)) (node (node (lf 130304812884109) (lf 120959097602136) (lf 130304812884109) (lf 130304812884109)) (lf 121510733373595) (lf 139104664527037) (lf 116560715481146)) (node (node (lf 103916399648939) (lf 8707745989688981749780) (lf 103916399648939) (lf 103916399648939)) (lf 827461) (lf 3309861) (lf 131955220676686)))) (node (node (node (node (lf 172037) (lf 138553498501216) (lf 172037) (lf 172037)) (node (lf 68723839311901) (lf 828753596807315494) (lf 68723839311901) (lf 68723839311901)) (lf 9076870068535266164902) (lf 3342661)) (node (node (lf 1761431) (lf 1004423674323501094) (lf 1761431) (lf 1761431)) (node (lf 1486246157188947978) (lf 1044942872669356080) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 141303419347177) (lf 105563585773596)) (node (node (lf 401447) (lf 1062954528037240892) (lf 401447) (lf 401447)) (node (lf 51132995510293) (lf 9003002003250161090620) (lf 51132995510293) (lf 51132995510293)) (lf 113643749955257345633878072) (lf 9298086849239174463532)) (node (node (lf 7583703085) (lf 765688908372852748) (lf 7583703085) (lf 7583703085)) (lf 123709890928797) (lf 2023663) (lf 123159127523406))) (node (node (node (lf 7453250302387237781643) (lf 860285394758287372) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532543) (lf 882798990016774186) (lf 532543) (lf 532543)) (lf 7181262891) (lf 3473761)) (node (node (lf 12550627467) (lf 1062954526829281322) (lf 12550627467) (lf 12550627467)) (node (lf 8781650092566125265038) (lf 120952453791792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443662547) (lf 6715398563727063498796)) (node (node (lf 102815948431499) (lf 1004417079401119814) (lf 102815948431499) (lf 102815948431499)) (node (lf 1098995421161226388) (lf 9003002007648207601732) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389615675) (lf 116559910174766)) (node (node (lf 31339772796967) (lf 846753701665669132) (lf 31339772796967) (lf 31339772796967)) (lf 1843297) (lf 17249050865) (lf 123157516910646))) (node (node (node (lf 13892706443) (lf 105013292957716) (lf 13892706443) (lf 13892706443)) (node (lf 140750441922748) (lf 891806190613872682) (lf 140750441922748) (lf 140750441922748)) (lf 139104396091621) (lf 3309941)) (node (node (lf 121508719730829) (lf 122610311200816) (lf 121508719730829) (lf 121508719730829)) (node (lf 12470404365078758055954) (lf 9002857885863061717048) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 139104664576213) (lf 117659287601196)) (node (node (lf 59927477723179) (lf 1099000918181838922) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510288983) (lf 1099005860212703320) (lf 6510288983) (lf 6510288983)) (lf 139105067245805) (lf 9150512897748741242926)) (node (node (lf 8120639543) (lf 936830091722620948) (lf 8120639543) (lf 8120639543)) (lf 1990887) (lf 3178765) (lf 7896161332227578953792))) (node (node (node (lf 14161207443) (lf 1044957719029415956) (lf 14161207443) (lf 14161207443)) (node (lf 15436792007) (lf 909828284765110320) (lf 15436792007) (lf 15436792007)) (lf 16175194287) (lf 94568469331996)) (node (node (lf 1826959) (lf 1062954527366152242) (lf 1826959) (lf 1826959)) (node (lf 51133264076883) (lf 8560172059089269456956) (lf 51133264076883) (lf 51133264076883)) (lf 16712130775) (lf 7600923344060025405484)) (node (node (lf 1062952877763674252) (lf 129757338239064) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 9224371956933029675162) (lf 9445872513900345131196) (lf 1572928)) (node (node (lf 138001394393259) (lf 8707809040083765051412) (lf 138001394393259) (lf 138001394393259)) (lf 16443613413) (lf 3162419) (lf 119860995244116)))) (node (node (node (node (lf 1138699) (lf 8265105228598277226574) (lf 1138699) (lf 1138699)) (node (lf 139100906021037) (lf 8560172046994641551398) (lf 139100906021037) (lf 139100906021037)) (lf 991337) (lf 3260747)) (node (node (lf 1237141) (lf 1099000915765919782) (lf 1237141) (lf 1237141)) (node (lf 119860593516682) (lf 108857557303344) (lf 119860593516682) (lf 119860593516682)) (lf 9445818464107210014928) (lf 116558702215196)) (node (node (lf 860209) (lf 945863686705791044) (lf 860209) (lf 860209)) (node (lf 134705007206611) (lf 891820484265033796) (lf 134705007206611) (lf 134705007206611)) (lf 141303956283625) (lf 9150539918246993887276)) (node (node (lf 63225878470707) (lf 882782497342357516) (lf 63225878470707) (lf 63225878470707)) (lf 1008927827197329564) (lf 1958079) (lf 131955623329876))) (node (node (node (lf 9887652997285959254020) (lf 1004411577950584844) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1581247) (lf 990885382684278826) (lf 1581247) (lf 1581247)) (lf 15906726059) (lf 3309923)) (node (node (lf 51129505521685) (lf 122607894986800) (lf 51129505521685) (lf 51129505521685)) (node (lf 7583965263) (lf 1044956066809086000) (lf 7583965263) (lf 7583965263)) (lf 16846315731) (lf 7822203208151649861676)) (node (node (lf 129205167022219) (lf 1004423676470984774) (lf 129205167022219) (lf 129205167022219)) (node (lf 48934106587207) (lf 8560226107782356140102) (lf 48934106587207) (lf 48934106587207)) (lf 16980598971) (lf 105564793733166)) (node (node (lf 135802102669491) (lf 882782498684698636) (lf 135802102669491) (lf 135802102669491)) (lf 106390194929471083827036192) (lf 17249018081) (lf 8265006138411358617658))) (node (node (node (lf 1712271) (lf 882810540257738772) (lf 1712271) (lf 1712271)) (node (lf 15302557893) (lf 8707800044979138199594) (lf 15302557893) (lf 15302557893)) (lf 1135039063399416036) (lf 3449251)) (node (node (lf 990895282651873420) (lf 134153237332016) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 133605092925651) (lf 891813887195267128) (lf 133605092925651) (lf 133605092925651)) (lf 139104664461525) (lf 138550008840236)) (node (node (lf 7315267629) (lf 1098992671106433104) (lf 7315267629) (lf 7315267629)) (lf 66526963769429) (lf 139105067180221) (lf 8855446057362144362542)) (node (node (lf 16711622839) (lf 1098959680723877908) (lf 16711622839) (lf 16711622839)) (lf 7315726437) (lf 3326221) (lf 9150548936441364922432))) (node (node (node (lf 7748434236364146507923) (lf 1099000914557960212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7047012421) (lf 1098979471933243440) (lf 7047012421) (lf 7047012421)) (lf 16040911023) (lf 9150359765465805717532)) (node (node (lf 160535408902148) (lf 1004410481391730744) (lf 160535408902148) (lf 160535408902148)) (node (lf 51132995625029) (lf 8707755018878469062716) (lf 51132995625029) (lf 51132995625029)) (lf 16577781975) (lf 8855301941074556616748)) (node (node (lf 96218744414351) (lf 1062972122370768988) (lf 96218744414351) (lf 96218744414351)) (lf 53332555817045) (lf 9445872510601273245884) (lf 123158187999296)) (node (node (lf 7010609527555859234970) (lf 1098959680724205588) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892455) (lf 3506487) (lf 138552693194836))))) (node (node (node (node (node (lf 155659) (lf 138552827412566) (lf 155659) (lf 155659)) (node (lf 1548349) (lf 936839987327270950) (lf 1548349) (lf 1548349)) (lf 15638257863) (lf 3506497)) (node (node (lf 10537312403) (lf 1004406082137194534) (lf 10537312403) (lf 10537312403)) (node (lf 7047094341) (lf 1044938474622779440) (lf 7047094341) (lf 7047094341)) (lf 62129722695729) (lf 116558702215196)) (node (node (lf 30239724199943) (lf 1099000916973879352) (lf 30239724199943) (lf 30239724199943)) (node (lf 51133264076869) (lf 9002947960054632546364) (lf 51133264076869) (lf 51133264076869)) (lf 66528306077785) (lf 119858310889516)) (node (node (lf 1071961176664260750) (lf 666609713886167052) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 68725718605853) (lf 2105583) (lf 1753174))) (node (node (node (lf 11476770955) (lf 9150593983432754987092) (lf 11476770955) (lf 11476770955)) (node (lf 139100905906333) (lf 990883183661350950) (lf 139100905906333) (lf 139100905906333)) (lf 131957033582820) (lf 3277139)) (node (node (lf 6107144219) (lf 1004411579963850794) (lf 6107144219) (lf 6107144219)) (node (lf 44535523139655) (lf 990906273405468720) (lf 44535523139655) (lf 44535523139655)) (lf 1153054011597586640) (lf 136349911810076)) (node (node (lf 32438613270539) (lf 1004423676336767044) (lf 32438613270539) (lf 32438613270539)) (node (lf 134705007206597) (lf 8117513256112264724548) (lf 134705007206597) (lf 134705007206597)) (lf 9445854497302812360888) (lf 9150593961442522431532)) (node (node (lf 133602945163411) (lf 1062926485121531916) (lf 133602945163411) (lf 133602945163411)) (lf 794719) (lf 8658034801) (lf 131956428636256))) (node (node (node (lf 94568470126730) (lf 990896930777956364) (lf 94568470126730) (lf 94568470126730)) (node (lf 96718788228421268288241712) (lf 7231970447087142141994) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1941613) (lf 3375473)) (node (node (lf 103914386186389) (lf 122608834625584) (lf 103914386186389) (lf 103914386186389)) (node (lf 16175079633) (lf 6936804531906789441586) (lf 16175079633) (lf 16175079633)) (lf 68727597867093) (lf 9297942734051098345516)) (node (node (lf 1053944579064422538) (lf 1004417079669555274) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 999917328870719638) (lf 8707854109065387671632) (lf 999917328870719638) (lf 999917328870719638)) (lf 16846119099) (lf 8855301942174068244526)) (node (node (lf 7010591510958326464662) (lf 8707800028486463782924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 942183) (lf 9482761497348356702400) (lf 116561118134336))) (node (node (node (lf 5570207763) (lf 1004417076045676564) (lf 5570207763) (lf 5570207763)) (node (lf 5839118407) (lf 882803388063301680) (lf 5839118407) (lf 5839118407)) (lf 1135039063399366828) (lf 3416479)) (node (node (lf 1269903) (lf 936853737799548978) (lf 1269903) (lf 1269903)) (node (lf 133605361344659) (lf 990893079266000952) (lf 133605361344659) (lf 133605361344659)) (lf 1135041812513980628) (lf 9150404810258172526636)) (node (node (lf 103915460059277) (lf 1044957723190165586) (lf 103915460059277) (lf 103915460059277)) (lf 121510733439179) (lf 141304224653501) (lf 116560447045686)) (node (node (lf 67624059232299) (lf 7748515297854340235284) (lf 67624059232299) (lf 67624059232299)) (lf 893029) (lf 3178789) (lf 117661569302606)))) (node (node (node (node (lf 1409392645) (lf 138553095848026) (lf 1409392645) (lf 1409392645)) (node (lf 33539064438813) (lf 7231952430489609371686) (lf 33539064438813) (lf 33539064438813)) (lf 16577781959) (lf 3227973)) (node (node (lf 5838921751) (lf 1004418176765280294) (lf 5838921751) (lf 5838921751)) (node (lf 58829979639883) (lf 936856480001851440) (lf 58829979639883) (lf 58829979639883)) (lf 132507192107241) (lf 138548935098396)) (node (node (lf 15436464295) (lf 1004418178241675324) (lf 15436464295) (lf 15436464295)) (node (lf 48933972254741) (lf 1062952873400926268) (lf 48933972254741) (lf 48933972254741)) (lf 113643749955258445950812216) (lf 138550008840236)) (node (node (lf 4362477615) (lf 7231889365801174908940) (lf 4362477615) (lf 4362477615)) (lf 139103053766869) (lf 2056431) (lf 2031736))) (node (node (node (lf 11476885643) (lf 860268902083624972) (lf 11476885643) (lf 11476885643)) (node (lf 9298023808194401632412) (lf 9003056034351061729318) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1925227) (lf 3375457)) (node (node (lf 14698127515) (lf 122606955724842) (lf 14698127515) (lf 14698127515)) (node (lf 8781650092566125297862) (lf 115454627168304) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7718199347) (lf 9150539909450900865052)) (node (node (lf 102816082665643) (lf 1098986074036666436) (lf 102816082665643) (lf 102816082665643)) (node (lf 1098999269653364932) (lf 1044942872669519940) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153058410180968632) (lf 102266258800686)) (node (node (lf 133053390676114) (lf 8707691942095406694412) (lf 133053390676114) (lf 133053390676114)) (lf 1827035) (lf 8657969217) (lf 7896071254737473241142))) (node (node (node (lf 1433743) (lf 1098983321835044876) (lf 1433743) (lf 1433743)) (node (lf 141300197728441) (lf 8707709972986590625834) (lf 141300197728441) (lf 141300197728441)) (lf 139104396091627) (lf 3539313)) (node (node (lf 103914386137229) (lf 122609640030256) (lf 103914386137229) (lf 103914386137229)) (node (lf 63228026216531) (lf 846777890921480248) (lf 63228026216531) (lf 63228026216531)) (lf 13724936103172250566740) (lf 1409068)) (node (node (lf 4094009387) (lf 1004423676739420234) (lf 4094009387) (lf 4094009387)) (node (lf 53332287348821) (lf 1044956066809086040) (lf 53332287348821) (lf 53332287348821)) (lf 68727329366077) (lf 131953073193006)) (node (node (lf 1515577) (lf 8707908114877520871436) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 3285391) (lf 136352327729216))) (node (node (node (lf 12013707411) (lf 990896931314827284) (lf 12013707411) (lf 12013707411)) (node (lf 126458200178887) (lf 846777889042399280) (lf 126458200178887) (lf 126458200178887)) (lf 16175194347) (lf 6420241642551826022428)) (node (node (lf 1564823) (lf 990896933328093234) (lf 1564823) (lf 1564823)) (node (lf 1089990970819895442) (lf 8707908139066776682552) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 7986667575) (lf 8264979109117012951084)) (node (node (lf 103365704237196) (lf 122610311200856) (lf 103365704237196) (lf 103365704237196)) (lf 120410684874907) (lf 139104664395965) (lf 123157785346106)) (node (node (lf 103916399648923) (lf 9002893894868871446548) (lf 103916399648923) (lf 103916399648923)) (lf 15906709733) (lf 3326245) (lf 136353267253326)))) (node (node (node (node (lf 4630683653) (lf 136355548954736) (lf 4630683653) (lf 4630683653)) (node (lf 106115557187757) (lf 8560118003799113007142) (lf 106115557187757) (lf 106115557187757)) (lf 1908841) (lf 3424585)) (node (node (lf 12282159251) (lf 1044940128051331110) (lf 12282159251) (lf 12282159251)) (node (lf 129207314800843) (lf 1062957271447273520) (lf 129207314800843) (lf 129207314800843)) (lf 132507057856721) (lf 8265006121918684200988)) (node (node (lf 466983) (lf 1098983325056270396) (lf 466983) (lf 466983)) (node (lf 64327672045589) (lf 8707908141265799938108) (lf 64327672045589) (lf 64327672045589)) (lf 136905775554793) (lf 7896161321232462676012)) (node (node (lf 62126769446957) (lf 8707628891700623392780) (lf 62126769446957) (lf 62126769446957)) (lf 139103322218653) (lf 2023647) (lf 117661971955796))) (node (node (node (lf 1155085) (lf 860290892316508172) (lf 1155085) (lf 1155085)) (node (lf 516155) (lf 891806189405732906) (lf 516155) (lf 516155)) (lf 16040960235) (lf 3490145)) (node (node (lf 14698111115) (lf 1098983323848310826) (lf 14698111115) (lf 14698111115)) (node (lf 8781650092016033906830) (lf 127550328864816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515) (lf 7084333445201925619756)) (node (node (lf 129204227498123) (lf 1004418178912763974) (lf 129204227498123) (lf 129204227498123)) (node (lf 9003002017000365523092) (lf 9003056050843736145988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599027) (lf 123156980039726)) (node (node (lf 93696104730989123407855654) (lf 8560136003903971360780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332555800657) (lf 17249050849) (lf 136351656640566))) (node (node (node (lf 13892968591) (lf 122605479002132) (lf 13892968591) (lf 13892968591)) (node (lf 140750441922744) (lf 936842186887659562) (lf 140750441922744) (lf 140750441922744)) (lf 132507057823917) (lf 3252619)) (node (node (lf 846763051944411276) (lf 127556167467056) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12470512451469814947858) (lf 7305793459875714990136) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 139104933028069) (lf 119858310889516)) (node (node (lf 59926403964941) (lf 1004418179583852624) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769431) (lf 9003056064037875679324) (lf 66526963769431) (lf 66526963769431)) (lf 139105067245789) (lf 8265096203806836424750)) (node (node (lf 8120705081) (lf 81369766428692) (lf 8120705081) (lf 8120705081)) (lf 1990891) (lf 3244301) (lf 8265096213702441074752))) (node (node (node (lf 12013756563) (lf 1062954525352886292) (lf 12013756563) (lf 12013756563)) (node (lf 126458200178887) (lf 936849882931986480) (lf 126458200178887) (lf 126458200178887)) (lf 16040943823) (lf 7822194192156302082076)) (node (node (lf 999903581216882830) (lf 1062972119552196658) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 48933972369477) (lf 8707746011679214305340) (lf 48933972369477) (lf 48933972369477)) (lf 16712130743) (lf 7822284272944942678060)) (node (node (lf 129754989961356) (lf 134153237332056) (lf 129754989961356) (lf 129754989961356)) (lf 9224371956933029609626) (lf 9445872513900345000124) (lf 116561118134336)) (node (node (lf 138001394393243) (lf 9002956945263654748180) (lf 138001394393243) (lf 138001394393243)) (lf 15906676933) (lf 3309875) (lf 123159530176596)))) (node (node (node (node (lf 2885787659) (lf 8855401038958056620110) (lf 2885787659) (lf 2885787659)) (node (lf 139100906021021) (lf 8560181054193896308774) (lf 139100906021021) (lf 139100906021021)) (lf 136905372803303) (lf 3359055)) (node (node (lf 1515671) (lf 105014769352746) (lf 1515671) (lf 1515671)) (node (lf 128656686538890) (lf 1044943972181000240) (lf 128656686538890) (lf 128656686538890)) (lf 1153054011731837160) (lf 117658213859356)) (node (node (lf 860217) (lf 1004418178778546244) (lf 860217) (lf 860217)) (node (lf 121510330785941) (lf 8560181070686570725444) (lf 121510330785941) (lf 121510330785941)) (lf 141303956283577) (lf 8265105209906579554348)) (node (node (lf 1378164161762451474) (lf 936825693676109836) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 9298167940976811344028) (lf 9445859000902036996286) (lf 138552693194836))) (node (node (node (lf 1206988891270258692) (lf 909832137485139980) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564859) (lf 1044928579018031146) (lf 1564859) (lf 1564859)) (lf 16040943787) (lf 3342691)) (node (node (lf 33537050976269) (lf 105015977410608) (lf 33537050976269) (lf 33537050976269)) (node (lf 62128917192783) (lf 1062970465587003440) (lf 62128917192783) (lf 62128917192783)) (lf 16846315699) (lf 7895990184446622285868)) (node (node (lf 837765199746654346) (lf 1044943978019749958) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 65426781003847) (lf 990900775847395398) (lf 65426781003847) (lf 65426781003847)) (lf 16846315739) (lf 7600923345159537033262)) (node (node (lf 101717107859607) (lf 8560172032700990390284) (lf 101717107859607) (lf 101717107859607)) (lf 123709958095056) (lf 17249018049) (lf 9150449853951027707962))) (node (node (node (lf 1712269) (lf 1004410478975811604) (lf 1712269) (lf 1712269)) (node (lf 1736901) (lf 1044928579018358826) (lf 1736901) (lf 1736901)) (lf 9298240007368016167084) (lf 3539321)) (node (node (lf 990895282651824268) (lf 860290894866645042) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 118211795902611) (lf 8560181064089500958776) (lf 118211795902611) (lf 118211795902611)) (lf 9298276040563618513108) (lf 7084369473998944649260)) (node (node (lf 59926672416781) (lf 1099000918584492112) (lf 59926672416781) (lf 59926672416781)) (lf 8120901717) (lf 139105067049149) (lf 9150593962542034059310)) (node (node (lf 16711688377) (lf 828743701202665492) (lf 16711688377) (lf 16711688377)) (lf 7047258181) (lf 3178773) (lf 9298122889031309770816))) (node (node (node (lf 10182981046450943836164) (lf 105014500917286) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5973352519) (lf 882808885621522480) (lf 5973352519) (lf 5973352519)) (lf 16040714415) (lf 100066027552796)) (node (node (lf 1368103) (lf 891817741928415288) (lf 1368103) (lf 1368103)) (node (lf 51132995624981) (lf 8560199080687033729084) (lf 51132995624981) (lf 51132995624981)) (lf 16577781943) (lf 9150449846254446313516)) (node (node (lf 131403384971431) (lf 1099000919389798492) (lf 131403384971431) (lf 131403384971431)) (lf 68725987057755) (lf 1056887) (lf 131954281152576)) (node (node (lf 9224227824150620029098) (lf 8560280123490093989908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7047274567) (lf 3522871) (lf 119861129461846))))) (node (node (node (node (node (lf 1161938600137375748) (lf 123159932829786) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 35738222026797) (lf 91265371078694) (lf 35738222026797) (lf 35738222026797)) (lf 15638257831) (lf 3522881)) (node (node (lf 14295408787) (lf 882810541465698342) (lf 14295408787) (lf 14295408787)) (node (lf 7047159877) (lf 1062952873400696880) (lf 7047159877) (lf 7047159877)) (lf 111225898279995991999184976) (lf 119857237147676)) (node (node (lf 56628540203047) (lf 1004410481660166204) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327672078421) (lf 945859281747066940) (lf 64327672078421) (lf 64327672078421)) (lf 66528306077753) (lf 123156845821996)) (node (node (lf 1071961176664227982) (lf 8707610877302113878028) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725987057749) (lf 2105567) (lf 1785946))) (node (node (node (lf 13624254603) (lf 9298276022413756923988) (lf 13624254603) (lf 13624254603)) (node (lf 864795044787617948) (lf 1044926379995103270) (lf 864795044787617948) (lf 864795044787617948)) (lf 136355080093924) (lf 3424599)) (node (node (lf 10537361555) (lf 1004413778987139114) (lf 10537361555) (lf 10537361555)) (node (lf 100949364644900102929432590) (lf 1044949469739221040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1990771) (lf 138548935098396)) (node (node (lf 58827831877675) (lf 1044942878508122180) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 8707809066472044118084) (lf 121510330671253) (lf 121510330671253)) (lf 1153058410315284664) (lf 9298167914032467279916)) (node (node (lf 102266796662930) (lf 6936804511016068513804) (lf 102266796662930) (lf 102266796662930)) (lf 778327) (lf 8658034785) (lf 138553498501216))) (node (node (node (lf 1171471) (lf 1004423672578670604) (lf 1171471) (lf 1171471)) (node (lf 96718788228421268288241696) (lf 7674692304856976687146) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68727060930605) (lf 3441009)) (node (node (lf 121506572230805) (lf 111063492804656) (lf 121506572230805) (lf 121506572230805)) (node (lf 131956429430990) (lf 8117414167024857743410) (lf 131956429430990) (lf 131956429430990)) (lf 112434676557187077582389332) (lf 100067101294636)) (node (node (lf 1417261) (lf 1004418179181199434) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951382) (lf 1044950569250914386) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298289549712696230074) (lf 9150449847353957941294)) (node (node (lf 9076653869361651925142) (lf 1044912086343942156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 942187) (lf 3162371) (lf 117660629778496))) (node (node (node (lf 5570453523) (lf 1004418175557320724) (lf 5570453523) (lf 5570453523)) (node (lf 56630687948871) (lf 936846584397054000) (lf 56630687948871) (lf 56630687948871)) (lf 1957999) (lf 3359103)) (node (node (lf 1564827) (lf 945860937054306354) (lf 1564827) (lf 1564827)) (node (lf 1089990970954121427) (lf 1044936275599753272) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1135043461982748884) (lf 9297978762848117375020)) (node (node (lf 130304812884139) (lf 1062972121699680338) (lf 130304812884139) (lf 130304812884139)) (lf 138003542139091) (lf 141304224522429) (lf 138550679928886)) (node (node (lf 67623924949035) (lf 882786896731209748) (lf 67623924949035) (lf 67623924949035)) (lf 7852564549) (lf 3227941) (lf 119860592590926)))) (node (node (node (node (lf 106501) (lf 131956428636256) (lf 106501) (lf 106501)) (node (lf 68723570860061) (lf 7305739406784581795878) (lf 68723570860061) (lf 68723570860061)) (lf 16577781927) (lf 3260741)) (node (node (lf 1237139) (lf 105014501244966) (lf 1237139) (lf 1237139)) (node (lf 50033081278475) (lf 107758045659184) (lf 50033081278475) (lf 50033081278475)) (lf 132507192107217) (lf 102265050841116)) (node (node (lf 15436529831) (lf 122608163684412) (lf 15436529831) (lf 15436529831)) (node (lf 64327403610133) (lf 1098981670956761148) (lf 64327403610133) (lf 64327403610133)) (lf 113643491687329514818043960) (lf 8265069181109560524844)) (node (node (lf 7583703087) (lf 7305676342096147333132) (lf 7583703087) (lf 7583703087)) (lf 121510733455517) (lf 2056415) (lf 2064508))) (node (node (node (lf 13624369291) (lf 860280996711710732) (lf 13624369291) (lf 13624369291)) (node (lf 1135011022429847708) (lf 828755793683021866) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 7315742795) (lf 3408225)) (node (node (lf 12550627475) (lf 990896932791222314) (lf 12550627475) (lf 12550627475)) (node (lf 8191291231262545068174) (lf 990907372917112880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577896691) (lf 8855419025868775440412)) (node (node (lf 96218878664843) (lf 1099000917779185732) (lf 96218878664843) (lf 96218878664843)) (node (lf 990909030104334484) (lf 1062957271447437380) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056315) (lf 105564793733166)) (node (node (lf 1089973376620322962) (lf 7231970430594467725324) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1827031) (lf 8657838145) (lf 9298023804341949300790))) (node (node (node (lf 1695887) (lf 860278798225293332) (lf 1695887) (lf 1695887)) (node (lf 106115624304824) (lf 7674728333653995716650) (lf 106115624304824) (lf 106115624304824)) (lf 132507057873069) (lf 3178869)) (node (node (lf 121506572181645) (lf 12818513968) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033618214931) (lf 8560136028093227171896) (lf 50033618214931) (lf 50033618214931)) (lf 139104933028083) (lf 113261241024556)) (node (node (lf 3020251149) (lf 1044957722653294666) (lf 3020251149) (lf 3020251149)) (node (lf 5973401685) (lf 1062970465587003480) (lf 5973401685) (lf 5973401685)) (lf 114852675792889672658288700) (lf 136351119769646)) (node (node (lf 4362543159) (lf 846758097833033748) (lf 4362543159) (lf 4362543159)) (lf 1990885) (lf 3293443) (lf 138551351017536))) (node (node (node (lf 14161191059) (lf 1004423673115541524) (lf 14161191059) (lf 14161191059)) (node (lf 14362984647) (lf 882806686598234160) (lf 14362984647) (lf 14362984647)) (lf 16175194343) (lf 94568469331996)) (node (node (lf 1826967) (lf 1004423675128807474) (lf 1826967) (lf 1826967)) (node (lf 1089990970954113170) (lf 7305793462074738245692) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16712130803) (lf 9150422824656682041388)) (node (node (lf 129754989961386) (lf 127558314950744) (lf 129754989961386) (lf 129754989961386)) (lf 9224371956933029675210) (lf 139104127525053) (lf 131953878499386)) (node (node (lf 138001394393267) (lf 945837291514511380) (lf 138001394393267) (lf 138001394393267)) (lf 16443580645) (lf 3162411) (lf 138552290541646)))) (node (node (node (node (lf 565253) (lf 138554572243056) (lf 565253) (lf 565253)) (node (lf 139101174472891) (lf 8117414160427787976742) (lf 139101174472891) (lf 139101174472891)) (lf 8121098345) (lf 3457353)) (node (node (lf 14429642899) (lf 1044957720237375526) (lf 14429642899) (lf 14429642899)) (node (lf 120410416439435) (lf 1098986069003108400) (lf 120410416439435) (lf 120410416439435)) (lf 141303419347153) (lf 9150449837458353291292)) (node (node (lf 860199) (lf 1004411581708681284) (lf 860199) (lf 860199)) (node (lf 64327135043605) (lf 9003056046445689634876) (lf 64327135043605) (lf 64327135043605)) (lf 136905775554745) (lf 8265096202707324796972)) (node (node (lf 7583834161) (lf 828739301008605196) (lf 7583834161) (lf 7583834161)) (lf 139103053717661) (lf 2023615) (lf 119860995244116))) (node (node (node (lf 1206988890263601156) (lf 882810539720867852) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 516151) (lf 936842186350526506) (lf 516151) (lf 516151)) (lf 16846266603) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 105015306240048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1712209) (lf 129749620555824) (lf 1712209) (lf 1712209)) (lf 16577880275) (lf 95669054717996)) (node (node (lf 102816082649227) (lf 122608834773062) (lf 102816082649227) (lf 102816082649227)) (node (lf 1098999269653250196) (lf 9003074065242245660740) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980599019) (lf 7822239238048180518958)) (node (node (lf 93696104730989123407757334) (lf 8707709956493916209164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 106390194929471084095537184) (lf 17249050817) (lf 8265096208204882935862))) (node (node (node (lf 1171597) (lf 860285395295158292) (lf 1171597) (lf 1171597)) (node (lf 1613893) (lf 8117504234619358806058) (lf 1613893) (lf 1613893)) (lf 139104396091565) (lf 3375481)) (node (node (lf 990878240020267148) (lf 127558314950704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12470512453668838203410) (lf 882806687940509752) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 139104933028053) (lf 123156845821996)) (node (node (lf 4094042157) (lf 122609505861712) (lf 4094042157) (lf 4094042157)) (lf 8120901719) (lf 139105067245757) (lf 8855392014166615818286)) (node (node (lf 12953526455) (lf 990873288056373268) (lf 12953526455) (lf 12953526455)) (lf 133056612319460) (lf 3260685) (lf 8855392024062220468288))) (node (node (node (lf 14161240211) (lf 1062972117538930708) (lf 14161240211) (lf 14161240211)) (node (lf 5436399685) (lf 101160975794224) (lf 5436399685) (lf 5436399685)) (lf 16040943791) (lf 8043555121041219354652)) (node (node (lf 6509830173) (lf 1098983324385181746) (lf 6509830173) (lf 6509830173)) (node (lf 64327403610195) (lf 891816086218522684) (lf 64327403610195) (lf 64327403610195)) (lf 16577880279) (lf 7896071249239915102252)) (node (node (lf 26941189349415) (lf 134155384815704) (lf 26941189349415) (lf 26941189349415)) (lf 9224371956382669815962) (lf 9445872513899808129212) (lf 117660629778496)) (node (node (lf 102816351084699) (lf 1044916484390453268) (lf 102816351084699) (lf 102816351084699)) (lf 16443547845) (lf 3359031) (lf 131955623329876)))) (node (node (node (node (lf 5033271307) (lf 9150593980134220103758) (lf 5033271307) (lf 5033271307)) (node (lf 106115557073053) (lf 936839987864404006) (lf 106115557073053) (lf 106115557073053)) (lf 136905372803301) (lf 3440975)) (node (node (lf 1515669) (lf 860285396771553322) (lf 1515669) (lf 1515669)) (node (lf 128657491845258) (lf 1062958370958917680) (lf 128657491845258) (lf 128657491845258)) (lf 1085498367919587536) (lf 119857237147676)) (node (node (lf 7046897713) (lf 107764958036036) (lf 7046897713) (lf 7046897713)) (node (lf 134704470319301) (lf 936856480538820676) (lf 134704470319301) (lf 134704470319301)) (lf 136905641238713) (lf 9150548925446248644652)) (node (node (lf 1378164162030886930) (lf 76971719917580) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 1135030266232520860) (lf 8658067577) (lf 123159664394326))) (node (node (node (lf 10537246859) (lf 945860934504169484) (lf 10537246859) (lf 10537246859)) (node (lf 1564855) (lf 1062942977795948586) (lf 1564855) (lf 1564855)) (lf 16846250155) (lf 3178861)) (node (node (lf 51129237020685) (lf 107764957872176) (lf 51129237020685) (lf 51129237020685)) (node (lf 7584096337) (lf 1098999263142838320) (lf 7584096337) (lf 7584096337)) (lf 16309182643) (lf 8264925065921484406828)) (node (node (lf 1053944579064430763) (lf 1044957722384859206) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 103367511432038939215052822) (lf 1044943972181147718) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16846315707) (lf 7822284274044454305838)) (node (node (lf 135802102669479) (lf 891789697939456012) (lf 135802102669479) (lf 135802102669479)) (lf 140752589668572) (lf 17248952545) (lf 113262180548666))) (node (node (node (lf 13959807116) (lf 1004411578487455764) (lf 13959807116) (lf 13959807116)) (node (lf 1867973) (lf 1062942977796276266) (lf 1867973) (lf 1867973)) (lf 1080994218402152620) (lf 3187075)) (node (node (lf 270359) (lf 882810542271004722) (lf 270359) (lf 270359)) (node (lf 120410819158163) (lf 909828285704781880) (lf 120410819158163) (lf 120410819158163)) (lf 1135043461982863588) (lf 100067101294636)) (node (node (lf 4094009357) (lf 122609640079442) (lf 4094009357) (lf 4094009357)) (lf 8120967257) (lf 141304224719085) (lf 9150666020136072118318)) (node (node (lf 136352328261814) (lf 8560117993903508357140) (lf 136352328261814) (lf 136352328261814)) (lf 860261) (lf 3277077) (lf 9298167925027583557696))) (node (node (node (lf 1243039678052057092) (lf 860285396503117862) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7047094343) (lf 891816085010481200) (lf 7047094343) (lf 7047094343)) (lf 8855513644349823500462) (lf 102265050841116)) (node (node (lf 3691372583) (lf 1004411580903374904) (lf 3691372583) (lf 3691372583)) (node (lf 64327135158341) (lf 936852082492309564) (lf 64327135158341) (lf 64327135158341)) (lf 16577650871) (lf 113261241024556)) (node (node (lf 131403384971407) (lf 1062977070374420584) (lf 131403384971407) (lf 131403384971407)) (lf 53332555816989) (lf 115457138689183988937637950) (lf 138551351017536)) (node (node (lf 9224227824150620029082) (lf 8707628905994274553894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7047274535) (lf 3359035) (lf 123159664394326))))) (node (node (node (node (node (lf 1204363) (lf 131956025983066) (lf 1204363) (lf 1204363)) (node (lf 35738222026781) (lf 1044926379994775590) (lf 35738222026781) (lf 35738222026781)) (lf 16040911047) (lf 3547567)) (node (node (lf 14295474325) (lf 1004410480183771174) (lf 14295474325) (lf 14295474325)) (node (lf 7047159889) (lf 1098981670956531760) (lf 7047159889) (lf 7047159889)) (lf 111225898279995991998988336) (lf 123155772080156)) (node (node (lf 127005875364007) (lf 1004411581171810364) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133264076821) (lf 990895278289256508) (lf 51133264076821) (lf 51133264076821)) (lf 66528305946681) (lf 131952938975276)) (node (node (lf 3288719405) (lf 765688905688498188) (lf 3288719405) (lf 3288719405)) (lf 53332555767837) (lf 2105535) (lf 1835104))) (node (node (node (lf 11476787339) (lf 8855446079352376918102) (lf 11476787339) (lf 11476787339)) (node (lf 1135012671898730668) (lf 1098969576328855590) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 136355549880550) (lf 3490135)) (node (node (lf 10537361547) (lf 945860936517435434) (lf 10537361547) (lf 10537361547)) (node (lf 114912858300559) (lf 1062963868517138480) (lf 114912858300559) (lf 114912858300559)) (lf 7852679251) (lf 9150512887853136592924)) (node (node (lf 58827831894059) (lf 1044957722250641476) (lf 58827831894059) (lf 58827831894059)) (node (lf 134705007206549) (lf 9002956971651933814852) (lf 134705007206549) (lf 134705007206549)) (lf 1121531563521933496) (lf 9150666019036560490540)) (node (node (lf 133053390700723) (lf 828739303156154380) (lf 133053390700723) (lf 133053390700723)) (lf 778319) (lf 8658034753) (lf 7822257256844736544822))) (node (node (node (lf 5301985295) (lf 1044957718492545036) (lf 5301985295) (lf 5301985295)) (node (lf 96718788228421268288176160) (lf 846770194340085802) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 13429734148749317144620) (lf 3457393)) (node (node (lf 103914386186381) (lf 122609103093808) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728595) (lf 1044932977064869938) (lf 1728595) (lf 1728595)) (lf 13724918087124272316500) (lf 102266124582956)) (node (node (lf 3288703019) (lf 111063492919370) (lf 3288703019) (lf 3288703019)) (node (lf 1108007568553853078) (lf 1062964968028831826) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701) (lf 9298023799943902789678)) (node (node (lf 9076653869361651826838) (lf 1062926485121859596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1594336947366314084) (lf 3187075) (lf 123158187999296))) (node (node (node (lf 10134659219) (lf 105013293285396) (lf 10134659219) (lf 10134659219)) (node (lf 47834057990151) (lf 990889780730806320) (lf 47834057990151) (lf 47834057990151)) (lf 7584211023) (lf 3383707)) (node (node (lf 1826971) (lf 1004418177570586674) (lf 1826971) (lf 1826971)) (node (lf 981902380739747986) (lf 1062950674377670712) (lf 981902380739747986) (lf 981902380739747986)) (lf 2023543) (lf 102266124582956)) (node (node (lf 130303739125901) (lf 1099000918718709842) (lf 130303739125901) (lf 130303739125901)) (lf 121510733439131) (lf 139104664527069) (lf 105565599039546)) (node (node (lf 94905178124558541550600218) (lf 8117450179329202356244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 958565) (lf 3260709) (lf 123159127523406)))) (node (node (node (node (lf 4630618117) (lf 136354475212896) (lf 4630618117) (lf 4630618117)) (node (lf 35738221912093) (lf 7674674288259443916838) (lf 35738221912093) (lf 35738221912093)) (lf 15503777959) (lf 3293509)) (node (node (lf 1499287) (lf 122606687289382) (lf 1499287) (lf 1499287)) (node (lf 1486246156383641610) (lf 990899676335603760) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 132507192074449) (lf 9150422815860589019164)) (node (node (lf 126456052433063) (lf 1004423675799896124) (lf 126456052433063) (lf 126456052433063)) (node (lf 64327672045637) (lf 8560280145480326545468) (lf 64327672045637) (lf 64327672045637)) (lf 113643749955258445145505848) (lf 9150512896649229615148)) (node (node (lf 4362477613) (lf 7674611223571009454092) (lf 4362477613) (lf 4362477613)) (lf 139103322218709) (lf 2056383) (lf 117661569302606))) (node (node (node (lf 13624500363) (lf 105012756086796) (lf 13624500363) (lf 13624500363)) (node (lf 1135012671898615964) (lf 846770192460939306) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 7315742763) (lf 3440993)) (node (node (lf 14698111123) (lf 1004423674591936554) (lf 14698111123) (lf 14698111123)) (node (lf 8781650092566125297806) (lf 1044950569250865200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846332147) (lf 95669054717996)) (node (node (lf 129204361732267) (lf 1004413780866187334) (lf 129204361732267) (lf 129204361732267)) (node (lf 1098999269653364884) (lf 1098986069003272260) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389615707) (lf 1425454)) (node (node (lf 1499191) (lf 7305757406889440149516) (lf 1499191) (lf 1499191)) (lf 1827023) (lf 17249050873) (lf 113261912113206))) (node (node (node (lf 11745222795) (lf 860280997248581652) (lf 11745222795) (lf 11745222795)) (node (lf 1153027620231151800) (lf 7674737340853250474026) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104127639725) (lf 3277173)) (node (node (lf 121508719730837) (lf 14965997616) (lf 121508719730837) (lf 121508719730837)) (node (lf 12470512453668972429395) (lf 8707709980683172020280) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 136905641320661) (lf 116559775957036)) (node (node (lf 7315234859) (lf 1062972121162809418) (lf 7315234859) (lf 7315234859)) (node (lf 66526426882133) (lf 1098999263142838360) (lf 66526426882133) (lf 66526426882133)) (lf 114852675792889672121417788) (lf 8855364992568851546158)) (node (node (lf 66524816023607) (lf 882786895388868628) (lf 66524816023607) (lf 66524816023607)) (lf 1925351) (lf 3318163) (lf 9298086860234290741312))) (node (node (node (lf 12013723795) (lf 1044940126843371540) (lf 12013723795) (lf 12013723795)) (node (lf 15436726471) (lf 891813885987192880) (lf 15436726471) (lf 15436726471)) (lf 16175194319) (lf 6715389547731715719196)) (node (node (lf 1564815) (lf 1044957721042681906) (lf 1564815) (lf 1564815)) (node (lf 1744981) (lf 882808886963765308) (lf 1744981) (lf 1744981)) (lf 16712130791) (lf 105564659515436)) (node (node (lf 129753983303820) (lf 129755190755416) (lf 129753983303820) (lf 129753983303820)) (lf 8191345281055680184474) (lf 9445872513900345131228) (lf 138550948364346)) (node (node (lf 103916399583387) (lf 8117513229723985657876) (lf 103916399583387) (lf 103916399583387)) (lf 15638241477) (lf 3359023) (lf 117661971955796)))) (node (node (node (node (lf 4765048839) (lf 138555109113976) (lf 4765048839) (lf 4765048839)) (node (lf 103916399599773) (lf 8560136018197622521894) (lf 103916399599773) (lf 103916399599773)) (lf 925801) (lf 3162443)) (node (node (lf 14429905047) (lf 1098983323579875366) (lf 14429905047) (lf 14429905047)) (node (lf 128657491869899) (lf 936857579513495600) (lf 128657491869899) (lf 128657491869899)) (lf 141303419314385) (lf 113260167282716)) (node (node (lf 466993) (lf 1004413780731969604) (lf 466993) (lf 466993)) (node (lf 121510330785989) (lf 7674737355146901635140) (lf 121510330785989) (lf 121510330785989)) (lf 136905775456441) (lf 8855392013067104190508)) (node (node (lf 1466419) (lf 846753699786522636) (lf 1466419) (lf 1466419)) (lf 1135030266232520916) (lf 1958111) (lf 123159530176596))) (node (node (node (lf 1206988891270258698) (lf 1004410478438940684) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 516143) (lf 93464394334250) (lf 516143) (lf 516143)) (lf 15906726091) (lf 3162467)) (node (node (lf 1286173) (lf 105015708942384) (lf 1286173) (lf 1286173)) (node (lf 6510223439) (lf 134148203937840) (lf 6510223439) (lf 6510223439)) (lf 16577880243) (lf 7600842279266732589100)) (node (node (lf 129204361715851) (lf 990900782491205702) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 936857580050448454) (lf 1761367) (lf 1761367)) (lf 16980599003) (lf 7822257252446690033710)) (node (node (lf 101717107957927) (lf 7305793435686459179020) (lf 101717107957927) (lf 101717107957927)) (lf 106390194929471084095471648) (lf 17249018097) (lf 9150566945342316298294))) (node (node (node (lf 14026924173) (lf 860290892853379092) (lf 14026924173) (lf 14026924173)) (node (lf 1459221260487139332) (lf 8560226092389193351210) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 139104127590573) (lf 3424633)) (node (node (lf 990895282651873428) (lf 129755190755376) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 120410953392339) (lf 8560172056890246201400) (lf 120410953392339) (lf 120410953392339)) (lf 136905641205973) (lf 131952938975276)) (node (node (lf 3288702989) (lf 1044957723055947856) (lf 3288702989) (lf 3288702989)) (lf 6510288981) (lf 139105067180253) (lf 8265105211006091182126)) (node (node (lf 136902151184567) (lf 1044916484390125588) (lf 136902151184567) (lf 136902151184567)) (lf 1876069) (lf 3293453) (lf 9150539929242110165056))) (node (node (node (lf 14161436819) (lf 1098983322371915796) (lf 14161436819) (lf 14161436819)) (node (lf 5973270597) (lf 1044936275599491120) (lf 5973270597) (lf 5973270597)) (lf 16040911055) (lf 8264916049926136627228)) (node (node (lf 6510092321) (lf 860290895269298232) (lf 6510092321) (lf 6510092321)) (node (lf 48933972369429) (lf 8560181066288524214332) (lf 48933972369429) (lf 48933972369429)) (lf 16577880247) (lf 8265006130714777223212)) (node (node (lf 91277957943849737030778894) (lf 1044957723861254236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1810525) (lf 9335178535360133824700) (lf 119859653066816)) (node (node (lf 138001260109979) (lf 1062930883168370708) (lf 138001260109979) (lf 138001260109979)) (lf 1099008067021611204) (lf 3424567) (lf 136353669906516)))) (node (node (node (node (lf 9597722763) (lf 9150548947436481200212) (lf 9597722763) (lf 9597722763)) (node (lf 139101174472877) (lf 8560226090190170095654) (lf 139101174472877) (lf 139101174472877)) (lf 1117024664621465828) (lf 3490127)) (node (node (lf 12349259924) (lf 882810541734133802) (lf 12349259924) (lf 12349259924)) (node (lf 1053962173398212746) (lf 945870276460675120) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1153054011731837136) (lf 123155772080156)) (node (node (lf 1400875) (lf 122608700555332) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 8560226106682844512324) (lf 117112149942421) (lf 117112149942421)) (lf 141303956185273) (lf 9298122878036193493036)) (node (node (lf 102816619585683) (lf 990868890009862156) (lf 102816619585683) (lf 102816619585683)) (lf 1135030266232471708) (lf 8658067553) (lf 138552827412566))) (node (node (node (lf 11610988683) (lf 105012756414476) (lf 11610988683) (lf 11610988683)) (node (lf 1564847) (lf 6936804527508742930474) (lf 1564847) (lf 1564847)) (lf 15772246187) (lf 3244397)) (node (node (lf 51131384569877) (lf 122608700391472) (lf 51131384569877) (lf 51131384569877)) (node (lf 15101206735) (lf 1062977062656868400) (lf 15101206735) (lf 15101206735)) (lf 9224480056519836713138) (lf 8855220876281263800364)) (node (node (lf 1053937981860438154) (lf 1062972120894373958) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 135804116164807) (lf 9003002008747719229510) (lf 135804116164807) (lf 135804116164807)) (lf 16846250203) (lf 7896071250339426730030)) (node (node (lf 100617327796375) (lf 8560181039900245147660) (lf 100617327796375) (lf 100617327796375)) (lf 1153045214564942032) (lf 17248952513) (lf 123157785346106))) (node (node (node (lf 1204243) (lf 1004413777510744084) (lf 1204243) (lf 1204243)) (node (lf 15302557893) (lf 828760191729549360) (lf 15302557893) (lf 15302557893)) (lf 1135039063399415980) (lf 3375485)) (node (node (lf 86441664369572614215221262) (lf 1004410480989077554) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133604958691475) (lf 8117504242315940200504) (lf 133604958691475) (lf 133604958691475)) (lf 1135043461982863572) (lf 7822239236948668891180)) (node (node (lf 7315365933) (lf 990907379560972370) (lf 7315365933) (lf 7315365933)) (lf 1794139) (lf 141304224719037) (lf 102266795671606)) (node (node (lf 1531963) (lf 846758099712180244) (lf 1531963) (lf 1531963)) (lf 7852630117) (lf 3293461) (lf 9150666030031676768320))) (node (node (node (lf 10182981046450943836164) (lf 860288695038050342) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7047159879) (lf 936852081955274800) (lf 7047159879) (lf 7047159879)) (lf 1974385) (lf 105563585773596)) (node (node (lf 3691307015) (lf 122607895248952) (lf 3691307015) (lf 3691307015)) (node (lf 46734814781461) (lf 8560226102284798001212) (lf 46734814781461) (lf 46734814781461)) (lf 9150697582724241866934) (lf 116559775957036)) (node (node (lf 855780147877691534) (lf 1099005867393450088) (lf 855780147877691534) (lf 855780147877691534)) (lf 68725718605909) (lf 2105595) (lf 1687630)) (node (node (lf 9224227824150619963546) (lf 828753594659766310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040927463) (lf 3350935) (lf 131955757547606))))))
set_option maxRecDepth 524288 in
private def p19926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f4a327c23f179d192617e86ec8c8f16945dc464187be2e72118c23115cd122615d84888c7f0ea44cf463587562f9a29ac535134d18a62df849e8c3f00445c045cf8026173a303c5af0c7d09261188248876f0e8c1db41b5846a06d20d9c235036505de11b8176848b08c412242438462090a302c6070c0917ee30385fa8bff18d430f45eb8bfe17aa2ecc5ff0bb1001631480048baf18a42eb463b8c92191a30ac6490c29189632c86248c27196430946398cc619822e6c6670b9917d633385f48c6f190432743c78cba0f1a119c65d0465188632e86208afb19a42be45cd8cca15f21e3c637078d171631d83c6874f18e41e340058b9a0012119c5c50009079e11981e6867b0e9419e42a5874e0a924f7c30b13dd0ed607b83b497ab08e45ea4bc9875a2f225cdc23b17ad2b762d68adc972f12f45cd43e387c62e5a5bcc23f16f1060611f818085670ebc159436d87560db2156c3af05590aae1d782aa85630ebc15841c7847a071a0e4c23d0391080611d820083f708ec0fd41f9847607e21a4c3ad06910d1e1d68346868b0eb41a241c5847a07121a1c3ad0685093e11c824e877b0ea41de437587560dd21b8c3ab06e10dbe1d5836e86e70eac1b943bb87520eea1dfc3a9077d27960ec89e48bc30eb42f04b95847a2e525fac4710941060e084810d0812060a5f9c3d109b92fc604887ba8c4f18d431345f78cb217da5f5cbeb098d2fbe238849a97db02a40694beb8c1e194212fc3f304bd2c86225845107a909ce207827293db013c00449e5847a13cc04781c4876b0e8c2d683b4933f0e3c1de430193aa2a0405d899e85fb0bf417a830d0612278a17ec9ed06020bf44f249ed93da0c545904be9847e012c5bc4be7816601240794be587d610921dcc3a307712f8e202842497c32cac4fa831116952f7e236846b07a9070e11e808f0385195e31786590cad2cbe1d180f5070e0ed2593c04101b527ae20284208ddb27ac59782f7164d1a562c085890add1a3e37686950d1e081433c47bb875a2ef408684f9068d1bb63dd86fb040e1bb20fec23b03f92f765ec810c97b70eac1d682e497b31034204859a8f77082c10787ba97af14e40fe49a78b62269a5eac5b5049d2f4e04781c683ff08ec0ff4bd1808201720c2c23f0309093611c824c979f06045e6c47908ea0f52129c5c104a52f2e2c4857f0a512056403881506f620325e4c09106892f1e00783e104ad17b609485ed04ad183e314860e978b018c00883010b962e022efc6290bbd2f0e1f8856909b92f061e783d10a892efe1e583cd0a892ef6207810c97770fac202853297730d641da42af87520afc02682ae976f16d42ba4bb58b8209425d9c04b00b92ec61108baf8b6a09425d6c3df0a9611225d5c5330b5e166a5d4c3af075a09ca5d3c5c107812e9628b851f0b3517c632e85f097471c142228810966b0f9c1f18b34973701dc1764add84622b725c9c1b70219190e01282988c370eb42318009014a03ca2f7c6670bdd12262d483a308ce0a9424486430c3514ce29a853307a9075e11c85bb03ae094a5c4c23904a52dc61d7805316e12ba6012829c95cf0e8c07b8add076e2b8630186338c6a18ca56ec0f70491276e11d8541134f11ac2cd463f89aa15ca30bc4bd00ee06a22e7c31500c201fa2e4c02b079e050c2e3c0ad00110f5e238849e86bf0f5c2e38ae507de2b5400a835f01f2171c57283eb0c2d0d7e2f485cf0c1e17241af8aca8b9317a42e7860f0bca172431f85c715ca0fbc56a801507da2ba41f58ae707ae152c0af825708922b842168adc86bf171c57283ef15aa0fb41f58ae706be269c00a8ae907ae2e2412b89db05de032c5cd80888a5714e42cd45278a5616042934ae38b6215ba570c315061e0bf44ed8ae315c201b41e682ef05fa2e4a5d0c56d08bd2e7e1e4826e973b152418984c8972f00345cb4b9b9712095c4ed82fd00da2b825ccc1ef01e52e4630586538ca618fa2f6cb910bd9185e573815914e9171e08c8a7486bf05840068ae907ae03e41eb83cd0bc617a42e385cf0c2e183c12b8b8905de0c3c17e89db15c62b8403682eb06be0d8c56e801d085a0a425cbc16101f12e5627e809703892e4e570836305d52e4632e8608971b00845c64b8f80c601f25c6c01f171702640794b8987ca004c18a8256970f0f3412f4b858922122c2cd4b838976150c0d54b8187ce03e22f0c4fd012e0d1206fc0f501be0ed42f086670c552dfe03f85e70bbb19042ee45cb8bce172c2ee807c8ba70f8c00680f90bca17242e980348ba3185c32e85d096fb144c28c859a96f711bc24f4b7988e206121e0c3a90781128e20281bb8376043224ec49d0b06128a5bbc42d08912dd621f802f0535019e034806701e52dce2f8865d0c992dc623d82ae96df08fc0c14579875e11ec15945778aee15fc2bc4b6d80020a3a5b5c3af055d2da62be84890cca190e333864296cf197430b4b658cba17b25b1c09101e5188e2e5862296c30fbc12e428f885a0a3a5afc3f50652097a0bfc23f02fd118e04a800888bf118c1e5845e96bb024c0044b5b811a0022128c23904a1197e24f83eb094117f62fe86670cbd091e118824689cb01ac0d444df89ca0f3426f4a3d9326261c0b08a3c932705640ab814713252d660358b57896606a25aac2bd05721f9a4f7c2f3060627ba122c0f70489) (ReplayFast.packedGroup 6 0x19416a483b802a03e2416c14f0e59049e07c81270bc51cb61f480151125171611d823901a215ac11442d589560b52081c103089106661f884e2824f1ca411d823d047e1d8c3b487310332049a224c729022222ea081c19701ca112441a88311056034c00a83e9128e03e42f185eb020504160f0883b105a018411e823f047202fc106820710862ddc42485670f5a1d1c0cc8729047608fc082410380c219ec4b78973020607842e2882c82071ca411d823f0e56040c119801919091716394823b047e08e40cc82070e5a041608281030b8a08cc2158019028525ce341883f861620fa4b7c23b04721b1c36482070cd9251e0a2814b02be20b460688488893065c22481ad835a1ca2001c003033922ce21b8460915b1ca407c8111028a052c62f889a915305d442848a787d2005462f8145112703e4307c5e90c1e095a224c23b0892229c42a876903c2224a453c3e9002a08ec11c87690ee6081410380f90bd2177c04044498892215418588e88893324c44982ff062a0c4418588a707d20054454896f02be03e42f286530891229e64588b3114e22b4345c3f10d1511262168448915322a463a8946889322a42248547191e0f2c1e984e312e5224e1f48015109e317c6458c8f028a21cc21583cb07a603e42f28653175a112444988769927078411d823d0ebe1ca432dc23f01fa1caa302c6050cb52e461b087948cf708ec11e82390ebe1d84103867a923315a40b48226917b0444417489784ae2e442234197832e1ca4088882f0e52044402d88c9050223320cbcc93106a065c42c41ad822222f20cbc8bd032e06b448c8c95028a2f140cb8896992b317c44f8147178a225a649c23b047a17ea093c105024e0f1a648c111022622da647c23b047e31e2646c1751179322e11d823f087231e2644c361052100e601c838316ed321e0ac814f113520ee4168c751075321611d823f1901320e0658042990305cc0b58439028531fe1e78460924b0f741f489248e5330843944c7d879e116263dc3d309b9237611e823910f5225e11d823d1256225c46e4c798046050a63bc01b006931d611d823f087e00bc0a14c73885e0f1a638c3610d3931be21b8ae88baf17a42eb803886c70d8c5744c6d8ada03441154c698b9603e21fac3f5064609620d6c23b047a01dc25e81ac98cf10dc22c4c6387d6097262fc23b047e2212606c23b047e303262ec0cb0449225e25981a68edf081c3b748938a8e138a345c4b10ace138a33ec67f0cfa0824345488d8a061e2a442c023027521fe201827085a712ac03282d290fb161c2ca8524909b03e426386370bcd1ca611e884d04721d8411f872890f731840ee472998be1ca2426cc6310fe223404e884d10fa21ec1ee83e718b921f6177830b061a2214605889690f721fc04e884d18ce0044631850100fa177c3288c6910fa21ec44b84a9098d21ee43f8c630a3a224c08c887a98d715a41134c69847608f40d384a50966131c44b4c67847608f402f8061034a21f243fc87f022e21ea632c0eb013d318e11e82390f1607740e8887e98c3161c2ca852098bf062c43d4c5d9126147444b4c21847a08fc08446618582198225bc4bb096d27b600489ed1841316e1fa825c877f16f416183be98b3160c1e04c578b02164424d4c558b5e13542924c5380920022628c5b90779313e27d81c8989b08741284c4b89d6022c0da4c498b762e22623c463068d31160b0815913412afe0b08159132926ae0ab89aa93972afc0ab89ca97472e8c406467586f60e2433a4c43988605840ac899c98872ad40ab89c68a5f025c1a443a78a5e0e9a038c07500e203ca620c391077530fe11d80a901e530f62bf853d0a82197c1ea4c3b88f6014c1584a2f932e05345174c39804630de21c813e986b04fc013802300b91d4615b8750973b03dc5ce442989661382213c427079210a2619c085001130c616b8344985f0fc426e4c0788f6301a616c5c1077930ae21e81409853021c06b4c27901e0e2435145fb80d606922cfc097068d15f62fd857c874f167c1d34c2593da0612603c05303091876603861c984702bc0794c21825a2dba332c0530cc9307e01a85d90c21303e11d8c0e983b115424f4ae781ee2b9a60dc04900b930662d983c08c4b189431741e78b6211541eb40a18142079a052c0a5014e002260bc0ad01e53056048834683cf08340f34c138b0216242ba4c1189ea166a607c53d03fa12de25b859a8c6716fc12846038c0618cc1dc41e78a62079a606c4390279302e1fa8258931f055c4c74b63875a2d8a31cc5bf0941180631c86008c2b18543184c0981060022603c62506790e4e2d98392980b05fc0c284750281300e02382a49803114c1ea4bff807e00225fec08f03892fee4c78147133504ae025812b16dd0ede0a1816e874f0e9c1db4bf9858616f41e04bf7880a042a316c46f009a128432f862d05612f9e207827097af15a419a4bd3810e03525e7c591068d091e2d582469773012c5b7439387260ef25cec5ad048d2e0605e89d68ccf012c3334ae78b5a091c4d3cae1076d267e047809e8ddb0094021464b8c0a192a334c04b0256199e2388b6e8ccb11ec5b74663880a0432316c4030849153e1f78258874f153c31c862c84a708e41294005800a0e9a210c3eb0841198623782b08cbb01dc25e81aa81bf0e8c06f4659847a)) (q (ReplayFast.packedGroup 6 0x17ae1d483ab070217aa30cc5cb0606257201cc5cb006600e430c8964858f0be416346578b9600cc2c683a901ce0eac48d8361058e20141c2838710161a7406c8569044624a40b087028ca710e422d45dd8b9600cc4a2894b122e0be42ee894f0c330ea407383ab0fe21fcc1bd837d0ff2186434c45dd8b9625144a5891705f216342c283a90756110c0b087f10fe61bfc1bd837d0ff2177434c46238672178c49c46198ad20362305c5cb0066039c1d5886d10be035443283610c161aa417888688c17217c43685cb10ca0d842c682c707520eac2f5c38710090a461328291085b04644294039801e095c30486110c162d9c2ec865300710ca61fc8ba912710a46148803301ce03c40188c3285ab12cc167c06b03550a46190832905de16141d483ad0b260eac16785eb0522247c48d891712460d8421687fb100a111c1a986191012188c29481d905aa2d6446f42918522252c5e386110bb2003c0b0812685232f1c30586530c2217643048b67001e09941ec8039050a252201cc01d085a0a440b0801d007117ae132858507520eb42c983ab129e25e44b8896512520d841ed800f0ff6201412b83530c122024310852903b20b545ac88f2859f0fc4132864105de0ca419082cf0066039c1d580d90bd6246c48b8923120a0d8406086848bd700341ee825707ba18442f5883a859f00341ee83ad075e057432b8905121e2434485890906c2095c3048b670c42111c1e282cf0672241c13981151105195e1f886418ad20e3a30fc3ab075e190a307c60f05890e9e32b850e84cb1f1439b87650c3e25fc1ef872b129a10b41d383ad07562e5c39a88ef10e212a403087ff05de0c5c4bb86410bc61934328893d16ce0f1c2ef826516da01f23ffcb8717b5187e30f8963063a172a3b2c7650f8b249c4b685e304ee24f23d3c3c918fd1d962f4897c8ec31e1c340837d0f091d7e17c87f08e6f187c4b14735863e0b9a395c61f12c619ee1d683ab075e0a6414b800707a60bb232dc3ab075e00bc21f829e8c8f12cc0d5461f874e25b419c85e31279179e31b84c48bcb0eb41d58b968bc70eb41d7826c8baf175c15e85e2874f17942cb858509420eac1d687fb07521ff42c280e7056a179c221861f08aa200c1bd8977072e0e74043804101a6313410187c501ee0e9a30fc3ad0e02016c46a8157108d183e2f4849a8c03179c2f4c3f304b9179e2cb8585093517961d483ad0ffa179c15e83a9075e17922f3c3ad0ffd179616289568bc70ebc1d6881b07520adc41345dd844615d22ebc3a9075a0ebc40c82b9104d1756300854c8b9f01b417642e7875a0eac17345cb89622f6a173c06d05cd17161d583af0a5f10dc14b43e1885a0f8444b452b83b62e22285c3a3070a130c32386570a15132e2db8528895716c42954449880a2e4a223c01d19110f8e201826e851f0574147436d8bba1752163c2c706ee0db207cc5d701f10db61b68b90871f10e40b28460868710e422e428f81762dfc07c4209886e0a6a0cbc3cf021505d621f829c824f007401a4125872e02ac1cf41238902111a090c01d051d04162e583e2820702441a140ff89fa14ba040c131016207e203fc007008500160cb800505de06b400a83e901fe040c0408831105620cc4a3806101f2178c2f485e50bd617c42ef865300fe02fc0828843033a0c64255883c8103112404083e9002a0bbc45685e90bbe0484030807c82431ca4177823b047e048a040c3e9002a215446d88ad0bd2177c1778081017e23ac18c8b8f11c9040e1f4801505de08ec072823d0472048408188db11ea22b42f485e70bbe18dc092867b0ebe1d8406b839504121d92092c12511b621541778239024e02fc106820711d6132c3be838f11d20d743bc412781022152092c7290476196a081c3e9002a0bbc08189130c1e22b2081c729047608fc08188570247229c42781e111521caa081c44900c212a41f48015020622b2090c3e9002a20c44158833128e212c03080f90952040e2f185e90bce17c42ef8637033a173c10684c881ff03fc080408185de0202080cc910e5103fe07f88bd0e5103fe0d68005032e03fc0b48101066a05a411d823918d903fe07f83e9002a0bbc081884f109221ca081c10301fe0bbc09083e9002a048c092891901f1049607f8b771161048e07f83e9002a246464380f882430fa400a82ef113a23c447a814f0c1e187a081c3e9002a0bbc307823b047a08e407c8145044e13540ee4101847608e463540058206001448e8835047e040439880ff113e3234394410190b20c34183892b0b8a2482002c103032e0014415883f0e5208f411f87350ec50016002812106220402090c00502420c2c4b483150e5204442e288d8824321ac2e288770612219a080c30310cd001607f8005109e03fc080823f04721dcc39886cf0312226a080c0ff113a01841f48015028a31a207fc16318bd001600288b50e5208fc0ba8730800b224c00287a707d20054093814711b1001603083e9002a1ca411d823f0952246430f8145024203fc08080fd0e6e048c0928004923301842e5489387d200544498919028e214248cc1210e5208fc416c0fd0d711e9e394823f105a24644b981210e6b03f43984121847608f411f87a70e6a048436f4919847608e448c88f096ef051c46b497387d20054449c145024d21260a7889285ab) (q (ReplayFast.packedGroup 6 0x9162d689a704891afe3a188230df2062c35f486782fe03ca00ac01504ad21960fa80f290af0afc1e046318b5218c41dc481b80e603ca401c097038d17d642b881b100617d241dc1910beb20ec38341b58bea06d241dc18d107611ec35a483b8b0609445c483cb079220ec23e484980e6212240dc8571036200e0ac899302ae200c088898490c70b1402e48598b22305242bc85302b2051c42b8111109e0f2c1e485dd021627f242bc8530322063c3bd485390a61b5a42ac84f1035214e0c6881b0d6a213e2c1825110762e22425c05b0781206e40d8706907b20f408547df831e06443ef482b8cba0722053c0a7016208b23a1c1910e8505fe071882b02fd21260f581aa8e87063c0c38742907b11ec39545298b061644294483b809620ec41e4847894603ca421c2bf174d20fe0ed8426907b16642cb863b013620ac079483b8b16165c2c181d50ff520d604d8346904303dc41048338042031c0214831832a1bc413186f48c2b18541dc482b83de00ac602482783de0502412c0f500750cf6131833c904706540c686b2876b0ed45708244904316b43018244903b065437d450f80e20bb21d3c5830b22148201dc35d074e0ee201bc4e90a1d000601d8001006d206e0ca86ee8c77012c0bf46318c6218ec242481982f611f2401c3c91005066e030819a900705ec0854105801a0412285c58b18790a3e006828e87b31674285412387b2048a3ffcc4513951fee6108bdc8d5301cc35444ab847612aa345c3190d151fde2df8b888c170bbc305463f8b6618fa122c5ad04891f8e0b38c388cc3013433043c3878622523e2c0e300b91ede0aa8147148902a611780a90401022603380888b3f13f42cf476587fe10042cd450b86b2142a39bc023003e2dba39ac5910b1612fc5ef472b880e09ba355c729022a044c48046a981ce039425b81aa8d4f0ebc02680f28d37081c3434685843e2eba32bc47307a908c62d6823086d300b41b4829c8c6f008c0a046238b06162c2b746198b5e1482307c635001218361d58c228a5716ec295460b85ee0c34185892d0b96246a2f9c2a30fd1179e4b583170ffd066e254819a8b9f0eb41d5837d0ff513761d6869a87b7316c1ed442d86720b4a1fdc3ad07560fe625882ec878f12cc26e43c3911e09ce13f8272863b0ce43f7430f98ee228a139c5e304e50a2e20c84c684e70464461406587f60ff41e383fd07f601942f3828a80cb0fec1fe806504e6172c18e860c84cf135411740658c1a099c30583fb07fa0f0c1fc84130bc622240868b93035e2384032819b0be6177c2e78305802201f2066c0cd0731099e1fd83fd05de099c14585cb0c1e09cc179830e84cf0fec1fe841305ea0c14186827304ce06c4216460f85de0fec1fe85cb04e60bc41fa82668c170ff41fd811b0c151836142830e84e70eb41d7888b04e624ca2f3c4c107f60ff42c285930826179a305c3ad075e23f413988808bcf148444683c68bbb008c09f45cf96be10b621682648b8b056442944c587b231ca252c0cb045d111e0d4820081e30c642e540398072171407843c5858a218a078c5970b0a126c078403984ca046401c826502360f121edc21b02320a1446743c5813a22e2078c3a9075e0b14078434b983e095a166c439028106c618d82e6807300e442f81b1059903c601980f100b906c60d8885b04f209920d8c1b10b2e16141d483af0c1d06c643182a307520eb41d787e30fce21a419c886506960c5c3f040398066039c01c81b110da035443c82650b0a0ea42c988690a42140c22383298d460df440742cd8bc621720d8c039059a06c419483c50e6a16142c983ab0a420f6c25284c506c20bc441044c592ce0c143fb44a58752111c407808706fa1a8a223c3ab10110f6e1d5895d06c220221e2c03904ca02741e285050a0623fa1e2c9750a12240a194c265129209fc2f1892e861f0eb41d783fd07f6221c13989148437046445f41b1859a00e41328585075a164c1d785210436245c496891f060a140c18781b106c2246c13f83c5122a0f4413541b1910e03b41d68593075620841958b9711be072404e87b7036223e2187c91f075a0ebc139827f1229086e2c980390b0a148416682650652086c2828503013a23fa10dc30f04350f1e1d683af111e09cc49a432984ca0ca41fe83fb05150ca613289750b261614290821b0a120274481430f801e0f6c1d483ab07860ff41fd828b06520c3c19582571042208c306837b0bcd0ca600782e705de2fac12b428b875a0ebc44c82731281086e00783db0756086c4a889750606095c3048b670652111c17383c710120ea41d7828b103a0df404386a6888f0eac195896706c220821e2c3ad0756173a194c3ad07560f1425284470b9e259a10dc00f07b616342c283a907560c3c12b860d0c6e0ca4195882110460dec1be84c5104a1aac25284a9094e15cc10d82cf11cd0ca618783db075a0eac03682ed094a131a166c03904ca0b34491828512d50b36132897b0b0a164c39a89610a4225ac2818623075a2002165c5e312d609fc49c429182ae2342133c3ad075e0ff41fd889104e624e201cc2650522182c5af85dd0072248c007826507b6172c4b0801d075a0eac1d782c70fde1fc43f0825705960b34145860904660f1c1338328858f172c4b082f312d500e62ee858d0cae0f6c16386190071) (ReplayFast.packedGroup 6 0x270a3adc16113351d5e3ab875b153609dc548475b84fe0a14544475795322a3413c8ab28ea3053c518472f829e28ca390c72f0e422a4413a8a9a8e5f2a2c54b827915491b9e1be87f08a1b081c10786e68493169c2868248890f16ac243472184fa0a0c544471d8c062b7238bca751566141455b43b981ee16b41dc8ae117391c3e096803f02dd1bee618839c8afb02bc2be46f587e20f1a018c0e101d200c45ad46158b32165c21d81430c2a009c0794605871615ba286c6050a191b8e21984588db7115c1ea46b98d720022366c06d06551b1e56c8ae504f22b52360c56707791aee1f884588d7316642cb806f10351ace09880308d63013415f805c8c2b00ac31742898c2a0a22349c6930f7208343ee469b984e205a2bec69b06e90e961d2857c8c5718ac3bd469b86e60b741cf468985b60d12317c43b028513ae1de82c488fb0f2423e44bf8d361daa1a6c4eb06aa0d3223ec3cb08f90b7e2c58591097e0b7c004462b8d12081c3b644658b32162c2cb858308c9189e5988b5304f22cfa312c5990b2e17fe010801f01e505f62cc859702f605f443345f58b32165c0f2888b1731069603981eb0349028e07a818f014517be1ae8868814703d415c8583014617bc238884f115a1f7c42580f5057222a420c87fe8bdf160c051884b0572028c07a85990b2e160c2f786bf1712094404d83c100b222a4079899303de07922f7cbf90147028c0c880f4874710ec09f40a381460e8c427877a87470ae445680f5074617d42c186bf171207541ae88928747061c3ac40a3857211b4212847108de03d42c180a30e8a2e2431981d5021e026c2f781870c8a1d443ad40a388da11bc2c1859101462e241d185f984de20d21d1c58317120754319846b08da11c4237826b013617bc61a80f50bf20d541d1814714b609f452845f981ea224c1ae81870ead17be235847101ea16642cb848d00b601644c980f303de04f2051c46b08e211bc07a886906ba028c1d1846b08e217bc07a45f7805603ca2f7c48d1111028e0c380a28b9b061c39f434d869a1f5a275c7d906b61f42232cbd9021d028e440874081170d4c04580a287b31f1c15b87c08747055c0a389c10bba294a152c7c501a9037e1bd878481470df405180de83cb10ec09e4177957e26aa07ac85308da11bc23580f510aa0ae42c185910a560f545fc88310e5e05dc35c8511099e0a94292852106a20764247810f067905de42a80f50a56214c237846d17f220c439784650b220d5c0f283a3111e05da1d1c46d0b22023c08581c683cb0ae407a885510a611b40ec810f0a5611ac1ea846f08ca1cbc1ab83a302ef0a940f28177031603dc2d684eb0d6e0ee431288a287472264247833d8222287211bc56909c506ce1ff842281eb21540d986fb036603d42c882b911621c9c5ef85110e3a11bc387846d10aa1b042c184651712072c0ea86e3021e03f4275808b189617e431385ff084a09ac131833d18060a1c50d41b390aa06cc11b8bf90d7d079637882b703c908de11b846d08d603d442a82b90b2210941d1810b0af50a9637a818b0d7508de0d988550d7d011e02382b7054906ce0d98bf910a506ce07a82b90b2206cc235846d046e0e8e44a851107a908de0d9846d0b060ae45c481d5084a224a0d9c8b10e420d742c18b8903aa0ae4456889281eb06cc07a88b117f21c9a0d9c0f517f206ca0f2c6b30de21bd443b86da836703d445888550e2e1afc15c825303aa22b41ad889282ef062c35840f581ea215440e86ee81eb1e2c36780f506b21b5207ac0f510a6160c5c488551762137c411846d03aa043c45f40f590a61b3c2c18b8910aa0944237846506b619b40ea81cb0daa1abc36686c50746169459780f5046e011c07e84e90c5e18ac1ec85f70bde173445e81b302ee079436348d987a20f4c23e48d58cda081c36346b98d721bca467c0e900b922fe0888a26917b085436c48b985b20d12458c8551161208e41186d8916b10ec2ee48b1831a1ad2456c3ff083d22a6219845c8caf11dc32b48a793e20bcc4f448a381160cf244fc63f045d227604b81c90bc212f625e83d490ab11c442a48998b061644048852109620d1244bc8950e460d4438e489586ba0d5438d47138e260d541a687188e271c4c1ad871c9127162c2cb85830ff615ee08c81111449144616c8bc88a1b14442bd850c91230ae422e4873830e21ca35cc18b0d71220615b873a8e5f0ec444082b703161bc215cc2b908e21b2c0c3872e911f02441378346904b1694412488b804e04fa37cc6f9028e295a444c83b0bba310a441cb41163a09e459b487182b221c2440c6b7056e1af243bc047054b022c1524873831e1cf2438c14714b121a60c3818f0e8121660c78738854b098c27582a48e8b063c0c387449077051c0ac8a5c8df71bec0c586c090631af40c586f68ebb1d74382464582321912411c4c30d9d15f6298857c903b062c35a475d856e1bf2322c111143d18760f4813c8c27025c0e442b98572184c30e884f0b45187636b861390760ae22fac1870eb9168e0c3874a8afb08d4275857d18950ae62d1818f05721c1a2d1c2b90f910a9630e82a4890b0e2410883b48573065435f847b0bea06441f583f10886160c2c885210de20ae420b83c904de119440e85a3090a1914309885910621bd41aa82888df3051c52782791499)))) (q (q (ReplayFast.packedGroup 6 0x2dec4b9843712060174637836305c20dac14949c38af60a044bd4433886610d42cd49bd937a1afa4e0c3c918f926f60518976913b13f444e44b187e212c427149b982f2305c16648658b022e220dfc1bf10c926ae2a885570669269e21984391771268e1e58c7a92fb1534125859a826f04dc23a8bb8812b02541d6807112fa0f024c2c61300ee17824bfc5af09c51a262788688899b133426983d492fb16041a247d585b60cc2135c40b09e209aa3aac57b12f60bcc1818309022204645108a290d1628aa39ec7550e7a06343ea493d8b6e24f22bec57d073925e621c897892f704640888a1880530134014482d893a028c23085b10941078608c882c825316042c884a080070784001812892f30b3409e8027030925de025818492e7013423782c116d525b6278834492d710144b049698872059c31b49638b622fba4b0c08f0219248e0aa815f02ba268a309c4fd0c25243e20e88f0853305d433282988ba313cc2e8424f8b76093a14dc3cb053523b6106876691a3001411d823902d23172466c72902222332457c3d1079a1092453c3ad182121b61e684588b4b28b452f81e114d50abe0128c59055d0af60ca82bc8117169404548459172108240dc5b5042a09423e4c04b0c762dbc23c810c8e970f241e884e28bef04ec01385f685cb0d9417244c38f02130c3c647398b221f7c0e3428b83160a2a354c6550e7206343e44655832a1d2a320c05d01d2027a036c34501e601b462940f9801a03e22f2c3cf0796107a263c26d04e20abc1e7829c812708f4049881b09e6071218ac0a501a509260ca824885972f7c24d42c782221ca20dac089018a2e2a06ec0dd13ee2cb417f8b4681bb229c18582f7164900ee047823d0b3607240fb86a8806f0d742d2841903a203f401b803b0caa03740da428b839a03f44ff40bd817a260c05f899683bf1a643fc83890fe50676145892303be0674396429189260172145cb610595077e17781df058e25ea0efc30912d506764b481df033a0fc446881550c82243a0cec19d03bf22bc0a388d0833b06741488844833b0674468811902b209946318978833b008c4b181451246067447681e9059a25a20cec86d12f617944b0814512d20c541f382cd03be06742f8864d0992131c14585470a021e9c5f2826490db258c0a2886d11a2055c4228023190525a64bc815911a1258e487815511a1179603180610bc90b2e165826492c312a425385e591da17944b04957815e01e24a7c5bf093525363d980531095135e26b84cf07a9252e11f84790b35251e02080d8927b2f7c250492b816624aa14dc3d309c500a6014829a852714ec1ea829306e5093e0ed824e927312c45e4491987e22462256c8f3096212b40758344925702bc004453f809a2daa29dc53b0a7e0f52494c04d0561249e016829c924301345e8491d880213d41ea4919886e0f52489c3cf08b924360128008803f007c0128b6a920b01b4004490389e22f22122c0f70489240611e84f30b3523fe2268c0082eb00bc0ba48fd8122183a1a0c3410d4d23e6160804b10962de247ac41d08360f52426c9b9137a09e44e2484b881e09ba2bdc57b10950d1e27c83468a9b07c4615418188e22de42a68180908f0f3c1e584248fdf12dc0d347e1989e10922fec3e7109916764238b78809f013c0868b788987130c3c544b5897212d42cd434989ea166c25c83488a9b013c0a045318fc2098c3f740a18b3a14c405085fd0a9923ce25784ad0b351c7629c82008b5716dc1eb42bd8b5603dc15e871c91e313bc27683d48db7113c36d482b89fa20aa2e8c1d90cb1049e27885208243049c2e8812091df16f425048eb89aa1862474c2950565239e2d7856e91cb133430c48e181aa236e0198004911313c41a348818b7e11bc160804d0cbe127c4598b6a8237220408d8888917f102c2cd482d8222045c50943f9866a0fe419647d789620b923e0c82d0fae1f0245ec3d104dd22e61e483cf08b522064408a7691632a3c55682ff13a922b62c5857f093520ae04b859f0bc21ecc41546038afe162429045a78b4e03dc56e835d0c0522a620e841b0a65228e04781c887b70f6c13248998b720f02060c403084502f605e80c113991a4e5c089a0897f12fc34946ad870e0de435648959342053451d489396b6183a243c993090d192e21d864a911f13d445c451189ea1442401c4fd10051ece207810a8f531ecc3d487ca8f6707340e987b28f5307443d448898226281a41ec40910790aa6154872a8f73122c3dc4881822a27fa404c40707a90ca6194880890ef1c5c28385091581219e02d849c8313062437c4487890e28f40a689a2905b1f04184830b13b11b7e41686de90b3016c0b9482390462c5c13f8b1e90470a1413b8b38902f191440b47e990462d5415b87e890ab01cc05a485384ee0a141408b38909f192417e830b05e627ca425cab3022a281241ac3eb08b9208e5aa880c8e97062c3a54819805a0dac05a46e98dd22a0a3aac18b032a1d5240bcaa5022a280a374c1151401192e2048818890f053c51e4247848e192c24342078de619cc10386e88fbf102408547dd895213223ecca37029e2ad23ebcab7062a274a3e0ca95151a0c344e7418987b2062442c4415954e053c51a4249882a09223dcc3ff07d6108a3bdca3b02962a0a3b6c419082e204a3b5c15902ae) (ReplayFast.packedGroup 6 0x16342c2856f12ce152418987f885f70eac12382fb0622302c48d42fb8dfe056446540f785460eac1d7864306ee16341d4894505f61fc437f87f30fea0dec3fc87eb0f86064c46340bf86ee16342c2844308be02fc2b98203078a088407b424786c20bec3f840f787520ebc3c487870d961dfc22e877108ce03dc123445d8f120aec3bf43c5829202fc1bb83ad075601fc176832f05450e8615d86a106fa201a151c3ab0bd6078e0f183870dcd078e34e83790d3105261e983cd08b902fe22f844307560ddc1d680e707e215a422e80d7079e0f4c21c807f05da2ea41ed837701ce035c1d583af0c86104c0a481e310ba241c49980bf18e1078e1bb80e701ae0cec15181e286770ea41d583af0fca1f9c1be869683c70ea41d783c506ee039c06b833b03c6173a19dc3a90756201434f8361017e242a0f1c41307520ebc0f182c512a5078e1d583af06c20ce4403869d0fca119c05c86308293163407381ff06ee035c1d483a1075e20a442f8909114a251449780bf09ba1a3434f86710d2e1a8419d81e30b52052415d846716d117c63d087a48bd70ea434f83a90bd61fca2e7c5cf09b913262d88c1c885f2f3461243df8f66167a001c4a907be152c21784c90c9a2d942f88002878f0fb428e83c681bf037c3c347a18d0e0e0c3d047d997a6021c3ec49bf84ee26fa470c0e511c108de1f8823693870fb427142478326091a4cfc0a501a910fe017843f027d264610080f302f2042a0f9c1f30451263e2c2858301f61ca4079808f16b61cdc08745238b22160c29140db8446036a4c4c405084522fe20388be91cb051c4c744b989720d9417645fd802212a42fe475586a60ee21a0c34107c50f0e39483c301e518162c584a0848303943aa421184820842256c3ad095914de29b860482fb05f42fa404786a2011a407c0ad101d0b9625c82e489db13b447241638046058a43bc1cb10ed17d621d85f4930f052c4c3498581222222492cb43029e295247ec71d044923be0a38157131121ce0ed84de90cb008402e486380122ffc60d485784462c9a427c39101a9203e0cf82008fd708845db4649901e1fac15d881283f307f40fc843d0bb91756246849511e5150654f8aa9178a274217ec4ef0821078617e8649109e0782121c5a10baa090a180c53d0a8223d205ec0bd06011df6106877c88b30fac22c457983b615e2023c469008d058e0b1854c85930b24465424983a60922169c62105a512160e984848b7b16f4161849e851b0a3411942f793de279c17b8b229087065411842f185e2278a3ecc0e1013d17b61438b1a886305cc0b782130285003600e800d07d2053421885ec8f9720ec3ec476f8ede26440ab8a368edf051c0a6899c8eab039c2cd474d821a15ea3a0c113022e2812399caf504f22c2237dc88304ea0a0c59e45c197f20e72108c2110b810bfe198856b065907864fc82ff1691046e0f0811a8d67033c19841bd837a0432344c1d5011e21940e246558b6a2e222bcc22117a9014e029857885970f241e8841b059519160ec899e8423084433e45c18ede19f22d6c5bf03aa2e22263cbe7180e09b2205cc070e560612201c5610aae166a0c6c6fb073d025e3968ad680db100c5f38bbd012e0634036884b0cca25342f18345047e03cc038802b0011100e0368c070e5625da157c4b505d509ae24f84a108062f9212cc21717d9063620584fd04e102562ac87a680db09ac3d9806d055e09640c684c70b5a170404a87408b83210c39945ad937a210c35e81910eb1063615786a9031a096415788430f46131e26387550f6613a61ae857a806f13a401b44c7855e09ac409826b031a1d321b5c0b10d6509663aa87b304da09bc1e4840b06d60164629864517920b6c12c89c286d709bc205826d0e560abc2f186a906d608e40488bc900e200242ff886286d708e42e08bb5077a0dac2ad859a855f1d542f182e1055e01641608b9f04da09bc20584c707a208e42df82510b360dac2ac82ca898f0abc036875504d61ecc16184c70f8d0dae048859b16c6183c5e0836b0b8d131e2bd835d0f950abe1708755093a12842c382af009a25cc439805c855f0b843aa84a10b7a18e403687b307b21912036c75500da19541708289858623ba04ac2bf0d620abc5ff8b5b057e013442b85830b0e025430784c680db090403686a90eaa09ac13082e109420ad434480f70b5a062c3a6835d08320a22036c06d0ca9207602682c100b901b63aa88fd0b0e01b424e8059058209b41378b630b9205bc243881c80db1ecc135875511fa125402e804d04da314c12089250eaa23f424a805d009a09b43e288cf0b0e16042f1806d013d24964c281dc91fb219c02a85870b02178c47e897304da02442ff800900e22f2247ec0550b0e21ce012889318dd1d56135842708060f8c42382e104e2109402689730582197c2c3874911fa2ba23a4c04d00b91a260c5874886c71ad40c687068697102c2788270852710f40f8814284d70d8c2958293055216dc16083e309362e7c12e826f04da09ac02c87b30bc6174448184cb0a4202741a584b108aa15442cd87290eaa21cc36f434b8122240c177868911d60b5c00487a7003205141b581ad000a2494007834a86d72d8c2cd80b117810a4e14983638a561aa2149c5b705c20a4c25042e188de1caa149c5b708060f8c20e8271009a)) (q (ReplayFast.packedGroup 6 0x14ec032430184760c0405f401d803a174a0afc15f086705744e3442d86ba0d543ce442b847216fc11944298c1e0192201c0bf0ade08ec11443fb80ba1f1403c8c5287eb288c0888ab087cb02c42e343e1897e0d7434743db8daa0d4436843c597ee16ac5f143b39046220a1d7c72b0e410eb62f48b6109390eae1608b7a8753029403e804900aa302406a41fb847a023c03e40b3800e02cc5c18374815302a40fd43a1809601f21bfc91d188d0dee249836187d603021acc1e90cb90d4e048809e869f14e410a857285f7101433184910a160f5427b80be837f016404781d913ca01f43078093037e029405ac02b016906ee23885bf047218cc3fb804b17d20bec03e82a30376253c1e483cf02b6156423042fb8cce1fdc31984710b7e08e40f7802b05f60b340a08bef0a2e211a0bdc17b0c5d0d2604786890472012c5dc807d005601cc004433b8a7e09ba008c01113210ce600888be865300442ea432380221fba188c01113710c3e0088432855f004415743098022100a17dc01112f906fe00881be85eb00442fb42f38022252a01dc011007506d600881b48127004404942d180220d22151c0110b390a3600885fe84e7004425a4265802223ca12fc01112010226008808884ab00445c5424780222f72119c0110ec9088e00884aa8437004425b41b1802230fa038c01100e106760088c0e8327004429a415b80222f620a9c0110ff5048e0088ba481f300445d540f380222df2078c011170903b600889da819b00445c640678022019a05fc0110b3501f600880f280cb004425a850e8023004403283ad075e09d4140826d126901961d783ad04da01940c9893480cb004413b806504e60992032c3af07c624c40328011075e0f8c02d8839001e0ea4162847f0926230c49f815b178e0f84308892f0bb2196c18740658022095405f819d03620bcc17a401180fa17a403e8b610b0a00442c9852104ca019407680cd111a256a066c06500fa2d842c280110b2614842cb80ed093209941d483af019a12044c085030c910336032807d16c2161400885930a42165c076849904ca178c1d788130a0625042f989510cf6175c19c896680cb01f45b0826500ca165c07685850932178c00880bf07560ebc2f38975126a25744b88955094e12042f989490cb6187c14b88ab108210ac0a980cc81db0ea41d78b610c020b1203ec07d123d035e05d815d01f10336262863d024501f600880bf0b0a0eb42c983af043609b4132891504f60a8c1a8835d0f1614940ec81db0396198c3ba8887022208c201cc3d1079a108a00bc351103d004605f819d01da0ea41d58223007220dc008809f064e0332008c3db0446247c04e885b0c1602fc0ce80f11236018c18285db0c42004401c88370c3e245c1d683af07c60fb428e8915067210b416888df08521e3c00b828c807302fc0ce80f10446246c01c832710b6018c00582ef01ae03b404f807d0bb6188411983db002f091c17780bf033a03c4111891b075e0f8c48a842d002e097a01cc2fb0072088c48f80bf033a03c448d83af07c6245419c83a9075a1e741ab879285f7088c48f860b075a02fc0ce80f112360ebc17d83e3063a245217dc223123e086c13240d7803a006c06b42f581e224ca169c2d30bb50b9e1ac834f0f390b263cb83530f2506c605f819d0c160b24496887905e606c44b342c98c1602fc0ce830905ea216c0d8891a85770f4427042a387520eb41d7879104c61e7212fc8df0892221a10dc2850435091e05f819d0646247a111c0bf07ea0672110c77705921de207bc7a1071203da0cdc19b16e6037a073c6d3048e1b5206fc3e70fb9035e48b865b114100561f28beb002902fe1bb80e7017e088406b89470545035e1bb822101be163407386071852035c15d83a90756173c1a9832881af0eac15d80d7017e037c2c682210b0a0ddc2ba845506760e841d783a9058a255206bc0d704420ddc0738c2881af0eac1d7858d044216141bb80df0aea14bc2b985cb04be035c4ae875f123d088617d80bf0446037a05fc3a9017e1e1a06bc94906c2257205fc3ab04420bec1bb80e7010e035c5e980bf01be165c2c2805b0942127c5b08bd685930dec3e6422185921e120c9c3ad075e1e0c131877e817f0bec11080bf0326021c18882c986f21e020c9c3a9101a1f1c1d4870503260eac40283ad0ffa021c17382c90fe5088605f83770b1a16141d483ab0766201404387f306fe088440843b3817e0ddc2c685850756021c1d982218fd608842bc81490ae60fc427043b387660e141bc880a87671fe41bd87f0817f02fc1bb80e701aa0bea1bec5f106270df435280f786f61a7205fc0f7017e21d42e286ca81ef0ddc05f80f70626037a1bec37d0712202a06fc3a90756037c3c643138b1a16141d683ab075e15bc2ba87d707f6080c26a807f0fd60aec18989710d961dc422e815907710c4e1d6835106ba200215dc3a90f0d03de1d4878701ee0eac1d7864305760ecc4a442bb87560ebc321805b128503de05f80f705760d84188c3ab0f090aee1bb858d0b0a0ea41d683af12ca0aec2b784d50aea080c18887830f0e1b2c3b8845d0f1605643aa43118b1a0ddc3f582fb87520eac3b042bb87520eac1d78ba3102a0bec22287ed0576016c4a942fb8e06091e1bd870a81ef02fc1d580f7048e259417d896506ee) (q (ReplayFast.packedGroup 6 0x63c2e642c789220b1c2124479807a034406588e116b60ea20acc11d17ee016c3a1814502b216dc5fc849f075621a445a8467894e0adc43841598e86051408e80a3108e127c2ee858102b219643d4445d844a08ec22e442587d6211c212853908c1110e44589928573099413983308323110c05f41898b22160c2924187920a001403840ed847602fc076853c82af01fc22e4147828e176c13a847e823b04740ab886708f102b65ad80ac82ef0154052803d083d055e08e805b02ee055c3a18ba7023a016c0368055028a05dc0ab87430a56028c15887e30bd2061c37c4157823a016c03681450cc22fe40ab852b014618e20c3c191030e119c3ac4157823a17a40bb87e300da062208ec177027605140ab89930ffe0ae43a1823918860a1c3b58059023a026c2f7c58505e904760ab811d0ffd0ae60ab8177093a310c16182b9093616dc4a785ef0e890ae60368145057217ca0abc06d02ad187e61b85a9181a012403e461b91e214822ffc5b10bfe02fa305c03d0c35171603882ec83e310f40f84025804a243423180710689055e2f485c4828f051c0ab898c82b305640a38a408c0f0fc44d1845a88f305dc23c4043851a010a302c265185d17fe19c827109ea2c822edc14702ae262a0f8c1f10279168e1ae883a812b13ec04a826e88bb08bc112845d089613dc111458b8afe181223cc1910b450d26112807f03521c720ebc55b0bb505fe02b807c82ef05dc0a281d702ee04ec0a28bb90c76160c2c582b9014605fc0a941d7977218ec051847903ae04321a1c471047e112c2d884510ab2068627b80be82ff2f342768227034202a20bbc14502ee14ac0518349028a05dc29580a3068608fc09d804b0ba6061408683cf0c6e05043ff802b0742026c08e417782ee2fa40bc817706862fbc2d8813b028a174c11341778276051402581770ba605fc2ff81fb014a08920bfc145009608fc09d817f030a26f41d08601813614a22ffc06d021a0f242f9c25d0b8905de0a2813b004605dc03f800882ef031c283411d823a05da1a1c13b0be6158c2ac81450b520d0c2288439047e11c405f84f7047e091c5f4434386860f2415c804b030a07ec08645f7847e02fc0c284f7081a04322f9c1450be606ec22f45f3828a04ec2d48227026a117c3d3823f00962fa403e8b5d021917ae4b083a08a7b14f41ea45e7914e13e41ea45c58b8a055c2f389b704fe26ea2f3c285137d178e5dc85831711148e266852285d301c417445db8aca02fa2ebc1ef018e08aa2eac27300f113ee19c826e88bb0894117856308ba1c7227bc4fb09ee0f522e9c23f026a07bc20f45cf8aaa02fa23ac47908ea135c1d342f38b5e145417984cc8b97145428d80be8b8b055c42645a983de0b3601582cc8b0b07bc03e45098ab2158c05f4507847e2d6c1d045058b0a141458a85071611141628285091619164e2c38599093516362c68af104fe2bb22c6c277050a2bda2c2cad1159a140c5654579861e0c2423041bd881a06f20e0c0fb0e52086c0e0830f07a9107e5ad807c815b02b403e4311908e050217dc4710e6e002411f8969062202b45ae806f0cc607f42bf84a0833b212c2054155857206ca09dc19d02b2055409d8157136a15e402d8b0100da09d457c419d82b2055409d8119162504ee20f81450b1a10e409d84710b2625a42c283eb09220bec5bc80e303390bee24983eb12d211c421c823f05f516162c9805b0b09132e1f884cb08c1161620f813b17d204ec20f8471094216342c98969028a05e42c28023001202b44c74593883e04ec5f4841f0276163421c823f028a164c1f5840507aa11845dd80f109ee198a2cdc49107d610e420283d50436198c4f28424899711442d883290aa2132a09dc58d0872107c0a2804b0b3604ec2c6841f004608fc0a2800916b60c422cec04b021a002405681fa8277163421c8145106a05540ab89b302aa055c09d459b912206122cbc8f101f1163620f8667083e05144d38891177106760ce83d50802088c230458587920f3c1e8893d105915ce04d807c883f15cc0a28155028e05640ab858d083e165a2bccb6115e5107e2c68573028a0fac2bc8633175e094445c851f083d15e60aa858d0b0a1f8c0a385e914861d0c24985790f6d16160aa814511de30dc01385848b2f292c48889b5116a17741e783cb087a048c212458d8b1a016c2c9c15502ae26cc0aa815902ae04ec4da458d8b1a05640aa81450b2610fc3f188b50bba2c04589853f079e09f41378af88b2705640a3815514961edc52485e90506290a2c6c15702b205540a288ef136a30dc013805c8ae705542b9458585221d0a09dc06d135e09e42f489ac821f177401183cf021e04ea2bcc281148d132e0ad83d483f3132c29383f111e1043e004810f015a067c0fc457580d600222b9c117028e05640ab8a3f159e1f8c4d2454996b6027a0e7c6c50d92073c3c5453b8ed61d6c55345398ab208ca29acc15112d143e4cd815d14fd142e077805c89c331243fb842689bb16042c8849e897f05bc0f78172896f1cbc54e44b5941a044453744ab94de09ec53a442d885a1e2a253c18f030e1cea24cca7502222842240ca730222283a19ec33d15411056438841488ff2fec01988e5029a28d2233c2b70e9d117610d81a88893256447185fd10c1111638f87110d861c9402386e48887) (ReplayFast.packedGroup 6 0x72220fc92b124d0e0646783fa808f1f3c3d687db008e1d1a134c2690cc1078e0f188050fe60e0434f43b384ca136a13ec3b3083e1bec58c827d1655107e429827b0bd90b46228844b0bfe0b441d783d4868f0b441a383d4875f13e4208438f873a1acc1cb42a388e21f7a0a6c6b9001201c439a407f80fe00440a6805b075a0a8c0a68055028a016c41981fb009e0eb41c787a7021a01fc25085870ae6046a1c7c07f00b60c0600885b109420a8e23783ae829b01fc0278011029a123417083ad0e410536027807f029a12842d8881d08f1029e0818b6300e2029c004414d828a013c1608163092a02542f4807f0945032e478830080ff032c0a6807f009e17a4019841b091612441f5849300220514151846104be10dc295866312e6129413780050327048c0c94343952e2a2c13b8aa0832706041d1874109550606501811314e5032e0a6807f009e122c24881450ab20d0c419825f019614ac0c940cb809e112c03f85e90066106c24583eb019600142cb414d8302013c24983eb071e0eb423f814d05021dba0c0c04f0926142c03f841b09160fac225859680ff01fc027814507d6211c23040d1847601f203fc04f09220514068804f030200cc248814500fe032c5b08005084901fe0a281810686013c245883307d601fc22e4343809e1f8c1a1866317d105360088999029a28c21d1c28104f62a220c0c04f0926142c24881450849013e027818109390b0e2668570853f019c0388330827f04fc0158b6282bf057c4d8422b814a0f9411541bb805a24ac14f4181809e0b0c0c085b716f60f8a0c0c2c30b6e05140dd804f00222d8424f85ab116a12dc20a827503010b0e161804f082a2d840c082810f95060600881808587211c0a281bb0046177431b8be9080a16720f8c90f11ea099429241ef96b60024033809e83cb10cc58541bb809e05144678487058e06ec2db85ab0bea127a0ddc145009e121c28588cf0f8a0e8409cc8470127222c02e404f80b6121c09c80930b6e0514027802317de0e8c24d404f858e04e4049804f0b6e05145f7849b08d618744f241398272016c2434139809e024c2db848f04be107420d823d087a0f5410d89e4809f016c24380930b6e051416582c7021a2fa4027849b0c0217d2027c0930b6e0b2c0868be9028a0b1c027818f00b20b0c15a848f16c210740798123017e23c43fb84f11886063c1638923037607bc09c841e837700440a28227044a1a54067839506ee1f040dd87530fa60a2c3da41bb86a22b9c3e8404f8a9a013c0f8418f802220bc0b088d68303063c549414f8022226c0a788d682ab12e419841418056171c0a0409380b2016c16182c7090e024c11d81ef16c610b4621409380b6121c1638059028a024c62b85930302089c4b18154830305140dd81e5129d024e4238093027a08fc0c0896b00f9128e008875685f70154330897304e2182c376410f85f6043a0a5c0110296226a24bc011029628d2210c0550cc225cc210802510fd11e60088145075a1e9c137872086930044287415d86920574008898688cf00440ae89a1050e2672221cab305062a32210c66112e621fc21b891c82c7051460681628693004451743118896114429981a0858f0044491899702c22a12151c559086a1182148c4cd074d064e11283490476086c38e418f80221d420b1c011113605344174159850e2a420abc78b0d0220943c34155827a064c113414789ee071209dc4f717f904761f58460818f086c2ea40938056209a008c11d027605140498011018e051c23c8742828f08e462485bb0a2e0562063c3eb108a27ac2b189bd0472031a008c157009608fc008811d028a264c0a3809302aa0614202810d037e01720abc011023a05144c98147012604ec3a181f1047231240aa8122828f024c213811c8127004408e809300960a4408e809317d21014333823f028e16ac0df810c828f04740498be9080a199c025823f027605144b088470742174c051c02b0281024e008811d027605140498493119e01b45b0861f028d024e00880930a562fe4434806d130a063c1a88c428127004408e813b028a028c42388af0126125c02c899303e204f40f7823b017e08cc5b181fb09fd024e008814508860172008c11d002214ac0498426818f055c4224093818e04740498011028a14ac09d824b01a308e421240c7828a004429580a300b618a2008c093028a047409d80c70e8600440aa8420802308fc05185e5137a2ee431b84050946058c0f781e90021031e0a28093023a04ec06380d1091612441f5841b0a2e0c042f48227044a15b407c80cb11c10346063811d0276051416340c78126047409d8145018e08fc025866708e20a8c011842103de0c42063c1450126047409d80d10b6e2fe428b83ab10d2129c15b846706022214063822488cf04740a2848f116a21c2068c145023a028c3a285bd10d2211c2ee85a2818f00f45ad813b018e032c068811d16c223840bf86a708cd11e64d38834884308fc5dc816302450566187883482af14e42104093823a138408e813b028a055c11f80930cce2fa40ac85a9080a17aa049c04b084e05540c2873700121014049810c82b3012c11f866717d211c4202896100fa175c2d8805b093d055e08e803302762d840ac88d10e86051409d811d16c211e40ac88330fc60fac2458156831f))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8a0a9c11d0272029c012807f009e124c5f2811708021d7418483be814f047409c8b61009e00941f1815301ea029a0a9c11d027200941f18bf903962fa403f85b1009e054c24f82b50e12118438286b503aa10820a9c8470b62124c1f5825f07bd04e65f4804f0ba214ac09c81910b2a047420d8bf900fe16c4027809d119a054c1d585f907b5054e24985e911b6142a09cc11d009e04e407a82e1068504e608e841b083a2fe403f804f027203e427883db089104e608e841b083a01fc28b80f8823b01fc2d8804f0272308415184a10936016c228844b0996081c08e87f702a6088c05f83090ab2036438486ef0ce2143428241538b1213dc0a9425f912e14d42c485e6823b01fc2d881390546126c228844b094230842658207056a0a2402781cb037a026c05f811d0a6616b40838460840f23c430c413980fe16c40278be90236072c04d809d02722fe42bd814b112e097c2508207056a08e4230425f8b220b8429a42078b62126c16885e9135504e62e88be900fe16c4027809d0af6097c24d82070bd2165439481ad0c3223ac36f856702720c2c435425f88d611b414842078b62126c228844b012b23c430d8551017d01fe03f825f012a2fdc42386630cce012c0a081fa812b097c027807f05460a246108207012a167c44b866104c5025603f82a305123084103825f012a1fdc027810d039e103429a835b14e9097e03f82a3184216dc17d841b17ee198c4b086670742097c21e814085f716dc03f8c210942126c3d3810d021606fc333409580fe026c08e81d9013601fc61082fb17ee211c04a42fb80fe026c08e85ad17f206f4610804f040e14d417d805900fa029422e42fb80fe308410383ad04f9081e425840f040d0476610810d02120f3c04ac66702820e8203fc04f012a2d8403f80f505c2029e247833280ff01fc04a8847014e04742de4283822222da134cb61077209d40abc1111415029e0538449012a01fc053802507c61fdc5b08413009e052c44b85350122200c273809f039e021c1418156814f01fc04a8be9009e009405381d50daa1d7435784210f1508ae0f681a6814f013c03f8095004a0f8c0e58b6117d2029c1348333067a11a415b8830814f013c03f8095004a0f8c44b859f03b9009602689730cc20b0440e887f0c5a16042c38024812b01fc02780950b2211b4237811b0bf215ec5fc8896812b046c144807f009e0bec11585bf0c66220431c894f00b215ec04a80a7112d0bee144804f0b2a161c2c988cd0942225c16087a70bf109a615a846084570a2403f804f0af6052c44b8269045617e427e81dc845715ec04d84f9075e0d1403682db18a6002403e80b1045602941f086e884d309a4103c2fb103901fe0278bf900fe03d417082070687123c5b0833386860e8c54c82751519081e4c283db0af501fe5fc804f08f2106c1d282c104de261403f83db119901fe2e8804f17d214ac03f819186be1bba03fc5d1009e2fe45f483a5058211e420d826f130a111420e825d00b2016c29585b70a2e147404d809d086601f418a892b01da06442e08333039601fc0f086750dbe081c50a43a58b6e127c23f85e9006611e420e8bf9009e04741d2875d086a045c04e80050245045e2408117030111fe23c841b103a09bc4c28bf9009e1d741ed833c88f317445fc85b7009e128424d82c10f4e09bc4c283db0e9911a6378818b0d6d119e01e800888c31c2438286ef0d6a062c2d3445d8e121c14377870b090a19c2131c7090832167c59e86fd04c61c02224c741093110ce11781b1044d108601b86dc87bf1d7419e43b996c20f8c536827514dd0e964b988b316f50d7e35a828b0db90d6e1af8be302322b920a5c14b06ae0d6c39141d383a61e2a1a4c07105d50a1e38283b90ddd09ee143827b15ed0c0e0d4830191fa08ba14ec1fb005a0022141c28104f62b4a0c9c19312e508162ca88cd07c614d20c9c29d005a026c353414b8e320d7438a413f92b22184186844882730c0c37f410f84b6001203fc6bd0e1a11a403f409387be184a03fc7250dee1af438d86e10dd6168407e83a4809f013c09c8451089616c4049807f0c66051402d810f0326052c24b8283091604fc3308301080215e41df83d9040a088c3df82b70f790c062cb8be4850717a418041938126013c2f4810f00b601fc0088a7f069229ec141877a815b02b4004413982720d24087814b027e199c5fb804f18c6122c1f58493002205143d3846117ca10d40c94349809e318c249807f002222ec53d8a7f027e09d453e413f809e0fac049842107c504e608781390296024c027805b028a1e9c17d84788273024c027810f0bd201fc008877b00b629fc1418a7a821f024c02d807f009e05143f1810f17d1024e027807f02ba10e40b181450126124c1f5847e8127013c03f815d02c6004404985e9027e1d5a049c07f0692119c027807f02ba10e40b18145086616c42288093092604e2049c01100fe013c21985e914f616c40ae81631506024c22e813f80b20b040278439028a23e409f826c8127013c21c814517ea024a23fc4910273122c2cd8be912f2032c09c443380fe0044027815d0872051423083f307d629ec541843306920b045cf845d84f229f2219c01105062a0a06cc0a501b10dbe495836e8417082c33f420f840a083c3464425847a2d74004807d00e6) (ReplayFast.packedGroup 6 0x3b6039807c819703b400f87f70f52007c065804f007e015410281ee81db032c02785b7003e03b402d803f093e166408bc05503dd03b60a9804f089a007c076848b0b6e098c0f840ed82a6013c226848b003e16dc10281f0819f06b413b88fa8197032c0928153009e113424584930922033c285801f0fee07c43d440cf82a6124c285804f16c21244245844d0cc6007c0f8826b022d032e00f87f703be1ea4067801f0fee054c33180cb0b6e0eac20e841b03be013c0b78223091e016412f80ed0451033e00f81530cc62fa406585b7083a077c027821702de09a42478059019e097c29282750fb2138a13ac26504c7044c39440cf803e054c2db80cf04be1494131843d18ca02fa134c8cf0c2a127a131c5b711ea3194132425f803e013c2ca890f048304cc0f741df82a62d8400f815303be0b041f1866302af055c25a827708910816141872883bf007c331874907c6045e08b81df02ad032e00f87f702a6032c3318493040a25cc111c11707b207343d882b70f5d0816249804f089a0862065c15309261244245801f019609ac3168204843300a402e42058cc6045c13484b48197054c02784910916114c22680cb02a6198c2498b610836081400f87f70451081600f8157022e013c490826f03bf09d425a415782ae29b20dfc0070162111a0a9c04f003e054c334819282a7013c0a9801f10ce059c33381938212046a0a6c11b029a04220c5c3b510420ddc15a82a482a7007c3fb804f02a608a40b5811b02123084025814c82a7013c00f811b02120294333812d0a0d053609681ee824b05cc02740fd8ea6062c199401f97f2007c3c340f980b212fc03e40478efa1d9a012c4630689007e00f804f08aa1a14012805b00aa00fc43384c90b32077428e841d02990096027801f08aa05cc00f804f08aa16c41d586850396080c0ee82cb021a09bc5f48985004a0ad4023851d083a145c454848f0ade03e41bb8729119a09141a8873f01fa1eaa023c5b10596126c2358290804b013c10c845510c61324003862f02dd007e0238125003e011c1d8804f013602745b08663004a00cc02d8055008200fc5ff8169000a061c30784dd17920e74189832d037d009600f8047004a0f8c3318be9013a026c4578847009e064c11c821d0426069c0a9849300b205bc03e81c18056050a0a9c04f17d222bc423886307f6001c0a1816f07d623fc1bf842b17820b741b28153037f005c1fa4193808e07720a9c3b102a5049631981dc803f007c02c805b0582027404d80470762013c0928c570b26183c03e80a5073a0c4c0c981bf03321eec2fc816f17d217220dfc05b009e09740b784bf07920f2c015810d17d2050a0ccc32d00e20fe20c9c09b04b6064c1a285f900e20f44175419384da005c0aacb3b169609e45944125803e016402d82c10136011c1d8804f089a125424685e9024a055428887bb11fe13e42088c31068a01b414b82db00120dac5e08241017e0f0c08ac11511a5055604e809b02aa183c03e8429014a056e1ce832c82ab08e40ee4125803e17a40278453091a125402c82c1013a026c023812502aa30541a2806d02b6064646681ad050a234a0adc60f02b505561d8826d002e2334307807d08520e5c0528313167614c41d981e0802f0d5c00b4125803e125402c82c101360ec42c485950c1e01f427d8397014a0c4c092401786ba005a092c04f08a6007c24a8047091a0ecc2f484c30c4d007e027849d0bd204a4431801f000e04940198055030e2f24136827c824b127400f85e9008e142c09285bf03b904962c584fb04f9031e0aa8334808f064428b841b083a14ac2db81cb009e026c04e8047056a0b04247849300b601642fc80ed10b2080c11480a501aa01f41bb88cd048a0d443ba40478322198c5f4809d0136107428e85b70762013c4318007008e127c2cc8bdf029a01540b781730c5e07a410b83fb05be0e7c171831307ea0d5c3c04047809e218c00381910cc62fa404e809b0836107429585b70762113424585e911fe032c063803300aa01040b48005030e15cc30682b9120604940c98313008e2a040888a14818f142c3e280c6808f19f410888ed008d06460c8805900b6027404d85b70396013c0df819902de126c2c98bef10b2161430a419980b20b0415a85b70762013c226848d08a617a4478861b038208140cc81df119a0ca2102c3b1038214ac26b832d040a261417e8c2108510816136806d18620c4c118877083bf17a4246819909620f442578329095a09bc12081ad06e227bc189895f063a24da0e0c39d073e063430784d704da308420841bf80b2016c04e809b058216dc05280d500fa165439485930a4217a4345890304da04443ab41918b16007c24e85b70942166427d81818bd209f20adc071055d054e0ef8385070e1a9208ec11d08e2041c1eb865f0381007e24e804d12e611bc40e84370942007c57485871125050602c807c8273179c05f411d81f61ca40858bf70b16056a053cc5316c501fe4b083a10215013e03f85b1023a013c61082a317ee1014331866700960c440fd849f028206fc423404f814e04e408e804f17f2009410240a78272047402780a70fee00940a9859101ea123c32c8181039e0ee20a9c11d0272029c01283e300fe013c0a985bd108e16c4224814b112e14d412f8091020616241f6809f0636)) (q (ReplayFast.packedGroup 6 0x2f0a184c07d03e602fa183c32b05f60bb2172c665173e0b9217dc6cd06690be62dc861a85ef19940ba805285e307944588aab05f22a32106c11d13820fc448c86e3056503fe08e89c101fe083210dc0fb0e52113c22b821b03c50bae27b82d085cf1dcc410879685cb199442588bd0c9d0b8e1b5822881ff03fc61742e1847208ec023421186362f22023c211008e19f216fc22b085a2d0206dc08701b50b4645181dc855f0da415740c5818a01f2167c3e907ce0f7459942cb8f0a0de43c342c9920617840ee42c180ea206215cc1a711b20c8a153c4d10aa20ce436d40d181a206a2092c437054e049215bc3c9079e0f44167813a85630d543c1405180fa09bc028800883a31e2c0e886c4855f0a9c03e42ab8ada2f5a152c2d906610a8e3c582e703fd0a6e20b8726852701bc0d441ed812204e40f68591127220220e9c1d30d9107fe164878a831b0cc419a833f031901ce03981fe852301bc0d541e593de0bdc18382f082bf07940b0815e85130dac00442838de608c438a41c9800e072403e409583c6101c04a427f87ce035a064c0c900f909e6156892908e60da2034c0170d7e01a44bb418b83162a820b3c1670f1503b61e48bf280df01bc076427588ea25da135c55110b109a61e483d112fd097e3b981950f3102ae055825e84cb07ac064822884c709dc0888a1a84bf0e3406a424587e20c3c2a8845a839307240588646846b2d5c25980d180e601bc06881a6845710643c54223873a0fe20f4c48703d20b1a10dc409012905660ac84428433135435d421791b209920c1c1450305004e0348bb90d7d002e0058013001e260a03cc2e500f1083e136827108ee14fa106c29b0d750816008836282b308140ac8a8a840b0a040fcc285154907de15682ab187603a430a41f5887a10ec2e541f18ace181a07fc51b01fd07b65e7834683cf1b1c0f38ad704ee2b6a0f3c27f050a2b4a08cc1190222285a0bfc17f0a4d068611e81a083c713b436d41df805610920e3c3cf0796108a0d1c0bf12ee0a4a01dc72d0075062e4e88aa914ca0c342fe418598a601720c1c43f090d0606198833505da0e2c22c40958b5e02520bfc3eb08460f3c41a4015895200520b3c8770e2e29dc2818a7882af195c1584153979a0612005c9990016273a099c3c9122504a661081090096060a08ec3d310d9041e3e281fc81ff145418784d681fb0ec440a40f5841e2352078c4bb0455032e11f83a0815f16d41a740a182ca16a2045c235011501de10680a080d3004407a4027804e00ac12a404f86620cd41c682ec80772a5453185fd139d007e1ae86d4802f2fe400f801713ca00ec02d801f011e013c01d801700d21134229816709ee199c0e487b317ee0602034c04f10c6007c047803b0082005c11e849d09ba07245fb83a103ce02bc03a806916c20f141ce832d07da032a01dc04f00ee114c2268455103a007c0478017047a00ec02c8141092a12342f4808f047a13dc09d860f014a072404e839d0c0a212c60a83350852032e0f08780807701dc2f4801f011e00ec00b812900ba07244a6827c80ef007c2d6808f0076005c11e804f093a315c45681410392029415180bf0b6205cc25f82288077007c027803b0926016442381fb00ee05bc25f81c080ef00ec00f805903f60294047823d0c1e16b424982b516c2013c3338be9025a00245f1807500ce0fb40b98203013e078419881cb0fe61f0c0f1824480af074c3b8403b802e007c11e804f0f8a233c01d845307422fdc3f0403b803e233c00b84dd039208f420287c500fd005e0658017003e08f40278057007e2d7401d4017819601dc2db80170596007c279823d01e22fbc08585d081e316dc165804f091e107405f821b07aa10f40b740cb809e007c03b85b7002e127c24e841d17be068c43140b38162002203bc077003e023c00b823d009e032c03b805b002e01dc00f808f047a02cc02740cb80d605fc0f581f502d902ce0b780590282183c01580a510a901de00f8017009e218c0038073033e141c0fd8055093a013c42383b680d705bc0f48172802f007c0278017007e2d7411e80550077032c03e4017903a013c229801f089a13dc22a823d011e16b401d8491092603c40a983e30f8a218c2f481c7023a07b40e581d9078e0e840358077040608a407f81e1066202cc1a6801701f902ce19e83d9031603f201dc01f009e113401d81d903f100ee00f808f009e114c22684f708aa08f40ab81c7092a123410d80bf11fe04cc01d8659020e02cc0fb81408077013c00f845302ae071c24a844d09ee08f4246808f036e00ec0a041c7811e08f43e288630742001c0cf8c8082af007c047823d02ae1254246821b109205020abc04f08aa1bd400f85ad011e113411e87c510c6162c10c85e900ee067c1ba8229071e0ea20a9c04f08a6113427b823d09161244249821b119e23fc20281c6816719742a280b3190104ce104852f000e2e0a065c07317fd007e00f87f702a61ea406582050836013c00f81570196054c102804f08aa107420d801f03be123c02c81f102de04cc13181ee840b013c22a85b1003e126c235846d0a4507c62cb84cd10f9055e02d81de82a7054c331804f019611542d883ab07c62d8400f815683bf11542d884c909ba11ac266852482a7013c0658455003e16c424d8bef08ca046a092c41f00f9) (q (ReplayFast.packedGroup 6 0xb140498043070102c6353804d04f20abc1594093828a005c16287e9002e25dc3548540805308bc114831704b203e41c040218006026c00b8021047a07540dc802903ae09741e6884901961a9c23e4029845209940cf8c5303f50086001809b002e069407880cb004208e4125807d0d4e05041e08c53057209741e58029042a15f2010c09b034a032c0848003062e316c00b81dd031a0e9c03e86a70282015444c80210ada159419187e900d607a40348540804308bc11485e900d5007e084810d0252032c1e780a28007316c197809b05de005c0018b61003e024c11c81d5185a09dc30b822b0f1602c421682db18a600245b18019004202cc06f85e90aed037e1ae85f081672c3c4fd8b5304fe2722058c23701ee029a049c00316c2316c197809b039607740c681af015e039c04940af85b6167c629800916c602c401582e51055024e62d832f04ee03f41dd825d00b20f342e2401f80062d8462d832f05de02cc2a3863f012608e4057821f0cba029c21682db04561e2c629800916c600842f487ff003d029e1158b5113ea2b1c06f80610ca2177c18240938166000c5b08c5b065e026c0ee818d035e039c16c82db0b3e13f405380930c26032c41e80090a121c3c0588224814f06ac0f580a681cf18fc2a38b6118b60cbc1778051045610b45a889f503362b1a059c00316c2316c197809b0166075461680e705ae2fc4088812b0d3504461158a2902222ae2095c4e90be1039e1978c2d01ce08b4083842d0af5041e0868409027204a2073cc2d04720cbc00b8277042610b411b80e70456004455940b380062d8462d832f0136072c0ee818d045e08a412e83c904b203e41dd810705b602cc2cf4107865e09dc07ec01701fa10b411b405184ee2e5a001cc5b065e026c0e582ef0a02076c0ec8c510c2e04ac12e83c9079a0fcc1f7857718c2180c13b837d020e0b6c444800900a201b40158002820f041c176805500e1041e30b8169020e011c1318011150109de16e86350011098e58889e10bfa2b12095cc5118b609741f983ef18c20e9c30188e7045e08a412c812a816702cc028425980aa0a34056412b81f204ac0848817002e017402687e8844308ac2168ae4840303841178229040204c45ad4169802e0ad42f48859058e06a436a86c910861b5a07cc23b0bd203e207ec5f102d2088407e83510579007657d8b13003a26ca124c5e910b20b1c44b42438c6a255c004406380c60b4c1824237884e08ac5a540b98982005c213822b0f161e8c343877913ea02e412442319036069a001ca81157a2aec53380031471022e0458670804b001c16d802483e707cc3b982310f2d086e36c80e704861b22045c6dd0e061c24045870084131b2444b88210da906fe21b8b75052e08242a181be801b26545168a71001a29b2085c10b056e0422105c02702d5058611e82e10f5223da013c027186505465868b05178a277a08cc1190dd100760b0801c80070544001418f808209620b1c163031d02b611d80ac83ff0d0443f41f98b5e0b0a0d4c6d90cda0e2436a4073835201cc0d340f581ea1d9c10586c883e70b2c3c040db872a036a0f1c0470a0a1e2a0d0c7390341077e077859916d505a607b879e82ab011c3c58afd15fe140c581412581c6107c1564053977a014c08440ff9506140c5434095812a0fac060809b084e1ee44c48423107e145c4bb86a90666016c07f81410b9205ac28489c081ff06b446682771181025604a8169047203fc0b481d503b608e404d809d024a025413e8757028205540b28129039308ac0ddc57b04c625ea0aac27d00b2016c11c8bb504a205ac18a892b0b0200ac60a8009053e01c41cd81e103fe1e6c07b815482f30bac0ee4169824a05e40b281690c760c6a0c6c23d10f505a60bc81650136049404a8129063605940b4804b134e032c33280a503e606ec114880f051105e604d809d024a025413e805b02d60c540bc858d0e662bba0bcc2e1008e050409885c682733084084817900e227b2092c1250b221664154872b062601345e4805d00e22ffa092c095024a02744e081c904de0f2c026853f00ba107c01980050ae5049604d809500b601640f1813907e2047435d8c67024a10e40b5823703be03fc0ed890301ca08a43458bd2827301b404e87c1012a078c02c809b028a270413782bf027231843c08b63014a06320f1c9c104e1077e61780ed09be223c13841c99382319c19d415982b207e20c8c22904760c2209cc22b0e5a2a42092c23b06d6171c5b14095824a115c04a827d0eae04e418884ed0cae0b1209cc05900b6115c2c185910d0a113c09c84eb0ada05ac32581dd03be07ea09cc5990b2211ec23b810b03ba0b4404e809b084a12f40e481e106621cf204ac5990d0a113c22b84070e560c4c04a847b021622740ee4125824a113c22b813911e2078c10d8410827301b40c88094824b1a142278457024a16cc60c83bd00b2155c2fb813906371aa43ab413980da064409c41258396027404d831b04fa016416282b3024a06b4466828504ee24ea18dc685089e115c03681910272215c18d81f90fd214fc20f86a6863701b415a805b0eda2ae4349869f0d46169c3484313880e09c20fccaa103f22a2a188c5af0d820e9a04ac44f08ae0252153c55d054d04e62ab856102720c3e19c8270861b092c2e14217842e) (ReplayFast.packedGroup 6 0x1db40a086a70fd22a92053c015002e000c04a816f013a038c07284bf005608a4004807105fd01d600b8003002a025404d809d066a0cc403a863f00a2032c00b82290476050444c84270d52056203ac003013a0cd41988017002a025404d8051019601d4001801700ba218c02687d504da022e354833280eb02740018331002a005c04a816f06b20cd4028814501360bbc02c814103f6166463a81dd0a020b14159806d007501460b784bf06ce01d405a4037813a000c19883350136063403e836700a2159400ec3e50451005600a808b176a022c00e8017002a20fc0ed8003175e03b401b8749025500de00a808b04a2160c0ea801d03b62ebc076810d12ee005c30382c70b0220fc04e82b5006e15ec44b8535179201b418c80bc8117005411c809b014e0054125801d002e20fc0ed81d50472000c0938749011603b4095c26f04f9022e00a823903b6092c00e801703aa049c5d98749042e017402281850136027400182ff042a09dc16d82f50fd21e1c20a808a824f026c04e8003002e01640a0860f07ca08b400f82ff0556134426c855502a601c416082ed0bde0b140f686570881007600a801d176a005404e8003003a026c11c833104ee0cd45d7839c803b005411c809b003a029e5d3863f028201861f2822c803b02740018335002e2e8404d801504720274001833104ee075419a8017107e076c1ce800307ee0cc430b82ef0a8e0854053801f085a1f54152878b045610bc0c287ff0d5e0ad400e4015802e005431f845f113e039a028c331031a0e9c0938064802b005c0958051084e07643318069002a058c4b788ba802b005c028842703b20274001851d0662185c33180690256140404d801503fe0504199401580060bbc1f280f5150e29ec00a8a6080a3026c0018017028e08f409c812b028e027404d81d900a2072c00b80e307ca24ac3e28061056a0c640f882c9058e03d41044061847a000c19680af0331014611e800305de0cc416780af00a208ac21689f5161227145638061051d00de33586770cf200dc3374147802e051c11f814f8e521afc08a41478136000c00b81390256051c04d83e5008e007c08c414783ba000c475834b037a01a43ab412b8136027400180170256109c112822f03b2147428b823b05fe0cd40eb861702fa0f94180412b813604ac1128003047a005c1f281398196050435f81588257026c04e8003044a08bc0ee823b05fe23ac2d78267074e09dc1a584f100ca016413e4111844a08ec2f741058b02162460983270ae103f644b8286819b0b1414a822281530dcc0cc402987ca0892012c7a90441000e001802516c2021c12e83c901f900960148003004a00fc5ad80a8804b005c62d800316c200a437685270bd2016c0828099064a0c7c61983bb06de033431280230472165411e85870b1e077c2018024820b2d8404f8549011e008c094811a8053000c01480f9919e0174058c049015330cc04f402d835600b41b5402984ba0f245b08003005203e407e402980b209741e683c916c2000c07e8085005206ac05884e48053316c0018b6104ba0f2402c80fd064a0264293802904a618fc1de84330afe161c0f18027015100a662d800316c217a412e83c901fa0c9404c8527020a2e5434481c500521a54117410580062d8412e83c901ff043408d40fd813e258408d40f9864a316c2f4885902de009c11c85950b0e16642c78402805b15d414e802d0bf608ec12a40f78386065c0a3407393ba26a40828aea80530924014406384da09bc27c8bc8804b15dc1be87e915be24940e7400398b6000c04d8b6100c6015402d80410bd209740d88c41079618dc0bb84670b2a3184466814f004a225a031c01716c2026c001808718b602ac18a8063188201cc052899f019609742f4839507920f2c1e68b9301ee08740c7818d177e069c35381d9037211f418680be81ef187402e8487009a1d7440b407380c6000c043899f062e0e02031c00316c2026c62d80a511ba0502001c09d000500a62f4815f0aee1b640d48b4d169e152c58340218d5e007636280370da9000e0108b6100060c5c04d8c5b05de00740ea81db04ba17a41e483cb079a043401485470c7e16d411880a70ae216245e4842c805308e41288bb50afe160c1ce89770486037c039401d80422d8400183170136316c164818d003a0e2c31f825d0bd20f241e5827100c603dc02182c7112e08ac01440f7802e05cc0b6885904b22ba40fb87e905bd018e30181f8803b03dc62d8b61031a000c18b82c90042026c12e85e907920f2c13880f90086018c0a083e5083e011c115801c80c70b1c0ee8017070201740db8c5300d2067c031804701fe1c2207cc14502e6216412c804702aa09ec0a840f798b62d840c680210136076412e85e907920f2c086827501be010c073c2c70d9501ce149888b00e5037e0b9816d04b231e2031c76d00532d145a88bc513e900865b08003062e026c1778021066e2f242f0896d020616042c4859500da13ec35381a504562abc534806313ad008600183170136316c1778021005207640ea80e701be08a2073c23d016502c61f281fa8053008401481db0161037e2a3863f085a029a059c25907020f940a040b184ba0f24086857b05621e2a014c003062e026c62d801703ba06341d386030052159431f8619048e0d2c12e83cb0162)))) (q (q (ReplayFast.packedGroup 6 0x14ec38386fd0e0a081420b848904c20cca00ac00d010e0c5402c80150136003411c80c907510056006809b00b2021c18a8433010e0e544cf400d802e003400a823d011e0a3402a801d084e00b200ec23d03b207ba00ac00d0066000c00b8055005a109c00a803f17fe30cc5ad809f0a3a061c1984015801a016c00b802d084e226400e824f0cc601a400a808518660264486828d03be1fa44644015802a00741268026805b00dc006401d801a00b40428bff005a003404c805b003a000c02184e10049010e112823b04b100b600e802d001a138401bc00300b60092016c02d003a00340198003007e001408b403184e2083c1e7841e805b0074013c00d0006027c0468091004e008e02d8009004604a40348332804f016c486820e803b027400a800d0006016c00b801d107e00960ac806d04f900760068055000600cc002803f03ba007428e829f0011007600681dd00aa00fc01b84d5015a08a200ac00d0066000c04e809b000a010a006c01500c2007400a800d004a08f40fd81ef005605aa012c015003a09340068015003a000c00b80250a22024404f8085186600b4013803106422f24081896d0b2a0a9c6174031802e000c00a801d001a0094048809f010a30cc288802d004e00c444483610a4d00c60a282ef0f52025a013cc330102011c018887d004e05c2018c0910f76109c3d48030808f0c840b88bc90b2a009a018c2ef006205840238acf14122b244d28ac3159a2b445e38027147e0ff425484c50c1100c608282110aed009600b80250062014c035832709aa3144053805c80d7014c00e80150062003443e820a80a7005400687a9002e051400182ef012d00c601280150006005c04f808d00a600c421c806a8063027c0468003002e00c421b806b8432149c01c818080a7007400a809f16b6003400b816b02620282012c00d003a05ca006c025001a08f4057400d802a00741268015004a024404f851109ca1eec058801d00060bbc034805306422f244b6859509f21ea401389190b4a0032029c02501221eec03480150162005c02e802f11120dec293402f884e059a012c0b1002a0074012808f03f6027c1f2802f07e20b5403a402f83f60f941268052804b005400e824d0162005400e8003002e01ac01283f10166042401784d51172108c08d4025802e005405880a902fe109c012406b813e038404680b50662031c30b81fd00d6149c01c81c7030102d604680e107e22d5c05a84d5099e22e43298919006102d63038b9b00d502be05785e080a7005c029823d13ca149c01c8290816708fc01387c88163007407340a9802e18fc22f40a7858a2704138820c81431ea4213822b14ee27744d48acd017618ac0ca867e812f109c115809680eb04ec4d380f680a7109c11580f500a62a0c00881d280d71ea4029c427045603d4566402f884e046a00ec015002e0074017863f04a6014c22f811d0d62018431f81fb045208ec0df836b03dd014e035805900a501ae00a802f04a618fc0358229047605bc09881ee80d700540178253113d01460fd85d30f9100be00a8061005e014400e80150006005c035805c80e7138408d406b82ca040403e825516c6023415582c5044607bc14a803080a3007400a806103f600540178061003a014411c8b8900fa13842c1808d00cb27b40c9406181d202c2028c015000601842ca85870b3203ac466819118aa01443d4806d019d018600b805d005e007400a8003028209545b181ef011a018406682e280c3005c02e82c505fe01940838427180e0182032cc5509aa16bc17f85910a6e0192017c01501f2007401782390282005c295801509c201645b18b5b1712160c2bf808d04aa195400182c5044603341598375015201b418c8166805f0074017823d011e0504029402f803a000c00b805300b200bc5d0845f0266052416285690556043460382fb013204441814053802a03e2017c01d002a000c00b8059005e099c0c4852710fa0a7c01c814104aa2d8c5ad833110fe0bb447482c4805f00741018015002e0b1403180cb0f92301c5ad802f00a5018e00b842700b20ad435f805116c603f43b687fe80a31ea445b401d802a014431f8253003901863d486a90eda29da02bc4190535014602880e1002a015c05085e309c219540308213013e042c08d405780a2039407080150caa01840b78027013d014607280e1002a005c0288427013e015c21183eb07ca009c0b7822480af13bc1f28c550451014600a80510a4e135400e4051802a014401480170f8a0b14050866501c20f9411485630ab2113c22b81a103250146072801505de005c1f2822502de009c015800900be015c3b68072806f00dc0ee40158006005c00a809502e6005c0018015012a026c04e806b047207540ed883f0d0a01d45d38c2d0d620504028833100c603b408681c90ead01d600a801700060254035816f0426092c34281db03aa08e404d809d00ea032c03e81410d4e0ae430a804918a60e04139843105b60b741ce89a3060d01d600a801700060254035816f0d0a08e404e80e3005624ac004807102b501ae00b8003002a025404d809d00ea02d431f82290476029c03580b302820c641dd40b580ea005c0018015012a026c04e80a7019602d4114823b00d602cc0a086a704ee0c643f486a906fa2a8a05ac01709aa109c0ee823d0d52) (ReplayFast.packedGroup 6 0xc43e83ed0182044c0674003813a001c00180010a16002e019810e800f001c02580030016027400a81ee8017000c003800f0096005c213800b0c8a004c00c81ee8027003c00b84270c8a001c0e3800b0136032c1f280a30f91002e003804b001e000c0008017028a2ecc431803f011a01bc03380710c1a153c14c81ef084e2dc441f851d0a0222643f481e104be062a003c00f002e109c2958007002e1afc0098003001e00042a78089009a002a009c01b001e2fdc00b84270ba200042a78007013e0234048887f0026138401140138036027c07480128037003c00b8427000600e400380010a9e20fc35f801b009a00ec43f83328037153c005c3e30665001e000800f0a9e003c00b84270a56003c00580170006218c00381ef009a0f8c045400b802e02540078017084e147428f8517107e026c04e8bf7000622640e380390002218c06f8007003601542b982590c1e00ec01082290732002c31180928037005c02e816f009a00b200cc04b0f92017409b81350c6d005643282548027000c02e400f8002096c00180248017038c01881250796055a001c0030202016c0018017047e002c11c86bf105e08ec00781c7027a226c00d80010a9e06b41f4809d10a2089406b88ba801f002c0018017047e08e40a7400b8006005c0098427000a147408040058002153c0d68017038e109c02d81450476161c2ca823f0472149404e8095000a05bc00a800f0286006401a85d90c22095c00587c08027000c355800104b6027402d800301d6163c2cc80ef0b0e039411e85950472005c04a817302de31d446e81dd032215ac62883730039002e00b86a88007000400b800300b60164005854f084e00e427081ef007621fc1748037002600ac289851907da06cc05f824500720224004801f058e0bc405e86728057002c02c8017084e000c017401380d2004c202802b00fd00be0c48017007200ec27080010a9e0224322866312ee00ba01dc091004225b201bc00b000200dc00b84270a260fb40d98519017e00e4271800904d500de00b800b084e261402c800303de001c27080390002153c0c489ed17ee1744017c2e901120784014c7310ee60a2c3b1400b80b2000c000800b012200a2005c00300162f9c08d400b80b2002c0488c15020613d4010400b80b2000c000800b011e00a6044809e801701640008089000600a404f808d01c2000400b8011001614a45e58193184a01fc13482468017005c00580118a4e00bc00880570e26074457240298002096c00180590002022404f808f00b600a40a6816a805300040448029006e1a1429584de806f0004044809f011e08d4046800b0a522f2c4f682010212134c2b484ed05fa05bc12083d48017002c07f4029813e023c04680291712160c03240298a4e027c04787a903cd009e0f7812d0f91007e4e1855301e5002621380390a260fb428c89c30366173a001c00104b6000400b800900b6027404d81410006109c41f86450a3a00dc3e086cf07ca089401340038136050402c805b00120ad401481d503b600ec5da825107ca160c00f802712ee000a01dc1db03aa026c04e803b00221d5c5de840b045617bc44a403b8002005c02b803b13ae2a44559830b0d9d00ee00b805700da0f9400f81ba8053002402d809b0282027401483e5004e00ec322801f01ea046201dc0590002005c0ee80570076052c38982bf105606742cf403b81ea2c2201bc06907ca007a013c2c7059a0572004c001002e051402c809d013601f41f28009084e20fc01c851d0a02008414881e104be00ea004c017012a016c02c809b00fa0f94307809d000205bc08f802b001201c401b81db0d0a009c0f0879b0f2a1a0c3b4878b0706130c03b403780b2005c04a805b013601f40b7802b001201c4037885907ca027400082c9045200dc15f85b304da13ac2ad856b07ee07843ab873d025e17dc17c817b02f100de00b809500b6016404d807d07ca2164114816f0056002403882c90c1e02740e582b5000200dc01e855f0aaa0c3c3ab403d856a07840f9403787ca08a41648203013a005c04a81cb000200f42b58555006e07d417981c0806f0b2404e81cb000200dc00b80dd03ca2f8411b84830d5a02e201ec3f703c21cf40978207006f0a8c173402d801a068a013c0010d0a21ca010c0010c1e0d22009c017002500561f48b34801b11f40d9400b87920aea001c0210f15000600b8003001a021c00083530016010406d818f0156027c3ec80eb011a023c1c888cf058a00540138426802b00540c940278072071c027854509ae1464119400b801a021c000800b007a1522005c001001a021c320800d010e000404f808f06a602ac3ec8391002e0b1400a810900e6002a00ac4c705ed002e00680010fb20e4400b82c5010e0c545d08395013e023c04680eb01c2016410180ab06a6000c113805100c61afc084811b0072071c43f804f09ae130428c83ff04660acc29681830d921b140e6821a8003003404380b700060bbc00b809b002a051402080ab062a0874052884f0196007449088630fd2017c354800b13362744000836d00f5007600b809500b2050416282a1035a16640a2816f000a05d400782b300da235c09088c4802b00340438003002a00cc0028176802b026c0068003002e005462087c50a1601745e980cb0d4e01141ca845f0fd2)) (q (ReplayFast.packedGroup 3 0xa0409f4007800605dc004800700ba000c07480491812027a003c003002e003c05284270002027404d81d901a6035403e80cb0d4e314c00683e3024626140034009801e000c00080170072109c2a78059014a14ac0a0825516c607ec04d80d305d2198c00b8427001206240f089770051003e00181770006004404c8083001e0ea2008c01100261902008c003000201640088255036a030c06c401180060c5402c80130002005c00a80a5133e07ec5b180110ad61d2c07f401580b2004c04f808f004e064a009c00104b6009404d8003014a0502007cc530189001e07880788007000400b80070e522334007854f084e) (q (ReplayFast.packedGroup 2 0x58c39480fb00d2000c07280d506ee072c077823d0b2a00040ee8433072615ac30c82830a9e1f02002c00701d6233404f823d0472000400b81dd000a302c28e81ad00120c2c142886e80131ca411f82390e7a0452002c00701d6027c11e823903ba14040a288cd01de000400b818d0a9e00e400281ad01a2) (ReplayFast.packedGroup 1 0x38001013a0402000c00701ca000c00080050016034a002c0070002002c00380eb0472001428582b5013e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19926 : (runProg 6 (evenMask 217) (s19926,get4 s19926 0) p19926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h68 h72 h76 h82 h88 h90 h102 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5226 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have good : Claims4 f s19926 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5805 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1499,(R Z7309 u88 88),Z1499,Z1499⟩,(R u113 Z2622 113),Z3615⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z6248,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u36 Z1829 36),(R Z7518 u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2871,(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z926 20),Z6482,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2146,Z7716,Z2146,Z2146⟩,Z3071,(R (R Z5384 u38 38) u102 102)⟩,⟨⟨(R Z1177 u88 88),Z6712,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2355,(R u127 Z3249 127),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5845,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1542,Z7385,Z1542,Z1542⟩,(R Z2695 u84 84),Z3697⟩,⟨⟨(R u15 Z621 15),Z6312,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1977,(R (R Z7547 u88 88) u108 108),Z1977,Z1977⟩,(R Z2910 u88 88),(R (R Z5162 u38 38) u102 102)⟩,⟨⟨Z1025,Z6554,Z1025,Z1025⟩,⟨Z2172,(R Z7754 u108 108),Z2172,Z2172⟩,(R Z3118 u108 108),Z5412⟩,⟨⟨Z1274,(R Z6956 u88 88),Z1274,Z1274⟩,Z2401,(R u63 Z3268 63),(R (R Z5577 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z6084 u108 108),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1606,Z7432,Z1606,Z1606⟩,Z2750,Z3823⟩,⟨⟨Z691,(R Z6366 u88 88),Z691,Z691⟩,⟨(R u72 Z2066 72),(R Z7565 u88 88),(R u72 Z2066 72),(R u72 Z2066 72)⟩,Z2965,Z5325⟩,⟨⟨(R Z1074 u81 81),Z6600,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2230,(R Z7824 u108 108),Z2230,Z2230⟩,(R u127 Z3165 127),Z5460⟩,⟨⟨Z1382,(R Z7017 u108 108),Z1382,Z1382⟩,(R (R Z2505 u80 80) u108 108),(R u127 Z3300 127),(R (R Z5717 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z6142,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1765,(R Z7490 u88 88),Z1765,Z1765⟩,(R Z2804 u102 102),Z3874⟩,⟨⟨(R u79 Z747 79),Z6416,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2121,(R Z7673 u108 108),Z2121,Z2121⟩,(R Z3015 u90 90),Z5348⟩,⟨⟨(R u18 Z1095 18),Z6660,(R u18 Z1095 18),(R u18 Z1095 18)⟩,Z2300,Z3217,(R (R Z5510 u26 26) u90 90)⟩,⟨⟨Z1452,Z7124,Z1452,Z1452⟩,(R u49 Z2547 49),Z3460,(R (R Z5789 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R Z5809 u38 38) u102 102),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1504,Z7332,Z1504,Z1504⟩,(R u113 Z2633 113),Z3632⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z6260,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u36 (R Z1843 u4 4) 36),(R Z7522 u88 88),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,Z2884,(R (R Z5112 u26 26) u90 90)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z6504,(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨Z2150,(R Z7724 u108 108),Z2150,Z2150⟩,Z3091,(R (R Z5388 u38 38) u102 102)⟩,⟨⟨Z1184,Z6935,Z1184,Z1184⟩,Z2364,(R u127 Z3253 127),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5922,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1549 u90 90),Z7392,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R (R Z2699 u84 84) u100 100),Z3756⟩,⟨⟨(R u79 Z647 79),(R Z6330 u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2009,(R Z7551 u88 88),Z2009,Z2009⟩,(R u49 Z2921 49),Z5173⟩,⟨⟨(R Z1048 u17 17),Z6564,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2182,(R Z7759 u108 108),Z2182,Z2182⟩,(R Z3122 u108 108),(R (R Z5418 u26 26) u90 90)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),Z6979,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u127 (R u79 Z2437 79) 127),(R u63 Z3272 63),(R (R Z5599 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z6094,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1631,Z7441,Z1631,Z1631⟩,(R Z2778 u38 38),Z3830⟩,⟨⟨Z707,(R Z6374 u88 88),Z707,Z707⟩,⟨Z2084,Z7633,Z2084,Z2084⟩,(R Z2990 u26 26),(R (R Z5329 u26 26) u90 90)⟩,⟨⟨Z1078,(R Z6612 u108 108),Z1078,Z1078⟩,⟨Z2241,(R Z7836 u108 108),Z2241,Z2241⟩,Z3194,(R (R Z5477 u38 38) u102 102)⟩,⟨⟨Z1393,Z7031,Z1393,Z1393⟩,(R u113 Z2525 113),Z3322,(R (R Z5722 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z6152 u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1808,(R Z7498 u88 88),Z1808,Z1808⟩,(R u63 Z2826 63),Z3886⟩,⟨⟨(R u79 Z751 79),(R Z6430 u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2133 u97 97),(R Z7681 u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u63 Z3025 63),Z5356⟩,⟨⟨Z1122,(R Z6674 u108 108),Z1122,Z1122⟩,Z2330,Z3221,(R (R Z5525 u26 26) u90 90)⟩,⟨⟨Z1478,Z7135,Z1478,Z1478⟩,(R u49 (R u18 Z2551 18) 49),Z3495,(R (R Z5793 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z5813 u38 38) u102 102),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1516,(R Z7338 u108 108),Z1516,Z1516⟩,Z2645,Z3641⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6280,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7528 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z2896,(R (R Z5139 u38 38) u102 102)⟩,⟨⟨(R u20 (R u18 Z971 18) 20),Z6526,(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨Z2154,Z7729,Z2154,Z2154⟩,Z3097,Z5396⟩,⟨⟨(R u20 Z1195 20),(R Z6941 u108 108),(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2387,(R u127 Z3257 127),(R (R Z5562 u26 26) u90 90)⟩⟩,⟨⟨⟨Z244,Z6050,Z244,Z244⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7401 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2719 49),Z3761⟩,⟨⟨(R u79 Z658 79),Z6342,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2028,(R (R Z7557 u88 88) u108 108),Z2028,Z2028⟩,(R u113 Z2946 113),Z5314⟩,⟨⟨Z1057,Z6576,Z1057,Z1057⟩,⟨(R Z2186 u108 108),Z7765,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 Z3128 63),(R (R Z5424 u26 26) u90 90)⟩,⟨⟨Z1343,(R Z6987 u108 108),Z1343,Z1343⟩,Z2454,(R u127 Z3292 127),(R (R Z5621 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z6114 u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7456 u108 108),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2790,Z3848⟩,⟨⟨Z717,(R Z6388 u88 88),Z717,Z717⟩,⟨(R Z2105 u33 33),Z7642,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z2997,(R (R Z5334 u26 26) u90 90)⟩,⟨⟨Z1085,Z6628,Z1085,Z1085⟩,⟨(R u36 Z2247 36),(R Z7847 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3208,Z5486⟩,⟨⟨(R u20 Z1403 20),(R Z7088 u88 88),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2531 113),Z3372,Z5732⟩⟩,⟨⟨⟨(R u65 Z447 65),Z6160,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z7504 u88 88),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R u127 Z2841 127),(R (R Z5079 u38 38) u102 102)⟩,⟨⟨(R u79 Z755 79),Z6442,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2137,Z7694,Z2137,Z2137⟩,(R u127 Z3050 127),Z5365⟩,⟨⟨(R Z1127 u82 82),(R Z6684 u108 108),(R Z1127 u82 82),(R Z1127 u82 82)⟩,Z2344,Z3225,(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1482,Z7161,Z1482,Z1482⟩,(R u113 Z2572 113),Z3553,(R (R Z5797 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z194,Z5824,Z194,Z194⟩,⟨Z1535,Z7359,Z1535,Z1535⟩,(R u36 (R u20 Z2667 20) 36),Z3666⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z6292,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7534 u88 88) u108 108),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z2906,(R (R Z5158 u38 38) u102 102)⟩,⟨⟨(R u20 (R u18 Z983 18) 20),Z6546,(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨Z2168,(R Z7736 u108 108),Z2168,Z2168⟩,Z3108,Z5401⟩,⟨⟨Z1248,(R Z6949 u88 88),Z1248,Z1248⟩,(R Z2396 u102 102),(R u127 Z3261 127),(R (R Z5569 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6068,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7407 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2733 113),Z3773⟩,⟨⟨Z684,(R Z6356 u88 88),Z684,Z684⟩,⟨(R u36 Z2036 36),(R Z7561 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u113 Z2955 113),Z5320⟩,⟨⟨Z1069,Z6588,Z1069,Z1069⟩,⟨Z2191,Z7779,Z2191,Z2191⟩,(R u127 Z3154 127),(R (R Z5455 u38 38) u102 102)⟩,⟨⟨Z1371,(R Z6996 u108 108),Z1371,Z1371⟩,Z2479,(R u127 Z3296 127),Z5659⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z6130,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z7472,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,(R Z2800 u102 102),Z3861⟩,⟨⟨(R Z721 u80 80),(R Z6398 u88 88),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z2112,(R Z7655 u108 108),Z2112,Z2112⟩,Z3008,(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R u18 Z1089 18),Z6650,(R u18 Z1089 18),(R u18 Z1089 18)⟩,Z2254,Z3212,Z5503⟩,⟨⟨(R u76 Z1430 76),(R Z7094 u88 88),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u49 Z2542 49),Z3380,Z5741⟩⟩,⟨⟨⟨Z455,Z6168,Z455,Z455⟩,⟨(R u36 Z1821 36),(R Z7511 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z2850 127),Z5086⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u26 26),Z6456,(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨Z2141,Z7703,Z2141,Z2141⟩,(R u127 Z3061 127),Z5370⟩,⟨⟨Z1167,Z6696,Z1167,Z1167⟩,Z2349,Z3229,(R (R Z5538 u26 26) u90 90)⟩,⟨⟨Z1494,(R Z7166 u108 108),Z1494,Z1494⟩,Z2594,Z3578,(R (R Z5801 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5806 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1500,(R Z7313 u88 88),Z1500,Z1500⟩,(R u113 Z2623 113),Z3618⟩,⟨⟨(R u76 Z486 76),Z6252,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u36 Z1830 36),(R Z7519 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2872,(R (R Z5108 u26 26) u90 90)⟩,⟨⟨Z934,Z6492,Z934,Z934⟩,⟨Z2147,Z7717,Z2147,Z2147⟩,Z3085,(R (R Z5385 u38 38) u102 102)⟩,⟨⟨(R Z1179 u88 88),(R Z6887 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2358,(R u127 Z3250 127),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1546,(R Z7388 u108 108),Z1546,Z1546⟩,(R (R Z2696 u84 84) u100 100),Z3703⟩,⟨⟨(R u15 Z622 15),Z6316,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1978,(R Z7548 u88 88),Z1978,Z1978⟩,(R Z2911 u88 88),(R (R Z5163 u38 38) u102 102)⟩,⟨⟨Z1031,Z6556,Z1031,Z1031⟩,⟨Z2179,Z7755,Z2179,Z2179⟩,Z3119,Z5413⟩,⟨⟨Z1277,(R Z6957 u88 88),Z1277,Z1277⟩,(R u63 (R u15 Z2411 15) 63),(R u63 Z3269 63),(R (R Z5581 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z6086,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1628,Z7434,Z1628,Z1628⟩,Z2753,Z3826⟩,⟨⟨Z703,(R Z6368 u88 88),Z703,Z703⟩,⟨(R u72 Z2076 72),Z7567,(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z2977,Z5326⟩,⟨⟨(R Z1075 u81 81),Z6604,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2237 u108 108),Z7828,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3166 127),Z5461⟩,⟨⟨Z1388,Z7020,Z1388,Z1388⟩,(R u49 Z2515 49),Z3316,(R (R Z5718 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z6144,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u36 Z1770 36),(R Z7491 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2805 u102 102),Z3875⟩,⟨⟨(R u79 Z748 79),Z6422,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2128,(R Z7678 u108 108),Z2128,Z2128⟩,(R Z3016 u90 90),Z5350⟩,⟨⟨Z1110,Z6664,Z1110,Z1110⟩,Z2326,Z3218,(R (R Z5514 u26 26) u90 90)⟩,⟨⟨Z1456,Z7131,Z1456,Z1456⟩,(R u49 (R u18 Z2548 18) 49),Z3488,(R (R Z5790 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5810 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1508,Z7333,Z1508,Z1508⟩,(R u113 Z2634 113),Z3635⟩,⟨⟨(R u15 Z531 15),Z6272,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1885,(R Z7524 u88 88),Z1885,Z1885⟩,Z2886,(R (R Z5114 u26 26) u90 90)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z6512,(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z2151,(R Z7725 u108 108),Z2151,Z2151⟩,Z3094,(R (R Z5389 u38 38) u102 102)⟩,⟨⟨(R u20 Z1187 20),Z6936,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2380,(R u127 Z3254 127),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6030,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1550,Z7396,Z1550,Z1550⟩,Z2700,Z3758⟩,⟨⟨(R u79 Z648 79),(R Z6332 u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2024,(R (R Z7552 u88 88) u108 108),Z2024,Z2024⟩,(R u49 Z2932 49),Z5176⟩,⟨⟨Z1051,Z6566,Z1051,Z1051⟩,⟨(R Z2183 u108 108),(R Z7760 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3123 u108 108),(R (R Z5419 u26 26) u90 90)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z6980,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u127 (R u79 Z2443 79) 127),(R u63 Z3273 63),Z5602⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z6098,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1645,Z7442,Z1645,Z1645⟩,Z2781,Z3832⟩,⟨⟨Z714,(R Z6380 u88 88),Z714,Z714⟩,⟨Z2095,(R Z7638 u108 108),Z2095,Z2095⟩,(R Z2991 u26 26),(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u18 Z1081 18),Z6616,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2243,(R Z7843 u108 108),Z2243,Z2243⟩,Z3195,(R (R Z5478 u38 38) u102 102)⟩,⟨⟨Z1394,Z7034,Z1394,Z1394⟩,(R u113 Z2526 113),Z3324,(R (R Z5723 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z6154,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7501 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u127 Z2834 127),Z5073⟩,⟨⟨(R u79 Z752 79),Z6434,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2134 u97 97),Z7685,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u63 Z3037 63),Z5359⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R Z6676 u108 108),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2339,Z3222,(R (R Z5528 u26 26) u90 90)⟩,⟨⟨Z1479,Z7136,Z1479,Z1479⟩,(R u113 Z2568 113),Z3496,(R (R Z5794 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5814 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1528,Z7340,Z1528,Z1528⟩,Z2647,Z3654⟩,⟨⟨(R u79 Z550 79),Z6282,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1911,(R Z7529 u88 88),Z1911,Z1911⟩,Z2897,Z5144⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z6530,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2155,Z7730,Z2155,Z2155⟩,Z3099,Z5397⟩,⟨⟨Z1197,Z6944,Z1197,Z1197⟩,Z2390,(R u127 Z3258 127),(R (R Z5566 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z6058,Z247,Z247⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7402 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2727 113),Z3762⟩,⟨⟨(R u79 Z659 79),Z6346,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2029,(R (R Z7558 u88 88) u108 108),Z2029,Z2029⟩,(R u113 Z2947 113),Z5316⟩,⟨⟨Z1059,Z6580,Z1059,Z1059⟩,⟨Z2187,Z7767,Z2187,Z2187⟩,(R u127 Z3151 127),(R (R Z5427 u26 26) u90 90)⟩,⟨⟨Z1363,Z6989,Z1363,Z1363⟩,Z2465,(R u127 Z3293 127),(R (R Z5623 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z6116 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7469 u108 108),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2792,Z3854⟩,⟨⟨(R Z718 u80 80),(R Z6390 u88 88),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z2107 u33 33),Z7643,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3002,(R (R Z5335 u26 26) u90 90)⟩,⟨⟨Z1086,Z6632,Z1086,Z1086⟩,⟨Z2248,Z7850,Z2248,Z2248⟩,Z3209,Z5490⟩,⟨⟨(R u20 Z1412 20),(R (R Z7090 u88 88) u108 108),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u113 Z2534 113),Z3375,Z5734⟩⟩,⟨⟨⟨(R u65 Z449 65),Z6162,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7505 u88 88),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u127 Z2846 127),Z5081⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z6444,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z2138,Z7695,Z2138,Z2138⟩,(R u127 Z3051 127),Z5366⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R Z6686 u108 108),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,Z2345,Z3226,(R (R Z5535 u26 26) u90 90)⟩,⟨⟨Z1483,Z7162,Z1483,Z1483⟩,(R u113 Z2573 113),Z3560,(R (R Z5798 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z5825,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1536,Z7367,Z1536,Z1536⟩,Z2678,Z3680⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z6294 u88 88),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7536 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z2907 u88 88),(R (R Z5159 u38 38) u102 102)⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z6548,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2169,Z7738,Z2169,Z2169⟩,Z3110,Z5404⟩,⟨⟨(R (R Z1259 u17 17) u26 26),(R Z6952 u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,Z2397,(R u127 Z3263 127),(R (R Z5571 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u38 38),Z6070,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7408 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2739 113),Z3774⟩,⟨⟨Z688,(R Z6358 u88 88),Z688,Z688⟩,⟨Z2038,(R Z7562 u88 88),Z2038,Z2038⟩,(R u113 Z2956 113),Z5321⟩,⟨⟨(R Z1070 u81 81),Z6590,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2203,(R Z7787 u108 108),Z2203,Z2203⟩,(R u127 Z3162 127),Z5456⟩,⟨⟨Z1375,Z6998,Z1375,Z1375⟩,(R (R Z2502 u80 80) u108 108),(R u127 Z3297 127),Z5661⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z6132,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102),(R Z7480 u108 108),(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102),(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102)⟩,Z2801,Z3864⟩,⟨⟨(R Z723 u80 80),Z6406,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z2113,Z7657,Z2113,Z2113⟩,Z3012,Z5341⟩,⟨⟨Z1092,Z6652,Z1092,Z1092⟩,(R u36 Z2256 36),Z3213,Z5504⟩,⟨⟨(R u76 Z1439 76),(R Z7113 u108 108),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u49 Z2544 49),Z3412,Z5742⟩⟩,⟨⟨⟨(R Z481 u12 12),(R Z6238 u88 88),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u36 Z1823 36),(R Z7512 u88 88),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u127 Z2852 127),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨Z917,Z6458,Z917,Z917⟩,⟨Z2143,Z7709,Z2143,Z2143⟩,(R u127 Z3062 127),Z5371⟩,⟨⟨Z1168,Z6700,Z1168,Z1168⟩,Z2351,(R u63 Z3233 63),(R (R Z5539 u26 26) u90 90)⟩,⟨⟨Z1495,Z7167,Z1495,Z1495⟩,(R u49 Z2597 49),Z3579,(R (R Z5802 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5807 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1502,(R (R Z7315 u88 88) u108 108),Z1502,Z1502⟩,(R u113 Z2624 113),Z3619⟩,⟨⟨(R u76 Z489 76),Z6254,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u36 Z1832 36),(R Z7520 u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2880,(R (R Z5110 u26 26) u90 90)⟩,⟨⟨Z935,Z6496,Z935,Z935⟩,⟨Z2148,(R Z7718 u108 108),Z2148,Z2148⟩,Z3086,(R (R Z5386 u38 38) u102 102)⟩,⟨⟨(R Z1180 u88 88),Z6930,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2360,(R u127 Z3251 127),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5852,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1547 u90 90),(R Z7389 u108 108),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R Z2697 u84 84) u100 100),Z3719⟩,⟨⟨(R u79 Z645 79),Z6320,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2002,(R Z7549 u88 88),Z2002,Z2002⟩,Z2912,(R (R Z5164 u38 38) u102 102)⟩,⟨⟨Z1032,Z6558,Z1032,Z1032⟩,⟨Z2180,Z7757,Z2180,Z2180⟩,(R Z3120 u108 108),Z5414⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z6971,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u63 (R u15 Z2420 15) 63),(R u63 Z3270 63),(R (R Z5583 u26 26) u90 90)⟩⟩,⟨⟨⟨Z300,Z6088,Z300,Z300⟩,⟨Z1629,Z7437,Z1629,Z1629⟩,Z2768,Z3828⟩,⟨⟨Z704,(R Z6370 u88 88),Z704,Z704⟩,⟨(R (R Z2077 u100 100) u102 102),Z7584,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z2986,(R (R Z5327 u26 26) u90 90)⟩,⟨⟨Z1076,Z6608,Z1076,Z1076⟩,⟨(R Z2238 u108 108),(R Z7834 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3175,Z5462⟩,⟨⟨Z1390,(R Z7028 u108 108),Z1390,Z1390⟩,(R u49 Z2518 49),Z3317,(R (R Z5719 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z6148,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1782,(R Z7494 u88 88),Z1782,Z1782⟩,Z2806,Z3880⟩,⟨⟨(R u79 Z749 79),Z6426,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2130 u97 97),(R Z7679 u108 108),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3017 u90 90),Z5351⟩,⟨⟨Z1111,Z6668,Z1111,Z1111⟩,Z2327,Z3219,(R (R Z5520 u26 26) u90 90)⟩,⟨⟨Z1465,(R Z7132 u108 108),Z1465,Z1465⟩,(R u49 Z2549 49),Z3491,(R (R Z5791 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z5811 u38 38) u102 102),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1510,Z7334,Z1510,Z1510⟩,(R u113 Z2635 113),Z3637⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z6274 u108 108),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1886,(R (R Z7526 u88 88) u108 108),Z1886,Z1886⟩,Z2888,(R (R Z5129 u38 38) u102 102)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z6516 u108 108),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z2152,(R Z7726 u108 108),Z2152,Z2152⟩,Z3095,Z5393⟩,⟨⟨(R u20 Z1189 20),Z6937,(R u20 Z1189 20),(R u20 Z1189 20)⟩,Z2381,(R u127 Z3255 127),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6042,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1551 u90 90),(R Z7399 u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u49 Z2706 49),Z3759⟩,⟨⟨(R u79 Z656 79),Z6334,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2025,(R Z7553 u88 88),Z2025,Z2025⟩,(R u113 Z2940 113),Z5184⟩,⟨⟨Z1052,Z6568,Z1052,Z1052⟩,⟨(R Z2184 u108 108),(R Z7761 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3124,(R (R Z5420 u26 26) u90 90)⟩,⟨⟨(R Z1287 u81 81),Z6982,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u127 (R u79 Z2446 79) 127),(R u63 Z3274 63),Z5607⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z6106,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7446,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2783,Z3842⟩,⟨⟨Z715,(R (R Z6382 u88 88) u108 108),Z715,Z715⟩,⟨Z2096,Z7640,Z2096,Z2096⟩,Z2992,(R (R Z5332 u26 26) u90 90)⟩,⟨⟨(R u18 Z1082 18),Z6620,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u36 Z2244 36),(R Z7844 u108 108),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3200,(R (R Z5479 u38 38) u102 102)⟩,⟨⟨(R u20 Z1399 20),(R Z7084 u88 88),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u113 Z2527 113),Z3325,(R (R Z5724 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z6156,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R Z7502 u88 88),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,(R u127 Z2837 127),(R (R Z5074 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),Z6436,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2135 u97 97),Z7688,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3045 127),Z5361⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z6680 u108 108),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2342,Z3223,(R (R Z5529 u26 26) u90 90)⟩,⟨⟨Z1480,(R Z7158 u108 108),Z1480,Z1480⟩,(R u113 Z2569 113),Z3517,(R (R Z5795 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5815 u38 38) u102 102),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1530,Z7349,Z1530,Z1530⟩,(R u20 Z2665 20),Z3656⟩,⟨⟨(R u79 Z551 79),Z6284,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1912,(R Z7530 u88 88),Z1912,Z1912⟩,Z2899,Z5146⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z6536,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2156,Z7731,Z2156,Z2156⟩,Z3101,Z5399⟩,⟨⟨(R u20 Z1200 20),(R Z6947 u88 88),(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2393,(R u127 Z3259 127),(R (R Z5567 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6062,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7404 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2731 113),Z3763⟩,⟨⟨Z669,(R Z6350 u88 88),Z669,Z669⟩,⟨Z2030,(R (R Z7559 u88 88) u108 108),Z2030,Z2030⟩,(R u113 Z2952 113),(R (R Z5318 u38 38) u102 102)⟩,⟨⟨Z1063,(R Z6584 u108 108),Z1063,Z1063⟩,⟨(R Z2188 u108 108),Z7768,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3152 127),Z5436⟩,⟨⟨Z1366,Z6990,Z1366,Z1366⟩,Z2477,(R u127 Z3294 127),Z5634⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z6118,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1712,Z7470,Z1712,Z1712⟩,Z2794,Z3858⟩,⟨⟨(R Z719 u80 80),(R Z6392 u88 88),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z2108 u33 33),(R Z7647 u108 108),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3003,(R (R Z5336 u26 26) u90 90)⟩,⟨⟨(R u18 Z1087 18),(R Z6636 u108 108),(R u18 Z1087 18),(R u18 Z1087 18)⟩,(R u36 Z2250 36),Z3210,Z5491⟩,⟨⟨(R u76 Z1426 76),(R Z7091 u88 88),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3376,Z5735⟩⟩,⟨⟨⟨(R u65 Z450 65),Z6164,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u36 Z1819 36),(R (R Z7507 u88 88) u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u127 Z2847 127),Z5083⟩,⟨⟨(R u15 Z762 15),Z6446,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2139,(R Z7700 u108 108),Z2139,Z2139⟩,(R u127 Z3056 127),Z5367⟩,⟨⟨Z1130,(R Z6688 u108 108),Z1130,Z1130⟩,Z2347,Z3227,(R (R Z5536 u26 26) u90 90)⟩,⟨⟨Z1490,(R Z7164 u108 108),Z1490,Z1490⟩,(R u113 Z2575 113),Z3572,(R (R Z5799 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5833,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1540,(R Z7378 u108 108),Z1540,Z1540⟩,Z2684,Z3683⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z6298,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7537 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R Z2908 u88 88),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R u20 Z988 20),(R Z6550 u108 108),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2170,(R Z7749 u108 108),Z2170,Z2170⟩,Z3112,Z5406⟩,⟨⟨(R (R Z1260 u17 17) u26 26),(R (R Z6954 u88 88) u108 108),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R Z2398 u102 102),(R u63 Z3265 63),(R (R Z5573 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z275 72),Z6078,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7409 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2744 113),Z3810⟩,⟨⟨Z689,(R Z6362 u88 88),Z689,Z689⟩,⟨(R u36 Z2047 36),(R Z7563 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u113 Z2958 113),Z5323⟩,⟨⟨(R Z1071 u81 81),Z6592,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2214,(R Z7788 u108 108),Z2214,Z2214⟩,(R u127 Z3163 127),Z5457⟩,⟨⟨Z1376,(R Z7004 u108 108),Z1376,Z1376⟩,(R (R Z2503 u80 80) u108 108),(R u127 Z3298 127),(R (R Z5672 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z6136,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102),(R Z7481 u108 108),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102)⟩,(R Z2802 u102 102),Z3866⟩,⟨⟨(R u15 Z727 15),Z6410,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2116,(R Z7662 u108 108),Z2116,Z2116⟩,(R Z3013 u90 90),(R (R Z5343 u38 38) u102 102)⟩,⟨⟨(R u18 Z1093 18),(R Z6656 u108 108),(R u18 Z1093 18),(R u18 Z1093 18)⟩,(R u36 Z2259 36),Z3214,Z5506⟩,⟨⟨(R (R Z1442 u84 84) u90 90),Z7115,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u49 (R u18 Z2545 18) 49),Z3417,Z5749⟩⟩,⟨⟨⟨(R (R Z483 u12 12) u26 26),Z6242,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u36 Z1824 36),(R Z7513 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2855,(R (R Z5103 u26 26) u90 90)⟩,⟨⟨(R u20 Z922 20),Z6460,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2144,(R Z7713 u108 108),Z2144,Z2144⟩,(R u127 Z3063 127),(R (R Z5382 u38 38) u102 102)⟩,⟨⟨Z1171,Z6704,Z1171,Z1171⟩,Z2352,(R u63 Z3247 63),(R (R Z5541 u26 26) u90 90)⟩,⟨⟨Z1496,Z7305,Z1496,Z1496⟩,(R u49 Z2598 49),Z3589,(R (R Z5803 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5808 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1503,(R Z7317 u88 88),Z1503,Z1503⟩,(R u113 Z2632 113),Z3620⟩,⟨⟨(R u76 Z498 76),Z6256,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u36 Z1835 36),(R Z7521 u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2883,(R (R Z5111 u26 26) u90 90)⟩,⟨⟨Z961,Z6500,Z961,Z961⟩,⟨Z2149,(R Z7723 u108 108),Z2149,Z2149⟩,Z3087,(R (R Z5387 u38 38) u102 102)⟩,⟨⟨(R u20 Z1183 20),(R Z6932 u88 88),(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2361,(R u127 Z3252 127),(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5857,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1548 u90 90),(R Z7391 u108 108),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R (R Z2698 u84 84) u100 100),Z3722⟩,⟨⟨(R u79 Z646 79),Z6326,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2007,(R Z7550 u88 88),Z2007,Z2007⟩,(R u49 Z2920 49),Z5170⟩,⟨⟨Z1038,Z6560,Z1038,Z1038⟩,⟨Z2181,Z7758,Z2181,Z2181⟩,(R Z3121 u108 108),Z5415⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R Z6977 u108 108),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u63 (R u15 Z2421 15) 63),(R u63 Z3271 63),Z5591⟩⟩,⟨⟨⟨(R u15 Z320 15),Z6092,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1630,(R Z7439 u108 108),Z1630,Z1630⟩,(R Z2776 u38 38),Z3829⟩,⟨⟨Z705,(R Z6372 u88 88),Z705,Z705⟩,⟨Z2083,(R Z7624 u108 108),Z2083,Z2083⟩,(R Z2989 u26 26),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R u18 Z1077 18),(R Z6610 u108 108),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R Z2240 u108 108),(R Z7835 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3177,Z5463⟩,⟨⟨Z1392,(R Z7029 u108 108),Z1392,Z1392⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3318,(R (R Z5721 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z6150 u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1783,(R Z7497 u88 88),Z1783,Z1783⟩,(R u63 Z2814 63),Z3881⟩,⟨⟨(R u79 Z750 79),Z6428,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2131 u97 97),(R Z7680 u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3018,(R (R Z5354 u38 38) u102 102)⟩,⟨⟨Z1112,Z6672,Z1112,Z1112⟩,Z2328,Z3220,(R (R Z5521 u26 26) u90 90)⟩,⟨⟨Z1471,Z7133,Z1471,Z1471⟩,(R u49 (R u18 Z2550 18) 49),Z3493,(R (R Z5792 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5812 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1514,Z7336,Z1514,Z1514⟩,(R u113 Z2636 113),Z3639⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6276 u108 108),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7527 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2891,Z5136⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z6520,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z2153,Z7727,Z2153,Z2153⟩,Z3096,Z5395⟩,⟨⟨(R u20 Z1193 20),Z6939,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2386,(R u127 Z3256 127),(R (R Z5560 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6046 u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1552 u90 90),(R Z7400 u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u49 Z2707 49),Z3760⟩,⟨⟨(R u79 Z657 79),Z6336,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2027,(R Z7554 u88 88),Z2027,Z2027⟩,(R u113 Z2943 113),(R (R Z5313 u26 26) u90 90)⟩,⟨⟨Z1053,Z6572,Z1053,Z1053⟩,⟨(R Z2185 u108 108),(R Z7762 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u63 Z3127 63),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1341,Z6983,Z1341,Z1341⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3291 127),(R (R Z5617 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z6110,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1655 u80 80),Z7454,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2788,Z3847⟩,⟨⟨Z716,(R (R Z6384 u88 88) u108 108),Z716,Z716⟩,⟨(R Z2104 u33 33),Z7641,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z2994,(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R u18 Z1083 18),Z6624,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2245,(R Z7845 u108 108),Z2245,Z2245⟩,Z3201,Z5485⟩,⟨⟨Z1401,(R Z7085 u88 88),Z1401,Z1401⟩,(R u113 Z2530 113),Z3326,Z5731⟩⟩,⟨⟨⟨(R u65 Z446 65),Z6158,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R Z7503 u88 88),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,(R u127 Z2840 127),Z5075⟩,⟨⟨(R u79 Z754 79),Z6440,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2136,(R Z7692 u108 108),Z2136,Z2136⟩,(R u127 Z3049 127),(R (R Z5364 u38 38) u102 102)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z6682 u108 108),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,Z2343,Z3224,(R (R Z5531 u26 26) u90 90)⟩,⟨⟨Z1481,Z7159,Z1481,Z1481⟩,(R u113 Z2570 113),Z3536,(R (R Z5796 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z5816 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1534,Z7350,Z1534,Z1534⟩,(R u36 (R u20 Z2666 20) 36),Z3661⟩,⟨⟨(R u79 Z557 79),Z6290,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7532 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2902,(R (R Z5157 u38 38) u102 102)⟩,⟨⟨(R u20 (R u18 Z981 18) 20),Z6540,(R u20 (R u18 Z981 18) 20),(R u20 (R u18 Z981 18) 20)⟩,⟨Z2167,Z7734,Z2167,Z2167⟩,Z3106,Z5400⟩,⟨⟨Z1235,(R Z6948 u88 88),Z1235,Z1235⟩,(R Z2395 u102 102),(R u127 Z3260 127),(R (R Z5568 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6064,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7406 u88 88) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2732 113),Z3765⟩,⟨⟨Z671,(R Z6354 u88 88),Z671,Z671⟩,⟨(R u36 Z2035 36),(R (R Z7560 u88 88) u108 108),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u113 Z2953 113),Z5319⟩,⟨⟨Z1065,Z6586,Z1065,Z1065⟩,⟨Z2189,(R Z7777 u108 108),Z2189,Z2189⟩,(R u127 Z3153 127),Z5447⟩,⟨⟨Z1369,Z6992,Z1369,Z1369⟩,Z2478,(R u127 Z3295 127),Z5645⟩⟩,⟨⟨⟨(R u72 Z383 72),Z6126,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1737 u33 33) u38 38),Z7471,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,Z2797,Z3860⟩,⟨⟨(R Z720 u80 80),(R Z6394 u88 88),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z2110,Z7649,Z2110,Z2110⟩,Z3005,(R (R Z5337 u26 26) u90 90)⟩,⟨⟨(R u18 Z1088 18),Z6644,(R u18 Z1088 18),(R u18 Z1088 18)⟩,(R u36 Z2253 36),Z3211,Z5495⟩,⟨⟨Z1427,(R Z7092 u88 88),Z1427,Z1427⟩,Z2541,Z3378,Z5736⟩⟩,⟨⟨⟨(R u65 Z452 65),Z6166,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 Z1820 36),(R Z7509 u88 88),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u127 Z2849 127),Z5084⟩,⟨⟨(R u15 Z768 15),Z6450,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2140,Z7702,Z2140,Z2140⟩,(R u127 Z3057 127),Z5369⟩,⟨⟨Z1155,Z6692,Z1155,Z1155⟩,Z2348,Z3228,(R (R Z5537 u26 26) u90 90)⟩,⟨⟨Z1492,(R Z7165 u108 108),Z1492,Z1492⟩,(R Z2593 u82 82),Z3575,(R (R Z5800 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5841,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1541,Z7380,Z1541,Z1541⟩,(R Z2694 u100 100),Z3686⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z6310,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R Z1923 u97 97),(R Z7546 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2909 u88 88),(R (R Z5161 u38 38) u102 102)⟩,⟨⟨Z1023,(R Z6552 u108 108),Z1023,Z1023⟩,⟨Z2171,Z7751,Z2171,Z2171⟩,Z3115,Z5407⟩,⟨⟨Z1273,(R Z6955 u88 88),Z1273,Z1273⟩,(R Z2400 u102 102),(R u63 Z3267 63),(R (R Z5576 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z6082 u108 108),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7423,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2745 113),Z3813⟩,⟨⟨Z690,(R Z6364 u88 88),Z690,Z690⟩,⟨(R u72 Z2065 72),(R Z7564 u88 88),(R u72 Z2065 72),(R u72 Z2065 72)⟩,Z2961,Z5324⟩,⟨⟨(R Z1072 u81 81),Z6596,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2229,Z7793,Z2229,Z2229⟩,(R u127 Z3164 127),Z5458⟩,⟨⟨Z1381,Z7006,Z1381,Z1381⟩,(R Z2504 u80 80),(R u127 Z3299 127),(R (R Z5676 u38 38) u102 102)⟩⟩,⟨⟨⟨Z406,Z6140,Z406,Z406⟩,⟨(R (R (R Z1763 u66 66) u97 97) u102 102),(R Z7489 u88 88),(R (R (R Z1763 u66 66) u97 97) u102 102),(R (R (R Z1763 u66 66) u97 97) u102 102)⟩,(R Z2803 u102 102),Z3873⟩,⟨⟨(R u15 Z741 15),Z6412,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2119,Z7669,Z2119,Z2119⟩,(R Z3014 u90 90),Z5345⟩,⟨⟨(R u18 Z1094 18),Z6658,(R u18 Z1094 18),(R u18 Z1094 18)⟩,Z2295,Z3216,(R (R Z5509 u26 26) u90 90)⟩,⟨⟨Z1447,(R Z7123 u108 108),Z1447,Z1447⟩,(R u49 Z2546 49),Z3418,Z5750⟩⟩,⟨⟨⟨(R Z484 u26 26),Z6246,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u36 Z1826 36),(R Z7515 u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2859,(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R u20 Z925 20),(R Z6476 u108 108),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2145,Z7715,Z2145,Z2145⟩,Z3068,(R (R Z5383 u38 38) u102 102)⟩,⟨⟨(R Z1176 u88 88),Z6708,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2354,(R u127 Z3248 127),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1497,(R Z7308 u88 88),Z1497,Z1497⟩,(R u113 Z2621 113),Z3613,(R (R Z5804 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19926 ok19926)
