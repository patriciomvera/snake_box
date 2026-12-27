import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s33899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 9003074048749571244070) (lf 57349)) (node (lf 88255274378863047984037892) (lf 6641602564839673528336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 532537) (lf 94564443144236) (lf 532537) (lf 532537)) (node (lf 7449960523) (lf 1099000918584492112) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033271307) (lf 3178861) (lf 8707800052675719594040) (lf 5033271307)) (node (lf 12550758539) (lf 810742494416699416) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644899552838074382) (lf 1080966172667281466) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347153) (lf 1098986069003108360) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155233932) (lf 13086752792) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 133603213615283) (lf 810733701276532764) (lf 133603213615283) (lf 133603213615283)) (node (lf 67626206978123) (lf 122610311200831) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 8117504218126684389388) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 113262784528448) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 8855274917277769089064) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 1062972118612672548) (lf 1990851) (lf 1990851)) (node (lf 17249042672) (lf 8707908119275567382548) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1204359) (lf 3211591) (lf 8117459198623085019178) (lf 1204359)) (node (lf 1368103) (lf 819734301314039824) (lf 1368103) (lf 1368103)) (node (lf 1459221259480481796) (lf 102266661453876) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 882782497342062600) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 80999653353768227677749252) (lf 3342709) (lf 8707800059272789360708) (lf 80999653353768227677749252)) (node (lf 368653) (lf 98964099989528) (lf 368653) (lf 368653)) (node (lf 1513271053890756624) (lf 1135020364117164096) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577896691) (lf 7453151215494289850380) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 927827290380304412) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057755) (lf 134148203733000) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615733) (lf 8707601874500905631764) (lf 8389615733) (lf 8389615733))) (node (node (lf 121506840682637) (lf 1597560) (lf 121506840682637) (lf 121506840682637)) (node (lf 66524816023593) (lf 138549740404776) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443580645) (lf 1004411579963850794) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 6789203550022498926628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 9002893911361545863218) (lf 4630683653)) (node (lf 2751782921) (lf 1134986279256588304) (lf 2751782921) (lf 2751782921)) (node (lf 15637995717) (lf 1135006070466150452) (lf 15637995717) (lf 15637995717)) (node (lf 1135039063399415980) (lf 936838887815544840) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 774704907479523466) (lf 3539327) (lf 8560280156475442823248) (lf 774704907479523466)) (node (lf 16040419471) (lf 16107044888) (lf 16040419471) (lf 16040419471)) (node (lf 1089990970752647314) (lf 14630469718) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389300) (lf 8707601870102859120652) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12147925139) (lf 878301994438541356) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 1080949679992864796) (lf 99517816152213) (lf 99517816152213)) (node (lf 778319) (lf 1004423672578670604) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 7748434233061047418900) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269911) (lf 131954482544752) (lf 1269911) (lf 1269911)) (node (lf 138001260109995) (lf 9297969755648862617644) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798663) (lf 1004410481391730744) (lf 7986798663) (lf 7986798663)) (node (lf 3522841) (lf 8117459195324550135844) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 8707908135768241799218) (lf 4764917767)) (node (lf 101166412513444) (lf 774704900767711256) (lf 101166412513444) (lf 101166412513444)) (node (lf 120410416439435) (lf 1080963973643943990) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958095) (lf 936846584397053960) (lf 1958095) (lf 1958095))) (node (node (lf 1187857) (lf 927820693310300176) (lf 1187857) (lf 1187857)) (node (lf 7583834129) (lf 8855193845887406506012) (lf 7583834129) (lf 7583834129)) (node (lf 2007189) (lf 981897976518230094) (lf 2007189) (lf 2007189)) (node (lf 8121147447) (lf 9002812825677532119052) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 1080971125033140276) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 6715425583125804515368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843843) (lf 1044957719029415956) (lf 843843) (lf 843843)) (node (lf 2056431) (lf 8117459186528457113620) (lf 2056431) (lf 2056431))) (node (node (lf 6509830161) (lf 702640711002193936) (lf 6509830161) (lf 6509830161)) (node (lf 4362510381) (lf 927836086473326636) (lf 4362510381) (lf 4362510381)) (node (lf 66528037642281) (lf 1004413780866187334) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 9002812839971183280166) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548869) (lf 3178813) (lf 9002812842170206535722) (lf 548869)) (node (lf 95119098552453) (lf 94567664025616) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 981879283209945132) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1099000918718709842) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033385995) (lf 3309933) (lf 8707908139066776682552) (lf 5033385995)) (node (lf 1417261) (lf 927836086473162776) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 1135009369001230394) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837136) (lf 1062963868517138440) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3422724115) (lf 119859854393368) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 100066027552796) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 122606552645640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 8707854071681992327180) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237069845) (lf 131952334995520) (lf 51129237069845) (lf 51129237069845)) (node (lf 35737953558569) (lf 927833887450071080) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 1004403883113906214) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 7453232293481722200100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3195211) (lf 8707908131370195288106) (lf 1597579)) (node (lf 11342766215) (lf 9297978747454954586128) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 12080119860) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 1062926485121237000) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9003056050843736145988) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 1080963973643681816) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948497) (lf 138546787303488) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 8559955859918876213260) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 1220629) (lf 1220629)) (node (lf 3825639445) (lf 1134992876326354972) (lf 3825639445) (lf 3825639445)) (node (lf 1567320846489067610) (lf 1004392886252634124) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889492573) (lf 6567806583544469602324) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 990879889489084564) (lf 113260637192270) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 101717040857256) (lf 1080956277062631464) (lf 101717040857256) (lf 101717040857256)) (node (lf 15906676933) (lf 1062972119015325738) (lf 15906676933) (lf 15906676933)) (node (lf 3260685) (lf 8117396144929766834212) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 8707755013380910923826) (lf 13221601413)) (node (lf 2751766537) (lf 9664659472) (lf 2751766537) (lf 2751766537)) (node (lf 15638077637) (lf 8855274924974350483510) (lf 15638077637) (lf 15638077637)) (node (lf 7584211051) (lf 1098968476816801800) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 1597475) (lf 9003074071839315427408) (lf 5301739535)) (node (lf 15973302414) (lf 8053850136) (lf 15973302414) (lf 15973302414)) (node (lf 1728661) (lf 131956025983066) (lf 1728661) (lf 1728661)) (node (lf 16980549875) (lf 6567806579146423091212) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147925125) (lf 927848737165393964) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025317) (lf 1134992876326813724) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555735073) (lf 1004392886789505044) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606910172) (lf 9002812830075578630164) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1826967) (lf 774698303697911824) (lf 1826967) (lf 1826967)) (node (lf 137451504222362) (lf 819749695953223724) (lf 137451504222362) (lf 137451504222362)) (node (lf 15638257863) (lf 1004423675531460664) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 8117504231320823922724) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 7674728341350577111096) (lf 11208417415)) (node (lf 127555698237604) (lf 85767678558232) (lf 127555698237604) (lf 127555698237604)) (node (lf 1053962173196812426) (lf 927843783054721082) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926084186217) (lf 1062947375842476040) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140957193) (lf 1080943082922598416) (lf 1140957193) (lf 1140957193)) (node (lf 1369155863667114000) (lf 774704902110019612) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 16443285653) (lf 1080983764853325914) (lf 16443285653) (lf 16443285653)) (node (lf 16577781943) (lf 8117396131735627300876) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 107214598045750) (lf 3959660571) (lf 3959660571)) (node (lf 101717107957911) (lf 810740297675210792) (lf 101717107957911) (lf 101717107957911)) (node (lf 942115) (lf 1004396186398179364) (lf 942115) (lf 942115)) (node (lf 1958111) (lf 8117477200926966628372) (lf 1958111) (lf 1958111))) (node (node (lf 303139) (lf 9297861653864642740240) (lf 303139) (lf 303139)) (node (lf 8389140525) (lf 94566053576748) (lf 8389140525) (lf 8389140525)) (node (lf 13282196222757368004648) (lf 1044957722384859206) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326251) (lf 8560118003799113007142) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 7305793452179133595690) (lf 548875)) (node (lf 125905424130181) (lf 8855211853688846254096) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 1080958476622889004) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 1062977070374420584) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3457393) (lf 7748524331441874059332) (lf 11476770955)) (node (lf 24741897609229) (lf 94566053412888) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 786496) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 1098999263142838280) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570256915) (lf 878294296783290396) (lf 5570256915) (lf 5570256915)) (node (lf 8929043885775664726162) (lf 9297978754052024352796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139035) (lf 122608700391432) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315739) (lf 9003074034455920082956) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 13826023502) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279136297) (lf 92367030321192) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258149) (lf 1004417077253636134) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 9002758795676143108132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3359055) (lf 9002839868166017318962) (lf 872488965)) (node (lf 12282290311) (lf 837748703581650960) (lf 12282290311) (lf 12282290311)) (node (lf 12027736546106338197510) (lf 1135006070465888308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639725) (lf 882786895388639240) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049483) (lf 3219847) (lf 8707854103567829532742) (lf 95118293049483)) (node (lf 130303739125901) (lf 1080966172666970136) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033618214931) (lf 138546787385408) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 6272631652368769122316) (lf 16309182643) (lf 16309182643))) (node (node (lf 83417800140907063963435012) (lf 878296496611885096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325255864341) (lf 10469769244) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832853149) (lf 1004400582834143244) (lf 14832853149) (lf 14832853149)) (node (lf 8389501021) (lf 8117333085738890510356) (lf 8389501021) (lf 8389501021))) (node (node (lf 270351) (lf 131954482479190) (lf 270351) (lf 270351)) (node (lf 12416630952) (lf 6715425585324827770924) (lf 12416630952) (lf 12416630952)) (node (lf 15369543845) (lf 1004411580500721714) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 7305793448880598712356) (lf 3178773) (lf 3178773)))) (node (node (node (lf 882795696851353733) (lf 3539287) (lf 7748569357542543196210) (lf 882795696851353733)) (node (lf 3825541129) (lf 1080943082923016208) (lf 3825541129) (lf 3825541129)) (node (lf 58829979639883) (lf 100062001102902) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 882798990016725000) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 878296495001272336) (lf 9003074078436385194076) (lf 9731956871)) (node (lf 3020234769) (lf 6346436651858344083484) (lf 3020234769) (lf 3020234769)) (node (lf 16443400389) (lf 983136) (lf 16443400389) (lf 16443400389)) (node (lf 139104664461493) (lf 8117333081340843999244) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691175955) (lf 1080971124496269356) (lf 3691175955) (lf 3691175955)) (node (lf 1098979476296319140) (lf 774711499179786280) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12987084341976450695200) (lf 1004403881905946644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 9002839851673342902292) (lf 1007735) (lf 1007735))) (node (node (lf 2214830105) (lf 9663873040) (lf 2214830105) (lf 2214830105)) (node (lf 4362559517) (lf 837764092986343468) (lf 4362559517) (lf 4362559517)) (node (lf 16577781959) (lf 909834881834975295) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 8560280132286187012132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3342691) (lf 7674737348549831868472) (lf 13745036271621)) (node (lf 10994736873683535806474) (lf 774711497837576216) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806795) (lf 1135009369000771642) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584194641) (lf 936849882931986440) (lf 7584194641) (lf 7584194641))) (node (node (lf 2214731785) (lf 107212048367632) (lf 2214731785) (lf 2214731785)) (node (lf 32439284441139) (lf 8043555121041219354652) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672326) (lf 1135039055815180400) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306077753) (lf 7674728317161321299980) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361555) (lf 107214866661434) (lf 10537361555) (lf 10537361555)) (node (lf 100617327796375) (lf 6863008542915004121128) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 1004411579561197604) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 7748569341049868779540) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351843) (lf 756683906530738192) (lf 1351843) (lf 1351843)) (node (lf 8389042205) (lf 119858310889516) (lf 8389042205) (lf 8389042205)) (node (lf 16175145189) (lf 1004418179181199434) (lf 16175145189) (lf 16175145189)) (node (lf 3309873) (lf 7674728331454972461094) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 8117450191423830261802) (lf 1138821)) (node (lf 8412526040113757855906) (lf 810727102059282448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 819754092523339828) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 738667307118723080) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 3195253) (lf 8560199085085080240196) (lf 13624369291)) (node (lf 59926403964941) (lf 98960341893144) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271053890756686) (lf 981897974504865856) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7986896979) (lf 6272559594774731063308) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013707411) (lf 878304192388087836) (lf 12013707411) (lf 12013707411)) (node (lf 3825639475) (lf 8855274910680699322396) (lf 3825639475) (lf 3825639475)) (node (lf 9224371956933029675162) (lf 122609640030216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 7231862348601457147924) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 1597536) (lf 121506572230805) (lf 121506572230805)) (node (lf 66524816023605) (lf 119858042454056) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564549) (lf 1062972118746890278) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 7674611236765148987428) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 7748515314347014651954) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 79170609086480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777927) (lf 131953475846196) (lf 15503777927) (lf 15503777927)) (node (lf 139104127590573) (lf 747687700647411720) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049477) (lf 3383707) (lf 9003056054142271029322) (lf 95118293049477)) (node (lf 129753983303820) (lf 8053587992) (lf 129753983303820) (lf 129753983303820)) (node (lf 12470512453668770955282) (lf 119860592590926) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867109) (lf 7305649320498383061004) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182836931262867980292) (lf 981891932425502760) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64324987297813) (lf 927827290917290012) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 1004410478438940684) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 6789203541226405904404) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319067) (lf 1135026965952036954) (lf 1319067) (lf 1319067)) (node (lf 3959840795) (lf 7600869300864496861228) (lf 3959840795) (lf 3959840795)) (node (lf 7986815079) (lf 1004423675128807474) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 8117450188125295378468) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8707809056576439468082) (lf 2617319431)) (node (lf 101716168335525) (lf 1080943083460100112) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175328519692063694914) (lf 131953610063926) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 1044928579017981960) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 79169334018064) (lf 13892706443) (lf 13892706443)) (node (lf 7583670289) (lf 756690503600504860) (lf 7583670289) (lf 7583670289)) (node (lf 2007261) (lf 16912449656) (lf 2007261) (lf 2007261)) (node (lf 2023543) (lf 7231925394598193938444) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 13087703092) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 774711501327269928) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 1004417076045676564) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 8117450179329202356244) (lf 2105591) (lf 2105591))) (node (node (lf 2214797329) (lf 6346382602065745772560) (lf 2214797329) (lf 2214797329)) (node (lf 8389091381) (lf 8855274919476792344620) (lf 8389091381) (lf 8389091381)) (node (lf 1908841) (lf 1004423676336767044) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 9003056033251550101540) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098481635332) (lf 3260777) (lf 7674755362948341383224) (lf 9740061028098481635332)) (node (lf 15772000427) (lf 92363272028184) (lf 15772000427) (lf 15772000427)) (node (lf 43435743043599) (lf 131953878499386) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107241) (lf 909834881834975240) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114909770817677) (lf 94568939094040) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816619602099) (lf 9297933718055750565916) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 122608700391487) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 8707745985290935238668) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 12550627475) (lf 12550627475)) (node (lf 1107986675685277862) (lf 837761893963087912) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1892547) (lf 1004423674189283364) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 9002947938064399990804) (lf 8657969249) (lf 8657969249))) (node (node (lf 1351717) (lf 756683908678221840) (lf 1351717) (lf 1351717)) (node (lf 11658900736126092673052) (lf 138550008840236) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1080992019110461608) (lf 1099000918181838922) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277107) (lf 8117477210822571278374) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 7231925411090868355114) (lf 90117)) (node (lf 88255274414891845003001860) (lf 6715389541134645952528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 532513) (lf 1080958476085805100) (lf 532513) (lf 532513)) (node (lf 8255266891) (lf 1004423677276291154) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885804043) (lf 3195245) (lf 9002947957855609290808) (lf 2885804043)) (node (lf 15772115115) (lf 819749693805658136) (lf 15772115115) (lf 15772115115)) (node (lf 114912858300615) (lf 1135009369001033786) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818464107210014928) (lf 1098989367538040840) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114359947894926) (lf 286744) (lf 114359947894926) (lf 114359947894926)) (node (lf 133602810945683) (lf 8855247889082935050268) (lf 133602810945683) (lf 133602810945683)) (node (lf 67626072694859) (lf 127558314950719) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 8560226075896518934540) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 13086933056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35737953558581) (lf 837761897721184296) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 1099000915631702052) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 9003056024455457079316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3260743) (lf 9002947950159027896362) (lf 1597575)) (node (lf 10847144904496058220550) (lf 100065222246416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1459221259480481796) (lf 837768493180338228) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 110016824881924623630630956) (lf 909804095508938760) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 9002947964452679057476) (lf 9887580933094851559428)) (node (lf 892973) (lf 837769590141796376) (lf 892973) (lf 892973)) (node (lf 16174948559) (lf 6443155520) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 7674512144379207122956) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 107212853395484) (lf 14161240211) (lf 14161240211)) (node (lf 64324987412517) (lf 85768349941788) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555816989) (lf 134148203995144) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615725) (lf 9002749779680795328532) (lf 8389615725) (lf 8389615725))) (node (node (lf 121506572181645) (lf 16912449571) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524816023577) (lf 927833888658145320) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638241477) (lf 1004413778987139114) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 8707664933691781955620) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 7453376416366379712562) (lf 4630814725)) (node (lf 7046766631) (lf 113259361976336) (lf 7046766631) (lf 7046766631)) (node (lf 1712327) (lf 9298239976024551850036) (lf 1712327) (lf 1712327)) (node (lf 1135037413930598572) (lf 990882084149297160) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774704907278172292) (lf 107212047671312) (lf 8707854109065387671632) (lf 774704907278172292)) (node (lf 16040386703) (lf 983064) (lf 16040386703) (lf 16040386703)) (node (lf 1810643) (lf 786518) (lf 1810643) (lf 1810643)) (node (lf 13724918087124272316468) (lf 9002749775282748817420) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 99516339626117) (lf 878304193461829676) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 1134992876326617116) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827035) (lf 1044957718492545036) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 8117369114535909539860) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269903) (lf 1135039060579942512) (lf 1269903) (lf 1269903)) (node (lf 102816283967642) (lf 819749694476828716) (lf 102816283967642) (lf 102816283967642)) (node (lf 6912794663) (lf 1004411580903374904) (lf 6912794663) (lf 6912794663)) (node (lf 3244315) (lf 8707755005684329529380) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 9003056040948131495986) (lf 4765048839)) (node (lf 1044936279962468516) (lf 819740897712504856) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053962173398212802) (lf 8855419040162426601526) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 945853783786012680) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 927831143100301328) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369129474045837328) (lf 9297915703657241051164) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 16443482309) (lf 119853210615894) (lf 16443482309) (lf 16443482309)) (node (lf 7986798679) (lf 7231952416195958210572) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330428900450345598996) (lf 1135014320561684532) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407855638) (lf 6862999535715749363752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843811) (lf 1062972117538930708) (lf 843811) (lf 843811)) (node (lf 2056415) (lf 8707754996888236507156) (lf 2056415) (lf 2056415))) (node (node (lf 6510092321) (lf 85771570872336) (lf 6510092321) (lf 6510092321)) (node (lf 4362510365) (lf 94563771875372) (lf 4362510365) (lf 4362510365)) (node (lf 13282196226605860044900) (lf 1004417079401119814) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195179) (lf 7231952430489609371686) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 90119) (lf 3309885) (lf 7674674290458467172394) (lf 90119)) (node (lf 125905692598437) (lf 7600833256674315042832) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 1080958476085887020) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 1044957723861254236) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3342701) (lf 9003056044246666379320) (lf 5033517067)) (node (lf 3020251173) (lf 94563771711512) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 13825065024) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 1098992666072973320) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570207763) (lf 13087211544) (lf 5570207763) (lf 5570207763)) (node (lf 133603213598867) (lf 819740899860201500) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 122606686879752) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 9003001976861882023948) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521685) (lf 131954482479168) (lf 51129505521685) (lf 51129505521685)) (node (lf 35737953558553) (lf 92364748619816) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 8117315080136474017828) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3244363) (lf 9003056036550084984874) (lf 1597587)) (node (lf 15503532199) (lf 837748699823554576) (lf 15503532199) (lf 15503532199)) (node (lf 56630687948871) (lf 98962489475124) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314358828) (lf 1098955282677071880) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997286160605188) (lf 3506553) (lf 9003074065242245660740) (lf 9887652997286160605188)) (node (lf 7315234829) (lf 100063611633688) (lf 7315234829) (lf 7315234829)) (node (lf 131955422773392) (lf 1080983764853276736) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880243) (lf 8707529812508821061644) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 107212853674012) (lf 15944596496389) (lf 15944596496389)) (node (lf 7852204085) (lf 113260167282716) (lf 7852204085) (lf 7852204085)) (node (lf 1567305453124927516) (lf 1004393985764278284) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329366109) (lf 7231889370199221420052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990879889489084556) (lf 113262784675918) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 101717040857256) (lf 92367030583336) (lf 101717040857256) (lf 101717040857256)) (node (lf 15906676901) (lf 1099000916034355242) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 8560118002699601379364) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 9002902918560800620594) (lf 11074183301)) (node (lf 7046766629) (lf 138548129792016) (lf 7046766629) (lf 7046766629)) (node (lf 1908933) (lf 9297996782744185028662) (lf 1908933) (lf 1908933)) (node (lf 7584211047) (lf 828753594659684360) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301723147) (lf 878287698908119056) (lf 9003074072938827055186) (lf 5301723147)) (node (lf 15973269646) (lf 131949449314328) (lf 15973269646) (lf 15973269646)) (node (lf 14832787653) (lf 14630715482) (lf 14832787653) (lf 14832787653)) (node (lf 139104664576181) (lf 6789167508031340363788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733704834072708) (lf 981891932693938220) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702591025301) (lf 6641602578033813061672) (lf 134702591025301) (lf 134702591025301)) (node (lf 70925010313249) (lf 1004393986301149204) (lf 70925010313249) (lf 70925010313249)) (node (lf 1139548161054703836) (lf 7674674278363839266836) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1826959) (lf 810727101253746704) (lf 1826959) (lf 1826959)) (node (lf 1126002723126591642) (lf 819749696624312364) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638257831) (lf 1062972119954849848) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 8560226089090658467876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 8117450199120411656248) (lf 13356032135)) (node (lf 1400875) (lf 85768349646872) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 102261024358458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 1098976173398310920) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 1080953530431176720) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369155863667081232) (lf 94568469331996) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1098999269451923604) (lf 1080983765390327898) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 135805928259766) (lf 8560117989505461846028) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6107144219) (lf 13087719478) (lf 6107144219) (lf 6107144219)) (node (lf 135802102669491) (lf 810740298346299432) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 1004400584444756004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058960071049438) (lf 8560199058696801173524) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 319523) (lf 6346436645261274316816) (lf 319523) (lf 319523)) (node (lf 8389140509) (lf 1135001672419377196) (lf 8389140509) (lf 8389140509)) (node (lf 16175145191) (lf 1062972120894373958) (lf 16175145191) (lf 16175145191)) (node (lf 3178801) (lf 8707691956389057855526) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 7453367404769078444074) (lf 286739)) (node (lf 99517413499013) (lf 774698308798349328) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 9298239971626505338924) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 1099005867393450088) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3482023) (lf 8117459212916736180292) (lf 13624254603)) (node (lf 59926403964965) (lf 1135001672419213336) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 16107044928) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255348851) (lf 1062977062656868360) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 878296495806578716) (lf 5570453523) (lf 5570453523)) (node (lf 8929061900174174208146) (lf 837755296893321244) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 122608834625544) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 6272631656766815633428) (lf 16846315707) (lf 16846315707))) (node (node (lf 6241361941) (lf 1597526) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136281) (lf 1134999473396121640) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 1004418176765280294) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 7231889378995314442276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 7305793456577180106802) (lf 1409359877)) (node (lf 15503646887) (lf 9297996761853464100880) (lf 15503646887) (lf 15503646887)) (node (lf 12027736550504384708614) (lf 113261777895476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091621) (lf 990873288056143880) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720901) (lf 3391869) (lf 9003002008747719229510) (lf 86321394720901)) (node (lf 130303739076749) (lf 524312) (lf 130303739076749) (lf 130303739076749)) (node (lf 12470512453668972421186) (lf 131949449314368) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9224480056519836713138) (lf 6567779557548658819084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182728842672787832836) (lf 878304193193394216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3557072917) (lf 131951865233436) (lf 3557072917) (lf 3557072917)) (node (lf 139103053766813) (lf 1004403881369075724) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 8560054943508725055508) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 516123) (lf 138551552344150) (lf 516123) (lf 516123)) (node (lf 12416614568) (lf 6862999537914772619308) (lf 12416614568) (lf 12416614568)) (node (lf 9003074085041038983332) (lf 1004413779524010034) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195157) (lf 7453367401470543560740) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8117504239017405317170) (lf 1105927)) (node (lf 7046897705) (lf 1134986279256768528) (lf 7046897705) (lf 7046897705)) (node (lf 50033081278475) (lf 1080963973643763766) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 936842186350477320) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187983) (lf 878304191582781456) (lf 9003074085033454960744) (lf 1187983)) (node (lf 7583670313) (lf 6641584557038233780252) (lf 7583670313) (lf 7583670313)) (node (lf 14161584277) (lf 16912449632) (lf 14161584277) (lf 14161584277)) (node (lf 16980549813) (lf 8560054939110678544396) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838659603) (lf 94568939716652) (lf 5838659603) (lf 5838659603)) (node (lf 1098979476296319124) (lf 94569274638376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 106390194929471084095471648) (lf 1004410478975811604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 7305793440084505690132) (lf 974959) (lf 974959))) (node (node (lf 2214830097) (lf 79171279847440) (lf 2214830097) (lf 2214830097)) (node (lf 8389140539) (lf 102266124582956) (lf 8389140539) (lf 8389140539)) (node (lf 16577781927) (lf 1004413780731969604) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 8707854084876131860516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 8117459206319666413624) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 810740295393411096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806791) (lf 113262180548666) (lf 61028331806791) (lf 61028331806791)) (node (lf 8657969257) (lf 990893079265738760) (lf 8657969257) (lf 8657969257))) (node (node (lf 5435957257) (lf 1135014318145765392) (lf 5435957257) (lf 5435957257)) (node (lf 92487031319406406334308386) (lf 774704904257503260) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12617996332616565440534) (lf 122605479125012) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515496) (lf 7748515293456293724172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361547) (lf 107214866743354) (lf 10537361547) (lf 10537361547)) (node (lf 135801968418983) (lf 819747495453573160) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 1004413778584485924) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 8117504222524730900500) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368227) (lf 92368640737296) (lf 1368227) (lf 1368227)) (node (lf 8388976669) (lf 11543511084) (lf 8388976669) (lf 8388976669)) (node (lf 132506789388457) (lf 1004423676739420234) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326257) (lf 8707745999584586399782) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 8560172049193664806954) (lf 1204357)) (node (lf 8412490009117514285188) (lf 98965710602256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 178127595151426) (lf 8855256909476329340980) (lf 178127595151426) (lf 178127595151426)) (node (lf 1941613) (lf 765688905285599240) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3228021) (lf 8707773037675025088580) (lf 13624500363)) (node (lf 368677) (lf 12080021528) (lf 368677) (lf 368677)) (node (lf 1513262256791076880) (lf 113256140750912) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8255332435) (lf 6567707499954620760076) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161191059) (lf 85766202220572) (lf 14161191059) (lf 14161191059)) (node (lf 3557187621) (lf 837755300651417628) (lf 3557187621) (lf 3557187621)) (node (lf 9224371956933029609626) (lf 122610311200776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 7453223277486374420500) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230797) (lf 16107044899) (lf 121506572230797) (lf 121506572230797)) (node (lf 66524279119913) (lf 11275075624) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852564517) (lf 1099000915765919782) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 7748398213060121411620) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 8117450195821876772914) (lf 2483134469)) (node (lf 1384489) (lf 79171280175120) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 12080578612) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135039063399416036) (lf 765702099425329160) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 9003074068540780544074) (lf 6346382602072256233604)) (node (lf 129753983254668) (lf 138546787123224) (lf 129753983254668) (lf 129753983254668)) (node (lf 16309248211) (lf 13825212494) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867061) (lf 7674584201973245181964) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931263069331460) (lf 1080971124227833896) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101716973740197) (lf 1080949679992782876) (lf 101716973740197) (lf 101716973740197)) (node (lf 794719) (lf 1004411577950584844) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 7231925398996240449556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319063) (lf 131952334995552) (lf 1319063) (lf 1319063)) (node (lf 8254873651) (lf 810742496698466348) (lf 8254873651) (lf 8254873651)) (node (lf 7047274567) (lf 1044957721042681906) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 8560172045895129923620) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 8560280139982768406578) (lf 4764803079)) (node (lf 128104447402149) (lf 9298239956233342550032) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175256455500754599946) (lf 12214796342) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958123) (lf 1062942977795899400) (lf 1958123) (lf 1958123))) (node (node (lf 1171591) (lf 107212047908880) (lf 1171591) (lf 1171591)) (node (lf 4362412049) (lf 92369446043676) (lf 4362412049) (lf 4362412049)) (node (lf 1810581) (lf 113256140816462) (lf 1810581) (lf 1810581)) (node (lf 8121147507) (lf 7305712370893166362636) (lf 8121147507) (lf 8121147507))) (node (node (lf 100065692762246) (lf 107214464008244) (lf 100065692762246) (lf 100065692762246)) (node (lf 31339772796967) (lf 8855211866882985787432) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 1004418175557320724) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 8560172037099036901396) (lf 2105583) (lf 2105583))) (node (node (lf 4362346521) (lf 6641530507245635469328) (lf 4362346521) (lf 4362346521)) (node (lf 3959791645) (lf 837764096744439852) (lf 3959791645) (lf 3959791645)) (node (lf 66528037642343) (lf 1044957722250641476) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 9003074047650059616292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061028098951421956) (lf 3309929) (lf 7748569360841078079544) (lf 9740061028098951421956)) (node (lf 102815948431499) (lf 11274616856) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 12483231802) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192107217) (lf 936856480001851400) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87970662170764) (lf 107213926793240) (lf 87970662170764) (lf 87970662170764)) (node (lf 100617462112403) (lf 6862999529118679597084) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 122608834625599) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 9002893890470824935436) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698111123) (lf 524323) (lf 14698111123) (lf 14698111123)) (node (lf 1107986675685277846) (lf 102265856147496) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892515) (lf 1044957720103157796) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 8117513229723985657876) (lf 8657969217) (lf 8657969217))) (node (node (lf 29140078370853) (lf 8855193839290336739344) (lf 29140078370853) (lf 29140078370853)) (node (lf 532543) (lf 927836087681400876) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 1004418179583852624) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 8707800042780114944038) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 8560090984400371990570) (lf 155653)) (node (lf 88255274414894044026257412) (lf 6862963493724590800912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1056833) (lf 94566053756972) (lf 1056833) (lf 1056833)) (node (lf 7181262891) (lf 1044957723190165586) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033287691) (lf 3244397) (lf 8560280143281303289912) (lf 5033287691)) (node (lf 15771984011) (lf 94562295316504) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125297862) (lf 1080966173204283450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731837160) (lf 990906273405468680) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 1335320) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 9297969746852769595420) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033349713947) (lf 122604941836296) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255266907) (lf 9002947933666353479692) (lf 8255266907) (lf 8255266907))) (node (node (lf 1286173) (lf 10939531328) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 9297996775047603634216) (lf 31339772813337) (lf 31339772813337)) (node (lf 1597603) (lf 1004396186532397094) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 9003074038853966594068) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3293511) (lf 8707809052178392956970) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 8855256889685120040976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1876165) (lf 8855274923874838855732) (lf 1876165) (lf 1876165)) (node (lf 13429734148749317144620) (lf 945832893064773640) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 9003002007648207601732) (lf 9887652990688889487364)) (node (lf 3020201997) (lf 100059853537304) (lf 3020201997) (lf 3020201997)) (node (lf 14027448465) (lf 131948912230464) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 7748299120674179547148) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 981891931620196380) (lf 14161436819) (lf 14161436819)) (node (lf 64324987412501) (lf 1080949679992602652) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 134155384815624) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615709) (lf 8707610881700160389140) (lf 8389615709) (lf 8389615709))) (node (node (lf 720662262378037388) (lf 16913031292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 66524279021593) (lf 8855364989270316662824) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638241445) (lf 1004423674591936554) (lf 15638241445) (lf 15638241445)) (node (lf 3195149) (lf 9002812838871671652388) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 7748524321546269409330) (lf 10000375941)) (node (lf 57727112241161) (lf 9664462864) (lf 57727112241161) (lf 57727112241161)) (node (lf 1908935) (lf 837769590544482358) (lf 1908935) (lf 1908935)) (node (lf 1135039063399366828) (lf 1044925280483049480) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 774704907479523460) (lf 107212852977692) (lf 9003002014245277368400) (lf 774704907479523460)) (node (lf 11409866894) (lf 16912449560) (lf 11409866894) (lf 11409866894)) (node (lf 1728709) (lf 16912449622) (lf 1728709) (lf 1728709)) (node (lf 13724936101522781798452) (lf 6789149493632830849036) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312389) (lf 13087637548) (lf 10537312389) (lf 10537312389)) (node (lf 134702322573461) (lf 1080949680529866780) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827023) (lf 1062972117002059788) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975724) (lf 8560090972305744085012) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826971) (lf 138551552344184) (lf 1826971) (lf 1826971)) (node (lf 137451504287914) (lf 100067101294636) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040927463) (lf 1004413779926663224) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 8707773020082839044132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 9003074055346641010738) (lf 11208351879)) (node (lf 127554691580068) (lf 85766202163224) (lf 127554691580068) (lf 127554691580068)) (node (lf 981897982089117834) (lf 1080963974181027894) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946257) (lf 990889780730806280) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1140973577) (lf 107212048089104) (lf 1140973577) (lf 1140973577)) (node (lf 1369155863667114024) (lf 6641602571436743295004) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14832672917) (lf 1080983764853276758) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 7305739392490930634764) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598984) (lf 878304194132918326) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123407757334) (lf 810740296198815784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 1099000914557960212) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 9002902902068126203924) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 702640713149677584) (lf 10805813393) (lf 10805813393)) (node (lf 8389140533) (lf 94564442964012) (lf 8389140533) (lf 8389140533)) (node (lf 108807751488355205487820840) (lf 1004418178912763974) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244331) (lf 7305739406784581795878) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3326269) (lf 8560118005998136262698) (lf 155655)) (node (lf 99517145063557) (lf 774698306516647952) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 94566053838892) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 1062972122370768988) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3285391) (lf 7453376426261984362564) (lf 9597722763)) (node (lf 368683) (lf 94564442800152) (lf 368683) (lf 368683)) (node (lf 8781650092016033906830) (lf 704576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011597586640) (lf 1098993765584617480) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5570224147) (lf 138551552344088) (lf 5570224147) (lf 5570224147)) (node (lf 6863008549520194945170) (lf 8855256896282189807644) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439179) (lf 122607492284424) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 8707908114877520871436) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521677) (lf 10939727936) (lf 51129505521677) (lf 51129505521677)) (node (lf 66524816023607) (lf 92365419708456) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 9003074050948594499626) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 102264245534736) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834057990151) (lf 1080962874132135988) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091627) (lf 738671705165299720) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720907) (lf 3539321) (lf 8117504250012521594950) (lf 86321394720907)) (node (lf 95119232770189) (lf 102258876825624) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 131948912312384) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 9002677717688710758412) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 1135014318951071772) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 10469687324) (lf 31339638464533) (lf 31339638464533)) (node (lf 1567320846287716380) (lf 1004396184787566604) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389566573) (lf 7453250299084138692628) (lf 8389566573) (lf 8389566573))) (node (node (lf 990878240020267148) (lf 1080977171206242382) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416630964) (lf 1080956277599633448) (lf 12416630964) (lf 12416630964)) (node (lf 16443547845) (lf 1004403883919212594) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 8707691955289546227748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 8707773027779420438578) (lf 13221666949)) (node (lf 57728185999397) (lf 8043708236831480463376) (lf 57728185999397) (lf 57728185999397)) (node (lf 1908945) (lf 12214337590) (lf 1908945) (lf 1908945)) (node (lf 7584211023) (lf 1044926379994693640) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 774708755769425936) (lf 8707908158857985982556) (lf 5301723143)) (node (lf 130853293572238) (lf 1135039055815114776) (lf 130853293572238) (lf 130853293572238)) (node (lf 16443482323) (lf 138553095848026) (lf 16443482323) (lf 16443482323)) (node (lf 16443662517) (lf 7231889365801174908940) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691192343) (lf 94568939520044) (lf 3691192343) (lf 3691192343)) (node (lf 134702322458773) (lf 6715389554328785485864) (lf 134702322458773) (lf 134702322458773)) (node (lf 12987084341976450695248) (lf 1004396185324437524) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1153060609204256988) (lf 8117396136133673811988) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 999887088542466190) (lf 819734300642705424) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4362559541) (lf 8855256905078282829868) (lf 4362559541) (lf 4362559541)) (node (lf 16040911047) (lf 1099000916973879352) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 8707800041680603316260) (lf 3178789) (lf 3178789)))) (node (node (node (lf 891803995751956615) (lf 3228003) (lf 8560172056890246201400) (lf 891803995751956615)) (node (lf 10994520700901422022666) (lf 1080949679992307736) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1695823) (lf 1080966172667019322) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 882806686598234120) (lf 7584194665) (lf 7584194665))) (node (node (lf 44532435656717) (lf 1080943082922860560) (lf 44532435656717) (lf 44532435656717)) (node (lf 11216124835160998084624) (lf 7600833263271384809500) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 65426781003847) (lf 9298239996915272777818) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 8707691942095406694412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107389979) (lf 1080971125167358006) (lf 6107389979) (lf 6107389979)) (node (lf 101717107859607) (lf 8855247895680004816936) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 1004403882979688484) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 8707773011286746021908) (lf 2105473) (lf 2105473))) (node (node (lf 352291) (lf 6641584550441164013584) (lf 352291) (lf 352291)) (node (lf 3557138461) (lf 113261241024556) (lf 3557138461) (lf 3557138461)) (node (lf 132506789404841) (lf 1099000917913403462) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211569) (lf 9002839861568947552294) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 7674728333653995716650) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 9297933711458680799248) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1135001672419835948) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 1099008066416705644) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3506545) (lf 8707755023276515573828) (lf 11476787339)) (node (lf 3020251149) (lf 819754091852234776) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434513) (lf 983104) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 1099008059235991560) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 878300893853155356) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 102265050841116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 122609103093768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 6567779561946705330196) (lf 16846250203) (lf 16846250203))) (node (node (lf 6241361933) (lf 14631329882) (lf 6241361933) (lf 6241361933)) (node (lf 35737953542185) (lf 113260972589096) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693637) (lf 1004423674323501094) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 7305676355290286866468) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 7453367409167124955186) (lf 2483101701)) (node (lf 15503515783) (lf 9664200720) (lf 15503515783) (lf 15503515783)) (node (lf 15503843527) (lf 119858847760436) (lf 15503843527) (lf 15503843527)) (node (lf 132507057823917) (lf 1062930883167813640) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743109) (lf 3416479) (lf 9003074066341757288518) (lf 95117487743109)) (node (lf 95119165653132) (lf 6442975256) (lf 95119165653132) (lf 95119165653132)) (node (lf 12470404365078690807826) (lf 1135039055815114816) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007157) (lf 6789140486433576091660) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931263069331474) (lf 92369916002344) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7852171301) (lf 10469965852) (lf 7852171301) (lf 7852171301)) (node (lf 16980353181) (lf 882782497342480396) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 8707628896098669903892) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 516119) (lf 119859854442586) (lf 516119) (lf 516119)) (node (lf 1531963) (lf 810742495222071340) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 1004417078058942514) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7674728330355460833316) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3244381) (lf 9002947954557074407474) (lf 1006706695)) (node (lf 7046766601) (lf 8855419019271705673744) (lf 7046766601) (lf 7046766601)) (node (lf 58829174300683) (lf 100063611715638) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194319) (lf 945849385739436040) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 79169132453904) (lf 13892722831) (lf 13892722831)) (node (lf 4362444817) (lf 6715371533333206204444) (lf 4362444817) (lf 4362444817)) (node (lf 16443400341) (lf 16107110512) (lf 16443400341) (lf 16443400341)) (node (lf 16443547829) (lf 8707628891700623392780) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 107213927415852) (lf 5838921751) (lf 5838921751)) (node (lf 1098977826827436180) (lf 7600833269868454576168) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12987084341976450596896) (lf 1004411578487455764) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 115457138689183988937637950) (lf 7453367392674450538516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346525) (lf 1080943082922508304) (lf 4362346525) (lf 4362346525)) (node (lf 3959857197) (lf 8043618180232095678508) (lf 3959857197) (lf 3959857197)) (node (lf 15503777959) (lf 1004417079266902084) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 9003001990056021557284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 8560181064089500958776) (lf 9739988966106397196292)) (node (lf 12550774955) (lf 819747494782369816) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 12482953274) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161873) (lf 1044936275599491080) (lf 7584161873) (lf 7584161873))) (node (node (lf 82209907356971112272592904) (lf 107212852920344) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 92487031301390908245950482) (lf 8855211860285916020764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 122606552866852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 8117450174931155845132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550643867) (lf 1080971125435793466) (lf 12550643867) (lf 12550643867)) (node (lf 135801968320663) (lf 100066832859176) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925351) (lf 1004417077119418404) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 8560226080294565445652) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400995) (lf 7600815242275805528080) (lf 1400995) (lf 1400995)) (node (lf 11658900736126495391772) (lf 131952938975276) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 15638241449) (lf 1044957722653294666) (lf 15638241449) (lf 15638241449)) (node (lf 3162419) (lf 7674737338654227218470) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 8707746001783609655338) (lf 1597573)) (node (lf 8412526037914533249156) (lf 8855247882485865283600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 178125514752004) (lf 819754096281436212) (lf 178125514752004) (lf 178125514752004)) (node (lf 62129722712109) (lf 801717702841434120) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 8117504248913009967172) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 98962489376792) (lf 3020201997) (lf 3020201997)) (node (lf 1513271052884099088) (lf 1080977167783411776) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255332403) (lf 7231790286609372577804) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013723795) (lf 85766403784732) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 9297996768450533867548) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956382669815962) (lf 127558314950664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7674584206371291693076) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 16107462768) (lf 88521223348365) (lf 88521223348365)) (node (lf 66524279119897) (lf 131952670539816) (lf 66524279119897) (lf 66524279119897)) (node (lf 6778560549) (lf 1004400584847409194) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 8560054952304818077732) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 8560172053591711318066) (lf 4630618117)) (node (lf 2751782949) (lf 1080943082922835984) (lf 2751782949) (lf 2751782949)) (node (lf 14027382981) (lf 138550545711156) (lf 14027382981) (lf 14027382981)) (node (lf 9298240007368016167084) (lf 828752495148040200) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 702640716170477700) (lf 3441023) (lf 8117513262709334491216) (lf 702640716170477700)) (node (lf 11476983951) (lf 14630469656) (lf 11476983951) (lf 11476983951)) (node (lf 14698569875) (lf 131955220676686) (lf 14698569875) (lf 14698569875)) (node (lf 66528306044981) (lf 7748371178268217606156) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 99516339626131) (lf 107213658980392) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 85769960734748) (lf 101716973740181) (lf 101716973740181)) (node (lf 778331) (lf 1004413776973873164) (lf 778331) (lf 778331)) (node (lf 141304224719069) (lf 7453286327881157722132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319055) (lf 131954482479200) (lf 1319055) (lf 1319055)) (node (lf 94905178124557991190806554) (lf 810742497369554988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047274535) (lf 1062972119552196658) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 8707745998485074772004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 8707854092572713254962) (lf 2617368583)) (node (lf 128105521160359) (lf 1134986279257047056) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175328513094792527882) (lf 138550679928886) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 1098971775351734280) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 10939924496) (lf 13892706439) (lf 13892706439)) (node (lf 7583834153) (lf 7600815248872875294748) (lf 7583834153) (lf 7583834153)) (node (lf 2007237) (lf 981897974907617358) (lf 2007237) (lf 2007237)) (node (lf 8121147495) (lf 8560090967907697573900) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 981891933230809140) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 774711502937882664) (lf 30239992635415) (lf 30239992635415)) (node (lf 876647) (lf 990873288056496148) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 8707745989688981749780) (lf 2105567) (lf 2105567))) (node (node (lf 6509830169) (lf 6715317483540607893520) (lf 6509830169) (lf 6509830169)) (node (lf 8389091373) (lf 9297996777246626889772) (lf 8389091373) (lf 8389091373)) (node (lf 66527500754985) (lf 1062972120760156228) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260711) (lf 8707628905994274553894) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138699) (lf 3342697) (lf 8117504242315940200504) (lf 1138699)) (node (lf 129205167038635) (lf 1080956277062172696) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465358) (lf 138550948364346) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 1044942872669356040) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 936836693155233932) (lf 107214463729688) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 133602945179827) (lf 810733699129049116) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626206978131) (lf 122609103093823) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056315) (lf 8117459182130410602508) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 548928) (lf 12550627467) (lf 12550627467)) (node (lf 1107986675685179542) (lf 837761895439482920) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990891) (lf 1062939679261188132) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 8707854076080038838292) (lf 8657838145) (lf 8657838145))) (node (node (lf 88253503491431971867082756) (lf 756683910288834576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516155) (lf 8855364991469339918380) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 1004423677142073424) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 9002947947960004640806) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 8707664936990316838954) (lf 286725)) (node (lf 99517413531813) (lf 774698305040252944) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 1135001672419557420) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261412394) (lf 1062972121699680338) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2885902347) (lf 3260781) (lf 8707854095871248138296) (lf 2885902347)) (node (lf 8633913990596238000266) (lf 11543085080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8191291231262545068174) (lf 9298239979323086733370) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1085498367919587536) (lf 1044949469739221000) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812111379) (lf 1597464) (lf 1812111379) (lf 1812111379)) (node (lf 133603213631667) (lf 819740898383806492) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694811) (lf 122605478772744) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255135803) (lf 8560280119092047478796) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378261) (lf 13087014976) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136309) (lf 11274813480) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 1004400584578973734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 6789149506826970382372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3162443) (lf 8560280135584721895466) (lf 1335435)) (node (lf 12282306727) (lf 819734305072136208) (lf 12282306727) (lf 12282306727)) (node (lf 1613957) (lf 9297996781644673400884) (lf 1613957) (lf 1613957)) (node (lf 13429788193594314407980) (lf 990868890009567240) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652997286160605194) (lf 3424633) (lf 8707908145663846449220) (lf 9887652997286160605194)) (node (lf 7315234853) (lf 12214255640) (lf 7315234853) (lf 7315234853)) (node (lf 132505178595473) (lf 8053768256) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662515) (lf 8117234002149041668108) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 107212853477404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639461) (lf 85769960554524) (lf 3825639461) (lf 3825639461)) (node (lf 68725987057693) (lf 1004384090159480844) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 9002758786880050085908) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117288054694580748428) (lf 113262784593998) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 101717107974313) (lf 1080956277062549544) (lf 101717107974313) (lf 101717107974313)) (node (lf 16443613413) (lf 1044957720505810986) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 7674674287159932289060) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3342675) (lf 8117459203021131530290) (lf 11074117765)) (node (lf 3825541157) (lf 131951059927056) (lf 3825541157) (lf 3825541157)) (node (lf 1712325) (lf 102266795671606) (lf 1712325) (lf 1712325)) (node (lf 1957999) (lf 1062939679260966920) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 107214463729699) (lf 9003056057440805912656) (lf 1171471)) (node (lf 15973302438) (lf 1080983764853276696) (lf 15973302438) (lf 15973302438)) (node (lf 2007251) (lf 14630518874) (lf 2007251) (lf 2007251)) (node (lf 13724936103172250566708) (lf 8707610877302113878028) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147990677) (lf 927836092177694764) (lf 12147990677) (lf 12147990677)) (node (lf 101716973625493) (lf 9298239962830412316700) (lf 101716973625493) (lf 101716973625493)) (node (lf 70925010313297) (lf 1099000914021089292) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609606975708) (lf 8707664924895688933396) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237135) (lf 756683904919994384) (lf 1237135) (lf 1237135)) (node (lf 137451504287898) (lf 7600878308063751618604) (lf 137451504287898) (lf 137451504287898)) (node (lf 16577798375) (lf 1004418177973239864) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 7748569349845961801764) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 7305793459875714990136) (lf 13355835527)) (node (lf 127555698237606) (lf 10469212184) (lf 127555698237606) (lf 127555698237606)) (node (lf 1053955576127045770) (lf 12482773050) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211049) (lf 1044932977064558600) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143082815497) (lf 89619862126608) (lf 18143082815497) (lf 18143082815497)) (node (lf 1369155862324903952) (lf 6715389547731715719196) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 16443482261) (lf 131949449314390) (lf 16443482261) (lf 16443482261)) (node (lf 16577880247) (lf 7674674273965792755724) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 100066497396790) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 98967321215016) (lf 101717107957927) (lf 101717107957927)) (node (lf 876579) (lf 1004393987374891044) (lf 876579) (lf 876579)) (node (lf 2023647) (lf 7674755343157132083220) (lf 2023647) (lf 2023647))) (node (node (lf 10805805200) (lf 702640714760290320) (lf 10805805200) (lf 10805805200)) (node (lf 4362444829) (lf 1080958476085624876) (lf 4362444829) (lf 4362444829)) (node (lf 13282160193960349040680) (lf 1004423676470984774) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309867) (lf 7674674288259443916838) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 8707691958588081111082) (lf 155659)) (node (lf 125906229469349) (lf 774698307187736592) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 1135001672419639340) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 1099000919389798492) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3441009) (lf 7674737355146901635140) (lf 10403029131)) (node (lf 3020251149) (lf 1080958476085461016) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 14630469696) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 1062970465587003400) (lf 1990771) (lf 1990771))) (node (node (lf 3422773267) (lf 756690501989851164) (lf 3422773267) (lf 3422773267)) (node (lf 8929061901273753084066) (lf 819740902141902876) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139083) (lf 122607894986760) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 9003056020057410568204) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946329101) (lf 13087211584) (lf 1946329101) (lf 1946329101)) (node (lf 31339772715033) (lf 1080956277062369320) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 1004413778718703654) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 8707610890496253411364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3293515) (lf 7674674294856513683506) (lf 1089541)) (node (lf 127005875314855) (lf 8855274904083629555728) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687883271) (lf 98964100087860) (lf 56630687883271) (lf 56630687883271)) (node (lf 132507057873069) (lf 801722100888010760) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743115) (lf 3187075) (lf 9002947965552190685254) (lf 95117487743115)) (node (lf 130303739125925) (lf 12482723864) (lf 130303739125925) (lf 130303739125925)) (node (lf 63228026216531) (lf 8053850176) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 6125057699778824273932) (lf 16846315699) (lf 16846315699))) (node (node (lf 29138736029701) (lf 774711505823563816) (lf 29138736029701) (lf 29138736029701)) (node (lf 64325255864357) (lf 119857237147676) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353243) (lf 801717703714160652) (lf 16980353243) (lf 16980353243)) (node (lf 8389566557) (lf 7674611227969055965204) (lf 8389566557) (lf 8389566557))) (node (node (lf 990879889489035404) (lf 119859854393430) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 101717040857256) (lf 9298239969427482083368) (lf 101717040857256) (lf 101717040857256)) (node (lf 16443547813) (lf 1004410480989077554) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 9002839860469435924516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 9002920932959310135346) (lf 13221798021)) (node (lf 57727112224777) (lf 8855364976076177129488) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557309087940) (lf 927841584031465526) (lf 127557309087940) (lf 127557309087940)) (node (lf 7449960527) (lf 801734195516096520) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956875) (lf 774698305241579536) (lf 9003056064037875679324) (lf 9731956875)) (node (lf 4362444841) (lf 138546787581976) (lf 4362444841) (lf 4362444841)) (node (lf 14832787605) (lf 16107044960) (lf 14832787605) (lf 14832787605)) (node (lf 16980549861) (lf 7674611223571009454092) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 107213927219244) (lf 5838675991) (lf 5838675991)) (node (lf 828761849185206420) (lf 6862963506918730334248) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12986944728738600452128) (lf 1004400583371014164) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056887) (lf 8560117993903508357140) (lf 1056887) (lf 1056887))) (node (node (lf 1318945) (lf 79169132363792) (lf 1318945) (lf 1318945)) (node (lf 4362559533) (lf 819749698234925100) (lf 4362559533) (lf 4362559533)) (node (lf 16040911015) (lf 1004411581708681284) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 9002947946860493013028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13745036271623) (lf 3309923) (lf 8707746009480191049784) (lf 13745036271623)) (node (lf 10994736881380184383522) (lf 85769960259608) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535523139655) (lf 102262634971194) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186193) (lf 891813885987192840) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5435957261) (lf 1080971122617221136) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 774704903586414620) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1135039055815114848) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122665) (lf 7453367388276404027404) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85232590957988797898440714) (lf 13087752250) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 135802102669479) (lf 9297969753449839362088) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 1004410480049553444) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 9002920916466635718676) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 6862945479326081286160) (lf 417827) (lf 417827)) (node (lf 8389042221) (lf 11543429164) (lf 8389042221) (lf 8389042221)) (node (lf 15638257833) (lf 1004417079669555274) (lf 15638257833) (lf 15638257833)) (node (lf 3244337) (lf 7453367402570055188518) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 7748515309948968140842) (lf 1106053)) (node (lf 6641602578041397330052) (lf 6862999522521609830416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 6863008549512073887796) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 666609712007053320) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3178869) (lf 9002902928456405270596) (lf 11476885643)) (node (lf 7315234859) (lf 837768490630152216) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192721) (lf 16912449600) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 6051198665889813790732) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 878301993364799516) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 837755299040804892) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 122609505796104) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 6789140490831622602772) (lf 16846250171) (lf 16846250171))) (node (node (lf 86322065875085) (lf 786467) (lf 86322065875085) (lf 86322065875085)) (node (lf 35737953542169) (lf 11274993704) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315693605) (lf 1044957720237375526) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 7674728338052042227762) (lf 4630585349)) (node (lf 127005875298439) (lf 927820693310537744) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165191) (lf 12080382004) (lf 13893165191) (lf 13893165191)) (node (lf 139104396091565) (lf 1098959680723648520) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293082253) (lf 3359103) (lf 9002947967751213940810) (lf 95118293082253)) (node (lf 129753983303844) (lf 131948912050200) (lf 129753983303844) (lf 129753983303844)) (node (lf 12470512451469747699730) (lf 138546787582016) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867123) (lf 7231862344203410636812) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182836929063844724740) (lf 107213658521640) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7852171285) (lf 138548935098396) (lf 7852171285) (lf 7852171285)) (node (lf 138553297944732) (lf 882782499154460684) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067245789) (lf 9002776801278559600660) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614215221262) (lf 119859854639194) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 3959840811) (lf 98967589650476) (lf 3959840811) (lf 3959840811)) (node (lf 7449944167) (lf 1004418177570586674) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 7748515306650433257508) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543577607) (lf 3277149) (lf 8560235103986494619698) (lf 1543577607)) (node (lf 57728185999369) (lf 1080943082923098128) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979607051) (lf 1135007169977516086) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974511) (lf 990885382684229640) (lf 1974511) (lf 1974511))) (node (node (lf 1171595) (lf 89619861864464) (lf 1171595) (lf 1171595)) (node (lf 7583834157) (lf 6862945485923151052828) (lf 7583834157) (lf 7583834157)) (node (lf 1810629) (lf 138554572243056) (lf 1810629) (lf 1810629)) (node (lf 1135041812513980596) (lf 9002776796880513089548) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159251) (lf 1135014320024813612) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296204436) (lf 774711500656181288) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 843877) (lf 1004413777510744084) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 7674728321559367811092) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 79172890460176) (lf 6509830173) (lf 6509830173)) (node (lf 3959857181) (lf 837764095133827116) (lf 3959857181) (lf 3959857181)) (node (lf 9076870068535266164902) (lf 1004418178778546244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 8707908128071660404772) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061023700435124228) (lf 3228009) (lf 8707755016679445807160) (lf 9740061023700435124228)) (node (lf 11611234443) (lf 837761893560287256) (lf 11611234443) (lf 11611234443)) (node (lf 61028197556295) (lf 12483035194) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991999184976) (lf 1062950674377408520) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114908697059469) (lf 107213658325016) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031319405306755432466) (lf 774704905868115996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 122606687084582) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872496543863466164280) (lf 8560172032700990390284) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698127515) (lf 107214866939962) (lf 14698127515) (lf 14698127515)) (node (lf 828762948696850582) (lf 819747499211669544) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990887) (lf 1004418176631062564) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 8707800032884510294036) (lf 8658034753) (lf 8658034753))) (node (node (lf 1466531) (lf 756683908007133200) (lf 1466531) (lf 1466531)) (node (lf 11658900732827557789724) (lf 11543707692) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16175145129) (lf 1062972121162809418) (lf 16175145129) (lf 16175145129)) (node (lf 3227955) (lf 8707755006783841157158) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 9002893906963499352106) (lf 1138823)) (node (lf 8412526040113556504708) (lf 9297969740255699828752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221259480481796) (lf 837768491032854580) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930605) (lf 828739301008310280) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3309941) (lf 8560226106682844512324) (lf 1155085)) (node (lf 7315234853) (lf 1080962874132037656) (lf 7315234853) (lf 7315234853)) (node (lf 12396716473473078771728) (lf 113257751363648) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 7305577262904345001996) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (node (lf 7852171315) (lf 10469507100) (lf 7852171315) (lf 7852171315)) (node (lf 1810525) (lf 129757338238984) (lf 1810525) (lf 1810525)) (node (lf 68727732084829) (lf 8117306064141126238228) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506840682645) (lf 16107724912) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953443865) (lf 11275272232) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906709733) (lf 1004410480452206634) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 8707628904894762926116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 8707746006181656166450) (lf 2483200005)) (node (lf 3825541159) (lf 79172890787856) (lf 3825541159) (lf 3825541159)) (node (lf 1630405) (lf 927840485727911988) (lf 1630405) (lf 1630405)) (node (lf 1080994218402152620) (lf 882795691481792520) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774698310208405636) (lf 3506559) (lf 9002956978249003581520) (lf 774698310208405636)) (node (lf 16040419495) (lf 786456) (lf 16040419495) (lf 16040419495)) (node (lf 16309182611) (lf 138552290541646) (lf 16309182611) (lf 16309182611)) (node (lf 13724936103172250681444) (lf 8560027917512914272268) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312403) (lf 1135014319756378152) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025331) (lf 1134992876326535196) (lf 134702591025331) (lf 134702591025331)) (node (lf 778327) (lf 1004418175020449804) (lf 778327) (lf 778327)) (node (lf 141304224653533) (lf 7674647256766074994708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826977) (lf 138551552344160) (lf 1826977) (lf 1826977)) (node (lf 102816351084699) (lf 8855247897879028072492) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449927751) (lf 1099000916571226162) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 9002893903664964468772) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 9003001997752602951730) (lf 4764852231)) (node (lf 128105521160357) (lf 756690501989793816) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328519691862294538) (lf 100062001283126) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1958119) (lf 882803388063301640) (lf 1958119) (lf 1958119))) (node (node (lf 1695887) (lf 13087408144) (lf 1695887) (lf 1695887)) (node (lf 7583637521) (lf 756690505747988508) (lf 7583637521) (lf 7583637521)) (node (lf 1613973) (lf 8855419053356566134862) (lf 1613973) (lf 1613973)) (node (lf 8121147479) (lf 8707664920497642422284) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 107214464090164) (lf 18143619751945) (lf 18143619751945)) (node (lf 93694038668630720082395158) (lf 9297933724652820332584) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942183) (lf 1004423673115541524) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 9002893894868871446548) (lf 2056439) (lf 2056439))) (node (node (lf 4362346513) (lf 6862891436130552741904) (lf 4362346513) (lf 4362346513)) (node (lf 8389091357) (lf 11543248940) (lf 8389091357) (lf 8389091357)) (node (lf 66528037642341) (lf 1099000917779185732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 7231925408891845099558) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2885787659) (lf 3391851) (lf 8560226100085774745656) (lf 2885787659)) (node (lf 129204227498123) (lf 92367030124568) (lf 129204227498123) (lf 129204227498123)) (node (lf 100949364644900102929432590) (lf 9298140900131284402234) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856721) (lf 1062957271447273480) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114358941237388) (lf 10939269144) (lf 114358941237388) (lf 114358941237388)) (node (lf 102816485367955) (lf 98966515908636) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398278171) (lf 122609640030271) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615723) (lf 8707754992490189996044) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111115) (lf 1597504) (lf 14698111115) (lf 14698111115)) (node (lf 1107986125593821334) (lf 837761896110571560) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925315) (lf 1062939679261450276) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 9003001981259928535060) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274414894044227608610) (lf 9297915697060171284496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516151) (lf 927836089292013612) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 1044957723055947856) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 8707908129171172032550) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p33899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ee2d591bca34f07d48d345858b0a46ea8cbc1f1232d47ee22380fea3f3042417a9181027147de0b191f590be1ef645487bca3e7010421051f1827247be8c78420a3db042c5bb51eb8aee1b5a026c04d029547a6401884f90ca213a400c8a91001479e32b8684a3cb09d41e151e38d86478621091df9036227a8eec10916ed476e3db889ea3b318b43198586a3af1dac16181cca3ab01ac2ea843aa3a707dc38787090629474606d80d7005910862048420a39f14ec3be8550a1bf05f486f51cd85a20b4c51e51cb8e1a14cc3a351c981a644428e3c1f10b9645b400b82388ca71c3c1e245558a761552328c6530ca2161a552c85f114f22a44534a75954a471c53c838d14e9471e1d1839316e52a961d2839107422a9247bd1c711ee0e8c49b51c7874a0e8448051c5816e06b2719ce330326065470b4e339c66063c71351c18b9617e28c6c5b123192dde2048041026e463c2104aab96ee2aaa495d1c1125546ce8d98b2716360f3c57b51c382e602c40d2493d8efe18dc3a2490b927a263c1cf890aa383263c1e88976a37f105430b8586a36746cc5f483d117b546f602382b3018946ee2bc802304711fa640787e896ef46ec1cf838b16ed46ee5c8838f18a92aae5558a7f07122ae28dcc315005a0a040be83c8a36f174c2e7876aa36b09d41e242f583de0bd28d9c3db07ce31ba8d8c70f078d46be64a8b3507a231ea8d6c1f10b5603143188586a35721ec3cfc8590f3d46a638783c8a34f185c04d8286a34b079405b8100843f07c42d78343043d468e151828d1da946862c785e8a33f0b1c617c65f0cb6161a20ec409083930760f6807f04e530662c78420954303bc0798e1e952b0e0c54a8aa118320e8c60e4aa187160e4c6174a9587062a8454a838d15314676025814aa337332466b8521199d107e01e841ea33307b404582729037216440d51978b62013c10e51958b5e1b5a3dbc8590f6d464e0238216a323011c10f518f903a1ee640787b8a31b013c06250f18baa43c28c5c59f0b96086a3a6c0b701621d34032802ca313102420fc595083d461e0758a44a30b164c3968628a307440c3e651818fea1ec28bfc4130a8a10ea8bec08b04e11fd645787f4a2f72fcc30f8cd2a2f307c41a3804b043945de8bb859b0b2e42aa8bbcfbd0b263efa8bad1752142166486451758b2616548515173824a13021b1c3ff06c545c601b841f00ea45be3cc8814a2db1694062516b806e107a033c41300ce037c21d5159882615148ac8d90a2d30d9c8785167805a43d4184837aa2cb16948b1c2ad22c3011c062515f81261192385c4970922290a10dc70b0e12161a062c1f1043503060608019018945760498466a1e307cc87840278c26119c23180270e22161a244c54501be12228adc09308d14566035843aa2af1c4425d851881ff034c07f486390ca218a8aac045220a00b28a9c7170ca21daa0d7c5430e321daa0d6c1ad037206ba89bc56b226e18a28a8c325021204e28a7c591040545362e180630865452e100914980ee1f3c3ccc8b10f31451e32b8688a28b1c3c3b55143909222e43dd5141849e080289fc72b0c5144f601880eb014944ee125828b040144e62b59137910222bc434513583d200ec1548204a267107c898c629225f205c442c8a3110944b639686c48fc344b43f0478f8f1e2274362512d915e204a895c1910151108e2cc8041084544a633e86790ed5449e0858138a24b166c19c8204a247075c0db85510f8a22e442d5121881e1a5408584b8a23f04e488ec7d30f6b22343da511b832202aa88cc14f0dbe059437c91178f7e21944555115837a06ec165876506f9444e307858700520a1a888c6570595443e1ff814d0dc20d9437c910d8ffe22e4452510b8e1a1462884c5a50431220e04880ba8c57105444146278c561564313468da20a052a343c6870eb61a32441c6170136119a3c5c71707891e1e336858b05461cb417387ed0fde1e1c3c5888310ee188c2ae85e6a20b045c08a81cca1cf07c41a38259042d168e2d185a91fad435e3fa88af112d1f6688287d889131984244482f8a8a1984246474d832e067405881cd022a20ba3a5c74b0eae1d32417c1f3017a00b40cb819d21ad0d160fb834521cd00260048003105d43f62a28488904b21644124827888e3ada40fc8af104d1e163c2881e800f001c002831f21f9441e40f9105915e21ca881c8af0fc120864108828a02717fc2fe901290871e3c421400180120004880c5bb086143fe2f488758f0e21d287ec3b70d2e0bda3fcc78f0ff120863c38820905f17f422e47938f2620ba87dc8af0fb143e63fb87e591461f9287bc1f1043d1ebe2de85e88c8b224c3d746418c8a15bc32050f582b2055c01650f38d12167c34550f180d608e2877c33d02320c42876c75b21d709dc1644383870643ac1ce8387154943ae1c18c55070a2ae21c1c39907060e5c5554ee99dd203a473950e98cea19c484450e782321a9c18850e5837607040d54319863240bc18f908286330cac18c9054a1c706f40e181aaa1c30d9c1d6420183d2080286fc75704f60f227d0cfa106560c641938fa4a1bb1d5c86dc175078d436608c802d0b020c4a7d0d0d9063e0cd47d050d99f5e0c6c81850d780d2073286ac25905753a5e86a90d7006200d474b50d7a1aa38b401d8e16a1ab00cc01c803f1c31) (ReplayFast.packedGroup 6 0x219a8aac09103ea4552966c09101854b2e2268268a57f0e4c95f52c9872605343708364a2f745ec66752c787fa1c0c326886aa58b07740b252c38dbe1bd2960c14d029e2f2295fc14d2575048e0b881a4823f048c08f81cca57b051c0d252bb8eea47d60ee91f4a573005c00f80c2a56f05d40e6526981ba195493452b582ea0f22959c7570e261c5c8798586a563198406f848aa55f1104132528982aa4a22956c34124894aae18b92991f414836383920ca55305d48d8525782ea495a953c0db04620b2a89fc53b029e44fc2aa52a58b4e1b5a951c05904494a36330928ca5430b1494fc1c706fd4a76221848ca53711f4419c83310c14a6608c830ca52f0d8c94ac8050ea94a4e26084eaa5234744165528f882e105428b528d81be0b2a945c17503514a263728362a50f12248d39170a50b4a140b248378f8a20da93fc7590eb649fa942c7bd0f854a0e0e1851aa50321d4434527d844e0b1c162876524f949fe11382cb24fb071c1be527b8f6e1f9a8b8c0df22e149e62109277814a49d63d6881ca4e721d440a527184421764133524b8c6e492a937c1c3020549b631b8688a4d7079491b430584f60c12934c4370915499e9118420a4cb1dfc31b9146a4c7176422752618096087292fc76124214976424885b0aa9496e1188305860a00b292cc1e5016e03ea92bc2752351495606980faa4a705c40b9802ca4a305d48d4524f8eb21d7c3a4524d8f5a222a925c70f0e91492638983c7248f1aac3b55245809643da91dc1752475490e38b83c8a4831e0c3e68204a47f09d490881c3235148f613a87570eb60f240e19210a47709d490892398ec20f2291bc0d3020548d614e8ecea467078c3be8554a46317648f3522f844e48b61be81c7222148ae436884d09ed47d62aa91f502c948a61108264a44f0b14165865b050d489610192238fae2072910c0b501fd487e87a837ca43b1c6428e521b8bee1a2a90cc6350b0d485e05a80af005909c68818270a42b011405e430b8e2605e418583caa427034c908c2750591483e2fb8686a41b05b4285520b81a64692904c5ab0431481e0bb851aa40b060438c851aa407218c2aa520181a60b228ffc0d322f947f604980c2a39b1c3428d51b98f06204a8c5c0d304ea45f632b82c8a2e3198416445098e0214223f4c7e90f9145ae02591518b4a08728a7c86b10b544fe3ca885aa277167c2fc5133836e21ba892c6550915448e2cc91e2a237167c8e051138a4e4752441c65f0bf102ee44180bb221f035c162510189521a1a86cc657058d306609286b106252aae0fb91b88e9b01143a6490b8a76448a47bc4092265230620491708aa31dd42a848bf8072446a45ec1f5222522ee2c9913e91730e4c88748b783ee436245ac2cf239922ce01b8c18916323dc48548af94ea2aaa454c1f32315228e204916a913b18148be489388164402432c03f224921660f4914e804f1054013483580824542408c591227507f60f481fc84df07b4137427383da09ca138c1ed04e1154e29d85528867102c219436587fe0d92112c1eb0449088e0f5822288bb103422e436187fe0d821afc3ff06bd080e0f4820283ff07a40ff426d83da09b2102c1e904090bde0f782f685e707bc179441b8812106a25bc40f096d10c620584308967103c25944b5881e12d2285c53d0a1511f62a0847c8f8b20443e24805902220123e0c8110f8106de43281b6901f219441a47bf90ca1efa00ac80f00292036407880c8fe7203c3f947d7901e1f5a3d6c80f0f591e8640787a08ffb203c3fe479190b21e4241ec85910791eae42c87aa908b2164422489191262242419c89310652136454884c8c0f22d4303488d916a22ca403c8b5100d21ae45c886a8f2b22e43ca48539172214a424c8b9109120c645c88308fff22e43ff487f911a227242bc88d10ad05be451816e90ab228c42a483b914620ea415c8a310551fbe45187ee8f4f228c3d34839916220e23f6c8b10fd91f2e45787ca8f0722bc3c1483f915e20fa3aac8c10ea921c645d875490df22fc3aa486d917a1d52435c8b70ea9181e43f86068ad721b42b5486990d615aa3e5c8690ad51f26438856a8f8f21bc2b541b78f9206da3e2c7cb036d1f0e3e381b68f2b1f140db416f8f8605ba00ac79500291e463c880148f1b1e3400a47898f1200523c1c78300290ef61fe83bc8a1314f428444f18a7e13c227ac53f09e913ce29f84f289ef14fc27b44818a82120223dc54108f511fe2a0847e88b7103422d445f881a117a22cc40d08b112e620784b8a3ab14ec2a8454d8a7615322a7c53b0a9d473e0f191cea38f096c8e3510b8a86442a8dfc1f5237d45a62ea9168a32307c48c8519383e2464a8ccc6052331457e20a915ea2e71ac48b9515b882a456a211c409084544d62cb9134a21307c4884515d882a45728a6c40b2299455e2a191568b4716c42d150e78096439a10ec1f10439085e0f88216843307c410c448d8a8a123228ac5430a2911ae20a846a88cb10542324463882a118a877c1f721dd121e2a28486890b1514242448b8a8a122a11cc1f304710a1e0fa8286861b07dc186431183ee0c42260c417098143b606b90ec862b07dc18a430f83ee0c3a189c1f7062510ee209843a88cf10542334469882a11a228ec5430a3914662a185188a2f150c28b451b8a86146a8dec41323a9)) (q (ReplayFast.packedGroup 6 0x384ca0484d70986376c70280410b32042c34a940ea8135054a0454218b5e4642a0fc4fb283b457c6fa541b8a864fc2a0cc52315795056a0a87630eba505e2708746a82b382c0df81c51ac206a40c98a66a8271d8c3ae94118da61d1aa07c13723b7476c362540d86f60df417e822f0b0d50267059409157e502e2908ac4a813150c55e5407828e06a2a02c7630eba1d1a898c5430a8a457c231862b08ca4fac6a185fb0aea369c00f8e1122fe0a646f4840b0b2a44c420f54038a8633042908cc4a8034fc427553ff80964d7a9fec7690eba1a129fbc7a70f354fce2be8642a777046c260487990fe21e2933c5ab24c11ebe6a1858f27e6499c9fb8d2700821084409881d102a43ec3dc87d710ea1ebc9fd93fd1a8e13646a0819302720c741948d311a660eb487093baa7fb0cdc37882031a6634a41d983ad04b24eee1ac8d2b277634129fdc543020a042c0848d3f1a621ac426053f7a4ce350c2c781bf038a136c27084c91a8206ac6a38d3f0e5e1a549fb8421103221fc3628335063e34a469893f9823246729fbc0371a09499e6a1858f0ec607240df81c50ece499c02180411a52349c9fb834d068234cc6a383c706f61bc445792bd040e46ca933c3171a864fcc2c792671a66108440e88150f721f5c43a82030f5e34a43788d47069a0d0c6938d31021204e40c984d91a81499e18b93f30b1e4fdc9338d28a7ef0c5c1a383490676349c6a38d3100824fd634b810927571084409881d10321fd43dc93aaa7e7095468253f1882e45ca9f7c81510ea20743d085bb00b6179c16c80769a7734ec8de8d2aa7db16ac92253eb8a86151497cc60d08c51ebe2c7854525f234ec8de87af1a554fa65f9852117e14f9e38c818107914f962ca937e8d3b1a7438182f6a7c7128c24553e1954a1bd28a2c77f228946068c082f6a7bf49cc2f353dd84aa4caa9edc06304454a5e3709296a6ef02049bb42a58aca12e2102c2a504094f66085819109f64bfc25c883f0f454f5e88f9134908b21143fd53c9896e00342195139a2724f229eac337031e449a9e9c70d0a294f46307863e840b0ccc0c7911f04094f3e3068466a79b111c34353cb8c2e11a29e4c66b0c494f1e04080a4a78b4a541b253c38b7a016411153c18b76016c21853bf866e44b40c7889f0f6e449a9dec36704714eee2de92a2a77316ec2f453b786ce0c429dac6d10e894ece04c809b07914ec6021820484f709ec0be83c2a75f088c17387ef0fb54eb601280c2a75721fc17b883527530f7c36253a790d64e9645286f8a747009405f53a18b361a5c10182f50fea1f329cfc1130d3e12e29cec5fd0c514e6e00782f6a7330f4c5da4c7f98fe320c2918b1ca72f21fc44352fd8d3e4bf29cac2f70ffa1f229c9c7f5101101760f5808300ba00529c8cb09189a0f44623538f9036108a9c6c7830f614dee11f937aa71743ec11153898de246ca9c3c16116ed4e162ff8624a707007c05f53818036009405e537f884244bc312537d8bfe18a41ef9198a25b1a54896537b88020b8a9bcc6f10d854dde27d845ea6eb16ec02d85e700ee125421853738b764c229b8c0772356179a984c6750bcd20861db9308801311bc004882100014dbe43985e6a6db16ec2f3536b8d16040433a80ef149d4da68b78420a6cf00dc210916f00ed4d960219266a6c7095403c48238f1e208a3f4c6050fd246629a2c03126894d861c983a317854d7e2d7834d21ed4d762fd863ea6b715d4321535990021f0a9abc5750c754d56331863ea6a7046418a5351829e4b0c9a7d11702c54d3633185e6a69718348ae533d80864cf4101534980b601e29a3c6f118754d160748076a68715f436b534181d24cfe3c187a301414cf63e7887525f1499e9338202a677016c0b08078a65b0104210932d10294ce62ba85b522ba11b4218533780fe029299ac29f04014cce2368892a663206c210532f80ee080416c85e6a65b21d4995c66d0bcd4ca6427886ea64f00d41918858a64b17fc3e553238c0a1172990cac3263b4c7462d5203a406200a98fc4fb165d4c761c5839319294c6e2378a42939b27341c689cea23b0424190911ca6331e443ea53178c1a456a98ac01f0179120e241862aa62714348ad531190061efc0b1530f824a1ac418a530d8c1a18ea985c8850c454c26001800504e643e417b530799660e4c629530597d20e2c5e74bdd851a0edc5ee53038b1619b431253018b560acc8c84c2787a2309a97fc07f015123de2ca88f6983b0edc2ff8c1ca5fb0edc17b51e9a3d24b5a57dcafd15f60f4c582511d826e447442c52fb80b610ca97cc5bb23414bde34f8113096d4bd643f87d2a5e71b940aa92d725e347a427b52ef8b5e0872892c4a722494bb61fe870310d54bae021841b24460802923c1f503e60b1a357c6af248d4ba67a5908306723e9a875c02d23a243aa973c6c90d9e30ba972c2c9059609e4971c22b0b0d4b863ac87650d094b7e36f814f09ed4a6e0f080c92536155296ed16f0839498e36f814f0eea07740b187bb0f7a1efc424885f115613dc2aa86f90852123c93152db83021c6428c40cf819e034401652d98dd20dfa96bc6e502aa0d9296ac14f0dbe13d2969c2ef0d6a0d52968c59d08414b3e2908cca90cf219c12a82491f55219e73a824b1c791d4e42f8861114e224437c87530ced20162aa92c9100a) (ReplayFast.packedGroup 6 0x382c2638e050216126c2108813103a207c41f87ad097211642b28da726ee511a24dc50b031201742a384c71c0a042c705944d1bb6350c2ac855b0b2a12e4708884110564ddc9f58df48933142c24d8499289a376c2948d7b0b3a01746a1803d0a8e15a4210454789b2142a294c50b09b214a42a38d61031251346ed805d1a8600f4204850b037e07142a18e0b034e2bc42638e050ad2107c2108e110ab64fac1578df527b2369a2b4c50b00ba151c2638e051c163584a268ddb1a8600f4409881d0f5a11640548da70102511a2a3c4e10a1514a62858499093713846b0449980ba063c6a144718b3a4ec222cc05d1a8601fc0f6944d1bb600f420494090322042c051878300de34720c4d44d1bb601746a1803d0a16131c26c84e11c0a382c6b084fb032237d4a1593eb1b4e384414c92ff24ea462202ec50b09b2382c2638e05085e37d427d805d1bfe10bc6fa8189088637a2217c5430a8a457a0c4c50b098e3814a268ddb09c2358402084d91c161074409883f021612e42b48409103a5074043842d002a1a6c2ad856500ba37fca048d03037e071429c808b0112369c0c48e110b4e183c158863f095206a40604189902e221440c8857031214ac29481d10e5250520c4c1dd283e5052043c5430a8a32e202ed44d1bb6142c2708d6100821364705841d102620fc40f84c71c0a042c02e80871bea13ec23784b90aca1162043d44d1bb6142c2708d6100821364705841d00ba205441c8813107e2074a04941d029e131c702810b0812340c29c942b1b4e07b404381890abe10bc21584b9002a13fc04187c503ba076424d4189810e51346ed8543262e38442ca942b1b4e17fc0f68769091e1d74341850b098e3814a0e84e11ac2010426c8e0b083a0174276881910ae204ca04814f0216102435a8d030a721514a2887cb0d3611c424c852b19ba07440c480cd0f89126629c85430a8a151c43588a50de633ac2488ce088e3150c2a284730931021ea268ddb0a864c5c70885952856369c2ff81ed0ed2123c3ae86830a16131c702941d09c2358402084d91c16107402e84ed102a20e440c8857102620fc08584091a0614e42a2808728a21f2c34d84710a8e51043aa84998cca337a238c5390a8614a467487290cca1d52043c4ed0abe16fc21584b909fa1d542a3866f0931017640e8813281250740a7850b09b2382c2638e050a8a37a48de8d9703d6021c27d94511bea1b8c02e885109ed021e2a28de9237a365c0f5881910ae204c41f881f103a5024a0e814f289a376c28584e11ac2010426c8e0b098e381408584091a0614e425c85650d361a6427b8851109e01746fa845908be0334238808910de1f142a381d10a5501762a291bd1b2e07aca04941d029e51346ed850b09c2358402084c71c0a042c2048d030a7250ac6d3805d1a3a057c02c87c5010e0052a28d41d0a16136470584c71c0a51346ed84090a8613ec2578df528564c5c6d38e110bfe16543e5541d8a861514a0e850b09b2382c2638e050a8613ec660544f8a861d0429b544d89ba142a9fbd3f700ed511ea158df4a88311cc2a38754a83f1de43b88620a2631a548ed91268a17142c6ed941f09ae382c2628e05088e37fc2a1854522be37d427d85430a8a44c465c541f8a16376c68e84d71c16350c0e581bf038a137c6b081a70322111c6ff80fd01d6278a898c46f087e37a2709c0fd1b7703ac521450b9c26142c0208d610992381434a803d1a8600142cc85430a8a136c705841b102620fca0f84b88a17384c2cc8421103221fc6dd86952262510419b86c2810b07748ea885f10b61ef4429879502ca142c04280e301455106a048e131b761a542cc8421102620fc898810b096e04a425684190dbe13ac28f944106621aec0969447289707743ba91d528932a9437c544799a614d459854418d2a1664210881910fe20743dc943f8a8650e689394278d8a50960c29424a263384c6dd869528721664210881910fe358489886c5284e5102898d43f1ac2384c6dd94390d76136c70584fb226237d2a1fce131b761a54a1c85990842206443f86bf287e509e27d872b284e37d26ddce130b32108440c887f10261fd440e85431c0a105c8b98dbb288a13246b054458d2e1ee42cc8325106a042436283df05ed50e670985990842206443f881d0f72204c3fa84092812340c2a194391c0a105c8b98dbb03de1a5c2618e0b09923584192883502121b0c0e8818905ea511429386c4a88b14e42a1854519c633740aa92d5019a510e42687c2a873384c2cc8421102620fc34a84b902163584a1c944189b6382aa1fce0b09b63582a1ec14f03ba1dc48fb91d4a87350e4709543b874a4462a1cc59908421a5440c887f28721cbc36254398b321084409883f0d2a12e4085940909662064195872f10ae21fc2cc84190a52498c35f54378f1e20629adc56d26b550d661b8aff0a4630d2a19c59916ed2936075846f149950c614e8d7aa85f108491193b0a85b150c2a2846508c600942be84c0a857150c2a2809b0c2e11aaa14c6a70625509e9f58e10a84b1c7429b541589de13b423c8477226550262a19409282a1c7429b818509b6135c26184d91ac2376c7028e1300821664a11c10b23de04caa0ad41528121d8c3ae8ac509b21d12066c0cb019a1e0aa0ad41509b65022a0acac51ac250243a08e13066e))) (q (q (ReplayFast.packedGroup 6 0x6363b481cb117a08ac165415387ae4ea2030c0e924f1004e00984db00c105462de8480821f16448a0410d9bd646f46cc40e78c1e0a1a043c5bd0b7602166b391bd1ae101860098d5700c202146ac846f1ab2027c02e876903961d740df854526d502160438d53007a01742c78421102a21d440c887f103a1eb404081110a3e150c2a284d9098635946ad8695010a178c35f86630e3a12ac29b80e1030a028a042cd53007a163c210881d0f5a204c3c28081081a044467985390de21bbc683805b278210cc23c84ef108621642828503132e240c4858084810f111c6ac846f1ab2341c04f81cb037e151470940619aaa018421f8d5280c301746aa803d0b1e15148de8d4b0222108440a88750486341c02c93670dc603ac6ac4013813e01740df81c50a72151424c80131abe355c67981a71aca1034040858d010e354c01e84211026207440a90fb103e1e843d688750222018422f85670c02180c0868d55237a352c683805901ce09143c191a100f208940a886ed0de21bbc3aa8162821b35946af8d530b1a00f42108813103e020404f81bf038a069c030845f0c0618042b3856508b604443c2840d08f2043c086843300b6341a086c58d007a1084409842d021a1e0a087c4ad09d504360a9858d007a108440c885710fe33cc29c85431ab6105c8b98d4f021e043436f8840821b13d4428884d0f8a21b40c6854b0a550186088858d007a108440c887f10261e142068cf30a72150c27d85011ab6105c8b98d4f03de1a5c08686ed0dde1f2c300845110de213c22e84f109ea0184218445d8a8a336c2918b38822315142de85bb1a9646f46aa410d8d2e2102071cb350a463342043c4c51ab613ec2238d59013e072c0df85430a8a10fc6aa8d0701fa2932009c4df0ad2126402e87630eba132400984090b1e00f404380e31be237e434a8421102603b43e581e903da07bc6b98da31b66156c3a18df70e56268a076c5450b7a16ec6c791bd1bc1038e01e805d0b1e102426485390a8a02040868cff1c12038c4598813103a20543c290fb103e1e8443a845f08ba140412a80ed1bca46f49e18d9281db16ec02d847701da10ca086c03d0a524dda071c4c91a31021e2b484990026017426480871be2020468c80e901c503b62f480790dda1bbc99492d481c700f42c78421103a1eb40ca80a2810f15942ae85690932004c01e805d0b1e14e42a284211026207441f87ad096633f46fc8d1501da12e4007800d021a0444043864f0a92363c8de860701ce1c140719367014a093c12b82891ae6439c6e24705906e11f2073c03d031a039c0514607891e113a2a4c81321f606c2076c03d0b1e108440990fb0f0a15742a280ed278237848de8d8f090301640d8c245044503b627f870519fa00f42c78421102a20e4409881d0ace102429c81b10902330c2588549019a01fc07645498a8a12c442c80151bc201648de8d8e81db193c67e853919a21bb4377886f10e2203c0db860708fa03b433584a0890320fc2b2810d096e053c55f41b18c9e13fc382803d0b1e108440c887f103a1eb4409883f0f0a159429086bf0dda1bbc435886f10b6203c0d884810a9213bc57841b18362032c39385548a93203c0db854908f91d563e0875495e315942ae93c890b312c421687828e4f00f42918493014512ce2b48499002600f402e858f0842204c41f85650aba02042fe860509f6062425984b9001a2bc470a8dab1b7e156c6c18d25102a21d440e87d70f4200f42c7824f19c221642f3872700f21dcc1ce935095e3159424c8569002600f402e858f0842204c41f84fb0966206443f8af1108133862c7824f0bd12bc637888438a86331c9318abc905b01cc051471f86820d1c6d64013899201746e98ddf1bae163434a871f0de2370466f80130bfa18145788ddd1b3e35bc2d582af0f270d1c922401389f610349bb882d0f26210c3e380130971337e2a285bd0b7633766c591bd1b9d2bc667c805d0dda1bbc01d86950b1a34441278af1108e1f5c14e820095e3180429c860310de213c43184fb0102150c2a284b3097200340a9811109ee10a4227848f0e4e1554a0a8cdc8e4f063407393f701451c7e6ef84c91bae1a5402e858d19f214e45788d6f03d21c7c2ae8841113221d412585e88e3f13ec34a858d081a4ddc416879310fe210c3e386bf096612e42db85b90b761c7c393815324552bc62c68cdf1b5e13ec34a840d19f214e457884b30972004c0a98ce126ee20b43c9887f0f8e1afc2db85b90b761c7c393922a99c317f43028ddd0ab6367a66fc69503122bc641f889710831cbc35f482b8a8a366c8de8dec8e53150c9dd46f382320c4a2b4c49900ba383c2b484df013e37642c68421102a21d42ac81cb037e151468d82550bce1bcc2218dfd01fa1c2c8c346f380ba1264707858d0ab23764210881510ea346c6f3844f00b61b8e2a293670bce038433184aa8ad300f426f8dd88ab716ac15792ac8ab315142de85bb0a8f36548de8de68a53207c40984208a1700f405484d18f5a2074210449b8c1e18f224cc05d09c2357c6ab80810542126c2688d530b1e00f4210881d0f5a126224dcd5f013e06fc0e281a70a86356c27d8195165d12660ca80a888b30a3c6a6418989f64e7a02ec50b00ba350c24c8289031235849ff943083130624a268ddb00ba350c01e850b0a8e) (ReplayFast.packedGroup 6 0x1042108813107e1fd40848b7705ea05741b28803098e213c41b84f7096d21a61ac83671b62042417a48419086010442080870b7616f439385b90b6e155c2af85b523c61bbc2ee88691b1a45fc221915900a61d54079936690d30104210881910fe1b148f1838110b214e42a291bd04b21c84436880110d236c41b0833b06ce2d82434c0410842204c3fa810905ea4b245bb48598a8a33ec8de8cf69083155c2af8840908716ec2de85570abe17640c6834d010e1384021882b1083478c21085dd24491f1e97a82028c43205c44286208f5f36c48de8d868e4f16f42dd871f0f5e506c3aa8727006620dc08587c6906f15146c991bd1bc91c9e2ec8727069920462a28c3f09b2148c2ac47af8b7a16ec38f872702221ebc40880331a25204639381110b7616f438f87af1b6204243aa87c782c216ec2de85570abe4e1c09b8cdf0f6e137444f937910551ebe2de85570a8a46f46c38d0b087e04240b08b7719bd1d562a28d13237a342a393c4e10bb204a428280870b7a16ec38f85570abe20ac37884df19be010c8f1471f8a8a370c8de8d888903093c99343a98a8a34ea026c601069a0cf41b392990232004c3b181bf038a0f241d484810f5e34e40d5804c8d7f088c303d0fb0f2d18162be85710c850ea60488045067a04640fb836721de160401682290751021e2a280868c031da40e582ca8ad313841a6455b8f5e34e2278c24b00b90d360c6801300ba349c6a4834d1ac6156c278456786ce0c3a2adc59109ba354c0218421102a21d440e87d70b4e18044088d4c89e3359402e818d1a9216442ad84f11aa5156e2238d650ab6150c0098d27069a358c98b8d57081a01740c68d490b2207a40888d590ace354c2d4856910d221d42c8824b261118062c881110c1e0ac4125934d0c7d15a62a180131a4e0d346b193171aae1da43ae85fb0c0a3534158868b0c7d159e2c884f18086108440e87d704960cd4101434d8026349c2a1854509e206346a481e90ad20d346b2855b00ba04442c8840d0f8e206c2b38d59088e354c2b5c0430841159e2b481111aca156c206856b110a19ac31085670e56354c26b8d5e8bcb150c2a2809308d515a62fe85ff0a93355ca158d4c869b06346a4805d069a13746a944f1a2be355a1a6c5910086108440e87d704964cd20c6c50500ba0d34278818d0a92358c2718d530b1e13346ad85af0222011c3b487630eba07142a1854522be355c2fe856921ee0ab434283c90cda178e6498c79079a30e22b4c40f0686353c0f7869f0f8e206c4518d068a93138c6a9858f099a356c20785af02224c048dd82b30e820d0c11d86410c86353c33185fb03de1a7c94085e6831b1414278834d00ba1d8c0e285490ad2358c2d5930123760acc19d83c71a0e063426b8d52831b353c0f785450a86457c6ab840d1aca156c2c681110ec61d9c26188b30d66204c0c687cb0c0a35322b4c5050bc615a46a945e389ae0d322b4c5050a8a13c42a18d6522be355c2fe840d0ab601742c681110ad219b44cd85668ad3186c9fe45678f8e206c20d455b8a861a5434b8d5b27e2353a2a4c05d0a0a13c41a68d651aa21bc42a48d631aca1d8c3ae87450e5a33622a4cd651aa21bc42c68111008e4c048dd82b3062e08ec2a483532836356c34a85350c82198c2a5c6c310f217922a4c763038a030c04883c9236514ae8de82668a53072c0df81028a0b136c1a645018e8a14da278c34d0026136c69344d39a5a50ac69e44818f5e139469c445d83da162c992434d8ec61d741a6874909020d3422e84e109a638543988e0e89a71cbc3968e0c88bb12041a6801300ba1da43b1875d038a1a1427884d308ba350470682ad0cda36941e48cb5190e10041e683b70e3e310a269c7690396150c676866d1a8a0ab4164445d8512150c282866d1a8a1174156842f1b5237dc27481ed081a105c8b984d30e5236f46ee868f076e163c3f444f18ed21d74342804b00ba4d7c27885010cda38546e586f1182a0b5c65b45018a0214162a1919a8a0338347078dc90cda1bc467844f18ed2072c87382ca89d337dc27d8e068903357c1a68d6300ba1da43b1875d0a861d24342866d23350d360098763037e07142a1834d1a4e357c02393170566355c240821f1a9e0f1c0d480c3098e02446ad8d4d09f60edc1468bd48903004c1a68d651a4e0acc98080471abe1d8c0df81c50352030c0488d4d079214042788d4e869b1d8c3ae8505069a1d1c240805d27d634f46fc93010e5e0d1c6e286f119b10d361a693010f5e13a469c44818ec61d743a385050a86120498087af1a72351c269872f1a7e13ec666448180ba1d8c0df81c506820d1c1e384810356351c69986f1235d12063ae87630e8e1204282c05d0ec61d740e28d4126020acc1a68341068e1d1c70783c71b921bc463d8bf707ba3362240c5ab05661904321860f090212a40a380c08a03359402e8763037e071419d81a907924e246a844f18ec61d740df81c50a861cbc1db81a90e8e31fa277c1130d3e4e52240c1c50ec60f2402e875d069a0d041a3874709de34b46a38d31090234ca277c7690eba0acc345864089031cbc1db86f11911004e24080128967038425544999b4246f46c24481a8561da40e582c888bb15142de85bb0219116e012814a85230aa41488da888a304640a542258076164414e824b0401)) (q (ReplayFast.packedGroup 6 0x11c24cc25904390eae2ec811109c20d3408585d909c20d34020858f0842205443a881d0f720eac1d4813909b2126425ac24b0901126602b932a8757163c026805706ce0cfc1d5823b265512060c98d7887530c741998d6a82230444129813384aa343a088c58f00ae1764270932d069901362ec8133069a004c695818d1ace13246c9859103d2021420580570932366c34a83a909be362c08884211026136c41f87cb1b2a17ec2f28d8f009a06246c343a98932366c2ec8133069a06346b383a90b22120404244998bb204cc2b444819b120934378933d09be362a1d4c4e1066a366a099c4811b161764088858f0842206443f881d0f720ea46c981331b2a13646cd83370d2a50fa099c0850902362c2ec81110b1e108440e87ad102620fc40f83a91b2604cc67b85430a8a117c6c7942b08ca4fac8af8d8500fa366469582992255117e29c85430a8a13ec25a8cc7097232e42b2869b08be2af4665808903ba1dd4a0a42a589f60a949bb4481888e0ea46c984dd1b361a542c684d71b2a021420580570a8615146c884811b1e50ac2178d851a5607b423193eb0bf6366414c91388903150c2a2846f09f632e21d4c3a9098a362a1d4c5d90b1e0444210881910fe207440987f50a86105c8b98d87098e51146cd41338a86042c0848d9327e2361a088c041008606346b3410d83d221948c1889c8197372468d80a380664cea042c0850b1a20ac2c785dc810b1d542ec8481010a063401980a3019620ac26b84c5106e10fc6f380ed866e2102065c4dd0147028c41b84c7014620dc2a28561237a156420487551166206443f881d102617642408085031a1ebc2618d94814715643aa85d9090202140c68111014603b406584991055032e26c855908121d54459881300ae028c07681ef0d3e1f2c2fd85450ac246f441f85431b2a06242318d8e814715142b091bd0ab210243aa88b31032215c2408085014616bc1a186a7019613646ca86d70e3a14b427d8d8f28561d8c3ae81c50a8615143a483c90c1a0c4c012846a81971d5424080850bb206342ac8409116620743dc85450ac246f4065881510ea00cc02b8185025a04cc6ca944f27ba0432065c111006604e426c81931b29028e25685610826156420487551166206443f881d0f7217642408085031a00cc0948543105613ac0659439090202143aa85d9031a21640b0871f067615842a291bd0ab21024459881d0f5a00cc09680a310860432051d30127d60ea46c7808101d2028a42cc5590bb21204042818d02222162421c55908121d54459881510ea015c9ee45618ab210243aa88b3103221fc40e88130bb21204042818d0222158441587af1bce130c41b849901da210c42cc33716ed210e6c687550bb21204042818d02c21c7c12c833b03a5126620488b3102620fc3fa8325270e2ddc0ae84988f5f20ac3fa85590252150c28f84eb082e45cca2280ec8ac336342ac84090eaa22cc40e87b9102617642408085031a00cc02b85af098e20dc26c8de70266058438f82590692087400c8561075e0d9c0764561907e150c2a281ef0d3e06243e58de10bf611aa099c111032604ca042c545010912063d7882b0eaa00d42c885d90ac20d942408339065e03b4026871e8ac3158441b87af10561a542078755006a093c2c8885900ae14e42ec87cd0faa1f4c3e7883f0f6e206c43f88751166179c2f485590cce1bb426f834d0672210a408c0350b224f7414f887d0fae043a086c54502191ebe2ec85690eaa158441b840f006a164426e8559116620743eb833306c9177626e85588ac7460c8cc45618ac2131c41545618a86105c8b980ed0ac21d5412793270fa621fc191803502224e843e788750f9a1fd434b859110b2015c29c86c30d8a447437786ed25921a74400886d0cce179a2b0c5d909920d322acc54519b913ce8f484f289331a7c17a84b725ae1b9497841118216042408888370d6203b20e9c367075504462a181050216130441b40cb8a861a5434b883722e603b2043d34d0955015e2de85bb0eaa032c2dd85bd0bb2015c4158111031a0cd404341118b7616f402b8869105503b62a287ae80af16ec2de881119be00dc42c85b90aae157c2b085630a721514270811109b2131c2108559106e204c085883f096e12e427d84ff01da50ac02b815f02ba13dc42887c500aa1e0c041849880af16f42dd84c7106e13642ac855f09c20444085881119be00dc2ab8421102620fc25c84ff096e20743d087b910b216e429c81330a46015c2ee8ac880af01ec03c81d300ae0154a2184f6902320442dd85bd10d213744154869866e032a408c5d910d1032e2dd85bd0bb2032c66f8755102221a626f834c902300cc4084843821612dc09b84b90d861b140a786ef0e0248aa408c5bb0b7a032c66f84c5106e16f42dd80cb19be204441585571082135c2ac484183261cbc89848118196137466f472784b2465a1b2c24f0405032e42180410b7616f4393838110b216e42ab855f0ac2158c2da85390a8a210441584211026207441f87b910d246f48bf80530eaa0d946c3941b067e20dc08584b9096e2ddc09c878302d6053c27b815f1022032ca214869908601042ab87270b7616f4420882b084220743eb88130fea0e042dc855f0b6a3634434875506ca36c4353833f062230ec01085dd0472080c12c808686cb) (q (ReplayFast.packedGroup 6 0x15c43b082bf19d60f241b3833b02420c42621cc4307de0fa46164c4398860f8465a4d3397ce0f1c1f5817515e934b69ef842099ef1d843ad85af041e1d1467b4d2b857e22747cf4cf799ee304a68ec8ad102643ec0a84d0f85460a847604d0b85ae34165c983f315b1340e19d83c6842f012c1a3821699ff079407d4cfd8212081267dcb5f15a20fac5a84cf985b62f9a67bcbbf07ca2f9a679c8ad00b24e2c4094ceda4e62b7a675c761057e0f12674cc1317b20f4c5f34ce18ae215b41b393bd00420c523a6c1f30e9913be20784ee99bf00ec9eb4cdd8b1e4e1a3f4c40d0fd1330e92390ea995730bc9724c998ec24aca63fc1dd227d30fe0fb925a983b16048b34bd58b1a4de2279c15509e52ce619b912c95e3164c9df4adf8b164f72408c595083517162e288108d37075c34d44818b3a12021b2c59106c92b762c791f2949b00e49ea49a3807a10824cdc5952739265e14b8c1c8aa314ec2a847c58eea22e22b5c59d0ad505660ac87c4821f00d408749038caa4f8a20fc409083d22760f6889c8a0b04a428248bd81aa4492459c4a324d122b62c788a290f301248fe487190ce091c1298e4490d32e542498b9a90cb143423445c78b8a171c3b548598dc20d8a421c2610b4a099a420c091011a0b2241bc1770a3120ae3b287610d661942408c6090b3e161a3e2c22d06f91ebe12888668eab079406881cc8e3f16f411146e38a8a03540e646d783b6058a34dc52323a917a60f181db159117961e683d1160115a62b48523164a124459045699932124465545618c2e026c29984688a0f19642c344ed81921254326847e8903010ca17445f81220a1a1d7c2d705c2283a1d5c77525850ea62378cbc867306fc0e28535034d09366fc942b1b55081634b82f483a71dd40ee925d25a9044619c83251ad501362a18523198100fe15880be802717642b484dd002604446b78591098e375c085803f009a081469c41338d4e1b5a065c03f223e080a026c013022213746b784c71bae04cc6ee85a7019600fc085859103d2021402b8d1100b601343cb87cd10e64cba026c08500b6150c98b8dd3009a07cc2058785107e4f043c1808b08a6367c25c89951732183c34792e28267004c26e81111ade015c4088d10822313742ec818d0196004c263804d010a375c0858d11006604446e0816126761e743da8329026d04460c68349075609640238d39025206fc0e281a5031e2b4c18e83af06ce36ba065c01309ba095468840138bb2163c0888481019604cc12681d31a52004c01c818f02160ca48f841d384ae163c2ec818d0082042c0e9413381961204088858f0bb20ea40c68041021604cc0e9c421103a1ee40e98d048753032c24081110bb215a42c780410216108440e87b90fae117c69481d38652141a099c037010a163c9b4933a819712042ec813309c20d3408580cb0476044402683a9067e074a1d4c0410b1e108440e87b90476092c1d4834907650ea669483a90a0d04ce09980cb8196010c088858f084220743eb84ed044a3412276c0cb0086163c0428421103a1f5c02b881510ea179c100805b09330b649b340cb822202142c7804d0bb2032c6948d33031a0d2412c80411a0a1084409881d102a1e143d088750931032e240808509da032c6874507831e04e2065c0570b1e176400980390842205443a85e90bce1dcc40e87a1102620fc40f878502161ad402d93c126ea10cc9b3864d2586032426c88ab0196203c152847c89db021402b858f0bb2004c01c8421102a21d42f485e70ee620743d08813107e1e14240810b0d6a14e42b08cf51a12016c9e0934908664d9c326815d02be13b496180c9114a22b43e2886b0a0e1a6c25c4561810a015c2c785d9002600e4210881510ea17a42f38773103a1eb43d08813107e207c3c28481021604a4088804d037e07142a285af0692096410c82890932136468d81a703220a9456e8adf01561934248929a8933015c2f485e70ee604a435a81bf038a016c9a493750866057c96188ab09b2218c0d3855515be04b45b54481822202142c784c70d6a015c2ec8d3f002600e42108813103a20543c287a110ea120424c85e90bce1dcc68c805b269210cc96a8559a58612d642488a48933131c12a8d18890317640098039010a163c210881d0f42120412b8d18890300e499d8d1888bf0cb41014111810a04442ac8041098e34642c78421102a21d440e87a110261e1402b805b04aa4dd43718dfa8223156425a84990222120422f824b1b01117e02080850b1e1084409883f103e042c24c856108be13646bc445f8a864c5c6b98cf508bd15860888499096a092c240c0410b1e108440c8857103a1f5c3dc85430bca4c5c2d3856107521a9c36b871d0e820ccc24045e5810a163c0208421103a1f5c6c0820127de347a240cd731af212042eec4fb0a591586085813904060614a2784808ab317642b444b58bb215a418b84990222163c020810b084220743dc87d7027206142ac944f096a080c24045599b02092c1014499822202142c7804d0bb206342d7804102161084409881d0fea1ee43d08499062e0d0c09c85592376458c6de92fd1b511566042804d0bb20634020858f084220743d08047075608ec26c81930195126602383ab0b5e0874980823b1a3e4cec6e543ab8b5e0d2424c4111809a04441d585af0692) (ReplayFast.packedGroup 6 0xb744f545a38b462f7a572c2df05c22d42108c2a30ec21d6c3a28d2b041e084467b8ae50e5a2f045f58d3305c20f8c50a926b15f12b963388d2b041e08442d290c715ca34ca69dcaa50aa934ce5e08da117d60b841f18a1515f2034c0f28d9f01f52b96695820f042236845ef82e107ca28040698ae49a570a8c2b3cbdf0b462fd210bc2530ace085c6998fd70bea094c2b382171a663eb42008d3b051a3e7c15f8f8f047e34ac5c74d3b9f5a10045a882511c8d34ce2d290d321120cac2008d33041e2ed41468d8b205134ce84484011a660a3481482bf1ffe08fc5c34d33a112310e2008be916a20e9454245678b4216bc7eb421784a6085c2b385f51fad2e463b986e1111f19dc37c88a7111d2bf606982c48acf1d843ad87450ade1694108820f21a6159c150828d18863c3481482d705b2117c1608afd186229041f68b9116512bf61f983ef15fa2e4450c45678b4a083c10882590ae21d843b48cf71b42159c1708d9905822b945e08a1507c60cdc18f8af91f0241840ba81e521de0da40e64ae587ca0fac5008dad15ca2e460f28d9f0205159e5f58bb50d762fa210bc7610eb61d141298217051a159c7cf82bf1f1e34ac6a582cf17222e3a695c2d717a30b4c5c34567851a0a842b785a51b1e3c3481482d308be464c19d8d5e842f1d843ad874504a6085c2b38c1316b633a45f383eb15ea4ad415f8b911f1d159e2b385a385ba2d4a2b3c5a31f7a159c5e88f8e9a172184448867697a32d445c8c2411c8d159e15f8f9f0ade16243b08e47006e19842108813220634ac7e2856727ce4ecc235456799c2365c5e842178ec21d6c3a285a5042e434c7c083370ace304c6748bbf067634ca2b3c5a51af60b742b38fff04823a4a2d6d38f0ff5159e2d282bf1a7640a46708bd1076e4182129c5670b5a0a8c1294673996a32cc35d8c2c84a719b42ec8be7172216bc12982631a1635845df82bf0ce5342e3b086d1182633a41f582bf256a2bd2129c5af17ce094c2ec886716b5094e2d785d904a62d6c1318c11071a089c5e64b918cda1d6c5f387610e8a304c2008ce90e5a0fac7d78af519ee4ad45ad82bf04863fb22d6c5670bb236145c885ad0b5e3ef47d6828d04a610047cf82bf1f1e098c5c782d91afe391a5c8cd850ace17646858fad1fb60a3412984010de23e7c5c882bf04c5342e1468d0b041e36246c5c2bf10853626807902d06564d1a685c28d0ec21d6c3a28d0b1a96094c6c582bf201d342e2d8875b0ec21d1416b82d905a636346858b93172205d495a83ef057e0f1c5b282f914ea37aa6c2c5670bb236147d68253080209a45a84d858b5e361410788430eb61d843a28da11b1237c41f28dca9be31d845e083eb057e4ad45724d898ec21d6c3a28bb517d60fc46c98ae89b0b1d6c2d787610e8a16c46c48d851b162d445ad840105c237ae7f5906f1afe39da6e5c3e315f2364e15f92b49b232fa461d83971521362e12182531fd536162d7875b0ec21d1415f83c91b0a094c12a8e769b1333a46c48b5116be0f4c5a745679b22159a5eec0bf24d6030a339c761256a2bd41f18be68acf19cc2ec856717ba16bc1468f9f057e09925eec5670ce617642b787610eb61d145ee8d0f0b660a347cf845f1b2609925eec23b0b620964108820f17ba362c6cf82a118863b1c77c8e2905b235fa6c5c20f0b6208ec621867505b242847448d7f1ff52f7610782590b6208ec2b782a1051a310c16c8bdd08be3b1c77c8d7f1c512f767ee901d1afe396a2b3c6730bb2362c6e586d50ace33ac1324bb3812202fa2b3c6d51b1617641328571057e3e7c2b38fa30d9e0edc5d98bdd07ca2f426b0cbbf1ac22f626f4cbf917a60f4c5ef4dcb9b9619ca6edd38d0271372e6c585d9084a16ca6c9c76100920afc6c94d8b841e16bc6c54dc3903622b26d6c0d3176a03ec1f581e515c936a60dc81c301f5369e1708bb49b3f15c43b087691b26024406180bf058205d407c8d9e9b432ecc5fc83d917a5362e3b0875b0e8a362a6cfc3c7256e0da408e83109b270f2495a817d01852ece5e093991765362e5fc8bb707ca2f7a339c6730cda364a675c5710ec20afc6754d61879a2f9a339cd8b1ac2362c2c487610eb62d4c1468f9f057e3e3c2de86730e8a16b47de8e4702a235fc87d82d926dd35fe01b8d7d80b2054430380768ce7362c687856f051a3e7c22f86731afa310c19f8d5e9afb1d8416b8d0b02ea2e4c1e383ef067e2d92339cd8b051a3e7c2b78d0f01220b0422f8d7f1afa0e042ec87610ed2191c2d98fdb0092030c05f817503ca352c1e392b705ae19cc177836917262dcc5c587210dca4a549444d998792070c1624ceb879233ac0bc93b69b2f0edc7d14d9583ca06926c9cb9d17ea0b3c6494d8b9b16364633682a317e9362e3b0875b0b5e1d142b78d8b05420a346c782d304860954621833b1abe3644763845f1fb9364614682bf1cb5363e6c78d911abe0cec6214d918ec20b5c685817517260f1c1f7833b16c9363e6c68baf07ba2e026c6c2d717260f745bc4d8b97ea1d843ad85af0e8a35ec6c4c2dd0bc22fa26c3c14f23e935ee3b08b5f1af62d3c6c283c706762d2c1f28b509b0b2d7c6bd8b4f02ea33ea6bdc3d316a1359e3fa82f69ac309547234d5f8ec20f1c0ba8d4b059e32d41f98b249a972ebc1f48b8e9a871a5c08482f69a77))))) (q (q (q (ReplayFast.packedGroup 6 0x3936125823d1c994a563b891f497832f041d1839915014a061f58af2a4f312a42f8868682d305a46ff4f8d84aa09041248f8ca4eb16c42d790aaa40f14cc9035273a69e1bd2381c7750aa90bc61ce8c0f0ede2fec5eb8bcb0a821c0c178814d252d47de8fb854e8157195c05552698986147292ec833244d496e0a687bd114e059412a8d5e9afb35f46c550eb844e098a781cf030de23c12412c82521d548ae0a68773257e4b1433a87bf1156357a912c3ff0dca4a5496b520385f20d528fec9d505aa2ada8f4c3a3071631928a1d14302c9478e1d383569ac312440ee81f89a570e346af4bd1844e0b0e1d3826281572f446b082c3015634aa6b0c0ab17e9328e17c91b097a302ac64945a38b4646c244acca304aa092c72045a383820dfa2a6c14d10b102ae16180ab05ae168a055c2c317a20b0c33080ab0b4e186c3238b511ac22f845f285e10ee6124433b889510c619043308be109221d843ad854d0a3e1d1a651cfcb04923a1a60dca2505aa314a401cc5307c2306a161c803058602ac2d5859f04ca089c3308ca30c81460e1f38b02994716ac2cf8265044216a465191bd089e123c8c191ab07ce100c2028b451682201453651ab99662adc65691878eea45ca8c1cc5307ce2c328b9c1dd1009223e3bc85548a9b1de42a6480f8ee6223a401c0ab0b3e16a433085ab04ca09a41c0822705860b5c407822104760eb43208c4d192a0b5c4018ab29947169c3b0875b193714d43a348038e3a0c5c24782d905ae200c0ee8c9090071b8496487ff114a1dcc37a880107fe16243238805193615044368693029a4b2440187bf02ca058c01986e10ffe22943b986f5109e1b14651889f09ee10b489942c3858602ac2d5859f04ca19842d484ab0cc2203a161c0ab22e62f9c605877d0b56167c13282c3044e0afc11087611822460c2479187151d460e5f381030372079457a83d107922f628b9d173091e02ac2d5859f04ca089c3309182a343480c96b5183a30616ac2cf8265044209a42d3877b07020eb48d08c0d152217a45e78555029a217c3de88010dae0d7c09482ef06a946863bd8a8717e6461e0ed855510be20049648bc4a30716ac2cf8265044245be5f28a8503ba45ba8b9c0ab0b56167c13286610b52203a8b7ca8517ca2f0c5f08be90ef212444024d8f9b1e0fac607512ba2564db28b3c05b22b335ec9b6514fa20a056a5c8ccaf172231427f6c7690eca0dfc36ac3bf0399109637083930df107e63bc8d0b0aa902ae0558fed03f217d41328269044e0eb421286d50b6544962aa885f10b62004418847f224a2ffa8a6c77d23e9450609081cca27f124495f5139806a043c02d9148a2671e7c03b512d82ca445c37a512b90e643ec8755125a5922f1a88fc2e1141144765f082e1141543be3b0875b0e9143ae2e193daa1d30bbc1e3508b97860b845014fff83ca49527fdc49116b138e616b8e389fdb159c14d80aa99f31d843ad93b495cb33dc5728b5b19f228427f5d1bd00ce0b127edce451f8b0b5c16c8a3e8e3f43ec38f4387870e30ec60d8393153d0e1e7e2839d070e2aa27e2cc65070a2b2a4fac9fb13ea3e8e24889f89f2343a4840866d20fd38e65c484911719090e71c8e750486392a71cc25504823fa211fc251047e38e27bac0630e3d3b0604980be9c8b296416a8cb299ef33dc45a82d705b227c26f5ce390486391203dd16f00f5364e0348dea993b02fc419c0d71b251f662de81510fb2179a407d1bd089d1e2652381b785aa32742498cac82df1aec9f0855481130b546568c9d1966078406484930eea11fc419855480df1aec3b780c90a82076437a88ab114a1efc40781b725da21ac0b1816508fa041c0448701025a04bc037816f0f11384e61682d5143938460ee86e1029a1dd47084cf799ee22d44fd4e118aaa217c3de8801114e38426bec0331af9384642c8163064a1bd2705c66d214138167058e048d7f170c35f80769c1719d43388f809c0b3ddc3368f749bff1b840a691329beb1dd40ee85549be31c0443548258fbe20948a64deb86da08e26e5cdeb0ce2372a6f5cfd70cea3f326e5c66d1f9536b602d93669b4f0e345414da1888e040a6cfc0cd112d352e3ba8d4a9b3329c416e8a849b2f0e8c1d28b509b2702441624d8f83ca2bca6c6c12d1b1747dc2aa49c9950a0b844e44d8982320c42500cda7140136160e380fa9af746ac03b4d6197d20b745ae4ce98cc212aa5afcbe915f30b845094a158e0e453a129c4a50205085e5f582e1142902ae10b82a304a6085c0558af90eb602ac3b08b5f0b421d146748bf89a9751242aa4ceb844e0df2674c5a10e5a08447d74b5f81562d7a5e0cbb5073a2a125afc2111f552be63ad87610b5e16943a28af917ce304c200872d21152be63b08ce916be2fac1078bc11b420f8c57c8d8b256933a62d785a50e5a422c108c40117bd02ae1518bf51a9602ac10885a10b5e0a8c5fc8bdf0da209945db8ceb079a2f4a108cd4b0b5e168415182650ec22f7c1f583d315d6364c5e940ab8ec21d6c3a2821119d21cb40554d5f8dc21be2055c7610eb61d146af40a78156000c0534d5f85462fe2674cce90bea3f62674c2a31a96304c674872d17ce2d6c3b083eb15ea4ad415f8f91048239226a5c2a30b4534ce6498d2b859e2e7267bc2d505a22e3a5afcb5f05ba2faa572cae5140e) (ReplayFast.packedGroup 6 0x1d3c617801d01a6195c02a8765044e260c4b0837904c2251c87b4961844e007432b866100aa02ac1c083a721ee25845f0c5d904c9260e4c782d7138125864c1898b07c225824c1c77505ae2604480898309220774477c7030dbe512246dc65700aa02ac4778c2f00aa195c46d48ef91de23ac16a898891df0b5c16c88d691b7236c4c582d511dd236e16b82d911b524ee32b805501562f6c3a78c2f17c2262c167893a97c30b4c16b893697b7195c5724bcd83ea07cc0fb92a097931d043214bc783e607c41304bbb872e30ea5dad39307ed2d7e3b0875b0e8d2bb68b080fe954b071c081495383ba1c0c5528952842f12b410b4a8d8e4220924a9c77512a52a2e3b0875b0a6a1b243a14a89808a052a4e4c6090c79253e0ba82f9078d25360f981f706f11bde55286f692831d843ad8940929300d48a4810e92831d1432ec6090c7d141e32e850680ab015432b8bf490db0c041e347c1897620da3bdd1170dad0ebe1d383ae8e43229c27a86b5258511ee1a48744875f089c23d42f1829a07741c28d8c80ab015454680ab0f8201545f2877b075e303460086df17ca0e8c069866117f6150432f865b16ae253c4a686570eca0bc408180ff03761c945e5863f0e424b9c6c74725844e0dfc57e830708bd0bc660686df17ca0e8c1fd866117f6150432f865b16ae253c4a686570c8e1d94226863f119e2f2c39086a50d9a4b9c26c83ad177a303c178917b25b64fa4843472187f61d843ad864709ea21b43a28c0f22f61c841f587010e4a2bcc604853121a1233e069822704ca099c1d3919121ee03ec00c81bb244e0c1c1bf43638dc205341d188b91a56088445292270ffe43a41b142178d6a1aca02ac055042e19842488a88842f02ac32f865b11f22a1410b81e3111e217c42d87790cae196c0558a91114e0fec29d87610eb6191c370838d10d61bd435a872109ea4bc46034217950a02ac32f865b11f2078c447885f114e27243bc87c10156085c5e246bb8d9613b63b0875b0e89085e3b2822715222a2c36f821707022f0423dc2fd06f1085e54882270df2176413383a7176a2a041f18a6080ab07743bc8661042e2ee49608055091e19d42488be1223a2ffc5e380d31abe040c45581e510c61efc57691cf0326058a02ac21725822ee40ee87790a761f0411d865b0cbe19840558647111e362c42f885b100211ec5f48b5f180a2f3c4a483fb05c21b94944868f00aa233c43581090776359c3cb447b83ba223c42f88a7042e4b043bc8bb923ea1f0411d865b0cbe1984055864708f603843a7805509da1e5c1fd90fb0d7645cc0a88d5e8d7707744a08bc717921aec2c3447b83ba223c42f88a71002213442d87791772362c29d908b08f60ffc8b986e11c22357c42c81d3258613dc43585df1eea042434a87dd10fe1fe434e86c497734d8498248cf82520f941e69297182a2f6c0f281750a6a06a223dcb5f21160e4c23d471f9b16016442f8033114e01dc37c871f0f2d23368b986039afa357a276c77905c62f0c8b787eb2456357c87d93c288f707743bc853b16be447484586e1227e12441ff814d111e45cc6c5885f10b607ac41280590066229c418886b09da11ec03b8d5f0dea1a4c30188cf0f2e177c2ed87ca842f1f0411380ab0eca233493e8379222a07d41608947042e09848c880fa928f0bf417c8c2f0052489a10bcb5f1782085a466c7c1044e196c32f866101561d841c083a7042e034c57e88cd091e124408180ff128e06e497a845e919b03841d3838103ba1de411d86610c8e223c42f88a7176a23345f08aed07c62ee25dac22701a60e9c0f2810301f6464447d48cd83ba23340a78d8b176a04b457b833725852ed60ee8c3b176a074c96183fb0d2a4bf2466cbe315de0f8c5dd421783ba1de43e0823b0cb6197c33080ab0c8e2d7c88e8491042e0fec17088cd141a1aee34792fc842f0774447885f114e28043bc8be3029e074c36f92c31b1612b437c86b50d7604a409685d9042e2ba4132853521ee013c27546b183ee105c358858680ab077496091f51b1600cc03b805500b601648924953a2e649c46af48fb889a099247cc8f911f6161a4a4c95312aa161a4a3c9471292161a5abc94d129e161a547c19b0185214617e837a89eb1b940aa87610eca213440084f48f83195c572874f0cc202ac5ab8951151e2ff45ad8c0b17ce30bc2a087c1179a30443be839f07f607743b0875b0c8e1b8492d885f10da473c28f872518261b243a347c18cae300c32b8a8f029e2f9c3be8b5b073e07740558ae50e9e2544617865f0ec21d942fc8c110dbe365c36682fd0d6612b496a885110921f04452816504aa1be26cbcbe7151e2d6c1cf83b30432219a5abcd990cc22d5c16e8be517c207743bc849117c6223c42f88a717d2365c2f092e296af366432b8ae501c21984055864716a22d645aa92e50ef612443478b5716ba2d440ed83fb1b2e4bf6381885f114e216c29d814f0dbe1bec9618d8b0df221ac3ce858d0e420cdc3c752f5860e0f1a978c63f0e89234642493a48e9f07d40f98afc8df70774381885f109a1ef436f814f09ee4aec0b1842d006601da27ac4f5251212b417786b28def1bec3a786f6919b23444668586a5cb24bc4988c2ea5c71b7c37c52d78cae4ace32d8871815618fa3d7c7af10e14a6e3ff8858a52f04b457b8e1115cd)) (q (ReplayFast.packedGroup 6 0x420c19b8f4a99df17cc31a8686995329941c68a62955b2ab41c68aa2994f1dbc65842c3840e0b0a031c063275d312695f8b0d18a60f446244c6185f209ea62fc5a70c75313e36582fd06a130963b4811d2281306e10382ba98272c8c63583df196130362918c8e980b301459b8c0987a62c52602c3eb07a231f2601c7610eb614bca08435f829a0d7a5ffc44f0b9a10ea5fec05b26ce41ba5fdc4bd0a392f8e5f186750cda3a225f1ce870ce23a4a5f0c0d5090d23364668c2d18da0f5c5924bdb8eea1ddc65648d191a24b52068c0d100d92c7602d8acd806a452a554caa9071a2ada552d1e9260d0ea633883a8953f00d48a481fc951f1b7c3708c60951b078c0eb81dd14c92a2e0dd8d8494eb0c748184a37996a2c941ef8c6c942b1b2c49e499f82b230724c1c1f70b0e0c2490b496d879a0f8c1f28b1c92a706ec5524947956a07445914941856603fa49dcc93192224762488c8a923732cc6578ca7164e31543bc81d72341242e3708c5e91b716549b348d987c60f945a448d587c60f3458d48cf8242485c2c08310919b233458183d1184923361f183cd16312016308846690071a9c8ca47c1811e02340e6478990d227ca390c08f151d1c7e0cb80c28e0712a490746bd837249ba35dc4d70e8d19ce14d828d1f31196e26c84c31055180e29d8a150d35094e06a82528bbf148461a43638a4605ac48540898cb6180c1b1808901561d3c32b89bd0bbd196e1b180890cae015465682d514ad180e1b180890cae015467783e91959177e973894086f3195c32e436380aa02240dbc2d71921022632b805501561c7c0db8089156e195c3b0875b0cba0f8454f83e90bbe2b32044c1b70e3e195c02a80ab011232cc1f08c3b0cba0fa435d8cf081130de40db871f0cae1d9433983af01120e4c8f48c5281131d941bc871f0ce60ebc11d8775036e0224069865700aa02ac3b08603020603fc0dc81e51926197462c8363057e196c35e43639066030c1b1820d17c1196e15f82590cb51af6151828d201d1a96352811b06a9180e070848f18b20774381885f114e1dd40a688050c064afa339c055036e195c699465b85460a6c1468f9e8bbf1b2c3a245698542468a1bcc1b701121c7c32b865b00aa02ac3b2856906f2123c33980ff075a464413482610bb208843e28c5886f3195c1bc8387075a254c40143798cb61d941bc4569836e195c0558883076608643d78b9c836f015416b8c9500aa0b5c0db8ab2842f17646af41b7842e1de402a82d70112034c38f86570cc207740db848f0cea124462783931abe040c45581b903ca218c8ea851f22ae15a20dbc217036e015416b842b872631320dbc0890cc2038402a82d305ae085c215871f0cae02ac35e81b7062e0774381885f0ef2015416b80d30d1e195c32d80ab0ec2191c4e482a305360a3439085df03ca03ec056872508be489c80782591f3d1c9618090da8e430fcc39046ff8a621f022efc1dd0e06217c453880110b61de429d8b07123a246c59483ff0dc205346af885910d64bb46c585db0bbe042437f93948e43315c3908ca88d7b0eb44a98c4c88570774381885f114e1de45c48b7314ea44fc0a688cc842f015416b82d301121c7c32d80ab0eca085c53c8379919e113433942178ef2015416b82d30e3e14ec33087610c8e1d940ee842b075e0bf471c870310b6085c1c0837910a20afc0e08b8b07961b7c0e98b7925da12b45c9842d8d961aca10bc05505a619843b283af1c720bf43bc82d717160774381885f114e1d843b281d3042e4b0a215c05505ae022438f865b01561d9421588cf0bb219cc2478c29073a10b2339c0d3020603fc0dd8724885b07743bc82d70e06217c45386f90dbe3232215c05505ae0b4c32b80ab076608645b2839d00aa02ac151829b0cba3eb2044c65700aa10ac722842b0cae01548fe842d0856022432b866100aa33dc60d83930f12254a216c42b0e3e195c02a91fd0cae01543b28cf7075e384c1ce842c885701547e2805505b20b5c4e7842b00aa0b6416b80890cae198467b8a371442124423fc39312a510ae02a82d905ae273c02a82d905ae0b4c38f86570cc2191c3b28cf7075e10ac1ce8a188113195c02a847f1c8a11fc3398bdb04760e0438f865700aa02ac1d68c1b011228f432b83e914b606de365894081131dd432b86610c8e0b540f081b723561c0c42f8a8d011111fe02a8fc50ef2015416c82d70ce62f6c11d83810e3e198432389cf1442235451b88d903ba053489f84910e0620146c5805910be216c01988010e4220c403b8859104a11fc3cb8109019919ce32b80551fb61d945ed871f075e08ec1c086570cc20154323842b23fa10b632b80551c2610b41f08a3c885b07743ba86570cc2015405582d5036e1c0c1f6885f164a229c65292c30ce61974545442b8eea1a3c16b82d9139e235451b8a1911b20774248870310be216c42688a7106228e436f814f03a61bec27b92c32576362c0858797085610b435e8033107e03343e587830972115c23e471f8cae0154055893b11b61d3c617894713061c7c4cf82d7071a25b24cfc901072625a238fc93b11b6260c4a380ab0e9e30bc070823b0cae198402a871f133d260e05588db0e9e30bc32b898300a9258636987448e3f1dd416b8981120225a424881dd0e061b840a6913f0e3e45ca4a3c0ab11b6) (ReplayFast.packedGroup 6 0x45bc07f82af1b520f2423d848f1516182410a81f105861da43b2865f01a62bf48eb92590442073c52f84db06a60bbc49b858710a22e6c2a7885f10020d7c56a8b7288f702248b7821503e22b1c161847b06920cec8bc890b055e194c6d48a8b1b2a483a2c2cafd0b0a30ba52fca5f14f20f4453b4ad596e20f4456a520f8eca0ec41bf8231098624dc6bf516f8da61d843ad874722de29b2685c7791a16154a8b7c089158e0aec5638089056a0afc8b78da90c720b0c907833d1b2a09d41d882fd185e24de488893707a224ca907cac715160b0c3b2837f076147de2c8805b040546ae5a88b5d071a2d328a4cb5114e20e8c5ae4ffb8b4a220a23dc7610eb611ea5aacffb16a92e565cd849117292c3e0ee91f694c7298c5874ff781164c8a7c6d22308e139360c79130958f195c3698ac69bd73e347268dea958f13b43698ff7058646ec3b0875b158d3fde95982b115fa1b4c16187610eb61d1c8dd8ff6a23b08c41d84ff789b636366c683b09feb042ca194fd98b323f6235dc7610eb61aea54fc249153d3a1e53d8b9f07462e1a1c8c3a107222f0a709c2b115f9369e1ab8d8d86ce0d526bfc7610eca173c11c8d8d185d33e62ca858f1fad165e2c885970b3a429a672c63919f133461228d7e994b1a5434b8e62993f006c9d64c898d2a1b12642cb8107a22b82641c7610eb61d1467c86cb0ca1320683f8fe7048a39c232cc65922b62f82101c0352292080a03dc8a3006e01ea631c05b00b23fda5ecc04122452f5e2ca9176977300dc456922306c92e461ed8c44961f2c3c591494780b601647fa42c38eb60b0c3b08960919f233c4a34b4997722a12587cc6b07b62f92553c1f1041a00b2546cbb91b4e2a424a3ca8d128d29a61e883e717a5261e1ed8c66930329a457a83cf163124064c08901131635844c3490b8ec21d6c1a48746885b1d843b2842c8587182432b82c311f7081c107863e85870b0c96b82b5057e23ec07f480f8cae191c407890b11de07e4652490b972232b2407c6570c8e2a9c0fc880f0dbe242a553c777151e1be445588630aaa2d044b5c3d1190125a62ce92ea91b30e341d18aa685871d3c32f80e125ae081c05a80af05622bf4110822704522364587848f089a09a41c082c312d624044c38e1312d125ae36987610eb61d1c28f84db06aa0bbc4cc91cf10be20044b58b3d8dc20d82587c5810056104420982070d7a113c8d4825d062a1b4c1a84b0da356314a585c6d3158f1d1c536c4db06ad298e5318b17079e2bca535cce518c62b1c1c584f494d30f9c1e88bd894c70f9c1e88bd694bb0e9c4a6940c91e32c3c9448b3c82ab20044788a6314d2055442c48f1900221342a692df16152356536854d1619233e54681db03aa29aa33bc67707a60fac58b467799060f445a145e984ea0c0432942f184ea0ada161cc9501120b0c62a8a4885870bc404485e9119e23c44f382c307c630ea161c765179a0b0c33b48cf844e022457e82751692235461d45e994920bc42f48c3b01121d8452e88d501a60b14114874f235246d44678da894bb17a461d808904ea2352495c2af04c117a6069874f0cbe022410385e9091e488407f80af14ba0ac41628229125529763b0875b12c117a66688089040e034c3a7865f0bd20adc16282b5045202d4057892b934223663b08765005a3a1c365830306aa224608d86b28cef1d843ad874519f21b2c61745e9811209d415f874f0bd244742ec85f50efa195c3b0875b0c8e24ac61786cb0e8a1d1c30d851f0aa621844488677168a0f4464242f181120bc411388d9147e32dc0698afd04ea31bc1ef9259164d236617888d9169230ec9078a5c98ab034c92c48d985e22d2446c8c3a9693089c0448207074e0982178c6610cae02245a48c3b191228fc55c8caf18aa32cc64f80d3092249646578cb70ee20bc45934a5d87ca2972907c0d324b20222644cc3b07ca33625a4c0890ec22d2451f8a5d19120f4c51891e984ea4ad2644ca5d07d6279a5a4cb49192a034c3a78089040e195c3b092591d1215cc2cf911d057e08a415a9217163605e41e44b498112081c5a48a3f14ba0f4c15b827514612fee0bd8bfa80c7170c0314b498112081c5a48c8922392d2664a8089040e2d241308c89857e0ada5a4c08901a6097457e827524b22c6e5a483d307d62c6a5a4cb4907a232228d1c5a7026505be3ba816e9a771dd469d83aaa32b422c520517387b2319a550caa11dce03a4738516f83ea07c415a515794820fc450c406f873a1b7c0a7806e8b8b05743ca42c3840e1d843b4875b074e313c74385c5236e0b0a8a5c1470359444e3b79112a117422c4f083df145545063658354a27f0f5c1ec8b2893bf0f8c1e689dea24b1ee443e511d84ca099c10383ac994f1ddc65350e981220ada86dc26906da0992845c3d307d6277a807d22911713f6e33a867121a53dd61998f789d13182431d4e878c12391631c85869c7322343994e138eea48a48b94e118ec2285431b8cf90ca131b68d48c6c91df1dd44774d99a7022a224e5c9cb1b3228fc1ce89ce9b330e5c1cc89d6939730ec50c83a31395289e24b8c92939b289c4e683a307262882513ca3f13ae0e2c5134d979b2e0f941f589da9b2f27a41f18a1e9b1f1ddc3b98a3c9b1b0bf43594d858cea1f126bec0172629359e0d584db034934ce09e81a499e3))) (q (q (ReplayFast.packedGroup 6 0x15bc2fc453983ea2efa278c2fb06ed11e63bb814f0ef64b8a23bd25303490ea63288684815300e40c780a885eb0f7c633412d8bfe18a2080cd1b09e235e4080818d0066151c701805d00ae04b4247876903961d740df85430a8a1a2c081867504aa03cc52788e911da01dc52a87970f421e0c43e845315be4c146f94101825a0bd46a080ef0202376401e83a9103a1eb41509306875304046ec82f51a8200f420e42f58202376409684f11af2346c2a3803701e60bd470691bb04764b7403b42f5825a13c46bc81011bb2346c07985470b4a165417a867111b6205c11d888522c213c46bc8289055a4e146d242f5820220446ec4101825a123c3b481cb0eba06fc17a842f27d6350470681010d1203bc3388a4685eb37cc17a8e0d0882379c096848f0ed21d742a2868907510bd6096848f09e235e40e581c9037e1d9c17a91bb0206096c12f8d1b01e637241be89cc85eb11046f3812d08de123c0e581bf0a8a35040808dbb1a3506c63b481cb245104b668d8dfd088e3764226805d0b1e13c46bc818d008210844098e030812151c0968df3285610bc6d28d4102d307b403f8782825b151c6fe84471bb2113402e858f09e235e40c680410842204c87d8057025a06c4009412d903a1ee42238dd909e235e4226818d0a0a383c09688351b72506c275412d889a01742788d79031a151c40e87a1088e37640208169025a4d8a0b4ce0f25fa206443f88130fea1e142788d79089a0634701805d00ae111c6ec858f0a0a340429c8b770d861b140e886ef09d6110ca0d8de71b7210c423b84790d3a0bd40b482f6929303a45aa44f1a5d601742c884f1262a252433a8dfc92934bac278805d26120a6c2a284ab1a3603842a38948a5d74bac2258dd8a6134bac6ec93090b22112c02e53098cc64bac6ec829b26124c5402e84491bfa346c01a854704021f543cf80f300ed4c5614d80570bce21f43eb810f1a354c261248d1aa5d7346c2ce829b04924baa983c0a5266e02046d2942b1be54c169f58e0ca4ef49dc45145478a8a016402d85469347268c8ef8c888f8f166c3e38c889c07042c0848e02a5fb1a5c34a8e039b72506c70152f58d2a12e2138c55d04e14bc60f280b703554696328868a82ff31248d2417b82fe05ea972c1810e320f1a96bc881270905ee0bd802ca50712142438761250548760c0921c8e2b1c4438a8586a57f195487e52bb81aa122a671c77f0e8914f629e853f0a76338a950c5750c7d2f561988bd4905320e44144cdb8a8214fc29d8cdaa52f023404990fca4eb1f5c0875271806201da937c04f0b6243da915c72d0b26188a914c22105954866317921883b30764039943aa447183c321520f81364f2a879c0ab21e5481e00d93a2a2df195c888916f058d478606d82388d5b18ac8d684668d531ab4354876aa20f441c9b651d7a79e18ac8d6c0d7059145be06b8286a2b3172c11c483b9076205a892c6a30d421daa722c13f028a47426bfc13d02864742699c20706ad33e63188e44996710a49584ca7840e09a2650d1250271214621188510a5930462cc88350d2e476a235c60d08d517462e8876a977f07cc1664a0194022efa52cca5905aa3042634cbe91f8a32ca624c1bd038602dc6ca8d330286033a609c61308c5300e29a874a97b71d843ab868497af17ac2f8821a972b1d843ab86888be7147c2a8413b8bda17cc10d40138026017209ac13b000a04d25bcc349232d2dc62cf85750bf12d5602d866d0b1609548ac4ad787a62b5a59cc5a90c752c865908c6907be3282586cad917260f7c5bc4af187a62d1a33bc67718252b562c98b38958f00e45784ab18b3a33e2551c61b17ad29e63ba8ca690070d0c4014a6b8ee62f6a52fc34127f128563848a14875f1b9c1d7454d872615324c7c5ab24e90d9601a83648dff1c4437f47258e261c92386c70d240d262e2a094148e0b1504382496183de4e5249bc29726f91d063a0835692373a1c49b891b192924de1d083a51565106e897841a92370e7c561490b97da2fcc2488bf491ab235456d4901992631e41e88b3291ab2dec1e88b868c23184423148b197be29a457545e98bd230ba42ac59f0c7d214642a8816901f16749b246c796aa2d6a32fc5990082478436346038b5603122e7cb9517390b0e1618ac70b0b12a407f447b87a231da161c7610eb60b0c4b0435f87a22ac2161cac7011211ec32f82131b522a2c07f84a50ec20abc1e4890b0b9e0b0c0f886390eb60d7c28f87470d9616121afc2c3011211ec31c865f03e20abc56380ff094a242c1098a8b10a236a424787610792173c3ad80d30b0a2bf407d92590d9608840e787471806130c21682ef0c060b74667854f06be217a301c61b12362c342f0880e86bf200436583fb05ba1df4535860315960d7c63246038c36191c4078a8f11aa0954301836118922a8a2e7c2c30c36191c3b2837b0b9e0d044808d951161242e3b080890cbe0abc5638da9079203fc2528a8b03e218e430d847b0586191c3b28349067645e448583b106fe365411884c31afe22c4480c98f120217844c548b185ba25d41e889288cbf0b0c0448639110611ec56382b5057e37aa23dc75b0ec211ec4b045cf8eca173a23dc2c3011245bc109847b158e2a2c42886d30cbd21463b288af1162173e428837d0b9e46b232fc7610eb602243a3851f158e) (ReplayFast.packedGroup 6 0x3d429d84110826105420b81b30f761ef4424885f1bea4754247851f09d6051c2779359243a4a0c48c892125da11cc96f89228367269407a83170822105c401847d028e13ac28f853103661b7c4c941b391921dc40ee91d510be229c37a86b90d6e1be44268407036606d4962816308a64b544c94453806616dc08591270f621e1441f87cb096e193c9e092de836b053c4c941b38ee207748ea885f114e1be437a885b10a62134431853b03661a642298165036a053c284469983ba1dc48ea885b0a76058ca1e81b50a1337c44d741b3a5aa26bc3808509036621ba229c0330d6e217c4268863080e104420a810b224e1ec43da8785107e206497a84b7115a1c0496f886f00b64f046e884530f0511f60ee8771080e10442098417118a13bc491814f258a058c094803309d6147c8ea885f10b62134453883125be4b5434c86f50df216ec02d810b0d72449c2ec87b1089e1e1441f87cb0f06123c44992f508ae0334327847c8d331a6435b86f48e6700cc322c58d2261171642f87bd1006058a2e0c14f136503d607a89a48b7f0eac4d940f581ea25fc1f5891e89df1b7c49140f589de1ad426c928f0e6603d42df894481eb00ac0118029003a2414094877103ba475442f88a701ea17040ba89a112fe0e8c96189a68b83123c8e28413082a06a40de897f090e26841d192c311c903d609480f5035217040de897f07a648ec4bb45c183ba06a40de897f074634ec1e9923b12e103d63b881dd23aa2184322885b025206b404f91c50a76059c0ba896f11be0ff49b485c501e913be26c84ef028e16fc2e047239c7221722e0c751251e0c5c2c085730afe15e42e088f912aa252c391852106923d34401c3a312fd17060d6928f082a105c3998f7b1ed217047a182ad0d3e43e47984751a51e0c5c40185bf0b821cce29089948b8310442e047238822252c29085c19eb2120478f45bf87d225fa277c4e10ee21ad429d84110826105420b938913723dec7ac8f691ec24de41da85bf11ea24940ee870123aa216c42e888d0e660a8c27745bf88263d8420a8f6908223d6420b8f7b0ee21ad429d81d707e6475442f885b10ba229c44684ef0e661d4438089b712961bd42df83a5121116fe2088f59062e24e440782071e3d13be6ae83170e4617f42ca84811e3e0d0c7a181ef09de16fc2e0886aa713105420b921d26f34de448c938587d625fa4d3c3d312e123964728493134d26ae326934d13554da60649368a6fb247c29a89a4a6f30f4c4bf52d787f625fa87cc113076e0bdc87c9198a48305d41e14c27913a440c96b403b83d200ec040924092db309c4b65377858648029bac0e90102165493b536f8b2a228a100c59d04014dae2cc9366a6d34d344c84be1882610545f05365882610549a34be1894a2f824dcd359137224b29afc52f26bd48de0f284a9246d4d8e1b78238a6c31d9416349c1830a14da4dcc9b9137d26c64de89c11a7626c24dcc5231371388e7138e2509f6388a0ecc7730bc207629afc415082e4f4a9acd3590a4a149c4da5359924e14844925147a28e11348f35357a1c645f29a7c14709d54d363308413082a037c2465349838206ec0d453478caa1212947c177251d20be06f882e934716644d153438dbe0e8c96a84b50de9309e1f58afa92db2bec4b68c26a67b291416d8c90a677420c1938fcea66b2e745c382d716a54c5e98b8b9c9a373c5419a8d1a9e2b4cd4791831f1e294cd618e83371f494cbe39f87390ed54cb62d386d4907720ec24e532b95b60fac5d05329894e1a1a993c51309d51826304860b0ed54c960a6839325894c8e2b69356a62f198c7e282e113e5453e0448de695f3195c8a742df85be30b457c8a1c85bf4c5c50c82df16c94c5e16e82e113d94c165a982d5170d321e1f389e8963309d415a46d5985e161c30782c886e30dc436a434b86960eca578c6090c1e480251bca3715e22c641f58c8695e30f445784ab1a51a2014558509f85ba0b6c5234fc5946a4c145c34ba98ade4d0a5d2cba509262ea2705c13d06a92ac631582c68b2f165c5588fbd0b163eea634cc690cea382a634d09f0ce2429a57cc2db16d929666348a591f8a2be298ad28d0c5531c61f88c70a613143429b530797f614da422c84505ed36ee2be8dba91af262416f88d6a60b0b7c64952fd908202fa975c69705ed4b7601e858f0b7a34b2914c68723df0224321914f8efe1a2a8a1cb5317be0b6c50451399082030a874d0e905753f6615080a89f1b061c08381389c1f1d643b2868a9c1b0edc9cd82729c07039c04a82ca8ad7203c2b582d31f1937f68b891bc9be7053c8a192de9bcf034c1654dd982c22a626e4c60f0562117a09ad1ef026936ee13c919e9b73113481b4949806225226d2c6130a1e11a26bcd20f22e21192609c50f1825350611c80650591346e199831b1e91340611382ca99cb05349ac854c9627093c89c4afb95f625b489f8b1297a7123c90d4bbf8d5e0c525ddc5710c7517a667285e89693081c1784acb844e0eca54dc1e50351241e5528aca8c0f016c12085c300ee181c951486d8e2621b2179c697076e0bca482c907120a00b2546ca8d17762b0a546c39907462a6a52ac60d08d1293e8a781cc91db23b45fc83d317a523b61f483cf18f923a65468b488ef716542c7859921a51b0e2c78fd88d3b167c31d85478aea)) (q (ReplayFast.packedGroup 6 0xa3e7cc828f1d7518463158d790c2246b23e1c14f22991cae39586268f5322fc39587a90f5a21fc44586c50aca22ea3ddc1090d2e258237dc7610d150bce18f82f28b07160c37d469b8b061a6a100c04304011e7632b8d008d87167436144f182ae13c23cac01d042e47423a8c3ff1bfd0e3e1c7925a8cb3196495d46fb8dce267a37ac53f24491b5e3268d608d730a349bd46b783da1fa234dc6e718391a6612791f68c9f07448894607879a44fa2f9c7771a5517a68b88fea81ab035487e45dd829e4a122e2cdf50b830e4c2bc885e8b7f4c641b245b7807a4bfa29cc6d30e95085e2e282170e9e16dc29c84930b8223aa10bc2170e9e237210bc5dd0b7e24d42ee92470eca2f344b385c50bba07d40f990d913121de45e381f103e60e0447f898d1bea217c13288a7042d177617085c1133914e629c81f303ea43644d645c58b8226ec3a788e705c226122e0c1f303ea43622dfc1f303ea43643a785bf11d60b6c4c445bf8e9e0b7446b45b78a7216fc2db88e68b7f14e424b8495135116de24888e28a73037c33085388b0307dc0fa86528aff00742f4417f803a05fa2bcc6e1029a1ef440088a702c6153437a812925a515ce3308804896b4b8c25a92de8a13024c90a450380b6170c12093ae89ff19ec340912489df125c50444b18082508a257c1bd038606a2243c3e5166d11d66528e6b0d3e3a32239d0bf0d3e4152229c3df1861105e7e2909f262d10562cf863a882716642104411a422070c8f24407847247221b1c2af22f906d6103826082cf1dc48ea4165889a1a12097c6e1071a1bd2095c75f0e8d03d6161868880bf0b0c6f3401d803a2682015c1dd1b15007600e8992805314d4275402383c60e6469d401d804603d400e935f132900764cc80f500561b4c0a78029003a1b7c38e84110826105c3ba81dd00be03845f0812b100605940b1812909d6147c2a8885f109a229c96a92df0dea1be4257805b0bb21634072844f0d8a123c44f879f04aa1bea095c1dd0eea053c29f87bb0f7a212442f92d525be15446fa869b09fe4b5c49084750f85017e0158029003a03d40ee8775029e017c094812b1006362a095c12b08a6232a095c1dd0eea053c2e2869a80bf07743ba86d3029e14fc208841709d6147c2a8885f109a4b7c097805f0256123c2098415018e11d42438990825f217c400885b11964b5c097879501924d34490412f82ce05b448c91b119460bbc2a6891680bf077420886d3082e13ac28f855110be213496a84b1095e1dd40a7805f02574b5c1b1405f83ba1044369841709d6147c2a8885f109a4b7c38e812f1186200c02f81dd029e1b7c20384731a7623bc095858d01ca367c362412f83ba154442f884d25be017c38e80c9100634ec47780e58b1a208c449402b803a2562014c01d01ea256429a8411082e1b4c9a7401d8046053c18b86df01ea25fc3bb81db07c60f841e6814b10be04bc07283b3003a06d448882dd125100764bf83e1003a00a492b895105ba24c200ec3170ae6007410e83cd07c216040158313128624cc7d082db09c213ba072c0f512fe1ddc1f186df029e076c0a5885f025e0f341f080e50efe195c0da8029128618dc34284fd889a1a22014c77f0052007438781750e8e1d242708637035a2a6c05f41b58efe244c925891882970e743de88a702c60cdc37a412f8a3e14d48e7892681cb25fc07a80e509fa1ddc1ce83e303b6053c18b86df079a140c09786d724e61eec18f929a825f053c1ce8337063a4b0c886885881cb04bc4bf8777073a0f8c0ed814f062e14fc07a84110826113c2ec847925c6446409483e1079a0c7445287ff0a9a140c0da80e509b2052a072c0f301ca2f8435e8a9b1252249c248892081cb25fc1fd8227222a039446545038b0200ac188891725522592097c97f0eee0e740ed814f062e1b7c1d684fd02961ad426c934325864d4489688ab025e213c96f833300b60d6411d83e301ea1c742088413082a06d422780f304ba097c03b86070f3a3e2c7c488570bb9052e4bf83e301ea1c742088417036a052c9be84ea829725fc1ce831700560074094814b08f20f841e6867512a2495c4ba44fd92fe123c0da40e58352059c0ba879512860394277d1c511a506d61ac8777073a0f8c0ed83fb029e1b7c29f80f5082a142411384ef26864b0c9a8912d1a7622ac452812f124e26ac427886b036a14d496f82e1136a181c28184fd1ff113be2c085730afe15e4277892707c20f345ab925712e513be0ed8777073a13ba284c1db0eee0e744de89b109df0cdc6c544738822105c3ba81dd24e6058c35a87bd09d6217c2f94453891e125c2498473125103d622984ef12ae03d44b189c5121a1604015897f07c624b428483cd12f205d497888f305c20b6c4e1893f0cae47a413a91e50ebe0b1c18890e1245d14260ed839d0b82147c4df855110be1ef44538163066e16fa277c0f508a6258c1f0897e88a7114c1f2897e88a703d447e897f01ea30ec46392d70746257c1f584ef122a217c43181b50f7a2134453895d0e0214844ad853b0ede101c36f814f075650f496a92e310de4b1435c86b708a513be8e7852107d625740da891488fb034c6804473a6ca24820dac531251d06ce6d48d9481eb26644d2938501e9008e01580230052007448240f58056008c014801d120a26840ee89a50ee2) (q (ReplayFast.packedGroup 6 0x446a0389348047150c0c58cc717e6147c2a2831703f6008c9f883e102224ffca10821f068a0064598846507aa24a2088c54300464fc40fd818b198e2fcc2a282a70521008e0fd83170a86062c6638bf30a3e15141498023034e04448af8290834f49bc27592450b4a1412011c1fb0eba1d8c28f82930e8624d418b8023037e0714a1681110532069c92285710e510a663b4875d232216943424293898e147c18b894b068a07ec2a1818b198e2fcc269829185260aa4a1582911b020a646b442a989d20aa449344d38a3e0c5c4a5834503f6150c0c58cc717e61514153d15f09d20a9c49342939a8a34a469f829309f6134a494cd3d09f634fa1eac19112510d160df81c527fe50840d341fb831607ec1a28763038a0f1a1a2cbf307aa31da0fdc3e10a86151497c83170316331c5f9802303964fc44a893ed068a249c0fd879d1735254628f81bf038a06a44a5c18b17e60fb459849279ae613ec6bb41118a86062c0888cc687c3062c4938cd307ca3242088c3e1022213244a584fb1bf20c8c6d9494b9c120c8c6db43e19ae613ec6bb941b0992044219cc6b51272332a0c5c18b0a86252c49f833907c60f84575494b831624d428f94128673303458f4321a832299a0c5c54303160ce422c81b707460c824a2c397036d148e5468c9515660e74614418b8672150c0c583208673147c3b1875d037e07143a384e10351062e28f81bf038a501c0c580230a86148c19c81b707c2177a291c7690eba2fbc5ef8bb7150e2f4c0f1877500560cdc69d43398a860ce464783e118690ce63b481cb0eba150c2a2917d0f3a18441d68dc509f6371c2fb941b09921a149548dc90671062e291851f0a862d4c0c5941316ce0f845c345238046148c16782db141212a429445238476147c2a18bdf036e504c61483b303f6148c6b6494380b20212291c1bf038a44248c98505034d14869ad823886434b3c66c41b7991e148464b418b974214845cc4023836e008c2a185231289008e01185430316250c4a5832112a2051c2ef495187de0f8464b494b97e632441f48cd2928b33244a28bf09287008c27089278a3e50120dbc1b7199d00ae0a7802a88b3502c55e418b95d62ccc16b8b1e8047147c3b1875d037e07142a1818b034e24b449a8927126211643a3804d126a1ad4369893f166a008c58f493983ba0e7469d445983261162493c51f038a06fc0c581a7124e116249ac5430a4b187c6698cc70a4a2cc230fc939166e14845974459869a147c0e281bf0316069c49685430c3e062c693834d17e624a42cf863f0c1e1162494c2ab1ac5187e49889288317062c2a1851f0c3e24d48cd8943036f06dc5f949438a86147c0c5861f126a466c2a183210a8624e428f89430a42251616b8c8e928706fc0e281a9166d24e629185271999177e2a185df187924d63b1875d098e1d0a30fc18b0a8615148af851f0ec61d7449c8df70e92150c2a2915f22f6466c190861f197e124449a8dee9273062c49c851f037e07142a1854509f633246638cb90922250c666852703522cba4a1c543198e330428f87630eba1d0c35a86d3186a332c0118c8e9273147c3b1875d1c0e1d2449c493f8a8650d249cc5430a8a45ec8cd83210c3e32fc2488dfb126b19b4499c44d00b90c865f8852117f1062e28f87630eba19040c58746822304446b28d490646353a088c1111b7e0c846c1493189222ccc2918cc8924b15f42b8863e8317186c2a1851f0ed2072c0df81c50b4e18fc0d485750afa183c64f92b9098245fc0c5801304420b320c5c51f037e07140d485430a8a457c492818b1aaa37940c9931e8317147c0df81c5035224b4237818a925b150c2a28cb91976148c595418b831624a62268d588317147c0df81c50352062c493c1931661062e2ec818b089a37ea0c5c5430a8a13ec6648b2f197219340c581f8924b071428f81bf0352355c6d18193051a2baa491c44d1ba924862d4863e923f016402d808492334cc443d4917802e4e0a48ac6950d2e375ca0d8dae809b0134596450f8a1e4c9a2f6ccef0ca2237c34485ed1189244e3bf926c875f2f4411383af041a083c278885d11c924465fb8c9505ae335247ac5a511e9243634b85930e5a17fc362889722061fd4706490984be463225bc10b096d24169f383148bbf177c61b46558caa128c90d48ff918e1d2206ec0dd005923f624a8fa2807f024401f48f980b603cc6bd9372853f0a7c4b448f584be45e22bdc10b097101b62bd85cb0b9201b401648f3874e1a3238fcb0714ca2c8c23f8b268dab023c38f45d186760964670821c8b9b17342e8401d803a1b52475c01d2659239e00e8cf891cb007494848e3803a36ea38ac01d0e290ea600e83a882f700740bd4477803a11da46fc01d2349237600e8e4491af007492948d3803a312209dc01d0275232e00e8d7e9193007490f48c7803a2f5a462c01d2431230e00e8c82917f007452e48bb803a2a9a454c01d1c210c1600e8304912700744c14507803a141a32dc01d0cb520ae00e882a911b0074973486f803a330a067c01d019d218e00e8caa90c300748aa485d803a30ba42cc01d1931213e00e8c3e9063007490b4823803a4762328c01d0ca1201600e8aaa900700748cf474d803a1d323f4c01d1151086e00e821a8b0f007487a402d803a00b2147c01d0b0d0a2e147828b2469) (ReplayFast.packedGroup 6 0xc6c0818d17074a0e8c4f88b8d09262e220f5c599270d0216042825b0c01021619080610046040402e818d010a1bc426b84c3043d02160c682a9040e008c080808502c22ae454883e707d229bc29a8ace810b017402b818d06420aa4107820704760184692858d03d60214205824d1a1a07bc34b8bd50a96225c331866d0f964d7468f424d80ba0c84692858d00ae063411d82ef049a1a545ea90ff113107ae02e83211a4a163402b818d0ece004c154820f040e08ec03081c9044207ac1be88e906b60934207869517aa152c44b87cb0bf618749aa8d1e86b71a5c1ad8cfd21ae2f52154c0230202130c26b8321002601840e4876718762a541be825b00ba0634378821f9a4a377c704810b19b90716436828e8027004c0e587690705004e22c83e1083a0aa40c6805d043e01840df81c506922de400981a51a72134c688445987c2107422c821f0046040426b84c30962377a1f0c41d08b20aa40c6805d043e008c08087630eba011c26b83e1052637743a28ddf0b161cb403080230202150c29b8185098644c46eb441d855201740c68459083a008c08084c30b1e010402b8421102a21d4274810b1a322b7c70344e980ba163c0c680410eba1d8c02383e10e8a108440e87b900c2008c080854309d113ee085881d0f7213a64e0813889a709140c78ad2883b087c22c80230202136420e44598552063402e821f004604048dd84d70526156c22c84d90986134c456881d0f721eb4030818f0272003c7ec44d39a4a3464526918f15b911660df81c5034a0174149855b031e018401181010a8614dc26c84c30e3a377c3228dd687c30d2497742a985520cec1a485a5043e07c422c8047237645948b0875d0ec61d1401181010ed2072c0e481bf038a1d9c2a1854522be14dc30c91c309861acc09383e088b30aa40df821f038a069419d83490b4a07c422c44b19aa634e46ee8ac71bad028e2cc80a288b3008c08087690ec607243ae87670a860ec422684c306fe1acc2e591c1051e1a243168536883b008c0808543037e07140d2875d0ec614021f0c06d051d0c6e0308d1122463492154c1cb0ed20b2c0e585a522121da43ae82c9055e13f48e0429184aa23e2126c5431a1a4fc468c41b1889a35d2030c32100c206c46c18333067235920d8c061066a0cdc19c8d4880c30c6c011810100c206c4266941b1b7d06c6030831b004604040d88dbf1b6e16bc686824d00ba004c14884e31b5d0a46122805719e50936154821f0636353c019810b081e0c5c12f9197221208746d78289002e011c1488d311b62063c02d83e11b3a50ac1578db326ea36f20d8c0610552087c18b8763038a06c41e4824d04be16948cb9109043a0a4c14480170036011c14894291bda35947048d471b5634946ef840b00b6042c0c783e182d21e8c2db424d838a06c403082a9043e0c5c0118101037e150c2a2805d031a093404f81a507c249bc15c92f909c610746fc43e1831a00e402e83211c1236ac6928ddf081e042c0f6807f123e46e4456424d8ec607140d883c900c209341eac02309ae0402126c05d00ae0aa418b83211c12351c6d58d251bbe103c0239301115a174470a88131b3643ec22e824525461a3c1ac830e83630184154821f037e07141ea81a507c201740c6824d0362004a126c3d504d609346a3841d9a4a063c01c80811c12042c20782a9062e247c20e82591b3607ac1509340883b247c01c80811c12042c20791971bbe163c4568813103a12c43c187ad105a243a1f0c3d504d60184154821f062e097c8cb910905260a241578321049a351c6928ddf26ea3852030c061066e06321eac2a9062e1da40e582ad23260e0e12c82ca80c30cdc18b85a50552097c10e804722120a2410f91970526150c2a28d071aa6349c2cc8421102e22141c18d6325f20abc6ab8d4d011601821c1c5990e5a266c096854885530aa418b876903960c846e68335066e35b46a8818d054e0b2a1a2c025050d0c6e18e831b05520c7c1908d651b0614146e688f51b050ce601184db02010aa61c081c90ece0aa41bd838285530d1415483390b4a0c5c3b481cb07aa096c10c821d00364844a1443d583920e043b383d4868b0e043b381c9068a08841eac37d07050d1619582a906720c5c6cd82a70652359219cc2a906520632154c2a90643008c26c810085530c9c1958d8281470c948ee407984ae00cc03c80a312850a666e682991ac90a9640f883f05490a9e2d2825b24c10a660b08d2485270a4c02080371a0d0a4e6a980331a210a462a285c90875087e47a8504826b010409a41fb808204e48c7841c836f03ac93b41118d2a1a5c0888d76834f1b142b291848223506c6b540e3864a3042026c4430bad008e0118543034e07ec19040238a3e069c0db87630eba1d1c35a80230e9218dc2a18111037e071410f84e1035224b4026893f126224e4071421f8a8615146608cb9186a3324248833883f7147c0df81c503521d8c3ae9417036f069c08880230a3e06fc0e285430a8a187ca0185df25e206a4094845903ba053c0fd81630f7a217c0db83e5246632fc2498a4a83f7150c0d38459022225142ef41a79922044461b81a7079a31da0d3c0230ec607148f48275235224d20c5c1db157d044628f81bf038a504c08840238316008c61b851f0ec61d74a08818b004630dc28f81bf038a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c75e8eb30b32044c18f8413102620643fa887f25d60f74362455780ee4d9c3cb85572715156e14d8d0f0bbe1266150829b1d7e156c70c82a1104e0a842218eb900b616ec2c782550c1212642f3455b85360a8475d8e191d7e19d468785b70c1e0a243b187690ede3adc2ad8eae8ec71d8c227476f853616dc1508ebb1c3203cc75f86751a1e183c3b48eb7237a11b441d88ac8ed708844fd8a5104d2089c1c092f314491da614487628ecf27fc1f489f08a87167c10b8657222219f48b785eb0386150a3b1c5a90ebb47bc31f475581120b2a3a6c55b05b23342088c04502221b54032474395960eb2394c15b00ad1c062d38bc88db312a4300468d8b4e1a3432146afa60a27ca354c48923791a36319877f05261cd42a2464590e20b2a30ec73b037d15862b0848d0955184e578863e8c13370c43d4601809202fa2efc59f05124f442db45d1889a3f322e6c03301d9171e2b68575245116fe2c78d2c8b6f0a341508eb08ad70a347c9455b84aa163c3ec454b80b216f49b845498e260f1a2a2c0a3051d150e07e828e8a530bfc0e5802c8a0b281c501838d142514060bd851889ff0b5416c8c2c89fb1c5428a44fb8eb21d943444331823a056a196c32d06623f3a274caa51552241a269c85f239d13360b4831089731a5435b42a58e2a146a0c8c10b032200e415287b1027112de60c920527e112c619d82ba88b305e4016429f84920a7a03dc16104a201ea22bc38b0746316a0d8c1b1257110be10782070c85055e0ab8126884b1b643ac92311a9505f6140817d24720b2220ec5a900390f863ca82cc80cb01a4032805687ab0ab4a1043838d2a12da0dbc037036d0dc61df805686cb13e4260435b864a33f21a6c835231e104a19cc6cd11d50c8606f890286371dd4212911726490a7623384650c261462088c0f90221093602b88d70499004e00988f28533004c2e64293802613fa126c0130d19087e00986088407004c99741eb80260dc20f4c013149d07360098bbe8397004c3e041c980261aa20dfc013224906c60098754832f004c2e3416b802645120b4c0130d5d047e00992b68223004c43041018026047a07ec0132491028e00991b6810f004c3a64085802644a203cc01322a50186009910480bb004c3b5405780260732021c013032e1a3201dc2ad008e2ecc25291bc800b003c00280a4806b15943624023892e2e8a009c013006a008c1ea8d6e8047004c01a8d0900ae34a401d805d088a35c402d83391a9210240188cf500c2008c08081cb037e151426c84c31b0635dc2cc81110826042c8f68bd91026207440c816902be20fc3dc887f1ad212dc25c9127191250ac226816b0e021dbc6b98d7501fa02044c580eb11c21e0a01dc3391a92106401881b0806b010c03c8023020200d401d84db069900ee22583391aa500d6021803503d2015c0098061004604042a18545010a4be41ea8d391ba6103404084d90986377c6eb859b021600ec02e891f0b7d00ee2a2854325f2374c2068061088a373c02d829d0075021603080230202150c26c84d7098634e46ee8ddf22ee375c89a891502161f4c66f887f284d010e01181010086135c688405780ae008c08084d71a22004c684804380c2010c3ea829b08e1010e021881b25a1015e04380230202135c00980610146017402b8dd5177235d202bc013010e0724051805d123e015c011810109ae018419c8293069a06c40f4859106ca02143e687d50fae20fc2068023020213642618ddf1bae245408584b90f92115c3c841b180c2008c08085431ade163c26c84c3115a360c6bb881d1032044408587b910fe1b14a128138814706c4011810109ae248c2ce833900c2080c0f5844d1ab2028c039880e81470184011810123da37ec266941b1c02028c6da4203888a016c2268de283d701842ce82490405072621780230202135c0098d151ba635cc6f78933010b1674030891f049e080c0708084810f10bc011810109ae004c03080871a2a374c6b981c9177201720e4c087085e34540098d7300c211146f0805b0391021e24780230202135c00987690eba1514043868b089e46f46f582650b9d021e011810109ae004c22280871a2235bc6e7805b00c20726079818d85362a7a043c445002601840438d091a261674021846f0842203c40e88150fae20e4238856b05a21272043c013010e03cc222854500f24c6c6b84087891e14a2042c59d00c2151402b824f06ca1f3c43a808680f30184124880e8027004c01184c30201004e00980791b8e008c080854300c20c8400980791b9a1a5426b8dc10b32136c1498413103221fc362871d09f6354203cc24d0046040426b821f010a0c840e4805d031a095c03c8a7f0f421bc440e88ad1bbd072604280130ed207243ae87670b4a11340f591bb0d1222bc8e0837c83d70c84011810109ae130c26d824d0532087c04281cb037e03f40f580eb138e0aa64eb83a1139d07ae0308d271a72351c9fd81ea853301846ac8e011bf63fd46ea424d8046040426d84d70526130c10f8321002601840b08299031a354c6ad84450b321a546aa805b22460e949b3844d01e6356210fc3211a4a087c02e85050de20c8469280230202135c26182931a321a5418d421f864234940428061004604040e581bf0a8a135c26184db0526344468c8d070b32042c34a844d16ee) (ReplayFast.packedGroup 6 0x22490041d7872632a41ed8aac82270a0c08941c58512003402392cc82ab0a240aa82d717222c1a0aac98118a5044e10b820f0389019e11c88d70b0e015a006c1130512075c32b8841001a47243008155089a0034033829b05463ef47238f8f0aae3f320aac15500cf0a240eb80670cae00348e49111037a044c86c8dc90c1e150c6f582650182070c42080bf008a06a429a87010a3e123c0eb800d23921d9c16a8b8d172607842a783ef10be2d94400835706aa0be41c082ef16e64a245c54067801a0a240eb90d90c1e150c888844f0b8e019a006c1d702260a2400680490cae210436c8bdc801b00340aa844d03d6075c32b800d0d121dfc0aa85f70b96044c420829b05120a8c7238fcd01e62f7400b80b30ece0b3c1288a411f5a0f749de90dd145507ae0eb8657001a1a243bf81550bee156c1678b1f07e6325a0bac55b059e0b443b4415582260a240eb865710821a1c25480bf008a1e44017859705360a8c7de8e471fae09542218fc327de2b72006c11303ae0a24006859f0cfe172c33e8155018205d406f82bd269619cc222829b051a3e5c71d8f9501e64c6a0bac657042e45f400e8dc902ea03f20aac21701a6174400e400d83ae044c14486571082003405f80450cc60a6c14681eb02aa0af42b58e3b1f3a3e54789858f04aa4db443d881b15b9055608981d702aa128c9a58681051200340608657108202fc0228017240e085c8be860f1b921a340ba80fd093e0b5416882eb0342015c1ba805d07820d5468d815b21b62d9224fc289018205d407e920705d6068402b837502d601741e083551a3628641f48a1e86eb0dd40ad42eba40a4a4a0f5c44302ab0a240eb85c7089e019c0eb86570d16113c1448113001a030442080bf008a00bc00b920704420a6c8be860f1b9248a40ba90dd0b1215c42d3876302aa0b5417581a103d50bae24f83b5030a13ac1b282ea893f3ed40798e3e85d7108440e8819101a215c1758fcf1f923c7419b872f07e90bae0798e491c861cbc2964155889e2be43b3879d04d20e040aa81a10662015a0aac42909d612b40aa83e9144213cc51c4155945213cc529400d8226075c10b828901c2034c8ff84a915e21af40818dc90b8e48a40f288590b1215c42d383c7089e1d8c17781130512075c32b8841018601140178c9f08522be4331829b0ab61e741888317001a147c29b84c309f246f423682eb0842204c0aa883f1f9e3f1c8908f1c85d73efc7db8f190d2a15ec42387b90fe61f2489341558cc6207440a87f310720bac0aa84d3093d0036089828903ae195c42080c3008a00bc57c829b001a38b47248e4303261dbe3978b368ec708ec8b487ae82ab2004331855b05d61e741f3840102aa23c2006c44f0852075c57c8663053646f423684eb095a1dbc3e784210ec6207444a8fcf1e3a1ee49b383370326003409c476f84423efc7dc8f190e5e0cdc0c98b29167e2c1420084f31b4e2c423b1c83b0841174632b91ff0d7a03f46e443ed87d2321a0ebc1130512075c41985d1009202fc06180d307d9191616986008ba3075c322829b05463ef47238f8f0e9a3f5c2e88557848203cc01b80590aad19160eb8217051219144928ae504ca167c31f860f100519160698af10c89075e144876303ae0b4c089804901a60a6c144828d05463e7c04880c307db07946d042d395e224820ebc1d70ec6038414d82a31c8e0b4c1f6844d05463ef401b85971fae09548b3876e822303e408843ed85a61d8c069810303ca1ef2169c2d70536075c1518e470ec603841f6844d05a63ef42cb87a287db3f346e5893b088a4ac20ebc1130ec6034c14492b305923724578863f0b4e1904420829b0f0603e43ea80c3193e4ae40eb8045103e0efc1f6481f9e2a0d548c18c2c8fab034c05981752552047c42780650661075e3b1828915e218fc2cf81d687db46c40f5c05703d6056a0ebc2d7163e32440eb83ec8f071d8c069810303ca1e0c3de47cf9fa23f5478f8255066e22b49b3881d001a1ee43f981390f930f9c17547bd96660f9c649478385121d8c069810303ca2bc431f859f039e0fb616982d705122c7c6488b8715660fb43bc822718523134488900f0cea17123b1c763088e1d8c22687830b2e0a24089876305361ef416c82d10bbe2ecc01782a31f7a3f5c2218fc30f8324649b647bd8f06165c3b1829b0546391c7de8fd704aa1e8e2218dad1f851e4614d82a31e411e0e1448113240e03043b1848f042e1904959892515ca21041158227017e01142ef82bd1b9223ac0ba870f25520c4452c84430ac21d1c0d481cf0f061db416a82d918a632b42e28ab68f07363c3c182d71442273c2e28a3a8f07295c51285c513a91dbe2218fc28ec71d8c14d82a31f9a391c079876b948e0b5c51a476993c20fcc520476382260a249598841017e044c3b18dc9076a183c14492b31082180414d801b005e030449286410c7e061438e92a90b12167c57288b5089e089c2148311062e1da41fa880b103610847dd8e3f1f6a19d40798a3c8ed30b5416b876a8ec719cc8b8829b051a38ec0798a470e162912304c32d1e39179e04492fc8bbf45c425545b79b1a0eca2adcd0507ce0fa4571449985fe00b2089c29b05421264089844b1d6d044e14d82a11a1e12642cf85b70c1e085c70c80370ab6195c33e85eb051e1a3c0df81c902d2)) (q (ReplayFast.packedGroup 6 0x2ac10780ba854700ec144808905460b1a16cc7470ebe175c10d42d7843e080c321404d809a086a168c6eb04050a8e1448089001a0d1c10680690076083c146c21705962394091c1bd0245083e6f38bb2838b00ec10740bb80760a341518fdd2052396c3a6901c80d300ec006828900d2169412f85f70bde022408980bb058e07140eb93d105d5075e0eb828914b2272c1ce84fe838b0a2404482cb01b60b1c04a800d11760b4427881c485ab113407f4069822601a401d826705aa0a24006926f0076083c05dc04701750b5600685ab051200ec10b82d521b2249440142d5801a0a242d590f70036006401d860f01ce1d7431f86430d0219ec888816b038646c41b584cc841f0a8c1508e291e1a3b1c3a68ef880d300ec1338069001a08ec1a3834905aa1c0c14480c10076083a16ac1130ed60b5416c8c92841f0a8c1508f0d1e223b1c7148eab0b1a054402c80330fb21f7c16c913282270a24044803b1bcd01a601d806921b200ec034800d0512183c10682170cae23948b782ff041a085c86c911111ca380c0e1811301f746c49ad4069801a083401d82170512022416588e503860b1c1f68e0305fe46c2033c6eb043d00ee00682890076019c2d2825b238e172c0629161003233dc07d806907de169410b849f041e1b9c00e4069830a003412d85cb051216940628017009600648849161231a0d2419d838700d2083e10b849f0cfe02148be885901cd03ee00680670b4a0a2412d916101f60fbc006806704b600ec67b80fb051244240bac34902ea058610b877f118e1d1207dc00d00ce096c2e582890b4a031402591612212471c01d821719ee19e433e815501f60d4c0df88eb057a246c16b40fb801a019c2d2828904b600ec67b867d018a005c1c38085043e1fa4321406782c203ec10780670766148c175406781f6083c0b0806707df246c175406781f6083c006828902c2019c0c290e706920cec0068289231a01a615182a11c523be47888eab00d23b7a107c00d0512058403380fb007616ac301849f0432005c00c801b009606b42698cf722fa083c1f780e70ebe253c29044d38c06005c2d5838715ca083e32b917d0406488a0b0c0fb001a096426982eb044e2a54269828909d20e1426980fb0ad2003411582bd0452083c113825905d600ec27189cd05aa058455d8ac307ba2ab2274c00d01f6096426982eb0076138c0eb816185460a8475581611c51138e0a3806689a700342d5806701f6085c144822b093e0074269865709c61dfc10d861d1935138e07d8067001a08ac10b85ab0512127c9f9801c89a7085c00685ab0512127c492801c893f085c0e181bd034a232c9f643ed8b56126a033c06700760a2467b83ed070a05d21f6c3ed00ce00ec67b800d051216ac30182190036012c0ba83ef8cae085c3168af90efe1a341a98169051e174c119816b03990fb6033803b19ee0fb48f3877f02e90fb6006828921ce019c01d8cf70cae463407d85ab0c06086400b8019005e0d2419d838719ee0a2414682a102ea080c0b580e71d323b5c7668ec91da2064c1a643878ba64d8a1c2c77f04730224342406781f608e4113800d04b20bac0338a94847308e4113800d0512019c2d590f7005e49bc12c823b152a0a8400685ab01f60a2416b8eeb1c3e3b8c307858f0eba128c8de8ee527de22b211cc2270512019c00685ab04b203ec01d823927a20b5a1b9c2170efe230c342406781f6019c11d83850d0e0a8c1508f0d1c52111c1b98ef8870b00ec07d800d044e019c12c81c5838a0baa107c17d022622ea033c22b001a083410780fb0076085c144828d0542019c1c286570946475c1f6838705923b4c0e1879507de208c30e91a923661bc476b43ef885e182c1e48bfb260e298c30f8ed0870f1a0432b822b041e096410b838687db1a0432b822b001a083c12c821705120b5c1c3c2bd0c1e0074321868d02d2086c3a384db06a50e1610b8289124a00741bac0df0955019e115800d041e096410b82890eba15f4307801d05ae070c0338af9001a0a34150840106ea0e1470d80f31d9d0e16114822b042e1a1c14482bd05a205f49438a6323662c8424983391e050b4616888ba86eb0fb43b443738b1e00dc45693ef08863bfa175c2a305423bb2033c28d054210047698ecf0cea019a16bc28d05423b2a168c0e7022705e408942cf81564bf211cc38703ae0b5c16c8a21070a28620ebc1d705ae47f20ebc9cf05b22ada0e2c4e905b227320aac16906e6044610f828e81f70a24006803b008e179a034c037069900ee00682890076169412d844d15d9019e11c8b2480770a2400681c509520a6c15082a300763c347148255266a034c144800d0546071401d80fb03ca36a425482590456089c15182a10512003414d8eed152a0a8c144800d05360a84776828d1daa044c0aa81d7236500ee0698217008e03e40338259045202244209201018600b408888d700ae04740d4803b09c60d4c9374067808e034c8b0856d0ade02ac420920101860a1c0338069023d00ee07c804709520a6c069821704b2089c11480891082480401680c3007604440b881a900ae0cc4167845f0ade464426c8352859f085c02380c3045200b40b882270456096411d80e1022646442c48a951cee2ff483b429b8b56184a11cc3f307b631b465a41c581fe0a2493581c503d7) (ReplayFast.packedGroup 6 0x1acc1a58156872b1e0c1cd8399072a2e7a1cdcb87073632523c1c78316cd1fa69cb86228a23012c45b44a780aa1fa445e82a50a224ca425384fb10762164411806b0b92215c2c2485986fa06ec129483b86ce4a323f4c4a900aa07dc2c282a50fd20bec41880b5015e161c288883b09f608c41be47e9854a14442c287e900aa07dc05a85d10bd617c410e8859060e0a3c430c27d056d216615280550b0a02bc0fb80b50b0e20ec28884a909f60df42e887e90be2087435e8b95016e114460c82b70c560afc28e89130a6e04cc22584ea90af17c444948459f4e25a4834483b854a0d9c8e4483398560fc4591474f968632c41f18c408e07253446445f3a25e188a152c2a50bee17ca031d06700c63f8a2f9c2a50e06015415285f30b0a0acc13446ad9f52203c83542a5854a01542549264854b22bc25487e923921af402a918b0b0a47fc6e48b950cae208c87888bd0d5a172c156874f016e17cc93c844b02260a9441988358c3e19da419d06b1f52421c14f8e72905b1b84a25482986020f12413caaf158a0f7c533482380aa09e48ff481f9ce6095484240cf842e033a3f4c51122011f3e5b383e517411d9e46992588277301409d474d8ece1d323e4c62b056917963e485e518560f5c63545e58bca0f8c61147c99646179458b47bf9b5246c23b3cb0d07d60f445c2474d95c62b5c56c46e982f220c2303c7150d6517ce1d885d18a221c0a2a6c5d106a9144602a858508a70ac48ff43a18a2214da1c7c453183d0c763038c7082c71944374414d83ba2aca09dcc67163e0f7c64b4101820220c2089d2690a6d0156089800d074201542fb914880ab0e842fb805481eb04ec02e40558952044c00680f5169a24bc1d0838f0bd6015207ac00d022629c45ae80f516a2076c1d085d9071e05342f988ab114a1efc3ff81630a9a04a4177831d16961b4c1a94609978236421d0c38f095200343bf83a081eb12a407a431b8efe07cc3b340f5a392003418d877f01ea09741d040f5a3920c6c0f983b30c1203d41d8405580aa1dfc3a6868881eb0b0c3bf84a90bd61d3407a46258c4a2a12327c23d1c7a09047c342478f9e2f9211ec23d0492091c7254113871e044c32b84a90efe1a2c34485eb042e1d32203c2fb07650e3e254831b801a49ac18d438997ee2fcc54381d317dd0c6e5ef8bf907d62baa089c3890bb2044c0068a8517862fa45f287c504820c6a1c4c08902260034254868b17ca2a145e18be90eda1dfc0ee8beb071e48dc42f864f15d1044e254823b02262be42f580ff0d7a254c0d884068227207c91b800d0712472411081130bb218943f487c90f8a1b7c23c8ae70326512a089c00d071208ec1d891010226219a40fd237001a1f3a1d0c0550d150e261cf838915050e561ca83a118751fa657b83eb18291f3e9408c0e8f932bbc1f58c068f7b04f40a1802c8c4b2a4c1f58a6087230e445f48389179d106e2ca841b0c491a0e3ab87610d051e8e5438bdf17de2fdc0ed8df28e33070404e8586879f0f3c1f38b148a371c6428d479194f62e7c5cd9263172d1e0e3c18c3a8a3749a428d4783874a0e8454c476ba6562e1a3b4c5870761152e122854a893b11bc24e88291fed0f7614488ed18ce0f7464b4767845e1d323b1d30101fd1d760df816906a91d363168633043615a207ac77f01e918263bf82c30d150e1e0678cfe865f4c8419788d915650cbe1c3931c865b1824196832f1ef11c5e167837a8e03053498892c88df74a7c88846f1859e0dfa0e4c1bf03911ba630c828e8dcf12ec29b46d98b4a458222bc7730df10f2e1e5871308ad1b5610f863e8ce715ac278c0450da901e602e807909e106267c290d1219642ec0c490648c7b050401641898212062434f88448c273d2c83d8ee720f2064483e45e7820213022e8d30f09d5171e3bf86848b2f169c5d4863c8b13072c061457b837e4a922b8c7570df515ae07c80f700ad15a6167805c8ab714dc261921c8aaf327c54445439d76203c778452d83ce0ec41b680568a43049c01644ff8c1613c6389828e89d3149c57f44e38926322a269c4a903cd07260e484ea893f17a422744578e2e0a3a215c04717650fbe626847f19210e1e22b842a85d716ac9e842cf8dd21b9c14742a3850e15f418a42a18ade117a107ce03058d075e307828e838b049c3ca41759b0a461a089c5ab15e2190a07dc2550b7d02ee16189c88157476c09c4069806e163c8b3403b8c861c24147400d801a0a24034918d0076464c10c91090b56071201dc00d00d20a2407d803b017602ac67b811307de0a2401d80fb00d2003405d80ab19ee044c8b6804b2222070c0de81a502e9044e86c860f0a8503ee01d80690512003405d80ab19ee436488880950386463410b81c50b56039c307886d051e03ec19d82f9115e0a8470f8ec51dd61d3477140ab842e034c16580ab10ba031400c92271b5221b205dc069001a0a240239161007602ac16580d3059d01a6151811300d202ec01d800d05120e1c2d285f7248a06cc10781d705d50e1e05d803b04cd0a8e01d80bb02260a24006884323210a3609e80ce8227044c006820d00d200ec1448089042e0a3409e88e482270034106803b0512044c64e40bb80d200ec006828904be0a8c93780bb038a083e2d5849f0596444432e40bb85120034151926f04be00ec02391912602))) (q (q (ReplayFast.packedGroup 6 0x257ea00835492b31d6c2eb412b8eb204aa4a2d2d907611b965478c650dca339a0cfc0a311cd06660cf819900ad065e0cb913a925b161c1bf48e3831e3c1a2cdc6c30b361644854417782ee145a446c2170e260f0c42e89588e4717843a946b18b4e18c4446892c8d13141c49642998d921cd414c88e68c2b25147e783371e39146e55783d3158911ee648847b16610fa661d8bbd176211fc54043e796c62b4c1e88b64868b18541e0834503990f3e1e78987163d06069f3862b0302146a123c24707ce32c41f98b2287cf0fa41f38b428c9f43a490a458581d23a2a1cec77f0d621a22154c16906a1090e154895e82cf110c25440fd8ee21c8c0b340f193fe27c41e989ee80c7085c03180f101fa099c45782430c5e18d4167922c8487018c07e8267115e4b8491640fd8bee246c03140f181fa099c07840fd80c617dc2c240f18b0a018e33180fd048603c41ce864f0512110c47189671cda018c77149678b1e259c725912b1cdd259e2c7896701d21d3c7624967806e163c034854b1fc9238e73a8fe91dd641d407485028c9f03f4121826712f10e761218267073903c686c80fd04ce03c402a82b10ba103f62fb85eb21b203c433e859f0cf219fc10b860f051e238c550805501fa0abc32789f291c719f433c82b101fb380c07e81c322211abe4bb936c81e303c4121826700aa2e1c35791e721b209d43bf88e316f5018e074806281e311340788aa112fe0ae402a926504ea259a078c44d0bee03c24b3ca3514960f4c51648699b2e455c4f040f192fe176402a844510d23f9c7389071048227cc5cd80f1173d21a64c090d9251a0ab4327886880c7259c031498180aa27cc86c82ad0c9d25fe226897f00aa2a840068a0892ff17dc36c864f12f300345a947cf8f9e2e1a1cec0550cc625fc1ce89f28e33071c38c439d92f20e740758e6d25ba392a1cece1f1dc600dc1ce8ec492f339d40758eea873b16f41ce45bf82d206fc1a9439d9dd616fc77143998fc246621cbc979072e0e6455a4397873a0e5c657497f990241fc8348fe725ba3b9a0ddc1bb1acd124e5f98bed092628221b8c33106e10c7e18f83371e7125e661d8c2b07462a721ccc39915910f761ee8de88c43165431091888d9f1b24367828e92ef49d443e4703817202c438144a783ce0e7e0e580bc85530aa41cf84a692eb195c45d427f84fe02f2412c35126a60d5a30cc13d010d09fe049827f0c3103c641280f111dd25ce023915092e304fc43745f38b2a17cc210496f8cae21624b3ce6d04823f8a499cb1b126525960258602859b46fc07e91a6850b068c060423f850a0b3211ec64f047a08fa4b1c197051d2586167837c92bf271c4fe83a313e1172e2e58d4092bb017414c86ea896711b4259495b8b1e1654844495983860b3231ec1490c79121608e831288b3141c2424281878a0f1c14084588bcf14dc2f384ea92af45cc64b4955879a0f9463e4933926631bc1ef8cb692a3318422c83c2929f1cc4985494d98fa325c1e88b36929731e464983d319ad251619a8f749287324463b83d319a524d649a8fba892b28d424a8c8a927f24fc7dc445d88ba408a49fd0a5064640ea49cc3f118522bfc1f58c3c890f047440243f1890e325c1f88b1e890f0f8c2434935a152426480d810d1eb524c64988ef503263a72499cb1b164d24c60ca818f1eb124be17e9140925b1cec39a856892531e0410f4927855a2bf2238c831023a0d52199c33308e115b62b691ea924701048f8491f8eca379a48cc2b11179245608e802c92230154320424d83e60db4126490f8fde0b8a470c00d11c10476090811d00ad238612589688e171c2c470430986120dfa483cba918bd1c2e3858a47092632f2481cc331872124461b48fd8112080a47cd3d1100523ce61c8a1b092e30da478cf01031e3dca476d2e5241d23ae8e08de691d30b0c10145338a6606b245ac279116923968b891a7105d0e461c891aa91c70f4c5d048e1948a32ec24a8cce89df2fd42778bf291b320bc25548d3999e0b7464848cb856a183c20a48c996e22152011c9f5174a27d447e80229187217416548bd95e24804161863a91774a9c43746d58b4e1cec36a48b78ada4a8245ac233051d22ae5998cd707d6324a44acc5f0c1e0ad2449c57d177521ee8d789010bc22352438c00d0acd21b61b381690951219e41f939e883b085c20e429b80aa0a6a1d7c3a7075d218e18f890c803b085c00e4581842e23aa23bc21708ed14461a085108177015405d434d80820d32097c777025d15fe2c0857e90b3491c47248578ade238a23cc3a308f120ee00693029053085c4314803842e200a171c00d05c50bb600682ec85d3003417442e7801a0b9a172c00d05c91c4e389882888570ab421543ed855e0fb20bec0d702f920ce01b92768ea71dcc3a9482387fe33923ecc00d275d140e00685028f071654613474f848a1f62182c1f706091ac610b88c28ba300348a14585801a310a254c635042e231432885d6894f0e9451f445386660cd47a8434b828e485213ed30f04fa1ac20b1c21702c50cb619692e8854b1d3c41983e507d62c0202ac58500aa114c25484fb220217ac93c86bd172a174415284a700aa161405a80af0d4a0ecc10b91ff1046195c953886f055a0d2c1474717992e149c58f46a586f625342c3439b8e2e07cc1bb434b8d4a) (ReplayFast.packedGroup 6 0x122e06c848a8a8309dc3ca44bb897615ca06ec19301b914f67e78969214513d60de82ca85331cec14c44cf93560c72240d21304ea48e2216c541258d0c2e401830b0f29101e103826482b7183c16340238046056c20a82170d3a097442b435f9d1609047fe4307860e09ea0e2c827038907e60c981951d45056e1af815b004607e405780b5042e446c89d87690b92034441883b1080e4b621afc02304ba056c70981f980460b540adc41702b607e405c82b10046167c10b85ef11ce097c12e879506120eb436583031c1507e6011863102b6085c2f7825d13221b3c29a88dd16be0b2a0adc1f902b6008c2cf8883247d07e6011825d02b6085c318859f0bde239c0fc835f05621c4c1d6435f8046056c12f8b1883f30b3c18385a2831b220c163415b82b6105a0c3c9d115660b84560415b8046056c467825d0bb2186c1c0818d062e23342f28187235d0636946870a82b7008c2ec861b0702056c1d388cf11e630ec46685e5030f1d4c447415b82b60eb20c1d28d0955056e10b80230bde239c12f86cb0e120a2401182170bde239c21682b11afa4e040f386cb04be097411d85d90c360e0428f873f0a5e133c8a0875d02b60bbc0e5844d088a14f40c18057018e45c432388cf0e16120406e8947031a1ca40c381f906be13d44b58cac89eb1b942a7944b09ea217a1afc35f156d07e60fc82e1195e314441189868e531ca45a08b4511de2cea394c1f905c22c8a0c6c18d1f6a4dac7e744cf9afa4e0490a808f011a1ca2216c217004617bc47386cb04be1c24011825f042e17bc12e823b0bb20a241c0851f085a0cf4226844525621c2c06e85430a1e063c41689d0885b239c8a081410292133c2168858905b279c4f2882d13b921ae74080e91df520be33a84b4904f200c25f87958f2a0b1237ec22900591bb62a6920512bd17160ee85c48d53305c54b9187184519de11081748ccf4c344c9461d9e0203a474244f598ca13d4673458185620144230457f8d52113a2b1c3b704d90e661cc8f191e563d542b181fe873325a42108f1307323c6a25dc62b221d0fee2bf923e867345c4907882e846b19842b440fd855e081c4c440238b02008c07e823504ee09d40fa82b10226183c1578c5f0c760ecc19c83879bd61d3219ccce1067108d631c82750c1e0abc0fa83b10d620b3c1d988e905861c2445a8de6822736a41c38d9481fb008c2c082b101fe129411a860f18be0abc132848f1b52186c62a827504ee08a4113862b04ca08840fa8381075a18f42a68cdb0a3e044c37e88cf146e19dc49988270ef2223c3a9817510b6199c25d80fd0dda21ac97683fb188912ee6258c5707a22c4211ac581055e099401182bf0c720abc13281f501a6484c13b8229044e20a411a83ac86730d5488e863c846b187431e87090e7e1d72011c4bb0b020abc19c82bf1bd60994330802304ea08d41588289076603c418b850f933e120225dcce9067308d425d8781089e160415882af03ea09d413b850f086a10dc24480df251a1d0c19c863d0eba369c2a68da512b9143e8de82651bd60b2c1d981c3037a4af43a644bb8b0212ec11a860f18be026c98682af03ea09d4558850f19c20ec495387430c7a0d52287c5810976026c558920f046a183c62f8893264607d41148227075a18f43c086eb0a1e0172344c14512e112ee22188d8891b30e450d82e1185108d62c082af046a113c24684bb04ca105a25dc6d30c720abc2ea91bd057e0af4244801d2422483c2978708891b160415789a8846b18e42c0860f03ea12ac34484bb251a110c25582b1055e08d4028899106aa369c0f383b108c307d415e822904ee245211ac63903ea0cf40a4814109b6132406c8b5f025612344d2920f08c208d401644bb83ea183c31c868909560ac415783ad07660b3c132822f21c2086c47386b3099212fc26184bb00a203645af920f132516064d08afd117a26544d09323016e02d44d682b3134e127c07b80f911264c8c90085810ec20d546d38487184a24142f38064934f22f4991849f132a268410b80f701f2018441882292239268645e89a12646127a4d0c9a7134126c605880b9005922f631c88bd0aef15dc22748bd934218e44d688bd134d26be39a873b0d96067a4d3c5df134d26b64ca82b313531d0c4d445e7838606e42f349ab808a2a242288117078504565448d99022a045c2b549a984ca0eca4d0d17115fa12aa4cac9a1132a0ad42d588bc934f37f422745779bfa200c2bb85e8934b239c10d86b29343265415a82070762084c2d59171061208cc4cc499f81d2150a13dc27b125926761138264933312ac24f4995856a16ac4c44993a53a12aa4c8c5350359263652f919d022a0dfa378d1a317521bc41d641c5858a070c0e381c4931700740d2c1c3037a06924c4c3b3075a082412c8309a6c20c224c3c9d305c22ad21c3c13f028a0e1a448c2c710060b143b287610f2a0464448496d8f2a0b22184c803058a071c184879489834f9c13d8468871f4f9c260431d871e2bec4b6831c890339042408e7a871f25b41c78afa930b036424640dd9eae25a478e40d981b203724c1c21725e2051446b498198522c7c1eb8c6692ff06544bb449791e61794466849713be28d24bbd09d12d23f224b3c3070ca51a2636486d309561a241d647098e1204ac4b3892f0a99259e264833d0d65)) (q (ReplayFast.packedGroup 6 0xa41d389250c82110c255824d0182079c02882bd045223943878486849b12ac221848f0442183c00e835505de00a41d38381010e1904126845f057a198419c856123964a2c3b681cf14b20c360068319061e0c3218cc00d0622283c1708c0a8623155442f8801167a2f12187c85f10022cf40068bc2849b14cc19c42038e7e1ce44ae40d9810e22dc8b889988053021c5728087003a0d5c2d593d1124a00a412d88028053021c00e83570b5618fc30682170c824f4418b89250052135c262843f088e04ac22c870b01b20304309832f041a085c38c8cea81b322dc1068925229602fc046841c807f41ec841906913463b9a014c01d06ae021c1a98029041a16ac31f860d0cba24940f3803f095614ac227403f807e037c08e403f842e03f406c89928053021c320801d06ae16ac9e8925106a600fc9878028807f16ac31f860d0c821c3449282fb07d100760438ae5010e0cb4043803f003a080c126892505bf167c12e88f8849b021c00e803f04060cdc1d642038992136c9f68925042e3e84379845125b6006452a82690b3e1134222859b066906762d5825911f100fe043803f15c90486188830f024246a201fc087065a021c01f85ab0c7e183487b801b27a2197400e892504060eb4188878b092e0c6425580df0339080e043803f0b564f44492820304b2200a101c087007e16ac320863f0c1a43dc00d93d10cba249410191a90626089c1bb81c70339080e043803f0b5618fc306865d038606764c990fd0e1633c40068608807f00fc043832d010e16a431f860d124a085c223843f0b361852092cee3101e3ad201fc087065a00740438d1b064e43841d683271a360dac1b489250c82079c01f8125040613ac98a84b6824b0b047f68484807f346c492803f09d63064092838e807f0c9c68d836b11fa190200ec087065a007416f8045010e2494320803f260249443798fa1033a011490380bf011a068c5af8917075a09341f042df810e2b9400e808705be4c0468d832c85bf481c98089250c820c44189925105be4f421f4c53525250c362aa8be4803b021c572808707d20c3400e845306591d561348575933a0eb2229c641025643949f68fa1075a089c1bf43e9810e190400e89250de64944572808727a2167c4928d89066f4fb44ce432d801a2802186c0870a6a190216fc59f133900760438925034a0b7c2d5863f0aea007216fc2df075a0b7c0438ae5064e23cc043800d07d10b7e16f83b3010e0694113875485bf021c572808724fa4f442cf90ea810f019c043830d028e0b7a184c5ef04c708ac13142df810e0c341ab82b31322021c6998357042616ac1a982170611021e033832d11260c3404382af0b5618ec30592b505660b7c379882722e2232a16fc8932646262a043c48d05be0cb4449830d1f421bcc08c8d8904ea0ad495a80870ebe1c0a16fc32d104e0c9c47982df119a0ac445e432b987a30a41e98c20864f0cdc193832b06523c8a19bc4531f5e0cdc78b432d80ce0cb4157917105660c3492b88271322499c3e99299119712ac3858aa1201640bc18c83b7142d0cb6246832d061a495c95587d3082d1aa605c8468865b209c19688f3119a0ac43544827872a1f4c54a46a993220c32196c30d065a45c41588990866b0cd4195933a8613224c18482fb0d5106368e0818c861b0c3420b47918f5e1daa38fc7af0f210cd699d83351f4d1aa642e88ba861b019c3e9882700ce0c3410582b3055e082454a917109561c2c77386a90632297c67846a9952a30ec3548f4b031e1c7c4ed82e116051aa68058451233a2244817811704420edc1e186a8861b079c413806711963e8446c832d22e2037c13a830c865b12ac385832c91b3366458c92aa9197209c54a823b00ce0a2447992cb11962112466c289056a45c49a584ab20f23d2c7d3900b021a420a465c44b04d1209e03387d3040e019c4138d33119a0d42413c20700ce085c4658c4f11ce17bc41348cb80ce34cc10383510232474c58581490eb6079c46788cb0569233e6be8331094d233610388bd1126046441692149197118442c48bf859e22fa37ec2770df922f64658268905b05f418a46e58dca2922413c22f04c51f4e93e822712550c3608e830c8f8f46548458a3307a227a2283c495192502760b9809c897b292c64b82e119ad11a642082c9095e02f2184c63b2646224c42b91e10039049e0128127097a11a2033c0230896019a11bc71312a208dc14740fd81b2141c87e406780460c2403383b10b5218ec3078e89058e0dbc07e45e5888e008a184c02300ce0ec410b83b30bca16a431882cf084e1f4c157833b061208cc3e347d39b4e24bc1aa855990ba0bec42c44f78dbe053c2ac84f68f8f13144d240fd925218ea033c0230b5203f44ce83ad00ce101a0ffc6bb02721ed43e981fd03fe3f3c2c68fca8d773de478e87c71ee107fe35d81ff1d7600e478e46bb83fa3aec78e8fc71c9a3f3a181d0c5217a1f1c7e44067845208ac1d680230b5203f42f28427060618ec449878100cd0c0e1aa821711ce0c0c35d886e90470d5423082b48ed30b8458f4753842e10f44c284aa8b0b161478247298896008a384c22910dd1b961708cd48d8704fc04345e589be008a2e4cb5f1d11168e10b8893261a166e22c870a8ae7166c3618fbf0b1a3eea2a7cf1b113a3c4a25dd28d0975) (q (ReplayFast.packedGroup 6 0xd243178217094601a436688c5067e0d2426384d907624d240bb808f25b10266009833f013204ac2b891b482570264009867b067e104204cc09900260d2400982170d9a231407885d5070d03c626e844e8133004c31785a7042e1b341d882cf02ce004c366821704662312034d15d0f91004e00986370039004e10b801d013217ac46286790896111433e80690026084c317842f23760abc31a80f10ad20bf4388812b05160c84308412b842e007431a862f0ad21c4403482af085e46ec1a381c908b214da078c5cb21b10266034801304260074317842f055e18d410b809901e21c4c32893e7022e490417f896c822f22bc1d8876b0a6e149440f40f181e204ea04cc0690026084c157801d0c5e18d410b82cf01320be411b827a813301a400e8013042618bc21791bb042e03c408b81590ae204ac0f384c5106a14642808515013222cc23341e78c6a0abc2bb412b82561f1a0acc01d0c5e01a40098635055e084c08b8159042e0b3c340867b088e110c0e488c5046612a208bc01d0c6a18bc00982af01e2135c2bb8537042e0b3c340867b088615a408b82330e29056610b834109920504415896c81e301a400e862f002610bc8dd82af028e1162009c069003a085c009835706aa03c42fb85eb118a0bf41d840f180d2004c1ab815901e2480c1d840f181e20564034801306ae0ec46d3838681e30564034801306aa0d5c18b801d0c5e18d4144821707620b3c6d382fd092e0bec6f584a9118a10fc21c84350f1203c44d8850e82b301a40098355003a101c8f1815909ae109c11781e7119e208a117c1ad0562073632b846882b301a4009840706aa00740ac81e7039a113c19685810bd1073610b86810cf61d740e6415980d2101c00e821702b21c940e6c22b118905668f184070a9a14c4047844f065a15fc90785e8811f18bc340867b0eba231438d80a2802701a400e862f0c6a085c00985f70bd619f433c88c50292050404784ff060215a41d88350811f19e433e84df0c6a08bc1a8806302aa0732009c069028e05240ac9215011e02346be81e7054a004c2968deb0ed5004e00981e8854b09a43c8415980d2051c0a08149056a01a400e821702b21e44117c9750761056637e8406824b22ec24288b4822f01742eb871480d324e403483b3003a085c092811705660ac405c80b102b2137c22583270ae21ebc95a843682b3018c6fe844f0bd619e42e588c504621a6a08bc39507662a8408b412580d20ecc00e867f024a0acc3d787ce824b111c00e867f091e01a41ca83b3024a06b409492670e3d04961ca83b309b606941b183270f5e29cc5b28b6913da2dac09280e90f85045e50d8a3507ca292a034c01d0bee01a422385711c1e131421384df09ae045c1d6849910d2056415990db094d0566095831d054a4b6c30f411784d20acc0d6822f042e2a544e5839702b204ac280861e80d3045c00e85f70c5e18d410b846b04120abc24c806904b20eb4167848b0ae20c749f383070bce0f22245c6350c5e0b3c340867b0886125c2eb84a909160722034c49908d60acc1578209003a17dc11d8663004e01a4221822f954221a2034c31d054a4f9c29b861f00d1009e2fb82670c5e18d410b8a95045e23142c18027089e46f418e90df0ca9009e340867b094615a40aa80270515126623582b3055e045c22c801c892f1a0433d844310d9122e29b86e70c0d121e05c80b111ae00b4242c4bf02ad04ae095861c822f11ac15982af09b600749ab919d14be045c1e1831c80d339cc839906b210a3ba4034446b803a17dc3aa445b80b216f43ec4459834a45f2229c779005510de5b18b6f07a62d920cfc6c90e6a1cec0cf41b18362245a1f4d2ab064d0f860f989ae875f085c461438f842e0eba11fc29710c5035e06b823e86f7085c42b41d783ea075a1bbc3930af10dae0f9868c86d302b43ea434583ee14a20aac1f702a9010e0dc8042867b0c943dd40fb806e03ea19cc30105010cde324864b0f950cb62f7844f0baa0992160c0d90ec20b046128804837706ec2bf431986aa014424c430d886e122a181d09d101e3f22145c2cf05150b7e165820f038646c20ffc01908b507e60a2813f005906ee8d3809b25b611ac0168437256106760fc88f0825703cc0778e2681fb1114134408780562df201fc39b038206ea00ec087003a2b92014c3cf116100760ce8029003a021c0ff88fb0c1a16ac9e88347041a4ab426f83170c821c744928217028e030426484db02560a2c01f870b028203f2145c71906f500fe197803e849b2f7c88f8bf483ff07fc11d800d010e00a406084df033a007418b84ef049a0a2c4bf85428517136c014424d95d22bd417089d883ff00740a38028833b021c572844d010e12ac0ce85ab27a245c20cec087003a110c255802904d20cf419c92e511c900a6043802915c903661a2805c805300a40438925033a00a4043892505be00741aa8029074e08ec18b8087116e190438e8925042e03642d4843f088e18fc9e8860d08b21c2c12680c11d2e0a2c20e81c323520c5498781fe849b0d549288315240e26420ffc10509ae1aec181819303fd036600e835500520e9c1c08087124a190406c826504420934227806b057e0af4101812b237a1224943920f06e206bc0e7876d06aa0bbc0068a5909de0c32187ca2714690936043801d06aa) (ReplayFast.packedGroup 6 0x1e7437d93f109d6069429b40d78946060400b804d011a11341d682390eb64b845ed874322de035c37d857d15622fec18940fd808e0872046c44d009a02341d983ad0cae1d0c4ce82ad058d0236026808d07660eb40d2879c81b725544ab408d802e11345ed893d1272013602685f701b5013602680170d0d013622680db011a099411083a7091e0134006809881b701342e8408d809a036c023842b017e02348be40db809a036c1d385d081b7005c2268347091e01341d88259041a036c98a90d881b7036c256800d0711036e5ed837309d625bc8888123260d021601e8e16809b005c02685f717b624f434384a3080e081c1d382bb056e43a406d834b0c561bb404280b903421182042c55b0275013600b804d0be217ac04282170762036c17e82b704f20a3a06dc2bb21d20d2c1aa4085802e013422685f10bd61114190833b042623d41d880fd09d6021415681cc810b085c06d8085051d03f627d8b95042e130c32d86b3051e036c156827f02c614c48af40db84f20ae2026c0170d0e110c10b804d057616cc874834b06aa36341d882fd0752023c065c37b051d013619d92e1009a1bec1d8404d8676084c5ed92e1076201343598085897e25d2026c36d06760d1c1098215042e194402688b508d20ae2034c23f1ca1013610b84c3009a22d415c404d842e129c0d0819b0396019429040178026005c02680690b2e0eb404287350e76169c06540d9844e4a32065c2170112056c2b4408586de1b52026c0690da60132034c0170039013600b80f0805f15fc1324017810a01a4017877f0caa17dc00b8265237a113c33d831b0759005e0428069005e1dfc32a86330bee004c87b8017009a19ec5ff404d80d200bc3bf80850c66085c2fb8259009a18b42b483ac8133032c543408580d20e9c017877f0caa18cc2fb82170da6021413291bd089e19ec04c874704ca085c115821a8133136c39c80a301f90216034802f0efe1b4c31985f70026085c1068259067601343a3865b0596036c088404d8ebe1d840268570805f01a42fb802f0d02113c3ac8013010a0eb44ce860526b616ac12c864303ae43dc3068017003610ec95f81c3038e0dfc9218312810b00bc34080690bee004c10b80850992136c0288149028209940dd803e810b01a41d385f7005e1a0422784290eae1db4009860526b608ec1c0808504ca00fc110806b0afe0264307809b050e483c00680d90a624a2c41b81cf095a0d54177810d02b203cc3d141598a7a25dc3978c150622303a086ca0309e6283206cc21701820c62042c0130c0a4d6c03485ab041a096419d81d7038900be009860500d217dc10b802f21e6237a017c0690bee004c32a8443005e014413282210e86003424783a7028e0176065862480a316ac3c9402f8cf600bc1d6899d0c0a4d6c2d58259010900be017935b0c0a0e9c375867b00a2099410f805d06d613ac376851308c5032e5fb8bc5230e2fca028c21f085d00be26184d926b618141d386eb062e19ec11d8381001a05642b98265043e0174609810d030a14c438d83b506aa0364028891703420cc41a2802f0732059c49a80cb02ee3efa065c1fd01961f34007810b220609b480b41779f623edc7d98f930b7612e20b3c80f0842204c40e91030f7204e4893800f04da3e6a028c35505fe01444b6410da6b61814375867b00ba003428f8317091e198c06084d3074218942ad8e9700a201949608355058225b408281670f8e46cc1238a79161e47d4074886b1d6e3bbc0868ecc82cf003440784211026207488187b90fe6153c1728a69027105662d582d682670a7428b412b801a2d2a08bc5710e8d0446140820e8133169c04c40fd8eba1bac08840f180261902034c0130ba1008600b8021061900fe196849e804f390c74883231cc9004e10b8013004e00fc03486310b4e1b3c0cf86c906120abc4014069804e004c39d87350c6e065c01386370026085c0cf8299030603c201fc0270026085c36986b10759009e01f8013004e241a01fc013007e009c2d384dd098e138426c8069022e08ec10380fd02560ac4144821726463a2498685a309fa05644bb412b840e225208bc01300d2137436680270b4e4c8c34e809983ae127a047c75912b102160eb82c680d3004c01385a71d120dd4333403f8026009c26e8022804f004c26e801309c21364034803f0bee004c952809904d20abc1598209035a009c4348293154100fe0098069254a1a8c35085a7026615b404c862f00c6021414980f1236a127c87882b1055e00fc3d7874c80d3004c04c82170d9a23142f58069040e098a034c21700261b3446285eb0b4e194418b84d909c2131c04c862f00c617542e9844f0d02128c051811700d20d3c3d7812b0562023c17c81af115e1ab40acc6a90a49023e031808f02ee0a92095c2b522960f043a64117842e004c36688c50bd6136431785a7055e0d0c8dd8213229604ec9728237022d026600984e10256004c04c85f702b215c426c83ad0b4e04cc952821702ce1bc40e09349078e0c720b3c217045a24e424381ac82b304ac00986810cf615ea095c0990bee101c10b80130d9a23141158099802613841d98013042e02642f5867d0cf206fc462409980260cfc04c812b24820ac426c81ac825704ac04c8013067e085c36680f1118a175426c83b126924b62095c0990026))))) (q (q (q (ReplayFast.packedGroup 6 0x493409640719cd21cb4735404d80aa0132025c013057500762d5801d06f2083a00ec071009e012c2d58217017e018c00e888d06a6126c365885d05bd0076038804f017e018c1a1801c817f16ac19d80d1111901c62d5830b0c1e01c432b863e80e316ac185860f0c0621640bc81fd236210ba02fc5ab042e46ec9808047027a01c46e4860f01221c3c0a0805f017d0506114822b06720a3a09ec0470b5604f4420864100aa02fa09ec657139101c602393010b564ddc903837912d900ae0a7813d0ee207742aa885f109a4b7c45381d30dbe361c477802b075605bc038858d26da042c650413d80e60e9494a40ab8d2e0424055413ba466217c3be81dd029e1b7c0e98d3b11de1f0c015814b0e6504560d18114824b29c45ad8b590d8e114a08fc5ff04e5047608e818b192104760f1814c823701544fb80550cae1a1c2478685138e01544f881db0cc61db44fc89fd048648cc01588ef1a761f0c42f80330b1a21348b392de8227096c03141018e6218a206ac3251a85034615780d101aa463406ec055002d035615782ea81a30abc2d593d104b2097c30782af00aa44448b781c301a2033c2b88d0281a30154157926f002d033e223801681671dd42e240ad81a206cc10b802f01a2079405980f7015a033c2c3856b023e235c118925c81a3003401780d10586033c06a802701ba0cec0808055023904065a88ad107a21efc5a740dd8586369c6f340d59bce44e40238da681a3009c017800d00aa047467d403f9b4e453a017c02f019e0aec10a8213151636a415c84b1007d033e01383b0807f085c13c803e80af05d45ba402f804e0ec422380d3042e02d407c8057042a0ab457e920106de1d840174057842e0d542d98da705fa156201fc2cf06fe0afc092402f82022172013c02f004e0b52017c217007e009c01783ad00ae0964089891f1319015e2ba803f804e03fc006803f0396123c02a864105860e9c6f382210131010e0f281ab027a050c067403f805e009c1a381cc804f00bc10b803f00ae010c35e8953004e04ec2ab81b1015a07e2013c043005e00fc068805700860974017803f0476011405b8a890236114447a82b7262a0a244a986bd075a0dfc3b2814901aa009a02bc03f005e010c0688057005e01540f98023056213942e4920080af010c01f802f00ae0346935855680af00fc01780b70aea096415683ad131a05242674043807e085c017804501ee03e408a804300ae02b42c383ac807f00fc12e914f01ba00fc12e802f015e254c10b863d088a034201fc02f028203741a38217008a07240f280c30122137c01f41c9808a254c081828d0b11050606e802f008a02bc203814100d604ce26f844e81bb113401780f701f20d1c1d3826501ba13c403281e881bb099407b80f900c2085c1148830804f07fc02a80e109b6112c222813301ba1494013405d8892008a017c02f05aa00bc02a805d02760666578885482770154394405d805e09748a7802f04ba06640e4802f00ba0eb412f85ef0bea09744a986bd016a02dc22280d102760c720e4c02f04be09741d38199056e17bc2fa835504fa02dc225844d0d7a379c25d87610a3a14dc275413b856e085c43083050a920a3a088c223121e1f6a06ec11112060c0a02ec44d005f07244ce83ad012e49ac04b80ff0392025c0f3805d005e0b0c1d3823b0702015413282210276327c492882d0c8a113c101844f08521af402a800d03ee037448584891af2442c256821b001a01545fa8bf7178a05d4543421b979613cc60040dd81ba25da0fbc00d00aa2bd457b8ae714c205d4579402f85861d2c42084d70a5e35e4017413b80aa18e448c405d83ce025c0e483a700aa099407f86bd24d6088411587810276190410d81f7001a017210dc48922e2198443c85b3059907de006890a827703fc132822924d607dc41882ff027507ce2d4802283cf07241aa41cf89ae113a04bc1c9133a0eb40e481f303ce0b0c1d381cf012e099402a892506aa085c0698229240207f44168315063203e41b841fd804a0bfc07341f3839e025c02a82d283cf073c4888096839f025c0e5c0550bc9025e0f381cb039e07241aa80f901ee02241d381c904ca08a49008097066215aa0f3c1cf039603e407b81c904ca07cc114847083af129421d41cf8392072c0e6c3a704ca43540068221091e02620e5c575039309648a781c7055a096457e41c781fe111c0e3805500460a6a0e3c259229e081c0f88259022624e40ccc4ed1bcd033e0678198838b249445b82d08377224c41241af85ba2c7a0c1ca6b175a1de45d54101842e0d9c11881010d6506062ff815882ef430474290ad0d323f22035c1f300d600b208ecbf505ba2f7a04bc097023a0efc15141678cda2e720adc77b02b642a42c990a682b7162c2c690aa821b1e2c08641598b2618a48978422822330f42748c36804f0444013805b127e009c4b4936715463f4a0a4c7590ebe493c273874482471664a1b4111a08e3f0419190b2821b1c4c147408d8b261ea2026c08d022204342fb804d075a438410b826514be23743ce4111821a17dc02683ad133a17dc00b825925c21bea086c04d0765035e4638682811b023402680170d0e17dc1d9408d809a113404680d7240e0ecc1d686570e862674023885881af005c226808d070a035c00b844d25c201341d983ad0e86) (ReplayFast.packedGroup 6 0x3c7d2801d20c6092c0068095208208043e887ef1cd62c4c82582e70cea110c82a40959cd6003c7d2801d20c60034589814080f7016c938401d9cd600740078fa5049200342ce844d088a415482580f31639014e2c8824f0d5d00762259040801f025400e80531dc2011c156807b20c616944b9825b1cd6003c8188401003a22447a483291bb101ee0298ee1003a4c0400790310bb20ab4023807b25c22f6c49e83c5063a02c43528a9480f7007498090650cda003c81884011925014e0298e6a80bb100412880590d72044413887ea80a700c4144801d001e40c402982af20ca03a402e90410b2a03ec83180bb1fc20a9c03d8f488177014c157906505120174820800f20620944074805911b501760748031003a003c818919700ba418c12d8fe101761e6c3d393c7262a413a05dc05904a24d1202ec00f2062100412880e90cda0bb43f887ab014e063c26f8f4880a70a24804803101d24cdc3d287ed001e40c4128840105c5007606e801d1cd60174770800f206203a412889f2803b39ac02e801d00a6016c02c904b1fc217540eb80fe803b02ec3d2879901c20074831800f206239ac12b805d24e23b8205dc0e1003a418c0b7904101760a2402e8ee1001e029c1a9819509ca417a00ec0bb05120384735801d20ca0174770800f2062112c82085951066002c12888da82df007483285951cd60174770800f2062095c9b3800b055620ca06ec207012b003c818800d0421017600e9065001e40c402e8055012a0374103825b20c60034336840117cd037600790311cd609447434095812a017405dc055003a41940079031001a10045f3866d0ce205bc8314095924e0176023800f00ba0854156835311220074832805d055a003c1038e6b06a61864818840120120a2412889f101e64154284904f113a1f9c3f1881b0fda0b94336906308924dbc820405d801e0d4c00e80c1050a10ac3a5924107b9007600e8ee100870acc02f401d801a0074021800f206210040738a06803b007402185ab01764802021c00f206210041a98207003a027c2d58e6b01d209444f88da915160f0c021874d0c620e6c457401d81ba015400e8095001e40c4006805d055e1e7428280e781d239aa06ec60f001e23ec02e401d801e017430788fb055e039c007805d041a183c2d581f100aa00741158229051e13fc19c405d855e25941a9400f801e0374831825f237606a402a80ff00ba23220d4c00f01ba418c00b8013121103760078e6b01ba46ec77081a92082163c0689009052a01fc0d981b701c2033c82a41b3a0823b844198e6a8357015400941a9801e03748dd918d031747ec00940dd81ba003c09ec02704b2081c00e40dd801e03748cb926f004e004a06ec00f01ba009c00b40dda4120374011400f801e39ac832813d11ea418c2c5818b20ca04f447a90631cd604fe01b80fa827b003c7359065027e011c0d490630b1604f40c5d0410e4e062a0d4c25f22a104f6832813d1cd5062e7f0866d0e9d04fe7a48e6b20ca3b84155818f035241042ca88a3103a1eb40c5400f868e04fc007904103533d24770818f20ca135c82f81ad0e96068e3988b36831703a4053400f868e3d2409f8ee1031e419415583170b2a3d24285800f03f5052e286920e827f04fc831814b02df113482a414ba0ca04fc831825f22ca40242ff800d1cd60d1c7a480330ce24f94820813f0896418a09fce6b068e3d2401990650b1604fc820844720aa0a440a0c43f209504fe8328e6b068e04f67a4803301f719b42c5800d01f615749bf410fa18e198c336802321910196032915881fb015422580168197453c0068b4f16a207ac307845f057a33fc1e88aea810b10844518084816f050435a813f01960534025801f051204f4837908912b6052c05b811d02de1f5c73b88ad021e204c40a8fad0f0a21d42d780fd0476062c247844320ee16ec02d93b908664db49b38d3b05c232420c5d0810d0e3e440b8c0f3148d05be40e88ad1ced052e0a6804b027e04f48378eed007a007c4ad84d1029a04f409f81851dda0a2405380e91ced04f600f813f0096052c83680cb029a04f20a7d25718f1052e065814d029604f609e866d24ae178a0a5c14b027e007c0a6895b02821c742708f4f00820a248f988f7103a17fc3eb900d06660ab47d5414b8a6a050427081ac82930c7c53a8f5082830534601413f81962a54065814d0a6a493c1ca82270e0643941be40cb8a6a053429c406d842e1d9a025c04b002602dc03684e51b524bc2036c04b002602dc4c8404b89ba300a00fc04b180601b429a90e3009643bc00f80cb04b60b2a065c04b057601b6036801f0282085c2d085ef009614d405c80b1249e04fc49683ad0d96032a0a2c6f71be9050600f804b0a6a0504103806d21de0f54163414180da098400f413f80da085c2d0801f0bde1a9c065406d803e012c12d82b7042e17bc13c86ce8097004c05b82d4803f007c05b8013180613840a4801f0172300c2d080b1042e151c44185f92382052c9a4814109ea06a200fc01f0b3e169415d401f829214d44c890e321ca051409f804b1306007c03685f88097264429a914b22d6012a0a6cc550025052e39e8737037e258a0a4c77f0c6e085c46385350e91050e73f82411fe5044e12f81128283070c0b8806c827b195c29a85c70efe085c47f40bfa5fe)) (q (ReplayFast.packedGroup 6 0x2d7c10b83b1087e137c1d98da7125e0b6404788e6807f254c35e80e700aa22dc0d8803f08760154169844e807f254c35e80f9004e46ec0518b5f0dc64a5c0f280c307620ecc022803e81f3028c5af80e700aa037408886bd12a6045413487af116e06c408c86e3252e0794061804501f1046607380a300aa03849a585cf0876473419a813302ee0d5c54d9434822b037402f411181ba039c051805f094a2d7c13487af0222011408a8147227104560948055072a2e5c0068124822309a407cc357064e04aa06ec0a301b9039e05180f905aa03761588b5f2401028e06e80e70222113405141118e721cfc02a825d032d028e07380a301f301540cc40a38e7e039c2cf80dd0e72028c10b852f00aa0a2447391c10476096c910811901fe1af415880af2352160c54a83e9088a196448184d71089039e06e82170e7e1ce407380f90c6218e408881cf022a25041344115a37a08d48784111842e1ce439f80dd014603e447380e7044214d402a8111023209a43d78141056204541938c3b16d62db453983e702ea259c5b04141856a09d415a87af057e05a47d083e682330b0c154411181f214d415982af01f736a48d4806081f31cfc07380dd0e72028c02a84db01f619740e2815506a603e4113821881f30d4c07c40fb8b561d0407cc327001a2eda073c0dd004e039c47483b281cf0dbc1d840dda29e03741578afc81bb03740738639042e18c429a823d14da384c54582b512c209d41f483e681cf015426b802281bb009c1338261036a11343b140d78c1a2482060c14906a62eda05dd25f2369018603080b501760f4455940bb955e02d603080b507a202ea05ac0c101ce02d41d380d701ba240205dc02901f2030407380b5235e04441d39391040e02ec4a6821718ce28b423d85c505c2123c480877f142a17b207cc0c101ce02d405d894d0da6009a05ac8d5016a01841e882db145a015416e8900816b02ec4a680e701f20b0c06080d710f646bc088838100c2074423d80b5191a12d44778429257624ea07cc0d7120246bc46a8a3503b23232060c02901f6030405d894d00c2039c1e886d301f103ee07380bb129a1b4c07d41118ee61ddc06b890081f746bc07380bb129a00a43a584ed0a3e03ec02a8119123621ec0888c8d0dbe512c64841118222018208cc217040e34cc1a882bb023220c41148de681f7039c01480fb1a66081c3278c1a81f7018407d811187a203e207dc0d7082d03e68d780e70052319c07c80fb0bb20444699812908f231d2088c0f901f602ec4a681611202044463340fb8176253463380e7028228b41b980fa8283319c073802900aa2404653811081f303e409dc0290026039c05d894d26ee0abc65387af11a903e601480130bb202ec4a680e7058618dc480861b088a113495d8c730dae31da030cb35163e01844f180551202299c07c8b3080c32c7c07d80bb129a00a431b80e706e602ec4a6877f005218dc09d8b1f01ce05043a4806118360b6c46a41418176253410b88c68277039c05d894d005204ec31b839c82772c7c07dc2e1120103e607380bb129a0b844f182c301f603e2088c2dd11a903ee1d182e113c61df4247849116564aec214882f165903e61d180bb02762cb2073c98101ce2c541e68afe81cf0f441f18c2081af02ec4a680290c6e2c7c8d78c6707ae30a410b86d319c602d406b40dda72203748d787730cc61b841978b1f03a2319c1eb8c2901762534014847b0a72147ca25855110f6217c103837681bb00a4060c013235e02ec4a680290c6e24043b98b1f18ce0f5c61482c31566037401180c1040e0e9c9c8847b016a171448e92bb255e0f8401340dd81ba030648d80c081bb46bc05a8029156602ec4a6863712021dcc3188639163e319c1eb8c29042e329c0da89530bb2088445f88b92721030605d894d005218dc43d8ab3163e319c1eb8c29058646bc48087730c3611ec05a86d719164aec21484b5191902d658f8c6707ae30a405d894d0052085c05a86370efe22a40b240b588f61dd458f8c6707ae30a424780bb129a00a405a820701820b0c55985c508fa4e42060c0b508f612ac0148b1f18ce0f5c61482070eea123c94682272722171455940b5920211ec4bd8c6712fa123c05d894d079e235443d80b50d6a2acc48d8df50e46217c42d861b0b26229c429874b08ae147c36e86db226e17f4906852f191d02d643d847b091e2acc48d814480c32c7c03089e30182039c58f8b15079a2bfc014848f040e0e9c53391af16121ddc2e28b3080c32c7c58a83cd15fe02ec4a68029042e015405a80f701f20b0c48082dd11aa081c9bb8de70dfa1184030914106aa1b4441440c181f62c7c58a83cd15fe00a410380c101b903ee58f89e301cf0b6c56d40dd963e2c541e68aff036a00a2060c221163e278c0ef8b15079a2bfc05d894d0052123c10b851f08f61df42a9885f1002089c5848b3513c64e046be86e1071a0b841b08b3305de22a41a7804510dd02ee05d8c09163d02ee1f582f4807700ec3a386428077182c01d40b1848a01da04ac00d04922b3200ec7d10fde0b9a007c095001e039c770400f803a418c007867520aa19b483280950cc603842ef82b11b9203049548640801f003c7d2801d20c602c4470904081630074831800d001e3e940588e6b00a610f482540b1812a41540798e6a812b) (ReplayFast.packedGroup 6 0x1a1c5ca868f0bd6058a07cc72d0d2e08fc06585fd1e5903be215802722c5039e336867101ce08fc79f84491e89039e79784491e65036e30d874b00021cb45fc8207055a2e8406d80dd85ba325a06dc0db1e763ca43c18f3c81b700043968627110e21fc2c9831701af1a5c36240d1801a0d241a3800106760c5c06080d701b608fc0688f330ce2113479740db868e0cec06080d7001a3ca47a285ff01ba112c06d40dd8ce2113479f40db88363cea06bc33b01820d241a380010e5a003418b866d01a23ca42ff922b0196222434a881b1e82131471788ad1e75034639685930d2e033e362889b110a189a065c5930fd21b12062c601004e4632060c2ad0c2e23b422f40a58d8a477c45640a39c6a39a474a834d1cfd025e4858055092502560848697281d00a602a802880ff0e4c380405f8f16130202ec0db065500fe34580cf0d0900a6014803b012900a6006808900ba183c14d885500fe00a495383b100bd00a604a805d053601fc3078855007e36a4069808905960034014805f8f5e2d4a014c8b700be4ef48d88028807f00fc04a405d812a03fc01fc05d007d025630786411672008c1f6805d04ea02540dd805d07da02541ab82b124aa09dc0fa9115046218f204ac27500be0c7203fc05d004e4b2a031c1f30c75017e02f805d00c63ffc0f28dc906d22d7c6f340638a6a017e62a864080bb169c9e885a70c1e07d462f86c9033e034c1d74043801a093201dc04300ba18dc011801323f600ec1d9405d802618dc01184dd004d010e009805d00860ac416a40438026010c02e8bc7029a03ec15982610026067c07340438086017600980d3042e053431c813b247e02ec13a885d23521a9c01f8da88087004c31b8639110623aa01dc0130da600fa00ec0d31051002694685d52561000600e8001088a3e0a000c0091f0a00047af813f1c6d007601d804300123e147bc801d1c6e014e338817080873d947bc80e100a6010c07f40538002113a021c0091f0a00047af85951c6e016c9b3823b0086025479140439c6e00247c280011ebe1b64338807e807738dc2218f65012e00247c280011ebe007401b866d16aa12cc047400980760024791800d000225a47af403b80123c8c1248e368013000400e80090046017c00080091c6e3ab4074803b038e005a01dc01d00020024011800d2412190419d80d1001e194c79b83b703d62812004ce371ea20944004804300763a1a021ce3700863ab40748f5104a2003400e8053241219044f580cb1b52328c1c84053801216ac00e825b00ba022413582c6801338dc7a8825100023d7c0068f8300a60acc00440539f0638dc7a88251001a00047af805f00133ab4074858f018100062258e37000203cc06240019f06014c75680631f0a00040528255003a19b44fd800d1422162c5aa8b1326da000c791887310fa0ab410391030fe63cdc50e82ed079a047a000c0c51f06014c75680631f0a19b42c58255091e1af421f8f6516aa4db400488731ede1e140498001098a073c236829c80c7028c03180a5887e3d92051c049003a038407980131d82481c7bc80890ea5018e0068b1300863c8a029cf8304aa003404f803101d2014c7c280a31ede020405287a50f32018c21e807700b63d92031c00d003a3de407f80630cea2842062c4471ef1028e7c180531f0a027c00e818b01ad018e07f801280a725247b2866d01d2027c00e843d01fe291a00ece37003a3e140298ead01463e0c34389491eca04fc03140c1a6ce002c41940a388963d7c0298ead003a3e142ca8e3701d200343318085103a205c3d687f3110a029c31383eb05d1014e0068e3700aa198c0298f2301463dbc06280c108923de407980dd1eca4d1c237849d14160ab479b40dd818a110406040c5803a3e1471b8f83018a04fc7af40c5803a4f32051c0531e46011c006801d1f0a38dc02a86630126028c7c1868704aa162c21580bd1e6e17fc060843d09463d94232936d0a6221dc4a78f7e818300747c280a30d0e3e0c2c58e3704aa198c7af803708861f047b240a380a63c8c2d280470896044c062801d1f0a3d7c71b866300fd014e0518f5f0896003400e8e370cc63e0c3438053087a3d92051c01d1f0a0a7c71b4097889a3e0a00ec01d1c6e09541288f8301fa3d4200ec01d035625e200ec055002617dc7c1800d1c6e0154331801d1e4609a40298f65087e005a00ec01d00be3ab200ec1ab1c6e015404b801d1e46003407489eb014609647a8800d00aa100450340a39f0638dc331845b1e4d007671b80971f06198c074801d0449025e02a85f70cfe3de400680ef13d5023e2c78255220e4f0203fc595051200dc9bf85ff1e6e0ab414f8f2280c710f47af405da7a23cda01dc28905660abc12d8ead1e6e3c9c074807f00b9006e31686330c6e17dc914801b0efe18b402a82170c66023c00b86370cf6018c04b822b0075025e26d809680371dfc32a862d00aa18cc04780170c6e17dc05190f7248a006c03191bd089e19ec1b5831b099a2a5400680c0814718cc02a85f7011e005c965862d0c6e48a204bc7390b7e1512047c4dd09ae111c3bf85f7022d00ee10b86cf0075014612a936c808b111c275403f81ce03e401f80dd008a014404b91ba808b015401f80dd116e03e4013914f1b2619cc2db403f81f2028c0738055004e46ec01f80230c72))) (q (q (ReplayFast.packedGroup 6 0xcec0078347020a41743968044820b0cec1a4800f00521d2c1a3872f008b123c02284ad19b2334c56281d3198900161a4833b00020454014874b062e003c0028105023213142c9812320b6399c2e6905682470d2419d8001022a00a43a58317001e00140828119098a10fc2c981231cca414c82380330521048e19d8349001e0c5c0008029022a00143968593024639842e69050824700a41a4874b0cd61a1c66b4119801e40ec81e90370e5e19ac0268cd6820b164c0824005a0c239a482e858d0066064c0769059098a001481f4115867600a408c811509ae40fa08ac11906760d2400784d7022a40f208cc33b0692003c00080290ef6010418b84231026207440c883f0f7221fc08b84c320ae416409f8e62822f042c64492f5224e1c7427c89c0820b47cc40c887f102e22140068074800b07ec082872f000a21443478364822b40dc72f825501e61e1a089c18f0b1a38cc7808033087e0a4477e410d976a0352054c2ab0bfa02048c2924d015103f612c90f081f303cc2c240e7891e1a1c7ed8b46800f39a472d869701561b1486b800681cb0a5c1db808b023d00d601a862081bb064c0c78f0881b71cb434b86c5112e226c3fa888501aa0f6c31340d1831e3b7a067c2ab00e9027e07180ab0d2e00cc3628e7f1cf239f444d85fd110a20ea04dc19311c5021e34b91f8810b38741558e6880f7063c77840778326063c78540758e5a164c0d34021804215940ac404f831e00e40848697076e460409c4037821200e40c7899724f604e2018c2db1459002e0918412800b16340274001868e00140148e3500ea3d7401b800b1f0200c47bb83490002163419d8687001a095470280f30a963c9412c8b5b13f6034c9058b8f0176321203ac005068e00a40188f771c6a002c7c0868704aa381407984d7068e00141a480011efa1d2c3978a5b004e2eba018c447091e00c41a38005005238d40058f8106763d1c1a48001070201d41448207055a3cd412a83b700ee3db402f8b830dde2dfc0438a7680ef3cd41db80010b1a1a5c35b85bb08863d8a03ac347000a00a471a8f5d00163e0403a82591a3a3c9203ac029068e00140058e351f02003412a8b5280630d241a38001000a002c0148f810b1a38d4755803104aa03a403a80ad08863d8c02d807b22ce1e5c3318785266612aa03ac00d0d0e03fc702806b9422081c4fd404f8e5e0292014c029069204f2014c029002e004c8c6402980aa013c0118028809f46ec8fd4029805207aa01ec2ad0541002e226800b000a0d1c027844b1eba00f400b404f868e001400580fd08963d72005c347000a0d240008599089a11142d2825f0bb20cec0f8800b009e198c02a85eb01fa38d47a38f631eee3aac451805b0222204c40a810d1e6a1fd441c80f3076e0bcc460850309421f14518404f8832169412f804f002e3aac088818c809f097c2d291c1089a106422280e1007a38d47928c6304824d9a01ec5a504be008c576400b8832027c00580ff002d002e0008599013e021440e87a1083238d47b18f7701d601ec02691c104823c92002c00506920d1c00083170e5a036c00580218b261b148ef841e80170d1c19d80d11d360d24000800b047e3a62005c3470676034474d80db007a0d24000872d001a483c98a825909f200042c9861b062e1b1444b889b107e22149cf8ea50a1a3a9c3a5872b01ba2e82002c0db007a03441a4834700021cb419d8317000a3a7474d823f1d32002c21e862b1d3e385c236844900b60394754400b800a0d1c0688e9d0692000419d8e9b047e013c74c4005800a111c00284d701b603441a4834700021cb40068593062e1b1444f88a111361eac406888501ce1cb47b9819d0e56029c17083f8800b036c1a4834700021cb40068317000a3d6c0058f570b2619ac067400b868e00147ad8e311292110c7a94005868e38c422285d901b60d24000872d001a0cec18b844d1ea6016c79d85931eae008436080eb006219c431388811112222c3fa879f0f5620f40058077000a128412087c50409013e004803c801703ac01887a10f5a01d4005913c804303e444d40098c2e013c19d834703e2026c315920f262a00243308021256205ec12c806b1b26049a06dc0d106920d1c000872d001a164c19d85650d2e1a5474d8f410c52222440d841f098a3cea01ec0d106920d1c000872d001a164c19d80db0226159434b86291d363cec444803d2661044e1a380d101b60d24000872d001a164c18b86c5113e226c40d88850c5217f4750841f1ea903e644280e78ce2189a06dc349068e0004396800d062e036c34b80e70bfa00042c986c51136221431440e7862e0d241a38001001a036c34b872d0b261b1444d88850c4e19b43388f6b08923d9a06dc349068e0004396800d0b260cec18b8f3d0bfa18a4443887f01b61a542628f4081b7164c36240d186920d1c000872d001a0cec18b80d101b6044c2d884cb01de039c07c8f3d1e8217f434a80ca8227036c0688349068e0004396800d0b260cec18b8115022604b448688812206227479e41139e523cb40898f2a822b011c19d8349055a03bc3908bf90ade46c422f41138d2e1cb42c9899b0f1e221a07dd1030fea03ea088c25f22c903ee34b8e0c81b7186c1a4874b01a20d1c000872d001a0cec18b80db0b6203bc07380f91e5217fc22380cb19ae) (ReplayFast.packedGroup 6 0x140018021008203dc02a820724b200f412a8166807b42a4815803d2172017c0304041801a282410389f304aa42a481583b7007a28b402f90b880730084006800300520d2434380391412291c029810e80730cec0f886bd078607ac0bf8060806b0084001802900020d241a3803509ae111c03b81ad01fe278a01ac15b006a3c3c09f8efa806b063c00680a70f4a1eb443a881d1116228c854883b0aba2b7a010c003069203cc074803900423bec782844d027e3c3a010c03501c210ac00180f3069200842269022804300d402380e10072000c0798001000a04240148349062e11348519175007a008485b403581c210ac023803900060004002810900520d2418b815b006a42a4815803d004242e201ed36f0fc2039201ac66d000600a41a4803901c210ac0798005007a407c81184430082023c2368034807b056c079803d0082110c09f90a2808304fc84b40218126008201ec5ff076e19b412a800d26da21cc881826e8073000c079833b069216c42258447098a10fc86380f9217e11cc857858b04aa19b49b680ef081e16ec22e8872806f27bc02a8b80804302f40c28922801318ac22692b0800f01348e04003800a00a4000834900063a5400380091cb60edc06a87fb1036108c26b8e7e801300a4001800106760d241a380210012028a010c185031e0114714400989ae001e014800306923a54000833b068e1d2c74781930e5e028c2d8800701de00da003c02906923a54002800106760c5c72d8007076e16340868e9305122422001c005005200041a48347062e002400186970b261cb400580210072005471040398e5a132c3a58e33006f06b459b4021862e000400180050d2e1cb40058009004206140c98045006e132c11f8e56801701040054037808a01a2010c003000a00041a680210e5a164c002802900020cec18b823f1ca20444060809e80431314004400380120004002810900520d241a38317006e008401c85b1099603bc7488e5d001a064c39883f71012202c88187b7023e000c09c4039808e3a040208595007206140c98e91007a011472e85ff23e623dc40988170e3a440c442893726123a0a022c047055a4b3201ec289052e030c0488e5c80733a042ca8109062e248a01bce2b031e00e426580371d0100e63a58e91035a068a01bc59512450026000800502120cec1a4831708ea0024746803d1c5600e40c78037027239743d887b5107e20649cf841f09f23a0490784d71d060644748403d869234846918001000a042418b838100420bdc3fe881d108e4bdc01e8e5d01de16c44088e80807b042417b87f70fca1fec3db82970bfe208408f813702723e3404181d10bb900860028349076a0edc0078e5c8013001400083170b261cb400a872d0b260d2419d8475000a000418b823f0d8a225c44f87f5107e206c06a8423076a00847108e251c36135c223939f0012388a010c00500520d240078e511caa112c26b8447273e39643a58e570d0e394c27c866b2335003e1a4800e802b00e40c780aa801f00f407740058052000419d8349062e001412f8015004201c4225800f1cbe0104042800b0db2159414488f680430014225808b0042011419d90330692003c00a80050b4a097c0008317011a044480185ff001a01d491586711b7101d644090fb00ea47047ef408d801a1cb401985931db2063c56380e9017e02a481c808d200640d40a5903a81170d24026407580b6170c12082228043000419d8349001e00cc00a85930842204c41f80210706205c442881910fe1e14002825f062e1cb400585650abe011497d9045019e3b6c36c82890be6266c08086632086411c2a39312808b11140024035809a12aa010c53f06760d240078001006600542c98421103221fc002825f062e0e04010872d15aa064c0c7865f0dbe00d419d8005089a414c2619050806b1cb400586930b26108440b8885103221fc2ec803500ea19bc3328289274e1b646974021800200cc00a80050bb20cec1a4800f062e0e042c98923020e04d4210881d0f72449c406872d0cbe002c36f92d50aca1a4c4258849100e229422b86f90be61ddc14b83bd07e90056002833b0692003c0148001068e0c5c734844b207e005402380d1008a1d2c82e81ad0edd0056014833b07020c5c0008349001e00142ec8e690066112c81f84452092016c12f916d0512008482e859908422074409878508121694022818501a2044480381ed0116005408580ac811701f404580bd209a015499c85f8808b00cc2cc8421103a1ee489380ac80431664210881d101a204c3c2872f032603b432f800b026a0fe42af86910eee2344219400586760d240148001062e011400290611cd2135c81f800f0b1a22b4409883f103a1ee440c887f004202b62619058804300cc08b4005808a135c19d8349001e1cb4002802900020d1c18b8105207a02b408a8edd0556008208ad03d001e1cb421581152009041619d8349001e00140148001068e0c5c0828e5f010a02b472f800f0e5a10ac7278115852e0602042c72d010a008470e410586760d240078045000a00a40008347062e0414056866d022a130c81c4115822a1cb434a8ac701963b642ff842b2005045614b82ab200610ac76c4105800200cc19d8349001e1cb42c98317020901160228004820b0294210855f19d9011601483490e96)) (q (ReplayFast.packedGroup 6 0x198c0088003006604240f78021088a11342fc91c10b6a00dc3388ef100f6251c8478ff1015204c4218840b06ba057c0668704806f45943389014804300d444b831700020014004800f04be169400a86630022000c2c98033006e1a5c0f78337081e11140104035862e001400485930e5a035a010c40b081a008480840118b260a5c1db85ff01aa1fdc3f2811f002217e42da833c805f112c0074021a12642340a59090802b00243968593000a00040018033062e036c055400f800a002434b8001000600cc18b80150042164c396802f006e003c005803501561b140c28897008a1fd441f901901aa0f6c33680cb0bf6404c8ad809310ca13e48909016806b1cb42c98697052e0edc2ff80d501f61fdc44088970fca188c360811f0bb6004419e400f806a003a01bc72d0b26064c05540358012008439680050d2e000418b800a801f00bc0048021002a00140008317001e03543fb87e50e5a00340868185008a406c2ff826e801f00bc00a8005076a0edc007901a805f0024010872d0b26005400286970002000c0198349062e16c4077823f0156064c01784d7204d00be39685930d8a226443a84d7087e19b40289020804300540048001000600cc0028029069200bc2d880ef00420edc814858d098a00d40769024804300bc00280090002000c019810900520c5c06a87fb0f6e04e40c98020806b135c223843f21860a44858402f80120014000802f006a16b406a4035800a002434b8001062e002c1ef834c805f00040048005002a00dc06a87f5112e1fdc3f787fb0f6e00a4853834902b6011c34b8003006604241a38317006a04e4362807d030a0fac06180bd01c200bc12a8c6905d900de0028029076a0edc007901c806b1a5c01981090f62225c09c81530d8a061406a83f3008a1fdc80e87e50ac5005600280090d2e00040018033021207bc0148349062e00d40ad8015006e063c01c90a7009e04e480e87b10f0a00f484a840b00b616ec9e08ddb0f9611b422a862b213500f6000818f000600cc18b8005021204e43d987990012021c1ac8029007a03f48508ff301d60164058403d8002063c00480030066001408481ef00520c5c0278087027240741ac87b5090603f484d8ff3081a020402c878c807300dc0c78109124500de34b803302124eac77c401580121cb40148349006a056c0028001062e00dc00a872d0d2e002c77b403780121cb40148349006a056c002869700020c5c01b8039001608fc76640398e5a005201bc0090e5a00a4001800500020c5c01b818f055604341da8039234e081c01e4039806a00a401b80090e5a0014000818f01c60aac00180410072096401ec66d01d2095408d803d15c201b45ad404180121cb401b82ab008205440014041862e00040048005031e04341da800300660d1c3ef87dd0f561fe41ad83590762081c12c8aeb034a489c03e80e9014100e60548fee806f00240148349006a056c002800100060d1c18b83810e5a1a5c019810903de02ac04a86c5014a24c40ae8897113634dc69a87f5110a0d6c06a83bb07b600dc779814b1dde10342fe922b0f9619a419b85b90b7a4f1201bc83f0d2e07bc20792f525ee13e49078eef0bfa48ac3e58669066e16f437a4035801200040018033000a0d1c18b80350b261cb4055819309ae111c089809a806b0024000802906920d1c26b874b01ba06b43b780010012000c01980290043135c21f8447219a430c858858d05210026000800300660014084802906920c5c01080351e22063c01b80090072135c262874b21a2432c09c85250f6213e443340399e22063c0204009806e00041a48029004200d4788818f001240b414a82b915d5002600180290692008422290b500b6112c00080351e22063c0198005021207bc01c828901d2002485584091e2242ec040933e807300840148349006e000401a8f11031e00345754037804200a41a48035068e06b426b90ab00023c440c78036806b00840008005021200a41a48317006a111c01c844d008342ac0ad8922807300840148349006a111c8558003000a000418b818503260114868902d076e042426190cb0d3e0bdc3fd881b115a11348694035808e0cec01a8185008a00e41e181b90382070c081839e80730614030403580520d24010803509ae42ac0008037800a042418b81fa806b00d4014834900420004002810906760d1c18b90d1032607ec4c790ab01de131481683b7031100d6014834900420004002810906760c5c04980c1205a0edc01b90d1032607ec855844b018a017c01a403780520d2401090c9000603cc002833b018240b41db8093008e0d1c6d283c5006a097c2d2844522da00dc05e89ef033606841209001238201944ba8d790a1a055a01bc0550a8e3fec95d8466806b00a41a480212192000c07990d30d0e3f6c12a8a2f004e00da010c33b006a097c2d2802100aa17e422691c112a62512010c3490006008401a825f0072112c02640398b4a11348e089f300a60d7a01ac021000600a40008349068e0e0401a84d7088e1d2c34380410d7a009c54d8039219e431c0c9873101cd01060208053218d010600682550cda01aa01ec11b13f500e601982550cda2d5453e8183174e13dc5d64035806a00341a4803908560ab401380550acd00e60108003000a0cec1a4804103d600e401a83490676) (q (ReplayFast.packedGroup 6 0x8663383fd00de323200cc011005600140038c97000606ac5ed8c9123d2319c00a8c4d071e017200ac3d91852081c0598ab28023000c247920b002a0014001848f241628d407980071926018c5f1400f800a000c32b8661192a31542838005192200ac0018657007a3154002876123d2001c02e8207074e061c0598c4c800f0014001802b00963244003803d00460e0462a8a35061e078400784ed0d6a325469d8c8c801f00ac00380050006324462a830f1926003c62680190022325200cc019004a00ba008c0050006324462a8a3503c20044110918715650046002800319221de492b8c670a764a3455882cb19161c34063864d191e05b438387511565003e0158007000a000c6488c55061e28d4649877924ae319c1fe80d9044e322c0078ab1030e03243868c8f02da31fc6464007842e195c0164005800600ac10b80050cae001c00f802c800f001432b8055000600ac00382270f3a4a9c86c800f037a09d400880290df60994104842b0a2211da003c003000e00d2008c02b0bee0012003c005000e0eb40158039080d001e015825d000a000c008800700b900468f4923d00422f6a003c403080a00ac12e82590452001432b80550006085c01f90ed247a250c3de80110a36001c63d83d319b1001e2e08006802331741e98c46800f37d48e7848f0a3e1a1c0d684af056245f2002c003005600f462a818703b61b943bb8031000e081c1d38011259201fc1bb88b90ffe04a442f85d9114a04bc35a826500ce001486a8b49056e02e423081a10e96252c4a18675111d00c60158003007a315400383a70022081c018822106f64a343728777030e0e046af900f114a007c20a84bd16920114170894a80631764110802b080e001e0018c55000e1232007c0190065001e0018c55079a0f9425e9257000d002e13a800b056d001e01882e11459000e001802b001e0182001c041000600dc003848d07f60182020c0030082011c1d68008808f000c25e8037008e0fac51a4047800600dc455802b097a0b840788b4905e901165118a2d1492291c52186e108590106001800900560e9c49c400380c200ac00985f7000500e62fb802a804318bc31a8657042e09d490890d9038608ac14780790d560f2a005c25904160824005400780560fc401c8021247e1c3c0be80070cae02f400482090092008c178402180720fc418b852307ae00ac10b8c6718f628b40ea82e118f2195c31b89130042123c2128c7680730f5c015800f07c6319a008c0111445009e01c802b0086453c0f5822b004e01040068bdf042e2bac03083e307d60a0c5db8bf90d961b4414740398056002401e80610072003e0698217001d010608e81e5001a2fd45438bf3229e2f7c5e2877904420e2c129809723422fba01ec00900563154044803b88fa00e6006808917ea2a1c5e28bf317ee19dc6f34009808600d40044011989a0b8462c4009830e010c0158009091a004c5a480b48013010c18b8035001236640c38035002209d405a401180260ae2004c035062e00ac01c806104ea002491f870f24fa048400386a7002213b201cc03507e100de599876913c500d601580b7006a00dc01c803b18aa081c699834f04d21a9c2d08829057a03c415b403b98aa00d40158039044e123411080b7097a01741f2827519262acc64a8c4d192245c424a9186807300ac1308209036a02dc4218038806f02dc0158037036a098442182090073002c02e4037806a315401582270452085c46e81470d1207e4361923b091a1d8433082bf02e6027430886ff0a62146442e84d504160fa201ac0b718aa00ac2fb801304d22f6c10391e900b900ce012854080630f8c1e6814f166500be3848858805700ac019802f082e00c435e8480806700ac438402f891e00ac01780330c36004c01d80d324b200c4909803511561dac01e811d0c8e17846854033806600ac01b82b88067123c015802f007245c415b84ab007a011c06980af00622bf405d8221109e010402291870065011662682dd18b10106015802f173a015c53d4039805600de13a84170063034c92c8060805700dc01c891b00aa17440178055008200ac91e803080571dfc64b8055267a00ac1ef8b1e805706143bf8c9700aa28d43318ab300e632340f0802b1be6123c65984e2808301543bf875705b6292c1f589e323d20f4c018403980aa17443bf8ba1170e1d5c3b591e907a62dea01bc0550ba2004c8a340318062319a01ac03d006a00dc2938038806b00d456d403d91a62e6a01cccd705ba2e8201bc717192100be5cf802f14920b6c64a402f973e01540178cd4806b06bc599403395820b74559402f85ba3252016c63725c20082014c0550bee004c97040218c6e1dfc07a8684802b004c3434005800a0d52008c31726020c9a007c27505920b141148761000e1ba41e4400b84ea0c2a004c2750786070c05d4007842e09d40be83c9056a05e4104802d04521e52002c00106a5000e91e91e680030014005800f00520004017800880030004226800e8003000c02d80050016003c00080330052112c85080f3000e3fcc0a186be800f003c2d2825f0692001a004c445212900160048001000600cc00283170b324fd2005c00500121a5c00083170e5a00bc00580050002002401a88970fea03541dc835b07fe227c3db8785062e003c12f85a5002a) (ReplayFast.packedGroup 4 0x30002001c01340018006003400280010442001c04c4005805600041158039001a000c02a8005091e2be43438605012e037c20e8016800300e4002800700560eb40008264800f000c0158227229e010c2fb8003011200ac1138007000a453c021800d17be0e9c5db800907ca2fe2004c2c70efe05ac70191e6800f000c002802b044e453c021800d17be0e9c5db875907ca2fe42fb801b23cd001600180890056001401d8008800b000c006802b007200145e2822704cd0016001800d17ee2a1c5ef83a300aa28240158bf308fe123c04b80f3256210a43d140038056000c00380050bee00f2002c005001e4a341bd802b0006001c62a801f192e32540058c4d0022018c2838014802300e4003400b8056001c2fb80050006001c00f802b074e30a45598c97192a003c9468c8b06f6315451a897d12f6324c03185070c9a002c010400f800e000c015825d0069001e0028c950006001c01e8055002600140038ab3000600f401591e70d0e49fc24783ee800f001c015800f0ade15f41bd801d04b209e415b862f01e1003e0028007192e000c01580110032324c62a8063146a003c62680158016319c00a8c90801f003c0028007192e25f44bd802b01b2089c1c78c8b058e2acc614864d04ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33899 : (runProg 6 (evenMask 217) (s33899,get4 s33899 0) p33899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h38 h68 h87 h88 h94 h96 h100 h102 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s33899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,Z7397,(R u1 Z3 1)⟩,⟨Z887,Z4785,Z887,Z887⟩,⟨(R u30 (R u24 Z1617 24) 30),(R (R Z5404 u107 107) u112 112),(R u30 (R u24 Z1617 24) 30),(R u30 (R u24 Z1617 24) 30)⟩,⟨(R u49 Z2712 49),Z6652,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,Z7671,(R u1 Z201 1)⟩,⟨(R u87 Z1063 87),(R Z4938 u76 76),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2003,(R Z5702 u112 112),Z2003,Z2003⟩,⟨Z2899,(R Z6847 u68 68),Z2899,Z2899⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4080 u76 76) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1268,(R Z5111 u112 112),Z1268,Z1268⟩,⟨Z2303,Z5938,Z2303,Z2303⟩,⟨(R u63 Z3127 63),Z7018,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4524 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1394,Z5255,Z1394,Z1394⟩,⟨(R u113 Z2537 113),Z6228,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7170,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,Z7457,(R u65 Z25 65)⟩,⟨Z917,(R Z4827 u96 96),Z917,Z917⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5523 u38 38) u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2774 u38 38),(R Z6721 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z268,Z3849,Z7752,Z268⟩,⟨(R u30 (R u24 Z1090 24) 30),(R (R Z4977 u76 76) u124 124),(R u30 (R u24 Z1090 24) 30),(R u30 (R u24 Z1090 24) 30)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5731 u96 96),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z6893,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1296,(R Z5140 u96 96),Z1296,Z1296⟩,⟨Z2351,(R Z6025 u68 68),Z2351,Z2351⟩,⟨(R u30 Z3184 30),Z7051,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨Z712,(R (R (R Z4616 u38 38) u102 102) u124 124),Z712,Z712⟩,⟨Z1412,(R (R Z5284 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2569 113),Z6316,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,Z7215,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,Z7596,(R u1 Z44 1)⟩,⟨(R u24 Z976 24),(R Z4858 u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u100 Z1847 100),(R Z5583 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2803 u102 102),(R Z6757 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z297 u102 102),Z3886,Z7827,(R Z297 u102 102)⟩,⟨(R u87 Z1171 87),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R Z2135 u107 107),(R (R (R Z5802 u38 38) u102 102) u107 107),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z2987,Z6915,Z2987,Z2987⟩⟩,⟨⟨(R u106 Z495 106),Z4264,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1322,(R Z5187 u112 112),Z1322,Z1322⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6088,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,Z7101,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z747 79),(R Z4724 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1491,Z5339,Z1491,Z1491⟩,⟨(R u49 Z2608 49),Z6456,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3439,Z7261,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,Z7630,(R u1 Z103 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4905 u76 76),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1912,(R Z5640 u107 107),Z1912,Z1912⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6811 u68 68),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z353,Z4017,Z353,Z353⟩,⟨(R u24 Z1202 24),Z5070,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5830 u124 124),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3025 63),Z6970,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,Z4412,Z579,Z579⟩,⟨Z1363,Z5222,Z1363,Z1363⟩,⟨(R u49 Z2516 49),Z6160,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3254 127),Z7141,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4757 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u30 Z1511 30),(R Z5365 u96 96),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2665,Z6572,Z2665,Z2665⟩,⟨Z3517,Z7331,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3598,Z7422,(R u1 Z7 1)⟩,⟨Z902,(R (R Z4790 u38 38) u102 102),Z902,Z902⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5408 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z6672,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3816,Z7685,(R u1 Z212 1)⟩,⟨Z1076,(R Z4944 u76 76),Z1076,Z1076⟩,⟨Z2027,(R Z5707 u124 124),Z2027,Z2027⟩,⟨(R Z2909 u88 88),(R Z6867 u68 68),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4104 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1277,(R (R Z5118 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2318,(R Z5964 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z7032,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z678,(R Z4542 u96 96),Z678,Z678⟩,⟨Z1399,(R Z5260 u96 96),Z1399,Z1399⟩,⟨Z2541,Z6248,Z2541,Z2541⟩,⟨Z3321,Z7180,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7486,(R u65 Z30 65)⟩,⟨(R u87 Z949 87),Z4837,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1765,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1765,Z1765⟩,⟨(R Z2778 u38 38),(R Z6729 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3861,Z7767,(R Z272 u38 38)⟩,⟨Z1095,(R Z4988 u76 76),Z1095,Z1095⟩,⟨(R u100 Z2075 100),(R (R Z5742 u96 96) u107 107),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2952 113),Z6898,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z4180,Z459,Z459⟩,⟨(R u30 Z1300 30),(R Z5147 u96 96),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6036,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3191,Z7069,Z3191,Z3191⟩⟩,⟨⟨(R Z720 u94 94),(R Z4634 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z5307 u112 112),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u113 Z2573 113),Z6344,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3376,Z7234,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7603,(R u65 Z68 65)⟩,⟨(R u24 Z982 24),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u100 Z1856 100),Z5595,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 Z2808 63),(R Z6763 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3938 u38 38) u102 102),Z7832,(R u15 Z309 15)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R Z5052 u76 76) u112 112) u124 124),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5808 u38 38) u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z2997 106),Z6933,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4284,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1329,(R Z5192 u124 124),Z1329,Z1329⟩,⟨Z2469,Z6104,Z2469,Z2469⟩,⟨(R Z3227 u94 94),Z7106,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4735 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5346 u107 107),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2623 113),Z6480,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,Z7274,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,Z7645,(R u65 Z128 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z4915 u76 76) u107 107),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R Z1922 u102 102),(R Z5655 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2870,(R Z6816 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u24 Z365 24),Z4037,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R Z1206 u23 23) 24),(R Z5077 u96 96),(R u24 (R Z1206 u23 23) 24),(R u24 (R Z1206 u23 23) 24)⟩,⟨(R u106 Z2182 106),(R Z5863 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3062 127),Z6978,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4428 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1370,(R Z5229 u107 107),Z1370,Z1370⟩,⟨(R u49 Z2522 49),Z6176,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3260 127),Z7148,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4767,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u30 Z1515 30),(R (R Z5371 u96 96) u124 124),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2671 u36 36),Z6592,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3525,Z7340,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z7444,(R u1 Z14 1)⟩,⟨Z906,Z4796,Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5415 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6704,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,Z7735,(R u65 Z226 65)⟩,⟨Z1082,(R (R Z4950 u76 76) u124 124),Z1082,Z1082⟩,⟨Z2038,(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),Z2038,Z2038⟩,⟨(R u49 Z2914 49),(R Z6880 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4124,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1285,Z5126,Z1285,Z1285⟩,⟨Z2331,(R Z5992 u68 68),Z2331,Z2331⟩,⟨(R u127 Z3162 127),Z7036,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,(R (R Z4592 u38 38) u102 102),Z689,Z689⟩,⟨Z1403,(R (R Z5266 u96 96) u124 124),Z1403,Z1403⟩,⟨(R u49 Z2545 49),Z6268,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,Z7187,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,Z7577,(R u1 Z36 1)⟩,⟨(R u87 Z960 87),(R Z4847 u124 124),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z1788 u36 36),(R Z5541 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2788,(R Z6738 u68 68),Z2788,Z2788⟩⟩,⟨⟨Z281,Z3868,Z7792,Z281⟩,⟨Z1112,(R Z4999 u76 76),Z1112,Z1112⟩,⟨Z2096,(R (R Z5749 u96 96) u112 112),Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6902,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z480,Z4192,Z480,Z480⟩,⟨Z1304,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1304,Z1304⟩,⟨(R u106 Z2381 106),Z6052,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u30 Z3197 30),Z7078,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4684 u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5327,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2577 113),Z6416,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3412,Z7248,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3724,Z7612,(R Z87 u68 68)⟩,⟨(R u24 Z987 24),(R Z4891 u107 107),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1885,(R (R Z5604 u96 96) u112 112),Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R Z6783 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3988,Z7851,(R u79 Z331 79)⟩,⟨(R u24 Z1194 24),Z5057,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u106 Z2170 106),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3009,Z6942,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z524 15),Z4304,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1336 u94 94),(R Z5197 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2477 u44 44),Z6124,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3237 63),Z7117,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u30 Z1503 30),(R Z5352 u96 96),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2634 113),Z6537,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,Z7287,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3774,Z7653,Z152⟩,⟨(R Z1046 u23 23),(R Z4921 u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1980,(R Z5662 u96 96),Z1980,Z1980⟩,⟨(R u24 Z2875 24),(R Z6822 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4044 u124 124),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1236,Z5083,Z1236,Z1236⟩,⟨(R Z2210 u44 44),(R Z5872 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3086,Z6994,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z645 79),(R Z4492 u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1381,Z5235,Z1381,Z1381⟩,⟨(R u113 Z2527 113),Z6200,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z7152,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4773 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u30 Z1519 30),(R (R Z5385 u38 38) u102 102),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u100 Z2685 100),Z6608,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3550,Z7355,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7449,(R u65 Z20 65)⟩,⟨Z912,(R Z4815 u96 96),Z912,Z912⟩,⟨Z1712,(R Z5510 u96 96),Z1712,Z1712⟩,⟨Z2750,(R Z6714 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z3843,Z7745,(R u65 Z238 65)⟩,⟨Z1086,(R (R Z4968 u76 76) u96 96),Z1086,Z1086⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5727 u96 96),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),Z6886,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1289 30),Z5135,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2344,(R Z6008 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7043,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z704,(R (R (R Z4608 u38 38) u102 102) u112 112),Z704,Z704⟩,⟨Z1407,(R (R Z5280 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u49 Z2549 49),Z6288,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,Z7591,(R u1 Z40 1)⟩,⟨Z967,(R (R Z4853 u96 96) u107 107),Z967,Z967⟩,⟨(R u100 Z1801 100),(R (R Z5556 u38 38) u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2797,(R Z6748 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z290,Z3881,Z7816,Z290⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z5010 u76 76) u96 96) u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2108 u42 42),(R (R Z5791 u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2976,Z6908,Z2976,Z2976⟩⟩,⟨⟨(R Z484 u42 42),Z4236,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1308,(R Z5166 u107 107),Z1308,Z1308⟩,⟨Z2401,Z6064,Z2401,Z2401⟩,⟨Z3211,Z7095,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),Z4708,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u30 Z1453 30),Z5332,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u49 Z2596 49),Z6436,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,Z7253,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7621,(R u1 Z91 1)⟩,⟨Z998,(R Z4901 u124 124),Z998,Z998⟩,⟨(R Z1892 u38 38),(R (R Z5622 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6790 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4007 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1198 24),(R Z5062 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3018,Z6961,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4388 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1341,(R Z5204 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6144,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),Z7133,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4752,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u30 Z1507 30),Z5360,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2647,Z6556,Z2647,Z2647⟩,⟨Z3498,Z7291,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3797,Z7660,(R Z165 u36 36)⟩,⟨(R u87 Z1053 87),(R (R Z4926 u76 76) u96 96),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1990,(R (R Z5677 u38 38) u102 102),Z1990,Z1990⟩,⟨Z2886,(R Z6840 u68 68),Z2886,Z2886⟩⟩,⟨⟨Z394,(R Z4058 u76 76),Z394,Z394⟩,⟨Z1262,Z5087,Z1262,Z1262⟩,⟨Z2295,Z5914,Z2295,Z2295⟩,⟨(R Z3096 u44 44),Z6999,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4512,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1389 u95 95),(R Z5247 u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2532 113),Z6220,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z7157,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z864,(R Z4780 u112 112),Z864,Z864⟩,⟨(R u30 Z1526 30),(R (R Z5389 u38 38) u102 102),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2695 u124 124),Z6628,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3559,Z7373,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,Z7413,(R u1 Z4 1)⟩,⟨Z888,Z4786,Z888,Z888⟩,⟨(R u30 (R u24 Z1620 24) 30),(R Z5405 u107 107),(R u30 (R u24 Z1620 24) 30),(R u30 (R u24 Z1620 24) 30)⟩,⟨(R u49 Z2717 49),Z6660,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3811,Z7672,(R u1 Z206 1)⟩,⟨(R u87 Z1064 87),(R Z4939 u76 76),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2004,(R Z5704 u112 112),Z2004,Z2004⟩,⟨Z2906,(R Z6862 u68 68),Z2906,Z2906⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z4085 u38 38) u76 76) u102 102),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1271,Z5112,Z1271,Z1271⟩,⟨Z2312,Z5942,Z2312,Z2312⟩,⟨(R u63 Z3128 63),Z7019,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R (R Z4532 u96 96) u107 107),Z669,Z669⟩,⟨Z1395,(R Z5256 u124 124),Z1395,Z1395⟩,⟨(R u113 Z2538 113),Z6232,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z7171,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7473,(R u65 Z27 65)⟩,⟨(R Z940 u23 23),(R (R Z4829 u38 38) u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5528 u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2775,(R Z6723 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R Z269 u38 38),Z3854,Z7753,(R Z269 u38 38)⟩,⟨(R u30 (R u24 Z1091 24) 30),(R Z4979 u76 76),(R u30 (R u24 Z1091 24) 30),(R u30 (R u24 Z1091 24) 30)⟩,⟨(R u100 Z2062 100),(R (R (R Z5739 u96 96) u107 107) u112 112),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2943 113),Z6894,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4168 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1297,(R (R Z5144 u96 96) u112 112),Z1297,Z1297⟩,⟨Z2352,(R Z6027 u68 68),Z2352,Z2352⟩,⟨(R u30 Z3186 30),Z7052,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨Z715,(R (R Z4617 u38 38) u102 102),Z715,Z715⟩,⟨Z1413,(R Z5288 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2570 113),Z6320,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,Z7225,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,Z7597,(R u1 Z45 1)⟩,⟨(R u24 Z977 24),(R (R Z4868 u38 38) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5585,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2804 u102 102),(R Z6760 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z298 u102 102),Z3894,Z7828,(R Z298 u102 102)⟩,⟨(R u87 Z1174 87),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z2989 u42 42),Z6916,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z502,Z4268,Z502,Z502⟩,⟨Z1323,(R Z5189 u112 112),Z1323,Z1323⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6092,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z7103,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z748 79),Z4728,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5341 u96 96),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2610 49),Z6460,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3445,Z7263,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,Z7631,(R u1 Z104 1)⟩,⟨(R Z1018 u88 88),(R Z4908 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z1918 u102 102),Z5644,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R Z6812 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z354,Z4018,Z354,Z354⟩,⟨(R u24 (R Z1203 u23 23) 24),Z5072,(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨(R u106 Z2179 106),(R (R Z5853 u107 107) u112 112),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3035 63),Z6972,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4420,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1364,Z5223,Z1364,Z1364⟩,⟨(R u49 Z2517 49),Z6164,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3255 127),Z7143,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4759 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u30 Z1512 30),(R (R Z5367 u96 96) u107 107),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2668 u36 36),Z6576,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3519,Z7333,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3603,Z7427,(R u1 Z8 1)⟩,⟨Z903,Z4791,Z903,Z903⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5412 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),Z6692,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,Z7686,(R u1 Z213 1)⟩,⟨(R u24 Z1077 24),(R (R Z4946 u76 76) u107 107),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2028,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2028,Z2028⟩,⟨(R Z2910 u88 88),(R Z6868 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4116 u76 76) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1280,(R Z5121 u107 107),Z1280,Z1280⟩,⟨Z2319,(R Z5968 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z7033,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z684,(R Z4544 u96 96),Z684,Z684⟩,⟨Z1400,(R (R Z5262 u96 96) u107 107),Z1400,Z1400⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,Z7184,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7487,(R u65 Z32 65)⟩,⟨(R u87 Z950 87),(R Z4838 u96 96),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1782,(R (R Z5538 u96 96) u112 112),Z1782,Z1782⟩,⟨(R Z2779 u38 38),(R Z6730 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3863,Z7768,(R Z273 u38 38)⟩,⟨(R u30 Z1096 30),(R (R Z4989 u76 76) u124 124),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5744 u96 96),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2953 113),Z6899,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z470,(R Z4184 u124 124),Z470,Z470⟩,⟨(R u30 Z1301 30),(R (R Z5157 u38 38) u102 102),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6040,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3194,Z7072,Z3194,Z3194⟩⟩,⟨⟨(R Z721 u94 94),(R Z4636 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5308 u112 112) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u113 Z2574 113),Z6348,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3378,Z7235,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7604,(R u65 Z69 65)⟩,⟨(R u24 Z983 24),(R (R Z4875 u38 38) u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5597,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2811 63),(R Z6767 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3980,Z7842,(R u15 Z315 15)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z5054 u76 76) u124 124),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u106 Z2167 106),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2998,Z6934,Z2998,Z2998⟩⟩,⟨⟨(R Z506 u76 76),Z4296,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1330,Z5194,Z1330,Z1330⟩,⟨Z2470,Z6108,Z2470,Z2470⟩,⟨(R Z3228 u94 94),Z7111,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4737 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1499 u95 95),(R Z5348 u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2624 113),Z6488,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,Z7275,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,Z7648,(R u65 Z130 65)⟩,⟨Z1023,(R (R Z4917 u76 76) u112 112),Z1023,Z1023⟩,⟨Z1923,(R (R Z5659 u96 96) u112 112),Z1923,Z1923⟩,⟨Z2871,(R Z6817 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z366,Z4038,Z366,Z366⟩,⟨(R u24 (R Z1207 u23 23) 24),(R (R Z5079 u38 38) u102 102),(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨(R u106 Z2187 106),(R Z5866 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6979,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4436 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1371,(R Z5231 u112 112),Z1371,Z1371⟩,⟨(R u49 Z2524 49),Z6184,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7149,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4768,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u30 Z1516 30),(R Z5372 u96 96),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u100 Z2679 100),Z6596,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3545,Z7341,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z7445,(R u1 Z15 1)⟩,⟨Z907,(R Z4797 u124 124),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z6708,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7737,(R u65 Z227 65)⟩,⟨Z1083,(R Z4951 u76 76),Z1083,Z1083⟩,⟨Z2039,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2039,Z2039⟩,⟨(R u49 Z2917 49),(R Z6881 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1286,(R Z5127 u96 96),Z1286,Z1286⟩,⟨Z2338,(R Z5996 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z7038,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u30 Z690 30),(R (R (R Z4600 u38 38) u102 102) u107 107),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1404,(R Z5267 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2546 49),Z6272,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7192,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7588,(R u1 Z37 1)⟩,⟨(R u87 Z961 87),Z4848,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1789 u36 36),(R (R Z5551 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2790,(R Z6744 u68 68),Z2790,Z2790⟩⟩,⟨⟨Z284,Z3874,Z7793,Z284⟩,⟨Z1121,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z1121,Z1121⟩,⟨(R Z2104 u42 42),(R (R Z5750 u96 96) u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2961,Z6904,Z2961,Z2961⟩⟩,⟨⟨(R Z481 u42 42),Z4208,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u30 Z1305 30),(R (R Z5162 u38 38) u102 102),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2384,Z6056,Z2384,Z2384⟩,⟨Z3198,Z7079,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z733 15),(R Z4692 u107 107),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z5328,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨Z2593,Z6420,Z2593,Z2593⟩,⟨Z3413,Z7249,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7614,Z88⟩,⟨(R u24 Z988 24),(R Z4893 u107 107),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1886,(R Z5605 u96 96),Z1886,Z1886⟩,⟨(R u127 Z2837 127),(R Z6786 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4004,Z7852,(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1195 24),Z5059,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u106 Z2171 106),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3010 106),Z6943,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4306 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1337 u94 94),(R (R Z5199 u38 38) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2478,Z6132,Z2478,Z2478⟩,⟨(R u63 Z3241 63),Z7128,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4747 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u30 Z1504 30),(R (R Z5354 u38 38) u102 102),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2635 113),Z6540,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,Z7288,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z158,Z3793,Z7656,Z158⟩,⟨Z1048,(R Z4923 u76 76),Z1048,Z1048⟩,⟨Z1983,(R (R Z5672 u38 38) u102 102),Z1983,Z1983⟩,⟨(R u24 Z2877 24),(R Z6825 u68 68),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z372 24),Z4048,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1257,(R Z5084 u112 112),Z1257,Z1257⟩,⟨(R Z2211 u44 44),Z5882,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3092 u44 44),Z6995,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4500 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1382,(R Z5236 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2528 113),Z6204,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z7154,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4775 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u30 Z1520 30),(R (R (R Z5386 u38 38) u102 102) u112 112),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2686,Z6616,Z2686,Z2686⟩,⟨Z3551,Z7360,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7450,(R u65 Z21 65)⟩,⟨Z913,(R (R Z4817 u38 38) u102 102),Z913,Z913⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5518,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2753,(R Z6716 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3845,Z7746,(R u65 Z239 65)⟩,⟨(R u30 (R u24 Z1087 24) 30),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u30 (R u24 Z1087 24) 30),(R u30 (R u24 Z1087 24) 30)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5728 u96 96) u112 112),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),Z6888,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4145 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1293 30),(R Z5136 u124 124),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2345,(R Z6016 u68 68),Z2345,Z2345⟩,⟨Z3175,Z7045,Z3175,Z3175⟩⟩,⟨⟨Z706,(R (R Z4609 u38 38) u102 102),Z706,Z706⟩,⟨Z1409,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1409,Z1409⟩,⟨(R u49 Z2550 49),Z6292,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,Z7196,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7593,(R u1 Z41 1)⟩,⟨Z970,(R (R Z4855 u96 96) u112 112),Z970,Z970⟩,⟨(R Z1817 u107 107),(R (R (R Z5557 u38 38) u102 102) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2800 u102 102),(R Z6749 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z294,Z3882,Z7817,Z294⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5011 u76 76) u96 96),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u106 Z2115 106),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2978,Z6910,Z2978,Z2978⟩⟩,⟨⟨(R Z485 u42 42),Z4244,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1316,(R Z5180 u107 107),Z1316,Z1316⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6068,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,Z7097,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z743 79),(R Z4710 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u30 Z1454 30),(R Z5334 u107 107),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u49 Z2597 49),Z6440,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,Z7254,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7627,(R u1 Z92 1)⟩,⟨Z1000,Z4902,Z1000,Z1000⟩,⟨(R Z1893 u38 38),(R (R (R Z5623 u38 38) u102 102) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6791 u68 68),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4008 u96 96),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 Z1199 24),(R (R Z5064 u38 38) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5824 u107 107) u112 112),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3019 63),Z6962,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4400 u107 107),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1343,Z5205,Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z6148,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z7134,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4754,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u30 Z1508 30),(R Z5361 u124 124),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2652,Z6560,Z2652,Z2652⟩,⟨Z3501,Z7292,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3799,Z7667,(R Z167 u36 36)⟩,⟨Z1057,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1057,Z1057⟩,⟨Z1998,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1998,Z1998⟩,⟨Z2888,(R Z6841 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4060 u76 76),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1264,Z5103,Z1264,Z1264⟩,⟨Z2300,Z5918,Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z7000,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1390 u95 95),(R (R Z5249 u38 38) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2533 113),Z6224,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z7159,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z875,Z4781,Z875,Z875⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5393 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,Z6632,Z2700,Z2700⟩,⟨Z3560,Z7381,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7420,(R u1 Z5 1)⟩,⟨Z889,Z4787,Z889,Z889⟩,⟨(R u30 (R u24 Z1621 24) 30),(R (R Z5406 u107 107) u124 124),(R u30 (R u24 Z1621 24) 30),(R u30 (R u24 Z1621 24) 30)⟩,⟨(R u49 Z2719 49),Z6664,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3813,Z7682,(R u1 Z207 1)⟩,⟨(R u87 Z1065 87),(R (R Z4941 u76 76) u96 96),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2024,(R Z5705 u124 124),Z2024,Z2024⟩,⟨(R Z2907 u88 88),(R Z6865 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z406,(R (R (R Z4086 u38 38) u76 76) u102 102),Z406,Z406⟩,⟨Z1273,Z5114,Z1273,Z1273⟩,⟨Z2313,(R Z5956 u68 68),Z2313,Z2313⟩,⟨(R u63 Z3138 63),Z7021,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z671,(R (R Z4538 u96 96) u112 112),Z671,Z671⟩,⟨Z1397,Z5257,Z1397,Z1397⟩,⟨(R u113 Z2539 113),Z6236,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,Z7172,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7477,(R u65 Z28 65)⟩,⟨Z941,Z4835,Z941,Z941⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5529,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R Z2776 u38 38),(R Z6725 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3858,Z7765,(R Z270 u38 38)⟩,⟨(R u30 Z1093 30),(R (R Z4980 u76 76) u96 96),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u100 Z2063 100),(R (R Z5740 u96 96) u107 107),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2946 113),Z6895,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1298,(R Z5145 u96 96),Z1298,Z1298⟩,⟨Z2358,(R Z6028 u68 68),Z2358,Z2358⟩,⟨(R u30 Z3187 30),Z7066,(R u30 Z3187 30),(R u30 Z3187 30)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4620 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1414,Z5289,Z1414,Z1414⟩,⟨(R u113 Z2571 113),Z6336,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3373,Z7226,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,Z7599,(R u65 Z66 65)⟩,⟨Z980,(R (R (R Z4872 u38 38) u102 102) u112 112),Z980,Z980⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5587 u96 96),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2805 u102 102),(R Z6761 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z299 u102 102),Z3902,Z7829,(R Z299 u102 102)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R Z5028 u38 38) u76 76) u102 102),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z5806 u38 38) u102 102) u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z2990 u42 42),Z6920,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4280 u38 38) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1324,(R Z5190 u124 124),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6096,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3225 u94 94),Z7104,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4732 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5343 u38 38) u102 102),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2621 113),Z6464,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,Z7270,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7632,(R u65 Z126 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z4910 u76 76) u96 96),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z1919 u102 102),(R Z5650 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2862,(R Z6814 u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u24 Z359 24),(R Z4028 u107 107),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 (R Z1204 u23 23) 24),Z5074,(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨(R u106 Z2180 106),(R Z5854 u107 107),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3037 63),Z6973,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4424,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1366,(R Z5224 u96 96),Z1366,Z1366⟩,⟨(R u49 Z2518 49),Z6168,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z7144,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4764 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u30 Z1513 30),(R (R Z5369 u96 96) u112 112),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2669,Z6580,Z2669,Z2669⟩,⟨Z3521,Z7334,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3604,Z7431,(R u1 Z9 1)⟩,⟨Z904,(R Z4793 u107 107),Z904,Z904⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5413 u112 112) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),Z6696,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,Z7733,(R u65 Z221 65)⟩,⟨(R u30 (R u24 Z1078 24) 30),(R (R Z4948 u76 76) u112 112),(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,⟨Z2029,(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),Z2029,Z2029⟩,⟨(R Z2911 u88 88),(R Z6873 u68 68),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4120 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1282,Z5124,Z1282,Z1282⟩,⟨Z2326,(R Z5980 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z7034,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z686,(R (R Z4546 u96 96) u124 124),Z686,Z686⟩,⟨Z1401,(R (R Z5264 u96 96) u112 112),Z1401,Z1401⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,Z7185,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z7488,(R u65 Z34 65)⟩,⟨Z951,(R (R Z4840 u38 38) u102 102),Z951,Z951⟩,⟨Z1783,(R Z5539 u96 96),Z1783,Z1783⟩,⟨Z2781,(R Z6731 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z275,Z3864,Z7778,Z275⟩,⟨Z1108,(R (R Z4991 u76 76) u96 96),Z1108,Z1108⟩,⟨Z2083,(R (R Z5747 u96 96) u112 112),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6900,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z471,Z4188,Z471,Z471⟩,⟨Z1302,(R (R (R Z5159 u38 38) u102 102) u107 107),Z1302,Z1302⟩,⟨(R (R Z2373 u38 38) u42 42),Z6044,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u30 Z3195 30),Z7074,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R Z722 u94 94),Z4638,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5310 u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2575 113),Z6404,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z7236,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7610,(R u65 Z70 65)⟩,⟨Z985,Z4878,Z985,Z985⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z2814 63),(R Z6776 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3986,Z7849,(R u15 Z318 15)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5055 u76 76),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u106 Z2168 106),(R (R Z5810 u38 38) u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3001 106),Z6936,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4298 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1334,Z5195,Z1334,Z1334⟩,⟨(R Z2475 u44 44),Z6112,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3229 u94 94),Z7114,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4738 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u30 Z1501 30),Z5349,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2632 113),Z6492,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z7276,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3769,Z7649,(R Z139 u68 68)⟩,⟨(R Z1044 u23 23),(R Z4918 u76 76),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1977,(R Z5660 u96 96),Z1977,Z1977⟩,⟨(R u24 Z2872 24),(R Z6819 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z368,Z4039,Z368,Z368⟩,⟨(R u24 Z1208 24),Z5080,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2203,Z5867,Z2203,Z2203⟩,⟨Z3073,Z6980,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z634 15),Z4460,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1375,Z5232,Z1375,Z1375⟩,⟨(R u113 Z2525 113),Z6188,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z7150,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4770,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u30 Z1517 30),(R (R Z5382 u38 38) u102 102),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2680,Z6600,Z2680,Z2680⟩,⟨Z3546,Z7342,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7446,(R u1 Z18 1)⟩,⟨Z908,Z4798,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5417 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6712,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,Z7739,(R u65 Z232 65)⟩,⟨(R u30 Z1084 30),(R Z4966 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2040,(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R Z6883 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R (R Z5129 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2342,(R Z6000 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7040,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4604 u38 38) u102 102),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1405,(R (R Z5277 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u49 Z2547 49),Z6280,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7193,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,Z7589,(R u1 Z38 1)⟩,⟨(R u87 Z962 87),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u100 Z1797 100),(R (R Z5554 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2792,(R Z6746 u68 68),Z2792,Z2792⟩⟩,⟨⟨Z285,Z3875,Z7796,Z285⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z5008 u76 76) u96 96) u112 112),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2105 u42 42),(R Z5751 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2965,Z6905,Z2965,Z2965⟩⟩,⟨⟨(R Z482 u42 42),(R Z4210 u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u30 Z1306 30),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u106 Z2393 106),Z6061,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3208,Z7080,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z736 15),(R Z4696 u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1447,(R Z5329 u96 96),Z1447,Z1447⟩,⟨Z2594,Z6424,Z2594,Z2594⟩,⟨Z3417,Z7250,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,Z7617,(R u1 Z89 1)⟩,⟨(R u24 Z989 24),Z4895,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1887,(R (R Z5606 u96 96) u124 124),Z1887,Z1887⟩,⟨(R u127 Z2840 127),(R Z6787 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4005 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1196 24),Z5060,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 Z2172 106),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3011 106),Z6944,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4308 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1339 u94 94),Z5200,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2479 u44 44),Z6136,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3247 63),Z7129,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4748 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u30 Z1505 30),Z5358,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2636 113),Z6544,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,Z7289,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3794,Z7657,(R Z163 u36 36)⟩,⟨(R u87 Z1051 87),(R Z4924 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1984,(R (R (R Z5674 u38 38) u102 102) u107 107),Z1984,Z1984⟩,⟨(R u24 Z2878 24),(R Z6826 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z375,(R Z4052 u76 76),Z375,Z375⟩,⟨Z1259,Z5085,Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z5886,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),Z6997,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4504,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1387,(R (R Z5238 u38 38) u102 102),Z1387,Z1387⟩,⟨(R u113 Z2530 113),Z6208,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z7155,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4776,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u30 Z1523 30),(R (R Z5387 u38 38) u102 102),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u100 Z2689 100),Z6620,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3553,Z7363,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7451,(R u65 Z23 65)⟩,⟨Z914,Z4823,Z914,Z914⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5519 u124 124),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2757,(R Z6718 u68 68),Z2757,Z2757⟩⟩,⟨⟨Z244,Z3847,Z7750,Z244⟩,⟨(R u24 Z1088 24),(R (R Z4975 u76 76) u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5729 u96 96),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2930 49),Z6891,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4147 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1294 30),Z5137,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2347,(R Z6020 u68 68),Z2347,Z2347⟩,⟨Z3177,Z7046,Z3177,Z3177⟩⟩,⟨⟨Z708,(R (R Z4610 u38 38) u102 102),Z708,Z708⟩,⟨Z1410,(R (R Z5282 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2551 49),Z6300,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3355,Z7199,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,Z7594,(R u1 Z42 1)⟩,⟨(R u24 Z971 24),(R Z4856 u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u100 Z1845 100),(R (R Z5558 u38 38) u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2801,(R Z6752 u68 68),Z2801,Z2801⟩⟩,⟨⟨(R Z295 u102 102),Z3883,Z7819,(R Z295 u102 102)⟩,⟨(R u87 Z1167 87),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u106 Z2116 106),(R (R Z5793 u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2980,Z6911,Z2980,Z2980⟩⟩,⟨⟨Z491,(R Z4248 u124 124),Z491,Z491⟩,⟨Z1317,(R (R Z5181 u107 107) u124 124),Z1317,Z1317⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6072,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3215,Z7099,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z744 79),(R Z4712 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1473,(R Z5336 u112 112),Z1473,Z1473⟩,⟨(R u49 Z2598 49),Z6444,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,Z7255,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,Z7628,(R u1 Z100 1)⟩,⟨Z1005,(R Z4903 u124 124),Z1005,Z1005⟩,⟨(R Z1894 u38 38),(R (R Z5624 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6792 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4014 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1200 24),Z5065,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5828 u112 112),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3023 63),Z6968,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z567,Z4404,Z567,Z567⟩,⟨Z1355,(R Z5206 u124 124),Z1355,Z1355⟩,⟨(R u49 Z2514 49),Z6153,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),Z7135,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4755,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u30 Z1509 30),Z5362,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2656,Z6564,Z2656,Z2656⟩,⟨Z3503,Z7305,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z194,Z3800,Z7669,Z194⟩,⟨Z1058,(R Z4934 u76 76),Z1058,Z1058⟩,⟨Z2001,(R (R Z5679 u38 38) u102 102),Z2001,Z2001⟩,⟨Z2896,(R Z6845 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R Z401 u68 68),(R Z4068 u76 76),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1265,(R Z5104 u96 96),Z1265,Z1265⟩,⟨Z2301,Z5922,Z2301,Z2301⟩,⟨Z3124,Z7005,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1392 u95 95),(R Z5252 u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2534 113),Z6225,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),Z7168,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z885,(R Z4782 u124 124),Z885,Z885⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5394,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),Z6640,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3561,Z7382,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7421,(R u1 Z6 1)⟩,⟨Z901,(R Z4788 u96 96),Z901,Z901⟩,⟨Z1659,(R Z5407 u107 107),Z1659,Z1659⟩,⟨Z2724,Z6668,Z2724,Z2724⟩⟩,⟨⟨(R u1 Z211 1),Z3814,Z7683,(R u1 Z211 1)⟩,⟨Z1074,(R (R (R Z4943 u38 38) u76 76) u102 102),Z1074,Z1074⟩,⟨Z2025,Z5706,Z2025,Z2025⟩,⟨(R Z2908 u88 88),(R Z6866 u68 68),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1274,(R Z5116 u96 96),Z1274,Z1274⟩,⟨Z2314,(R Z5960 u68 68),Z2314,Z2314⟩,⟨(R u63 Z3140 63),Z7031,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4540 u96 96) u112 112),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1398,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1398,Z1398⟩,⟨(R u113 Z2540 113),Z6244,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7176,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7483,(R u65 Z29 65)⟩,⟨(R u87 Z948 87),(R Z4836 u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5531,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R Z2777 u38 38),(R Z6727 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z271 u38 38),Z3860,Z7766,(R Z271 u38 38)⟩,⟨(R u30 Z1094 30),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2066,(R (R (R Z5741 u96 96) u107 107) u124 124),Z2066,Z2066⟩,⟨(R u113 Z2947 113),Z6897,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,(R Z4176 u112 112),Z455,Z455⟩,⟨(R u30 Z1299 30),(R (R Z5146 u96 96) u124 124),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2364,Z6032,Z2364,Z2364⟩,⟨Z3189,Z7067,Z3189,Z3189⟩⟩,⟨⟨Z719,(R Z4628 u107 107),Z719,Z719⟩,⟨Z1422,(R Z5300 u107 107),Z1422,Z1422⟩,⟨(R u113 Z2572 113),Z6340,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,Z7231,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3706,Z7601,(R u65 Z67 65)⟩,⟨(R u24 Z981 24),(R (R Z4873 u38 38) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5589 u38 38) u102 102),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2806,(R Z6762 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z300,Z3918,Z7831,Z300⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5048 u76 76),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z2991 u42 42),Z6930,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z4282,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1328,Z5191,Z1328,Z1328⟩,⟨Z2468,Z6100,Z2468,Z2468⟩,⟨(R Z3226 u94 94),Z7105,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4734 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5344,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2622 113),Z6472,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,Z7272,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,Z7643,(R u65 Z127 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1920 u102 102),(R (R (R Z5654 u38 38) u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u24 Z2866 24),(R Z6815 u68 68),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z364,(R Z4034 u112 112),Z364,Z364⟩,⟨(R u24 (R Z1205 u23 23) 24),Z5075,(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R u106 Z2181 106),(R (R Z5860 u107 107) u124 124),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3057 127),Z6975,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R Z4426 u96 96),Z618,Z618⟩,⟨Z1369,(R (R Z5226 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u49 Z2520 49),Z6172,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3258 127),Z7145,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4766 u124 124),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u30 Z1514 30),(R Z5370 u96 96),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2670 u36 36),Z6588,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3524,Z7336,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7432,(R u1 Z12 1)⟩,⟨Z905,(R Z4795 u112 112),Z905,Z905⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5414 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),Z6700,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,Z7734,(R u65 Z225 65)⟩,⟨(R u24 Z1079 24),(R Z4949 u76 76),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2030,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2030,Z2030⟩,⟨Z2912,(R Z6879 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z423 1),Z4121,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1283,(R Z5125 u124 124),Z1283,Z1283⟩,⟨Z2329,(R Z5984 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z7035,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4548 u96 96) u124 124),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1402,(R Z5265 u96 96),Z1402,Z1402⟩,⟨(R u49 Z2544 49),Z6264,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7186,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z7571,Z35⟩,⟨Z952,Z4846,Z952,Z952⟩,⟨Z1785,(R (R Z5540 u96 96) u124 124),Z1785,Z1785⟩,⟨Z2783,(R Z6735 u68 68),Z2783,Z2783⟩⟩,⟨⟨Z276,Z3866,Z7781,Z276⟩,⟨Z1109,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1109,Z1109⟩,⟨Z2095,(R (R (R Z5748 u96 96) u112 112) u124 124),Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6901,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z473,Z4190,Z473,Z473⟩,⟨Z1303,(R (R Z5160 u38 38) u102 102),Z1303,Z1303⟩,⟨(R u106 Z2380 106),Z6049,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u30 Z3196 30),Z7075,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4676 u107 107),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1444 u76 76) u124 124),Z5311,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u113 Z2576 113),Z6412,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3395,Z7237,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7611,(R u65 Z71 65)⟩,⟨Z986,Z4880,Z986,Z986⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z5600 u96 96),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u63 Z2820 63),(R Z6780 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3987,Z7850,(R u79 Z328 79)⟩,⟨(R u24 Z1193 24),(R (R Z5056 u76 76) u124 124),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u106 Z2169 106),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3008 106),Z6939,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4300 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1335 u94 94),Z5196,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2476 u44 44),Z6120,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3233 63),Z7115,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z758,(R (R Z4740 u76 76) u96 96),Z758,Z758⟩,⟨(R u30 Z1502 30),(R Z5350 u124 124),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u113 Z2633 113),Z6536,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,Z7277,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z146,Z3773,Z7650,Z146⟩,⟨(R Z1045 u23 23),(R (R Z4919 u76 76) u124 124),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z1978,(R (R Z5661 u96 96) u124 124),Z1978,Z1978⟩,⟨Z2873,(R Z6820 u68 68),Z2873,Z2873⟩⟩,⟨⟨(R u24 Z369 24),Z4040,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1235,(R Z5082 u107 107),Z1235,Z1235⟩,⟨Z2204,(R Z5870 u112 112),Z2204,Z2204⟩,⟨Z3082,Z6993,Z3082,Z3082⟩⟩,⟨⟨Z643,(R (R Z4480 u38 38) u102 102),Z643,Z643⟩,⟨Z1376,Z5234,Z1376,Z1376⟩,⟨(R u113 Z2526 113),Z6196,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z7151,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4772,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u30 Z1518 30),(R (R (R Z5384 u38 38) u102 102) u107 107),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u100 Z2683 100),Z6604,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3547,Z7354,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7447,(R u65 Z19 65)⟩,⟨Z911,Z4814,Z911,Z911⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5509,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6713 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,Z7740,(R u65 Z237 65)⟩,⟨(R u30 Z1085 30),(R Z4967 u76 76),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2050,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z6884,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1288,(R Z5134 u112 112),Z1288,Z1288⟩,⟨Z2343,(R Z6004 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7041,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z702,(R (R (R Z4605 u38 38) u102 102) u112 112),Z702,Z702⟩,⟨Z1406,(R (R (R Z5279 u38 38) u102 102) u107 107),Z1406,Z1406⟩,⟨(R u49 Z2548 49),Z6284,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,Z7194,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,Z7590,(R u1 Z39 1)⟩,⟨Z963,(R Z4851 u96 96),Z963,Z963⟩,⟨(R u100 Z1798 100),(R (R (R Z5555 u38 38) u102 102) u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2794,(R Z6747 u68 68),Z2794,Z2794⟩⟩,⟨⟨Z287,Z3880,Z7802,Z287⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5009 u76 76) u96 96),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2107 u42 42),(R (R Z5752 u96 96) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2966,Z6907,Z2966,Z2966⟩⟩,⟨⟨(R Z483 u42 42),(R Z4212 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u30 Z1307 30),(R (R Z5164 u38 38) u102 102),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6063,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3209,Z7081,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z741 15),(R Z4704 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u30 Z1452 30),(R (R Z5331 u38 38) u102 102),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2595 49),Z6428,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,Z7251,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,Z7620,(R u1 Z90 1)⟩,⟨Z990,(R Z4898 u112 112),Z990,Z990⟩,⟨Z1891,(R Z5607 u96 96),Z1891,Z1891⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6789 u68 68),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4006 u96 96),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 Z1197 24),Z5061,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5815 u38 38) u102 102),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z3013 u124 124),Z6945,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4312,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1340 u94 94),(R Z5202 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u49 Z2509 49),Z6140,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),Z7130,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4749 u76 76) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u30 Z1506 30),(R Z5359 u112 112),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2645,Z6548,Z2645,Z2645⟩,⟨Z3496,Z7290,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3795,Z7658,(R Z164 u36 36)⟩,⟨(R u87 Z1052 87),(R Z4925 u76 76),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1989,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1989,Z1989⟩,⟨Z2880,(R Z6827 u68 68),Z2880,Z2880⟩⟩,⟨⟨Z383,(R Z4056 u76 76),Z383,Z383⟩,⟨Z1260,(R Z5086 u124 124),Z1260,Z1260⟩,⟨(R Z2214 u44 44),Z5890,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3095 u44 44),Z6998,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4508 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1388 u95 95),(R Z5245 u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2531 113),Z6212,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z7156,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4778 u107 107),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u30 Z1525 30),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u100 Z2692 100),Z6624,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3557,Z7368,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7452,(R u65 Z24 65)⟩,⟨Z915,Z4825,Z915,Z915⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5521 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2768,(R Z6719 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z247,Z3848,Z7751,Z247⟩,⟨(R u24 Z1089 24),(R Z4976 u76 76),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2055 u36 36),(R (R Z5730 u96 96) u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2932 49),Z6892,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4156 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1295 30),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2348,(R Z6024 u68 68),Z2348,Z2348⟩,⟨Z3183,Z7049,Z3183,Z3183⟩⟩,⟨⟨Z710,(R (R Z4612 u38 38) u102 102),Z710,Z710⟩,⟨Z1411,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1411,Z1411⟩,⟨(R u113 Z2568 113),Z6312,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,Z7200,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,Z7595,(R u1 Z43 1)⟩,⟨(R u24 Z975 24),(R (R Z4857 u96 96) u124 124),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5562 u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2802 u102 102),(R Z6754 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z296 u102 102),Z3885,Z7822,(R Z296 u102 102)⟩,⟨(R u87 Z1168 87),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u106 Z2119 106),(R (R Z5795 u38 38) u102 102),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2986 u42 42),Z6914,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),Z4252,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1318,(R Z5182 u107 107),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6080,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3217,Z7100,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z746 79),(R Z4720 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1490,Z5337,Z1490,Z1490⟩,⟨(R u49 Z2606 49),Z6448,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3437,Z7256,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,Z7629,(R u1 Z101 1)⟩,⟨Z1011,(R Z4904 u76 76),Z1011,Z1011⟩,⟨(R Z1896 u38 38),(R (R Z5639 u107 107) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6808 u68 68),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z4016 u38 38) u102 102),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u24 Z1201 24),(R Z5069 u112 112),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5829,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3024 63),Z6969,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,(R Z4408 u112 112),Z576,Z576⟩,⟨Z1362,Z5207,Z1362,Z1362⟩,⟨(R u49 Z2515 49),Z6156,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z7136,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4756,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u30 Z1510 30),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2658,Z6568,Z2658,Z2658⟩,⟨Z3505,Z7322,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3803,Z7670,(R u1 Z200 1)⟩,⟨Z1059,(R (R Z4935 u76 76) u124 124),Z1059,Z1059⟩,⟨Z2002,Z5701,Z2002,Z2002⟩,⟨Z2897,(R Z6846 u68 68),Z2897,Z2897⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4078 u76 76) u96 96),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1267,(R (R Z5106 u38 38) u102 102),Z1267,Z1267⟩,⟨Z2302,Z5930,Z2302,Z2302⟩,⟨(R u63 Z3126 63),Z7007,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1393 u95 95),(R Z5254 u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2535 113),Z6227,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),Z7169,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z886,Z4783,Z886,Z886⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5395 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),Z6644,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,Z7395,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33899 ok33899)
