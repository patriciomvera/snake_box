import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s26693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 1237135) (lf 774711505353801756) (lf 1237135) (lf 1237135)) (node (lf 15637979273) (lf 134155384815652) (lf 15637979273) (lf 15637979273)) (node (lf 62129856946281) (lf 107756703416356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11342520455) (lf 3449251) (lf 11342520455) (lf 11342520455)) (node (lf 90068884532266470469812234) (lf 136353670299768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319301) (lf 1004410481391730744) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440295513) (lf 120960775323736) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013723795) (lf 94568939651116) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 981901279884951616) (lf 1499191) (lf 1499191)) (node (lf 1567320846287716380) (lf 6789032397843495747592) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 1153060609606975724)) (node (node (lf 119309428007049) (lf 116560715268112) (lf 119309428007049) (lf 119309428007049)) (node (lf 68723839311917) (lf 990866691188293640) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257831) (lf 7969822179145682452492) (lf 15638257831) (lf 15638257831)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3227987) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 100066027552796) (lf 1335331) (lf 1335331)) (node (lf 1663173) (lf 1004410480452206634) (lf 1663173) (lf 1663173)) (node (lf 16846332147) (lf 11140562982) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 107212852920336) (lf 13624369291) (lf 13624369291)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 909834883244310596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 9002893914660080746552) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295408787) (lf 13087752250) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 917582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 765686707470549000) (lf 843877) (lf 843877)) (lf 2056439)) (node (node (lf 10537361547) (lf 6862891440528599253016) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 1004418175020449804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016101) (lf 972858889278357524) (lf 16712016101) (lf 16712016101)) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1117009266290393116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832672909) (lf 14966898758) (lf 14832672909) (lf 14832672909)) (node (lf 139104933028083) (lf 107764085456946) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11611119757) (lf 1116982327987077144) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 1116988373153202222) (lf 1433647) (lf 1433647)) (node (lf 66526426882073) (lf 990900776048754758) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 9003056050843736145988) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 981902379597906006) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297257) (lf 9298276023513268551766) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (lf 8657969217)) (node (node (lf 51131384569877) (lf 954857689203441688) (lf 51131384569877) (lf 51131384569877)) (node (lf 178125514752004) (lf 891794096455729172) (lf 178125514752004) (lf 178125514752004)) (node (lf 15906726091) (lf 7969876226739257507860) (lf 15906726091) (lf 15906726091)) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 864791195288076342) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 15839256684) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147447) (lf 16375513148) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224988445433233416) (lf 100066833752118) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11289920815357025861650) (lf 119858981978166) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 1062972121699680338) (lf 51133398278219) (lf 51133398278219)) (lf 68727732084829)) (node (node (lf 31338296188937) (lf 864774695634010128) (lf 31338296188937) (lf 31338296188937)) (node (lf 94905178124558541550665754) (lf 1004393985495842824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 7969759128750899150860) (lf 6778560549) (lf 6778560549)) (lf 3211529)) (node (node (lf 990878240020267148) (lf 9298023787849274884120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575395639430) (lf 122607894986788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639725) (lf 13556596772) (lf 139104127639725) (lf 139104127639725)) (lf 3277117)))) (node (node (node (node (lf 90119) (lf 3342663) (lf 90119) (lf 90119)) (node (lf 8191210140627507527822) (lf 92369446354972) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638143113) (lf 1004403883113906214) (lf 15638143113) (lf 15638143113)) (node (lf 1657395039200723052) (lf 129749620326436) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11342651529) (lf 3219847) (lf 11342651529) (lf 11342651529)) (node (lf 102815948431499) (lf 1376368) (lf 102815948431499) (lf 102815948431499)) (node (lf 134705007239381) (lf 1004421476508172344) (lf 134705007239381) (lf 134705007239381)) (node (lf 66528306077753) (lf 129757136912476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 11677319203) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258007) (lf 117660629778496) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053766813) (lf 666607514057605128) (lf 139103053766813) (lf 139103053766813)) (lf 1153060609204256988)) (node (node (lf 7969822186296669536392) (lf 638992) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532543) (lf 1099000913752653832) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 990868890009960460) (lf 16577781927) (lf 16577781927)) (lf 3375385))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 102265050841116) (lf 417827) (lf 417827)) (node (lf 15906463941) (lf 14966734898) (lf 15906463941) (lf 15906463941)) (node (lf 16577880243) (lf 11408998442) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 117660831105040) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 11543363628) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106587159) (lf 972885278027612228) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283577) (lf 1044942872669356092) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268876933) (lf 1135014320964337722) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 14631469146) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183)) (lf 2023663)) (node (node (lf 14698111123) (lf 9297861658262689251352) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922720) (lf 1099000914021089292) (lf 140750441922720) (lf 140750441922720)) (node (lf 1117020816129425576) (lf 9932603412) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 10469900316) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197556295) (lf 14094426194) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662549) (lf 118759604551736) (lf 16443662549) (lf 16443662549))) (node (node (lf 3154255887) (lf 774708756574732316) (lf 3154255887) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 11677859886) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248486510616) (lf 1099000917913403462) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8255266907)) (node (node (lf 12282159251) (lf 1135026963804553306) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 16643981424) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 8559955859918876213260) (lf 1990851) (lf 1990851)) (lf 141304157634752)) (node (node (lf 85837127663781805736280076) (lf 95667712540696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1745093) (lf 1004418175557320724) (lf 1745093) (lf 1745093)) (node (lf 15772246187) (lf 8117540251321749930004) (lf 15772246187) (lf 15772246187)) (lf 3227955))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 101166412513416) (lf 864793394311331898) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 16376389748) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 118760409858116) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 119858043052122) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 9298276005921082507318) (lf 12550824083) (lf 12550824083)) (node (lf 67626072629275) (lf 1044953867785855064) (lf 67626072629275) (lf 67626072629275)) (lf 68727329366077)) (node (node (lf 84628054252200188107210772) (lf 92369445945360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855786745484361882) (lf 801715506838388744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 9395732492) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 778267) (lf 116558434009112) (lf 778267) (lf 778267)) (node (lf 13356277897) (lf 108858027065380) (lf 13356277897) (lf 13356277897)) (node (lf 15906676909) (lf 15570108452) (lf 15906676909) (lf 15906676909)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 4362346525) (lf 92369446633500) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 1004413778718703654) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986913395) (lf 972888576092618788) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 129205167055019) (lf 7084369473998944649260) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704738771093) (lf 122608700391484) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955258445950943320) (lf 134156257230956) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182728842672787832836) (lf 837769597188259894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 138551351017536) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353181) (lf 9002677715489687502856) (lf 16980353181) (lf 16980353181)) (lf 1007735)) (node (node (lf 1946378259) (lf 138552693194768) (lf 1946378259) (lf 1946378259)) (node (lf 1581247) (lf 12818939916) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 8560172032700990390284) (lf 66528037642343) (lf 66528037642343)) (lf 3473693))) (node (node (node (lf 1409359877) (lf 3211609) (lf 1409359877) (lf 1409359877)) (node (lf 1315075282931302404) (lf 9150449837458353291292) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 15906463885) (lf 1564732) (lf 15906463885) (lf 15906463885)) (node (lf 9224480056519836713138) (lf 120957688315946) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652990688889487364) (lf 136352529055760) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 119858310889516) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215151126) (lf 1044942872669577284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 8707755023276515573828) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295474325) (lf 1135012670153392192) (lf 14295474325) (lf 14295474325)) (node (lf 1405189058262908952) (lf 16644735096) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581)) (lf 1958079)) (node (node (lf 8043618171440365453450) (lf 864783497632940056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 12819005460) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 129752305074196) (lf 7315742795) (lf 7315742795)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 864785697729937452) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339913230) (lf 14496292952) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114405) (lf 13153894460) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301723143) (lf 89620667285532) (lf 5301723143) (lf 5301723143)) (node (lf 855780147877691534) (lf 9150422830154240180278) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711885015) (lf 990902975072010314) (lf 16711885015) (lf 16711885015)) (lf 16980598971)) (node (node (lf 14429905047) (lf 16644333688) (lf 14429905047) (lf 14429905047)) (node (lf 106115288604825) (lf 122609103093823) (lf 106115288604825) (lf 106115288604825)) (node (lf 7852597349) (lf 882782497342259212) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 88521223348365) (lf 9150404799263056248856) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687948871) (lf 1099000914557960212) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930661) (lf 11408850980) (lf 68727060930661) (lf 68727060930661)) (lf 3522871))) (node (node (node (lf 13745036271623) (lf 3178869) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 116561118822464) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206032956583854226) (lf 1004411580500721714) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 134153572876356) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1597608) (lf 5570207763) (lf 5570207763)) (node (lf 16443187379) (lf 9298023806540972556346) (lf 16443187379) (lf 16443187379)) (node (lf 8191345281055680184474) (lf 1044956066809110620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672658288700)) (node (node (lf 101715094462601) (lf 105564391079952) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227823600260169882) (lf 1004410478170505224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 120955675049996) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 1319063) (lf 9150548914451132366872) (lf 1319063) (lf 1319063)) (node (lf 15638143175) (lf 122609640030244) (lf 15638143175) (lf 15638143175)) (node (lf 7584211023) (lf 972875381952888868) (lf 7584211023) (lf 7584211023)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 10805813401) (lf 9150359765465805717532) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385788735498) (lf 1099000915765919782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 1062977062656868388) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 954865387127128108) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704470204565) (lf 122610311200828) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445145505848) (lf 990893079265771576) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243008891927830532) (lf 1135007172595253302) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 135801968418983) (lf 138552693194830) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 74770817515528) (lf 778327) (lf 778327)) (lf 2105591)) (node (node (lf 3959644179) (lf 16643981328) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 882782499154460684) (lf 1581121) (lf 1581121)) (node (lf 1621361844068098148) (lf 828743699055018004) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3408159))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 963886878959517724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1941725) (lf 13154902084) (lf 1941725) (lf 1941725)) (node (lf 1675407239156768882) (lf 1062942977796046890) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 11610988683) (lf 878296495538143256) (lf 11610988683) (lf 11610988683)) (node (lf 129753983303820) (lf 100067235512366) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002144061571222) (lf 909835982755938374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 8117540277710028996676) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1677910023) (lf 1736867) (lf 1677910023) (lf 1677910023)) (node (lf 16711622839) (lf 119861129461846) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 7969876220142187741192) (lf 1876131) (lf 1876131)) (lf 8658067569)) (node (node (lf 51129237069837) (lf 1134999475275661336) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663171) (lf 828743701672427540) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 8707691946493453205524) (lf 7181262891) (lf 7181262891)) (lf 3260715))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 1135001675372658732) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12470512453668972421186) (lf 14967079004) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443547861) (lf 14496235580) (lf 16443547861) (lf 16443547861))) (node (node (lf 95667109314694) (lf 13087506460) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 9298023804341949300790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136903762026649) (lf 1062972121162809418) (lf 136903762026649) (lf 136903762026649)) (lf 16846250171)) (node (node (lf 48929945346069) (lf 138549404860528) (lf 48929945346069) (lf 48929945346069)) (node (lf 1531963) (lf 1004384089891045384) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 6789149493632830849036) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 720662262378037388) (lf 9297996766251510611992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 1564708) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314407980) (lf 12348489764) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3391803))) (node (node (node (lf 1188963496839159814) (lf 3342709) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 25841543503883) (lf 14228455502) (lf 25841543503883) (lf 25841543503883)) (node (lf 119311307530389) (lf 1004423675128807474) (lf 119311307530389) (lf 119311307530389)) (node (lf 9150697582724241866934) (lf 127556905664586) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 837764099630121004) (lf 10134659219) (lf 10134659219)) (node (lf 16376070322) (lf 9150548933142830039098) (lf 16376070322) (lf 16376070322)) (node (lf 1810525) (lf 5460866824533992112136) (lf 1810525) (lf 1810525)) (lf 141304224719085)) (node (node (lf 101715094446217) (lf 11543085072) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064438813) (lf 909801897895477256) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 801717703512834060) (lf 6912794663) (lf 6912794663)) (lf 3457297)) (node (node (lf 1269911) (lf 138548666662936) (lf 1269911) (lf 1269911)) (node (lf 1908933) (lf 122610311200804) (lf 1908933) (lf 1908933)) (node (lf 7449731119) (lf 972878680487821348) (lf 7449731119) (lf 7449731119)) (lf 3260741))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 1564823) (lf 819747501627588636) (lf 1564823) (lf 1564823)) (node (lf 1908953) (lf 12819152934) (lf 1908953) (lf 1908953)) (node (lf 70926084186217) (lf 118753161871396) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 92919001325701) (lf 3506553) (lf 92919001325701) (lf 92919001325701)) (node (lf 102816082665643) (lf 138552693555324) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 891813887665029176) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926621122665) (lf 127557845188696) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161207443) (lf 1116987276527599660) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 14228652096) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853205) (lf 630578718649188360) (lf 14832853205) (lf 14832853205)) (lf 1153060609606975708)) (node (node (lf 6789122479188201341064) (lf 116561117970448) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 1004423672310235144) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 8117396131735627300876) (lf 16040911047) (lf 16040911047)) (lf 3277077))) (node (node (node (lf 1335435) (lf 3277139) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 9150404801462079504412) (lf 303139) (lf 303139)) (node (lf 1810635) (lf 1004421475568648234) (lf 1810635) (lf 1810635)) (node (lf 16443662547) (lf 107763280150566) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 11275624464) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 864785693971841068) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834291348) (lf 1004413780731969604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775456441) (lf 8707836081472738623544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86321931657349) (lf 102265521045562) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 16643981390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 97865662087176) (lf 876645) (lf 876645)) (lf 2056431)) (node (node (lf 12550643867) (lf 7084252369413516525592) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 1004421473555382284) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835899561) (lf 990873288056274964) (lf 136904835899561) (lf 136904835899561)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 1135023664799907868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906414733) (lf 13557555274) (lf 15906414733) (lf 15906414733)) (node (lf 16712114419) (lf 118759201898546) (lf 16712114419) (lf 16712114419))) (node (node (lf 774704907278172292) (lf 1116999920173121560) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 25841409253391) (lf 14228504622) (lf 25841409253391) (lf 25841409253391)) (node (lf 189124053770326) (lf 1004423676470984774) (lf 189124053770326) (lf 189124053770326)) (node (lf 8389615707) (lf 9003074065242245660740) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 14362632278) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 14630649946) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 6789068428839538032652) (lf 1990891) (lf 1990891)) (lf 17249050873)) (node (node (lf 51131384569869) (lf 94568200896536) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 1004411578487455764) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 8117450179329202356244) (lf 15906726059) (lf 15906726059)) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 963870387090407478) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605092925651) (lf 15839518828) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986798679) (lf 108864805060676) (lf 7986798679) (lf 7986798679))) (node (node (lf 1224996691971784716) (lf 102265857007674) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12550856883) (lf 136351656640566) (lf 12550856883) (lf 12550856883)) (node (lf 67626206978131) (lf 1099000918718709842) (lf 67626206978131) (lf 67626206978131)) (lf 68727732019261)) (node (node (lf 48932092911641) (lf 116558433288208) (lf 48932092911641) (lf 48932092911641)) (node (lf 94905178124558541550600218) (lf 12818907144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 8117333081340843999244) (lf 15906709733) (lf 15906709733)) (lf 3227913)) (node (node (lf 990879889489035404) (lf 10201186328) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630405) (lf 14965768228) (lf 1630405) (lf 1630405)) (node (lf 15906726061) (lf 14093533220) (lf 15906726061) (lf 15906726061)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 116559508111388) (lf 1318945) (lf 1318945)) (node (lf 1044953874094915720) (lf 122606687060006) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1657395039200723048) (lf 1044942872669356068) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 756688309476966532) (lf 3391869) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 129205167038635) (lf 16644374648) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510599237781) (lf 1044936275599810616) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528305946681) (lf 134155183489116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 119859653066816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 81372987424776) (lf 16980353237) (lf 16980353237)) (lf 1056887)) (node (node (lf 7969822190145161576584) (lf 117661971955728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516155) (lf 122604942032908) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 1062926485121630220) (lf 15503777959) (lf 15503777959)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 9297996768450533867548) (lf 1368227) (lf 1368227)) (node (lf 13624713357) (lf 12819300408) (lf 13624713357) (lf 13624713357)) (node (lf 16846315731) (lf 107763548586026) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559941) (lf 1335312) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538124849165) (lf 14228488236) (lf 33538124849165) (lf 33538124849165)) (node (lf 65426915254343) (lf 1004421477313478724) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238745) (lf 1062957271447273532) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14295441557) (lf 12886237248) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136281) (lf 1117012568583372890) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 118756383326216) (lf 942187) (lf 942187)) (lf 2023647)) (node (node (lf 12550627467) (lf 774711505085366296) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 122605478903828) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 107762072190996) (lf 1925227) (lf 1925227)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3260771) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 136349911810076) (lf 100616656707719) (lf 100616656707719)) (node (lf 43435743043599) (lf 14966997074) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 127555697705016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301739535) (lf 819744752848519196) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 136351119769646) (lf 96218744414351) (lf 96218744414351)) (node (lf 189124053770264) (lf 1004418179181199434) (lf 189124053770264) (lf 189124053770264)) (lf 16980599027)) (node (node (lf 14429642899) (lf 1335408) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 16912449648) (lf 12416524441) (lf 12416524441)) (node (lf 1990819) (lf 9395535884) (lf 1990819) (lf 1990819)) (lf 3162371)) (node (node (lf 86322065875085) (lf 6863008534118911098904) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613957) (lf 990873288258060308) (lf 1613957) (lf 1613957)) (node (lf 9224444023324234301610) (lf 8707836061681529323540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277107))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 127555698237606) (lf 12483625018) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206034056162730178) (lf 122607492366386) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 120959433146436) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 1376291) (lf 1543675923) (lf 1543675923)) (node (lf 16308986035) (lf 954868686601584698) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 1062968266563772504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329235005)) (node (node (lf 84628054252200188107210760) (lf 116558701756432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004372998078634) (lf 1004400582565707784) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676933) (lf 107761535320076) (lf 15906676933) (lf 15906676933)) (lf 3178765)) (node (node (lf 778255) (lf 1117009266021957656) (lf 778255) (lf 778255)) (node (lf 1777863) (lf 122608834625572) (lf 1777863) (lf 1777863)) (node (lf 16980484269) (lf 15838576676) (lf 16980484269) (lf 16980484269)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 1134999475544096796) (lf 2214797329) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 1004418176765280294) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255348851) (lf 972892974139195428) (lf 8255348851) (lf 8255348851))) (node (node (lf 5033517067) (lf 3359103) (lf 5033517067) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 100067101294636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134705007206597) (lf 122608834625596) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943288) (lf 882803388063383602) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243008891927830546) (lf 12215148598) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 101717107859607) (lf 1116998268758130752) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 765686706262540296) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 909407)) (node (node (lf 1946378251) (lf 14362001424) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 9396019212) (lf 1564859) (lf 1564859)) (node (lf 1621357445551800420) (lf 9002893890470824935436) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3277145) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069726666786) (lf 9298023790048298139676) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1810629) (lf 778300) (lf 1810629) (lf 1810629)) (node (lf 2007157) (lf 127554758180906) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997285959254020) (lf 138549404860432) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739125901) (lf 11543642156) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215052822) (lf 1062957271447494724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136904835801273) (lf 7969903274725300846660) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295408773) (lf 1335374) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 16913170556) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 7231925392399170682888) (lf 1925349) (lf 1925349)) (lf 9445859000902036996286)) (node (node (lf 1286173) (lf 116559508078616) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 14966489108) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 828743699323617300) (lf 7315742763) (lf 7315742763)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 116559776645164) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 14967046232) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 13288128572) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301985295) (lf 963859940924637212) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260774) (lf 954868686333149238) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564384921) (lf 1004423676739420234) (lf 14564384921) (lf 14564384921)) (lf 16846315739)) (node (node (lf 7896026202252887867526) (lf 16644595832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184537) (lf 134155384815679) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047258181) (lf 972854491231846412) (lf 7047258181) (lf 7047258181)) (lf 3227907)) (node (node (lf 121506840682645) (lf 9297978751853001097240) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990151) (lf 122606686879780) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722662957) (lf 972870983906312228) (lf 62129722662957) (lf 62129722662957)) (lf 3211577))) (node (node (node (lf 9739988966106397196292) (lf 3195253) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555698237576) (lf 12886278208) (lf 127555698237576) (lf 127555698237576)) (node (lf 8929206034056095482002) (lf 1004413779524010034) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 118760544075846) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 138549740724348) (lf 5570224147) (lf 5570224147)) (node (lf 16443138197) (lf 14228602938) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029675162) (lf 1062970465587028060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672121417788)) (node (node (lf 88520954912905) (lf 14228455440) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222026797) (lf 891817738707189768) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274567) (lf 127552744914956) (lf 7047274567) (lf 7047274567)) (lf 3375377)) (node (node (lf 1319055) (lf 119856968712216) (lf 1319055) (lf 1319055)) (node (lf 14564253833) (lf 118753631862820) (lf 14564253833) (lf 14564253833)) (node (lf 7584210991) (lf 101159096746020) (lf 7584210991) (lf 7584210991)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 783712102304301084) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 12819185706) (lf 15772377291) (lf 15772377291)) (node (lf 8255332403) (lf 1099005860212703268) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 102266124582956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9003002018649834406084) (lf 134155384815676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955257345633878072) (lf 7969876246530466807864) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10268876947) (lf 864793393975787578) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 981902372551442510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 882780298319003656) (lf 778319) (lf 778319)) (lf 2105583)) (node (node (lf 3959644171) (lf 1135043453861691408) (lf 3959644171) (lf 3959644171)) (node (lf 11806208975238779568160) (lf 1004410478438940684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016103) (lf 81367887282196) (lf 16712016103) (lf 16712016103)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 981901277469032476) (lf 1368103) (lf 1368103)) (node (lf 1810573) (lf 13154115652) (lf 1810573) (lf 1810573)) (node (lf 1675405039932162148) (lf 7969876238833885413418) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 95118293049477) (lf 819744752580083736) (lf 95118293049477) (lf 95118293049477)) (node (lf 129753983303820) (lf 102266258800686) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002144061472918) (lf 1004413780866187334) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9187586568371679461560) (lf 8707836088069808390212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3691192343) (lf 1736899) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719529) (lf 14362214486) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 8707836055084459556872) (lf 1925351) (lf 1925351)) (lf 8658067521)) (node (node (lf 51129505521677) (lf 6715389545532692463640) (lf 51129505521677) (lf 51129505521677)) (node (lf 1728707) (lf 122605479100436) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261412394) (lf 882786895388966932) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3506539) (lf 9597689991) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 116559910862894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12470512451469747699730) (lf 15570821224) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298276040563618513108) (lf 14764703804) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9346855575561) (lf 1116982328255512604) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 14228570166) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 1099000918181838922) (lf 16711884953) (lf 16711884953)) (lf 16846119099)) (node (node (lf 31337759285257) (lf 1135043456478969976) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 105012487553032) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 747674507984289804) (lf 7315693605) (lf 7315693605)) (lf 3326211)) (node (node (lf 8117288054694580748428) (lf 105563317338136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 1826852) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788191944845590572) (lf 491556) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440955))) (node (node (node (lf 1188963496839159812) (lf 3252619) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 58827026571307) (lf 1376334) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510330785989) (lf 1062972119552196658) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 129755928952906) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 864785697394393132) (lf 10403094675) (lf 10403094675)) (node (lf 134152768077972) (lf 119859250413626) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605853) (lf 630578717038575624) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719069)) (node (node (lf 119307280490633) (lf 11677319184) (lf 119307280490633) (lf 119307280490633)) (node (lf 68723570860077) (lf 1004413776705437704) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040927463) (lf 828739301277106188) (lf 16040927463) (lf 16040927463)) (lf 3490065)) (node (node (lf 1269903) (lf 1116976278525575192) (lf 1269903) (lf 1269903)) (node (lf 1613961) (lf 127550328922148) (lf 1613961) (lf 1613961)) (node (lf 16040943791) (lf 990893079265738788) (lf 16040943791) (lf 16040943791)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 1826967) (lf 837761900137103388) (lf 1826967) (lf 1826967)) (node (lf 1777801) (lf 14966636582) (lf 1777801) (lf 1777801)) (node (lf 13577380161132323242088) (lf 120952453562404) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (node (lf 96218878664843) (lf 14362673238) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704470319253) (lf 1004411580903374904) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926621122649) (lf 129756868477016) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12013756563) (lf 1135001675037114412) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 1117009268706312256) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766869) (lf 7231754255613330292744) (lf 139103053766869) (lf 139103053766869)) (lf 1153060609606910172)) (node (node (lf 7969714099905612644488) (lf 12885426192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 68723570745373) (lf 1044909887320743944) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 882782497342455820) (lf 16040911015) (lf 16040911015)) (lf 3293461))) (node (node (node (lf 1597579) (lf 3293523) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 7084387479601361141788) (lf 319523) (lf 319523)) (node (lf 1941707) (lf 1062972119015325738) (lf 1941707) (lf 1941707)) (node (lf 16443662515) (lf 108862791794726) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 94568939094032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 9150449846254446313516) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 945863680263340100) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 972885277557686332) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537345173) (lf 1116994973108994106) (lf 10537345173) (lf 10537345173)) (node (lf 1515577) (lf 14363033686) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 101164197019656) (lf 942181) (lf 942181)) (lf 2056415)) (node (node (lf 14698127515) (lf 85772107743256) (lf 14698127515) (lf 14698127515)) (node (lf 106115624272032) (lf 990868890211549196) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638241449) (lf 93468420816916) (lf 15638241449) (lf 15638241449)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 117658213859356) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611341) (lf 13556768842) (lf 15906611341) (lf 15906611341)) (node (lf 139104664576213) (lf 12348522552) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 1134996726496591896) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 117659421818926) (lf 61026049810471) (lf 61026049810471)) (node (lf 189121973370904) (lf 1044943972181205062) (lf 189121973370904) (lf 189121973370904)) (lf 8389615675)) (node (node (lf 12282175639) (lf 14362894422) (lf 12282175639) (lf 12282175639)) (node (lf 12953526441) (lf 136354072559706) (lf 12953526441) (lf 12953526441)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315)) (lf 17249050817)) (node (node (lf 85835946946058649289785356) (lf 9150359763266782461976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221259480481796) (lf 909808494965243924) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 8560172037099036901396) (lf 16040943787) (lf 16040943787)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 12215189558) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211795902611) (lf 16376127604) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 111063828348996) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 105564391891008) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12282388627) (lf 138550679928886) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278171) (lf 990910671653404760) (lf 51133398278171) (lf 51133398278171)) (lf 68727731888189)) (node (node (lf 48932092846089) (lf 10200743952) (lf 48932092846089) (lf 48932092846089)) (node (lf 102816351084699) (lf 9127583752) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 97865930522636) (lf 16443580645) (lf 16443580645)) (lf 3260681)) (node (node (lf 270351) (lf 963886878691082264) (lf 270351) (lf 270351)) (node (lf 14564253893) (lf 107758515421220) (lf 14564253893) (lf 14564253893)) (node (lf 16980484325) (lf 14496235556) (lf 16980484325) (lf 16980484325)) (lf 3375425)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 2214830105) (lf 963862689703706652) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 1004410480183771174) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 1062957271447273508) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 129204227498123) (lf 16912810108) (lf 129204227498123) (lf 129204227498123)) (node (lf 134704738771141) (lf 1099000916973879352) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926621024345) (lf 129757942218856) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1220629) (lf 11677491246) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 12885819456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832803997) (lf 7231790284410349322248) (lf 14832803997) (lf 14832803997)) (lf 1056879)) (node (node (lf 7969822190145161560200) (lf 1736720) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516151) (lf 1004393985764278284) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 7969876222341210996748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 954868684588318748) (lf 1400995) (lf 1400995)) (node (lf 15906611403) (lf 12348809272) (lf 15906611403) (lf 15906611403)) (node (lf 16846315699) (lf 111062083518506) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 1597456) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723173) (lf 1117009267364134956) (lf 59927477723173) (lf 59927477723173)) (node (lf 48934106488855) (lf 990899676537126980) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238713) (lf 1098986069003108412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312389) (lf 13087801408) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023577) (lf 1135026967092887642) (lf 66524816023577) (lf 66524816023577)) (node (lf 876579) (lf 120955406614536) (lf 876579) (lf 876579)) (lf 2023615)) (node (node (lf 14698111115) (lf 819747501359153176) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 1004393986301149204) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 118757188632596) (lf 7449976939) (lf 7449976939)) (lf 3326245))) (node (node (node (lf 882786900221427845) (lf 3309923) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127005875314855) (lf 138548935098396) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322848423038629232654) (lf 14496235583) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028053) (lf 129754720993336) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3154239499) (lf 837759151358033948) (lf 3154239499) (lf 3154239499)) (node (lf 131403384971431) (lf 138550143057966) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564384981) (lf 972888576562495562) (lf 14564384981) (lf 14564384981)) (lf 16980599019)) (node (node (lf 12282159239) (lf 1597552) (lf 12282159239) (lf 12282159239)) (node (lf 16711622825) (lf 138555109113976) (lf 16711622825) (lf 16711622825)) (node (lf 8929278100447367282850) (lf 828739301008506892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3187075)) (node (node (lf 121506572230805) (lf 100065759117336) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369674949) (lf 1044916484390510612) (lf 15369674949) (lf 15369674949)) (node (lf 1941613) (lf 8560280123490093989908) (lf 1941613) (lf 1941613)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 1116994973444538426) (lf 127554691580040) (lf 127554691580040)) (node (lf 8043744303020015894674) (lf 882803389875388466) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 127556503011396) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 1376419) (lf 1812111379) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 105565599039546) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 1062972122102333528) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68726792364093)) (node (node (lf 84122774184073) (lf 10469212176) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078618) (lf 882810539452432392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 108861046964236) (lf 16443547845) (lf 16443547845)) (lf 3244301)) (node (node (lf 86441664369572614215221262) (lf 1135023664531472408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1908935) (lf 111057050353700) (lf 1908935) (lf 1908935)) (node (lf 1135037413930598572) (lf 16375513124) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 4362346521) (lf 954857689471877148) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 1004421475300212774) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 990910671452045348) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695816810658) (lf 9150404810258172526636) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 121510330671253) (lf 122609103093820) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445950812216) (lf 7969876243231931924530) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1243006692703223812) (lf 13087719478) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802102669479) (lf 9298276011418640646208) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 9127100424) (lf 1826911) (lf 1826911)) (lf 115457138689183988937637950)) (node (node (lf 3959660571) (lf 14630469648) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 14966423564) (lf 1564855) (lf 1564855)) (node (lf 1621361843598311524) (lf 8117540246923703418892) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3293529) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 116558702166044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1941701) (lf 1826876) (lf 1941701) (lf 1941701)) (node (lf 13724936103172250681444) (lf 129753781469226) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 95118293049483) (lf 734172511369134104) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611226252) (lf 136350985551916) (lf 11611226252) (lf 11611226252)) (node (lf 9076798002144061571270) (lf 1062972120760156228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 9002920942854914785348) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7822122132367603810436) (lf 1597518) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639145) (lf 138552693194864) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 8707691939896383438856) (lf 1990885) (lf 1990885)) (lf 2105473)) (node (node (lf 33537051025429) (lf 11275534360) (lf 33537051025429) (lf 33537051025429)) (node (lf 1614019) (lf 801722103908155412) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 7231952420594004721684) (lf 7449960523) (lf 7449960523)) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 127005338427527) (lf 11544100908) (lf 127005338427527) (lf 127005338427527)) (node (lf 63228026216531) (lf 14765514844) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 13556596796) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 981874339434151964) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 105565330604086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711885013) (lf 1044946171204460618) (lf 16711885013) (lf 16711885013)) (lf 16846315707)) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (node (lf 136901614182553) (lf 860264503768612872) (lf 136901614182553) (lf 136901614182553)) (node (lf 7047258149) (lf 990868890009763852) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 121506840682637) (lf 7084387477402337886232) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 122606955348004) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930605) (lf 990885382684229668) (lf 68727060930605) (lf 68727060930605)) (lf 3277113))) (node (node (node (lf 1188959098322862084) (lf 3277173) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 1116998271979421760) (lf 1400875) (lf 1400875)) (node (lf 121510599237843) (lf 1004418177570586674) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781943) (lf 129755660517446) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 138551552704636) (lf 5570256915) (lf 5570256915)) (node (lf 16443187349) (lf 1135023666813173818) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956933029609626) (lf 1062977062656868447) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067245805)) (node (node (lf 101715631349909) (lf 1376272) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738222026781) (lf 891787499385962504) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 129751768203276) (lf 7047274535) (lf 7047274535)) (lf 3408145)) (node (node (lf 1564833) (lf 10201464856) (lf 1564833) (lf 1564833)) (node (lf 15637995657) (lf 122610042732580) (lf 15637995657) (lf 15637995657)) (node (lf 7449960527) (lf 882806686598234148) (lf 7449960527) (lf 7449960527)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1204359) (lf 1204359)) (node (lf 12953329817) (lf 95667980976156) (lf 12953329817) (lf 12953329817)) (node (lf 14698504331) (lf 14966669354) (lf 14698504331) (lf 14698504331)) (node (lf 7718199347) (lf 1099008059235991588) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 9297996777246626889772) (lf 1417261) (lf 1417261)) (node (lf 8117540287063797563540) (lf 891820484734795844) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775554793) (lf 8117450199120411656248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 116560716128314) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 14362001486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 972852292208590856) (lf 1827035) (lf 1827035)) (lf 2105567)) (node (node (lf 6107389979) (lf 6346382606463792283672) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 1004411577950584844) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835915945) (lf 882786895388770324) (lf 136904835915945) (lf 136904835915945)) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199943) (lf 14228357148) (lf 30239724199943) (lf 30239724199943)) (node (lf 1941645) (lf 14966882372) (lf 1941645) (lf 1941645)) (node (lf 1675407238955417700) (lf 101167015591986) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537246853) (lf 10939990040) (lf 10537246853) (lf 10537246853)) (node (lf 129753983303820) (lf 105564793733166) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798001593970114710) (lf 1004418178912763974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302006923448) (lf 9003002007648207601732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5838675991) (lf 14228414576) (lf 5838675991) (lf 5838675991)) (node (lf 106115288719513) (lf 136353804124246) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990887) (lf 9003074032256896827400) (lf 1990887) (lf 1990887)) (lf 8658034801)) (node (node (lf 33537050976269) (lf 6862963498122637312024) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 882786897200971796) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 972858889278554132) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 11678318638) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470512453668770955282) (lf 15570108511) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 15570108476) (lf 2023543) (lf 2023543))) (node (node (lf 18143082815497) (lf 1134996726765027356) (lf 18143082815497) (lf 18143082815497)) (node (lf 63225878437907) (lf 1117009268035223606) (lf 63225878437907) (lf 63225878437907)) (node (lf 1117012018962530456) (lf 1004421478253002834) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 9298289549712696230074)) (node (node (lf 48929945329673) (lf 702645106632753168) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 74773166325768) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 93467883945996) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 990879889489084564) (lf 864774698855563288) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503909063) (lf 122607492284452) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314358828) (lf 13153894436) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3506491))) (node (node (node (lf 92919001325703) (lf 3375481) (lf 92919001325703) (lf 92919001325703)) (node (lf 58827831894059) (lf 1736872) (lf 58827831894059) (lf 58827831894059)) (node (lf 134705007206611) (lf 1099000916571226162) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 134153975529546) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 16376021140) (lf 138550948364346) (lf 16376021140) (lf 16376021140)) (node (lf 191323345494106) (lf 6272523563778688778248) (lf 191323345494106) (lf 191323345494106)) (lf 139104664527069)) (node (node (lf 119309428007061) (lf 864791188308672528) (lf 119309428007061) (lf 119309428007061)) (node (lf 68723570860061) (lf 945830694914506760) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 7231952416195958210572) (lf 16577798375) (lf 16577798375)) (lf 3522833)) (node (node (lf 1564827) (lf 1134990677303492632) (lf 1564827) (lf 1564827)) (node (lf 15638143173) (lf 129749620613156) (lf 15638143173) (lf 15638143173)) (node (lf 16040911023) (lf 1062950674377408548) (lf 16040911023) (lf 16040911023)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 1826959) (lf 864783497901375516) (lf 1826959) (lf 1826959)) (node (lf 1908873) (lf 1004400584578973734) (lf 1908873) (lf 1908873)) (node (lf 1657386792662171752) (lf 127550328635428) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11342520453) (lf 3187075) (lf 11342520453) (lf 11342520453)) (node (lf 129204361732267) (lf 14631108698) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510599237829) (lf 1004413779926663224) (lf 121510599237829) (lf 121510599237829)) (node (lf 66528306077785) (lf 134154915053656) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 1135014320024813612) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 1135023667215827008) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 7969624018563054534664) (lf 14832853149) (lf 14832853149)) (lf 1139548161054703836)) (node (node (lf 7969822190145161576596) (lf 1116998268757737488) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11658900734477227884572) (lf 1062924286098661384) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16577781959) (lf 972854491232043020) (lf 16577781959) (lf 16577781959)) (lf 3326229))) (node (node (node (lf 1335443) (lf 3342675) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 954865386053386268) (lf 352291) (lf 352291)) (node (lf 1663117) (lf 12819251250) (lf 1663117) (lf 1663117)) (node (lf 16577880275) (lf 101166478721066) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 102265520603152) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 9298023798844391161900) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106587207) (lf 1004418178778546244) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283609) (lf 990899676335603772) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 117108525703317) (lf 1135009371618508858) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558553) (lf 1117010369560117334) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 9127297032) (lf 876647) (lf 876647)) (lf 2056383)) (node (node (lf 12550627475) (lf 9150287705672744402968) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922744) (lf 1062926485121916940) (lf 140750441922744) (lf 140750441922744)) (node (lf 16712016041) (lf 101165002326036) (lf 16712016041) (lf 16712016041)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 119857237147676) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062970471896088716) (lf 14966931530) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980549875) (lf 107764488110136) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973575) (lf 92369916755996) (lf 1140973575) (lf 1140973575)) (node (lf 11142328850567594852366) (lf 119858445107246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248486510616) (lf 1062958370959122502) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8255332411)) (node (node (lf 14429659287) (lf 14631329882) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 138553095848026) (lf 12953526425) (lf 12953526425)) (node (lf 1925283) (lf 7969660049559096819724) (lf 1925283) (lf 1925283)) (lf 17249018049)) (node (node (lf 85837127663781805736280084) (lf 9297933715856727310360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221259480481796) (lf 945837291984273428) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 8560199058696801173524) (lf 16846250155) (lf 16846250155)) (lf 3195187))) (node (node (node (lf 11208417415) (lf 3441009) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160329) (lf 1116992774421282870) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361361107) (lf 16375513183) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 115461874925636) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971768328) (lf 14228676776) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16308953267) (lf 1116992771199991862) (lf 16308953267) (lf 16308953267)) (node (lf 67626072694859) (lf 1004423677678944344) (lf 67626072694859) (lf 67626072694859)) (lf 68727329366109)) (node (node (lf 84626873552489231146975240) (lf 1116976278524854288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 14966390792) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 101164465455116) (lf 15638241477) (lf 15638241477)) (lf 3293449)) (node (node (lf 221199) (lf 14228324376) (lf 221199) (lf 221199)) (node (lf 15637995717) (lf 122608700391460) (lf 15637995717) (lf 15637995717)) (node (lf 139104127590573) (lf 14764703780) (lf 139104127590573) (lf 139104127590573)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 11275567132) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 1004411579695415334) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 1098986069003108388) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 95669054717996) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311307415701) (lf 107758515421244) (lf 119311307415701) (lf 119311307415701)) (node (lf 66527500640313) (lf 134155988795496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944596496403) (lf 13087653934) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053717661) (lf 8707529810309797806088) (lf 139103053717661) (lf 139103053717661)) (lf 1056863)) (node (node (lf 1269787) (lf 136353669906448) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 860280996711710732) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 8117450174931155845132) (lf 1908841) (lf 1908841)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3178841) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 105563585773596) (lf 1466531) (lf 1466531)) (node (lf 14832722061) (lf 14966784056) (lf 14832722061) (lf 14832722061)) (node (lf 16309182643) (lf 118758665027626) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887580933094851559428) (lf 136350381572112) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 117659287601196) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834326425623) (lf 1004423676336767044) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641107641) (lf 990910671452045372) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117108525670533) (lf 105564055928896) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405189058732695606) (lf 1736816) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 106994141370981130044981282) (lf 129751499767816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1958111)) (node (node (lf 14698373275) (lf 837761899868667928) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 1004396185324437524) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 120956211920916) (lf 8255283307) (lf 8255283307)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 127004935774343) (lf 819749701456150572) (lf 127004935774343) (lf 127004935774343)) (node (lf 12322920488879339945998) (lf 14497079384) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980582645) (lf 134152767569976) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301723147) (lf 864780749122306076) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971407) (lf 7084387493895012302902) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441764505) (lf 1004421477716131914) (lf 119311441764505) (lf 119311441764505)) (lf 16980599003)) (node (node (lf 14429642887) (lf 16643981347) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 1135043453861691504) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 76969840771084) (lf 7315726437) (lf 7315726437)) (lf 3195139)) (node (node (lf 121506572230797) (lf 819738702581776408) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 1062972117538930708) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 11140382756) (lf 68727060930667) (lf 68727060930667)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 1135009371954053178) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929188018558074372242) (lf 1004410480989077554) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 129755526299716) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 1376323) (lf 3422724115) (lf 3422724115)) (node (lf 12416606357) (lf 9150449853951027707962) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675210) (lf 1099000919121363032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672658419772)) (node (node (lf 119307280507029) (lf 102265856147472) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126004372998013082) (lf 882780300131205128) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099008067021611204) (lf 118756651761676) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293453)) (node (node (lf 1319067) (lf 117657945423896) (lf 1319067) (lf 1319067)) (node (lf 1630345) (lf 122609103093796) (lf 1630345) (lf 1630345)) (node (lf 1957999) (lf 97860561813540) (lf 1957999) (lf 1957999)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 4362346513) (lf 94568469331996) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 1004423674323501094) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 1062968266563715108) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 8633859947400709554314) (lf 7084387488397454164012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206549) (lf 122609640030268) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643491687329514818043960) (lf 882806686598266936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1243008891726479364) (lf 1116992774085738550) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 1736782) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 828737101985251336) (lf 778331) (lf 778331)) (lf 2105595)) (node (node (lf 6107144219) (lf 917520) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 1004400582834143244) (lf 1564847) (lf 1564847)) (node (lf 1621361844068098150) (lf 9932406804) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3342681) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069256880132) (lf 10469621788) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613965) (lf 13153894463) (lf 1613965) (lf 1613965)) (node (lf 13724936103172250681444) (lf 990885382684377130) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246859) (lf 774708756306296856) (lf 10537246859) (lf 10537246859)) (node (lf 15839109290) (lf 138550008840236) (lf 15839109290) (lf 15839109290)) (node (lf 8191327264458147414166) (lf 1099000917779185732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360888) (lf 7969939303522319876164) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 1736739) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 1135043459767304312) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 882780298319200264) (lf 1876163) (lf 1876163)) (lf 8658067577)) (node (node (lf 33537051025421) (lf 1116985076766146584) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 1004400583371014164) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 8117396136133673811988) (lf 8255266891) (lf 8255266891)) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 1116987276863143980) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033618214931) (lf 14764728412) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549845) (lf 14093533244) (lf 16980549845) (lf 16980549845))) (node (node (lf 11745222791) (lf 10940022812) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 864791191529979958) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564368537) (lf 1062960569982378058) (lf 14564368537) (lf 14564368537)) (lf 16846250203)) (node (node (lf 13745439023113) (lf 16913031292) (lf 13745439023113) (lf 13745439023113)) (node (lf 9150449853405433495704) (lf 666607518017028104) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7852630117) (lf 1098955282677268492) (lf 7852630117) (lf 7852630117)) (lf 3293443)) (node (node (lf 121506572181645) (lf 9150422813661565763608) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 516132) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429734148749317144620) (lf 11945787428) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359035))) (node (node (node (lf 1188963496369373188) (lf 3309941) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 32438747504683) (lf 1135012670488936512) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704738771155) (lf 1004421476105519154) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 118760812511306) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 819749701120606252) (lf 5570453523) (lf 5570453523)) (node (lf 12349489300) (lf 117660227125306) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956382669815962) (lf 1099008066416705644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105067245789)) (node (node (lf 119307817394325) (lf 138549740404752) (lf 119307817394325) (lf 119307817394325)) (node (lf 68723839311931) (lf 1004411577682149384) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798631) (lf 134149814779916) (lf 7986798631) (lf 7986798631)) (lf 3440913)) (node (node (lf 1826977) (lf 136349643374616) (lf 1826977) (lf 1826977)) (node (lf 1777861) (lf 120952655151140) (lf 1777861) (lf 1777861)) (node (lf 7449927759) (lf 891813885987192868) (lf 7449927759) (lf 7449927759)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 1597575) (lf 1597575)) (node (lf 105563922071704) (lf 7084369465202851627036) (lf 105563922071704) (lf 105563922071704)) (node (lf 1053962173196812426) (lf 882798991828877354) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 101166210285606) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 94568939282476) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898341) (lf 954868685662060588) (lf 33538124898341) (lf 33538124898341)) (node (lf 9002984002601856041108) (lf 1004411581708681284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775554777) (lf 8707746009480191049784) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 117108525670547) (lf 12483584058) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 14630469710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 93467615510536) (lf 1827031) (lf 1827031)) (lf 2105535)) (node (node (lf 10537361555) (lf 6715317487938654404632) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 909804096918732812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257833) (lf 909808493555646484) (lf 15638257833) (lf 15638257833)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3244381) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 116558702444572) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906611397) (lf 13288333382) (lf 15906611397) (lf 15906611397)) (node (lf 1675407239156768868) (lf 11945869362) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 11610988677) (lf 13087473688) (lf 11610988677) (lf 11610988677)) (node (lf 15839109260) (lf 11677581358) (lf 15839109260) (lf 15839109260)) (node (lf 1777753) (lf 1004421477447696454) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 8707908145663846449220) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5838921751) (lf 138552693776508) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 138552827412566) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 666609713080860684) (lf 1892547) (lf 1892547)) (lf 8658034753)) (node (node (lf 51129237020685) (lf 7084324427007554584600) (lf 51129237020685) (lf 51129237020685)) (node (lf 178127595151426) (lf 1004410478975811604) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846266603) (lf 7305793440084505690132) (lf 16846266603) (lf 16846266603)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 837769597523804214) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222074355730) (lf 15571083368) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 15838576700) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 94569275613228) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920813158002606098) (lf 117659958689846) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1004423677276291154) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 48932092846101) (lf 819738698689216528) (lf 48932092846101) (lf 48932092846101)) (node (lf 67623924949035) (lf 122604673597448) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 765688906493804556) (lf 7852564517) (lf 7852564517)) (lf 3178761)) (node (node (lf 990879889489084556) (lf 9150449835259330035736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430036103) (lf 101161445556260) (lf 14430036103) (lf 14430036103)) (node (lf 16980484331) (lf 13288128548) (lf 16980484331) (lf 16980484331)) (lf 3178813))) (node (node (node (lf 10268778631) (lf 3424633) (lf 10268778631) (lf 10268778631)) (node (lf 90068884478223274941366282) (lf 14228455536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330785941) (lf 882806688410271800) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393817) (lf 118761349382226) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161191059) (lf 13087637548) (lf 14161191059) (lf 14161191059)) (node (lf 16376070292) (lf 963886881375436864) (lf 16376070292) (lf 16376070292)) (node (lf 191321265094684) (lf 76974940848136) (lf 191321265094684) (lf 191321265094684)) (lf 9445872513900345131228)) (node (node (lf 101715631349897) (lf 1116992771199516688) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738221912093) (lf 1004418174752014344) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 7305739392490930634764) (lf 15638257863) (lf 15638257863)) (lf 3178773)) (node (node (lf 1826971) (lf 9298275989428408090648) (lf 1826971) (lf 1826971)) (node (lf 14564237449) (lf 129757338239012) (lf 14564237449) (lf 14564237449)) (node (lf 131407344877742) (lf 1098979471933243428) (lf 131407344877742) (lf 131407344877742)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p26693 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216c2dd452f909614ba3d0c8490a5d1e7e426852e83db1e7c0f6479d8f3a07b23cdc7a103d91e5e3cd81ec8eb71e5c0f6400f8eb6003a3abc757001d1d4e3a9800e8e9f1d3c007474b8e96003a1b0c38b06c10d8e1c5836289d7145c27544b18a3212c2259c5190965113628d844c88a3146c22844138762104a20bc3b1082d10461d8841088bb0ecc22e4f8387263e0a7afc22b1ebd3cfe28f8f3e9ee708b47b94f5787263d5a7b5c3bb1ed53cee2dc8f3a9e4718bc79143c7875a0f1a11cc55b04713c461d78f109dcf0e4c77342d3872e0b4a16cc39705b10a4e1168292852f08b414b4295845a0a52277c51d09dd107e1dc841e863b0e5418e4321872a0c82191c39506450dc61c9837086d70e4c1b5436987260da212ec22b04b90966115825884bf08ac12f4299845a0a62239c3bb08e511b61dd846c84af08ac12b44bd8a3e12f225dc51f097512e628f84b886370e5418d431f872a0c7a76dc3931db50bb611782ec853708b414d43e1876e0f82238c3bb08e112d628f84b4896f147c25b43a787220e9a1d2c391074913de28e84f689e7147427944f18a3a13c227ac51d09e93e2e1db8f8e9f130d0c7c544d389a63e22235c3bb08d53eae10d8f2e9de7147c7794ef9872a3be22eec22b0bb93ea6438863a8f1722043c54fa79bda1b9c6f347998f3207b27d2c03f07893e8e08b8f359e6a0f127d0c0f114cd1f3e44087ce9f3f0a0c1b44f9d834607627cdc63b078a3e663fd88769f2f03bc5334f9584360ea27c9c21d07513e463c288768d7f017c35f4f8f80d6162c1f046cb845e1b4436582ec9f1b035c06a802a878b0eb41e24f8b872a19b40a2831e9ae336bc72d81bd1ae111be1dd846e9f13051c7ba4f8784220dd47c2c195038d1e563f887949f071b441b54f8185220daa7bfc395028a0c6a43fc88110fd3df67be89b1065226b27bec32d065629827bdc5810b513de602f80450115299e1d6803f022a3cd41e2446f8c5e11ba4dbca67136d3dde0d080b503b13dd628f867307ba12ea237c10908dd3dce1dc85c90a990db61c9836c9ee307bc0fc818294eb017c0454a6794ea0c9c5334f6f83ee08140c14f6d9eb608640fc81dc9ed703fc2384f698032007c0454f679eba3d7a7b2c045026a3d8e00e808a9ec3147c26e4f5f80be0972235c51d0a3e11aa7aec5890b0a1cca16fc22905bd3d6e10c818285630ac46a54f59877603fc2374f578da20db27aac3bb08dd3b8e2b980570b2a01dc42b8767908a1d9a427c22b0b0209623decee30f79186606482c88aef15dc30c83070a5e090c3ae884e86df0e4c1b74f538346077a16bc39705ad3d461c8821b07493d3e2a985949e9b0b4c7a5c5fd0bf615327a4c227011e0a027a3c3e1081536066c0816502ba350a6c0cd8102b6351a7a2cda71a4a05747244f438e421c5c35e4f418e721bc279fc14709711d661d885b90eb23cea1e1c03b07853cf60f781f903093cee113809305011fee42287fa9e7307bc0fc818a9e6f3bbc08a4785908a1e1278acf151e6b1ff43c3c7e30f0d3b762c58edc9e671d143824f318be60e3c06482c69e5f1d141d44f2d8e760e7a795c3ad078715641e14ee18aae3b82794c6cd0e861cca793c3b70a3e0f826dac16502ba36d2792c15d022909fe049827e8f8b221c3e24ec39b560574734418d831a157c2ad8ec2831b38342ab8e0e831306240f8818c9e470424239430b871a0c2a039c035078601cc790c7610fe93c7e01a83c29e3b1f9478dc8950f79205e77188168d9b1b34365854c84b708ac12d4edd84563b721d5c39107553c662b286ad0b510cf60a2821d067a062a78bc51d07261b6c39941e389aa166c35a41e183c207bc0f14f1581de045a789c555046d3c462bc805907b53c3e04f85410a7e14ec14d81a700553c3603a8f0b8f4a1d8644487608d7f01ac20546bb8d7e1c6435d4f0990be1e9a783c6e70bb53c163a687f29e0714bc42e8887109108e611180390471175e2d885d69e03030c0e581d104113bfe1e185db1dfb1fdc42fc87b10bd3bee374863c8eab1d5443a863c84730abc11c4ef98cee054418f480b9016221c3f94ef79016221c3d142358076089c150856104693bd60b9816d04110f1e2ae803f078d3bce33b815109713bc608b8eef8f521e0e43187828ed7202c443876a8d3b1a74352873291071e3442388829ddb07cc0f882d70e520c82775c099018517762c082630626019c12e45d98bba148c2ec4ee98b62176a773c6d906d51ece2a685ff0c421cca003c007000a1eca384c0fb01f2082216ac39705a91c1e38387170e111ece30b82de8ebb1d743d94807908a201a772c7150c16224c771c89510c91ffe443880a8e9b1d343ff47b5910e1ed2770c6e90bb5214e0a3820890471d5441148218b2a1d463a888528f971d543e548018ea220023ddc80f10f620823acc4150eb21eea409c7390c150b461cb82d08eb31d6440947af910e1eba3e4c7c90f6f21ec3db477990d61de20a4c14b029e00aa0a1c14d029200aa0a0c143028200aa1d4c39107513b7e06480e49dbb01ac12e4edb84360ea21d0c38907413b666ae82af1c693b5e6a58deb1dab0aa46e84ed383e207e40ef4ed1828a062a767c1f303f6077a766c22304693b2e38f871703460db2764c06300ce08221e0c3ad07813b1e15882a71ab93b1615382ad1ba1) (q (ReplayFast.packedGroup 6 0x3fda87bd027108943d63fd83c4a1e7026414950f1822a3bbc42250ef8ae643b602b83daa1d7080c0fa808907fa062a874c03d21cf04547778236a1cb15cc7a750e38112062a870c61d01ee116a86fc3ff0d79437676690db8c76218c3d450d98c2e18ea86bc6231ed543561ca839721a7017c12b50d18be61822853c4c1214d433e1c586c5109143363e687e4a1971d047ebc2171fad432602083bf1fca3b32863c22d04560b4a862c469097918a63168628a1871b14379504180563e3482050c1807a08c285fc2d505ae0a1c124854c8a5f208c29750bd843a0e9285dc0330abe42e603b90b79e1608da85ac055006a01dc859cf21078142c60d786db09e542be7da83a2a15b0654855c6c506c142a633a8322861b0f24250413f8cca04fc1864edb85ae3fb438d8edaa14f04f432f84b0a14b0b6c851c63305f942863a383aaa13f050c01582e5063d4276330832b0d25426e27d8b32a1330cac09d90978cc20c3284acd67055e3762849c47d09ed42462608b249a8f07040e18d46a11f379474282af1add42360a884bca117197c34a5089833e0762843c10702060822842c4610969420e27d8416a1030e4c0d18208a0ff068c1b74f99834a106c27a46358aba0f147cc8634a0fb0a845ec507b817a04b40f050799bb635a41508e28a0ef1f643f35075813241ca81bd037078941ce2e18296a0e31444382506f83463d5a0bdc17b04dd41b610b8f310e823c6c3f283a2a0d70a0c1b7506981ae094416b5021a042038a833c0430185419623084b8a0c7015412150618d861bca823d047038d417e0a884ba8fa31f4442d505d88e6128282dcf8d05ad41661dd83b909e1415e13b8f30a0ab1074829c1ad09e9414639c820f0baa413e0568f06a09b1e6c40e504b86760eac38c871b207941263ca81c8a08f1e4c3ee504580923baa821c0490185410614282d4a07f135c0c4503b848a0b4c1688729207540f612282d720770804190503988c23bca0ccc19906c140de2ca90358ea21fd2819c7270e0940661c990189e4b0114792802aa0633c94045502f8fd20e8a816c145030d3f4614b82930b923f42815c3a103921e4c3f650298196038a813cfe507893ffe0658f069ffb3ffc14183a903de07cc7fe502583e60ea27fcc1951ff1408e0cf81a100553fe61be8ff8a0431de43ce501f8e321c84382501d84ee38a280dc66f0e65406636a836d0c5318a4399501784363d4a80ac59520271d443d250118e360b5a807c6d906dd403613a900b8b9a0aea804c74b0f463b32803c0c90be63c1a802c3830e760e82801c0c901c540063a28f929fff0a0c38b871b06de07ec7ea4ffd9faa3fee391836e9ff31b141b14ff78b860a52429c51f10a53fd639d8ff387421bcc7f8c8750fcd3fbe2e684469fdb0b4416b85fb05313fae2b08fe980823f9e1df82371fcb1eb43fe4fe381c63cc47f0cf1b0ee53f7e0a183209fbb1b6c27b4fdb828a0c7a7d9c5f11f653f660648fd787423ed40714fd38be63f4a7eac28305a93f4e7dd886f0c113f460d784f48f2b1e544484fcf84ea0ae27e6c1f3040206127e5c14506413f2602f825a9f8f160412d4fc5827a05aa7e1c1a509e93f062f8844e89db065c27d86c309d93efe2ad82af04723ef678485da8e1b06bc36d84f48c1b1ca425d46078c1a1c343034fbb84223ee63a083a09f6f03947dac77b0fd93ece065844e9f6321a43054faf9f320efa7d6cf990c7d21be3f7886e8f1b1e343f64f9f81ca1df43054f8f90461fe27c0c6c309d53d9e100818a9e9b37b430a8de28f3f0f143fd879e9e5b086c1d54f2580b6017410447578eae1e7a78fc5630b513c4e0f6884c9e0f038c304877d8efa21ba780c01b01153bfe2ae8f9a9ddb158c7bd4edf819603924dbcddd0aba37b244ec6f10aae1bca44dc0491e0122661d68efe8aef08942bb4897872e3d3244ac22b1ecd01ce1d68072912700c4792488d8abe3bea445c5571e0d22261c98f9e910f0e5c7c0475981261d62158c2ad056118661c7861891033df44db487b87123cb2435c3ad1e3d09fe2dc827e908f07d4776484584463c4a0f1c66903c508c6111823087470e241d142c7871e0b1a140c227050110661d884189077085c76f43d5875e0f521edc3af07b50c361c6830c848708941214241844a0902164c38f059110561d88414846f088c11b4233844608ca170c22905c10e7e1c4839e873b0e241ce439b87120e6a3f8c03f07810efe1d683be88b70ecc22d43d7875e0f5a1ecc3af07b111661d9845888bf0ecc22f44ed8a2e13b2227c51b089d1e6e3f8879a8fdf1fc43f747d18fe21f423e1c7f10f851df63f8877c83db211c0f64793908e1e4a40dc84710351f8e423883a8ef7211c3bd478d908e1e32007c7e3001d1eb63f187ac8ee31f8c3b847698fc61da23abc8450ead20d642288348edf21143b74825908a2092434c86b10d1206643588188f7f21ac3df482b910220aa43ac88d111520e644688388fb322343ec4849912a21223adc8950eb520a644a88288faf22543eb47cd912a1f32431c86310e9210643188409067218c41947e190c61f823eac8630fa920fe43d883e901f21ec407476d90f61db2418c88910611f4e44487d28f43221c3d0474b910e1d2a40fc887103d1c5644c871490b7227438a484d91361c52425c8970e29212644987148b77) (ReplayFast.packedGroup 6 0x153c01780570ae631ac40191ed07b531ae4078c6aa3db1d8c42a807709821652635c76d18d547ae28e91e989c22ca28f3c51d165147962aa916b80723b32523ca471765420e270916698d7217c6354c7385e631ca64cc03b078a1fcc3ff8b55189531ae04885b116aa105c63582af17e131ae0489082948f121424c8c5f148e2f9c5fc8bf117de154c01d83c509c21fcc40f916705e62f72523cc5f0932121463580a703ee07fc0ef8c99194e328c6578c9109c2070c5234c99807215541e285550ffa1eb48b54c6b807215541558c911932325c64a84e1078a1fcc40f916705e631aa8d2c3c1234a1ff28e0c8232381478e598851f21210f6602c857907b1478628881dc8ea71d4c407918ca3bf11e48d351dd8c2e18f28edc48b1ec147664058f2aa3af15641df51d581d2299a596c6e71659474e240846aa3a30fa48e7c18505ea062a8e6c7550ff1472e07781149477029c0fb81ff0a3a04340df81db09c228ea523c51d148d472624191a691170aa444551c78ab222628e2c51d2387028c2e4841ea3831fe41e040d18036030a067c0cf01a21d2a8dfc51f0a3a468a8dec31f06420b9c8ddc24d0a9946e64d289f309f627e28c1c7f123061ff28dbd1a3094146d626288310fe91d5e07886150ead46ce3a085f1042e46c61d18fb19f621faa8d7cff10de146b6891807a973b1ff43b48b9d226946ae07f8472a35343d442b51a78a3e14748d3446b8c4611aa8d3c0ff08d946963c38116a3470eec7914fff86020b7a5cec7f50ea21ff43b487f30e9a15cc8c780570b2601d42f882131ffd2e365ce8f8b1719468636d81af06dd467e1c1837d13a93fce39d86c31fe5186e30d86c505c10d4e10e835307554676115826a933340d42c9499393262662882c551220920963c28825022a130422d519b80b209028ccc52b08b9464e1559192a32f116c00583daa32b1b3c2775193837a3bc47665191a0263b32058c091016102361d980f5011a1d2a8c6c0912319463e2b9805707b146362d884149e9316cc1548f48a3170c3c12e51898da21c028c3c57520c546162b98594a3071e1c08a51819e6e08e28bfc7210e3245f632a8700a11b19dc846517b807200cc6825177851206ac1b447cb81ee0b848bb8ecc8f7300f41ad80ef05021ee43da87cb0f460b842928ecc9f1f3e3c1e2517986fa18f28bad175187145de3e287a2a2eb3fac5ec517380420a6a8b8d00522df1d6c3f24fbd9f7a08da815c21120552d6e2b08b5aa2cf03dc8b3516d8ac245ae0208ecca2d30a8c88851678c3a11724b0c961109945960ae8076a2c7003417051618f561fec8afc56100820f12442c5b30bb51fbe3f78884a2bb3d3c42b87fb077d456e29283c4a2b31cfc8abc695110a1fbc1d151558e7e0e8a54ec38315394546299914f8a86196a8a4c40904d544560ad89ac90c3445443085daa173015485c5131878a3e3c22d51158ff60f1a77dc6151df543de43c87ad046d300e02a807696e71a2431d4b6d8c1e18ea5adc04121ed222e2d9888a96ab024427084168e4f2db421b8b5b0e4e2d545ec85551d9a1e8c3d587a70ffe1dbc42f8b730e4e2db45aa8bd916b615545c884210866310c6018c54a10702cc27d8ee898073ba42d8908296e7318421a8b6c8e4f2db41de8bd9180644543938b72a22b300c14e911517b20a8460d4b8f8aaa43da5b6cb5518722f645ad8555078a1ff43d68b5517b221145ad4b5597b2010401c8b5516e62db461c4b7398060a7488a8bd9171e0a8c8a44b6d97b201046018727888610ac393914896ab300c5ad8bd900662dcc01c80410aaa2d5489882330f4a1d445c89151229e30e25aacbd9006600e40208b6d086e2d528a9c15f0229454661c844318c1453e2a7859518561a3c1fb8c4ea29b15cc2c9514b910230aa5adcb5b18b54526601829d222a30e46308c1b08860a845c8514781e204528a2c6e71131450e3768f0896b70fe45ad4fe787260e5c89e4b5b98722f642b0839518060e5c42782651fce010401a8b5aa283150c14d513f806a0f147908074a27b0afc15a85c3053544ee01a87fd0fea1da43a8807706563d3a89cc76900ed2a46195832d152144561c98395072e0a5488a8292905b1d9c89a47978f9e1e5a40cc819105944de07e82ec9107220c0b447bda1a21ef430c512f808244bc11b513580ae01da899c62301fe12147aa513184c24352897c7a5225b1d44872512b80ae056c03b511b81320a6a5b9d11b072a0e5c2b8857304be017c5b947278e4e0e4c3988395072e0a74895853b0b96097c00d8292a2570e4c1cb829d05460a5460d51298a76097a893c03310893e467c88892a23b154488e51259046201280ac555202a21124c9c4c11325448e7858ecca23f1c7c1ca872d0722447a890c5510d0e3b8a4b0c51b01a607b23a7c8010e9d257e4af832912c1447e1ab86530d6943c607790f0a23b185c882511b872a0e5c88cc58b00d6097a88bc03d02b643c288ac53b2227006c12f4f098ab63b347848ee8a107024484180b2a2231584864510f82ca01da881c091220544362aa90c8a21715cc1ea5109812616e420b5107812202ca882c6870c75440e3d5876f016518de3d488630c6d44060ec844103b943fe311865aa1fb0e4c1ca8b13821218bc1764ad796260cac56b50fb8f86216a54acaa5064e2a5287cc393072e))) (q (q (ReplayFast.packedGroup 6 0x148411b87ab0ff62e3c0678c7101de2edc88b8b94976f14841ff83c50d012eb6793804f00ed2e5628f8b771f162d825c7c5750ae6163c08683d3001e2db45c7804100661a041f283ff16ed2e3e29082370f561fec5c784370d012e3e29083c4971b1a045c1c0411f352dee28f8c851f1630225b6c51f17192d4e1308f5e87a7147c1e94b5181320a5a596c485234d2c9e28e809b083d27ce5e491a3176d22662198b9a911733642708ce08553003c21e8b94801f003c21282a88d93070c05942a985522eca296c47d08d5149e1e4849c855314b4293800f238a317c5ea842317f20aa42108be685531b24600803b0b660aa4047854f0a3a22641e287f30ffa207c3b882f301662f7427d9167165212145f8481da06a3d3a364c3ad11163bf41e1452d97fe149e0078c5f0a4e1b242aa91c50a5a00e476687ab0ff60f142108cb48d932ecc36485b3001e4714293852d0072317c2aa881d189647248d383d9187a121462c914518d1207611185550072147c1d989f318823e2c60285751d9a1e8c3d5842121ea20724f9c3b30b6615cc2108423187a316444c83c50dce1fcc63487a105e61874614481d8b661e8430e861518de0bcc65b46c9801e471460e452d855e0a846124527801e471429382a11839149e01c8c5f0aaa14b43fe83c50a4d14b662f87ad23c9149e00784291879003e0078bb317b610e401c8c5f0aaa088c6238c63055e08e42d8809107b2149c24a84970a591a362198cb48beb1a1c2a88f9a8a5b0ec43d187ab0ff60f146538cb70d0218543d045278a3a1eac3d3876f10be02cc2ed84e5836612a636f851288af1554766444d8b860a621ecc47f234d0f4e2ba857304832f4c7c58bea837705f48ed400f801e2eca067c51f0aea15cc5d68f8b1785003e226800f019e0fdc38e872b0d6a0f2459840cf98b2113400780cf23920fdc1e4851d182e317c392871d0a3a1a1c66e84e1086a1bfc5968cec81eb03d43448687191103d6677868f1919033e62f8cdb01ea033c3448687190e333c0be848f1ec103d638e872b07ee1ad2067c0cf07ee333a067d1c91996147c1f18cbb094e0f24593400f98b2113462f83d923be30f41d685530076003c0678ccb19b618541e287f301e61e841118bee81e7147c2ba857318223e2c65d40cf98be154c8ef8c98815f202c1e2400f87b2003c8ef8c4a801f14ac62c844d07b230f401d8c5f0aa614541e287f30ffa1d3440f87710d1a2d4466d89f316f6003c22e800d001603cc07a80cf0bea02bc06e80db227d0376826844e815f00ec0dd80dd015d033e8c783d2801f2d4401d8553078a1fd43a887f30f5e1d34293851f0a2a1b24272800f231e32ec7c58c1100aa461c12090b50b2a44fc2c986610be604ec34180db01ba3c4a007c6c90076154c1e287f3103e1d343fe852d075a207422b800f019e023c254481d903a0f4e1f58cba801f147c22b83d3001e32ec02a8f8b182112a605384a893e710141ec44a98bea111c2e684a8903b14ac293919687a7115c1e9874a8d1b113461e803b18be154c1e2868d18021ff43d6803b10891a3661e803b18be2e3c34647c38ffa1eb4422468d98b230f4295803b18be154c1e287f3103e3e6c62f868921062f741778be08d03147c2ba85730b7730347c58c9e87b331642268c5f0e3a1cac35a83d9194632dc65586870d1a30342dd8575044a1a1c2a883b109c2329c5238b6d0c1e1a02346ccb719561a1c2a883b10a3e14747c58c9f0ae616ec2708ca707763c8c5238c6f16da183c11486818f423ea22ddc51d16890f66395844d0e3a1ad462c8c5f0aa600ec1e287fd0f5a0f642dd8687108a2fd22ddcb830b7516d628f8c151f1632fa1eccc5f07b215d42b98b2a87b3317c677803b0aa60f143f987ff19b620743fa87510ffa1da43a683ad0e561c7435a851f0a3a16ec34686810d1e32346358a470a7a16d41dd8f23079e31f411487a107b230642dbc40b02f209847bc43d9879e147478883d90982103c4f98179081516d65a987af18be14545958cc9044a1e842dc85b50b6e216c3e18f2707de013c5c4859300ea3cc41204c6b8a3a126c60bd1e919c52e0e2a985290aea15cc595803b1f352cae28f8c191f1633222ddc03b0aa60eb428f851d0b76336c1e287f30ffe207459583bb1e4631f411487a1168a2db62078b229657147424d8ce309c22caa523c51f0a3a46aa40ec51f0a3a14ac3078b552356338a2ddc03b0aa60f143fc88630b76126c59845bb8aa6147c28e80ff16da11ca271c51f0aea15cc60b8f8b198511365238c5f176631ac22684e3195e00ec2a9846b19be02441e287f3103e16ec8b38b828b7716ec2358cdf0762207463980f7170531ce40f846b19be116c30e8b8385e631e240ec4570e96207466184a700ae339c2028b82903b147c7c58c1707de01545c145bb84462fe2271c44d08d6479c2708c4a88ab170c2f6444d88d6332c651855300760f143f9881f1fde11348b38c72889b334c2358ccb0076154c1e287f30766147c27284e3164a2c5c49b845508ae033c2268ccf07d632ec2b983d30f421d2c2fa808f0953113c40d85ba889b2c5c28f8b2516a2145425484a7197611341f7881d131a2dec06e879a9fdf029c7f74c6b88d6317c28f843507ee0fec1f18c6b1996333c65d84a7164931ae2358c5923d6338466e8b7f197a) (ReplayFast.packedGroup 6 0x198409d8f129fa7017c02e832281a300440684aaf89822aba77ecefd1e55201e3d888071e213f2601a91c69f8b13047e24fa980ae44fa7cdd099219a0e7a556caad065a2a7a4ddc32913753e660188d1a9e9f00ec2ba8cd89e4f00840614f239e4221aa778c1a306d93bbe16685fe933326641e24cef822e00340594ce7875207bc1b64cdf8e461c6c8be4cd98aa640da3e5c61d0f95334e01c91809997431c8204cc99e9642fa60bc66f182d330e01c9192997f00f487847bd8be61ef265ec553225d32ee3a08fd2995f085c7ec4895a1aa22525ffc57b17fd326601e82369927154c7d24c8d8ab23ba2644c21720052fbe0a68bee990f00cc22b4c85808245ea63ec66f218931e61be90ac98e7141c7cc4887842240121e1c6d9110d09fe1d683c2844f089c13f4c6b856641d2631c48521ad31066208c63124e0dd446e4c6386ee0e0c4664c41923624c41be88ce984b154c4354c1d8aba0f1260ccfed0525305e2a58549029200ac1ef84ba982b19dc82f4c118af615f4399430b8cc20c2a607c2832341302e0d284f2981307e40f881da97ff16f42b1854c97f31cc4394851f029e12ec032c06504112fbe125832084b30ce41a6825897ab0bbc0ee4bc3842a05a24aec211042e08544ae4451819617c42284b8d8c4a196a5bfc09905312d863a186b486a71d1c1a94a3b89aa1e7e32986ba8b6b0d3c0c3452f86520c9c4fb422996c208a48e9852f0b6a2e8c66e84330b1e0f240078ce71476108466745b589c608a42da83c9094e147c59245b58a5e08a48e98b610b1e2e8400783fb021a08140fb818516fe05741e489e68a5f10dc114cb6109c60ebc067858f187a154c2da800f17660aa45968b8d04522e8c5fa8ced19ba31dc11180410c3a1e7c2d585b1164e333a114cb8d0b1e16d45d98b2d001e30f42a984e304522e5c5d08b8b0c3a03dc2538041226108a65c6858f0b6a2ecc59684e3055230f42a980cf084e3fa41d78bdd17e22ffc5f78229094e187407b85b10a5d2ede40f845a971f129c8704b8d978616d62da8b8d187a154c5b08b8f1f2e31da5c7cb8d187a2d842a991bf1f4233725c1c0f101de31d22dacb8d187a138c2a9803f078a1fcc3a680cf0b6a0f6c5bdc00b14cd16d62da852d170516d65c685b5187a154c5bd8089171e47545d64b8f96c2043424e8a7c96f72e345b084e3021a147c5c78bad093a2dec4f24bad8a3e14745cac62308e52e3e5c68c3d0aa647525c6cc050b6a30f45b08553007e0f143fa875118a6057c0678f4f0982147c5428261185d2e0e2718b7b894e312a2dacb6109c60f3c2da4b73807a3bc411b4b6196c20fdc61e487d880a2dc2414c82910f92db65fc81c117c52d86271855316c22ecc01f83c50ffa1eb411b8bda96c3154c7f4849116c200d42028b5e96c3154c06783c50ffa1fd43b487510b2a19ec7b0840502aa44d45af4b5589c246645aa452f8a5e116a5a9c51f0d5e060426e48c3a31e201c3d5468183b2144a2ddc031225516d62c7840a8483147c12044e38a3e31047c58c0488d7147c2dd43d39dde1172103c0f122a503ce1e4849e819f15cc2ba80cf0b6a2eb42908fe907a5033e2b98575019e2cac0798681040e0f4a079c46b0ae615d40678b2b0d0e12fc395858f0e3a1ad407984e3176627dc1a5812b1501138e23585730aea033c5958687097e1cac2c7871d0d6a03cc2b8810d13ee08140fb818506960cdc1f48f5f181d11ae2ba85730e5612fc2c7871d019e1ad48f18b2b07a62e3c103c6870a4214a45c140cf81e615cc2ba85210a5215c428f851d040e2f241dd8f23165a11ac2408623019e1a04239803f01d200741e28a671e4e1fcc0ae8c0f16ee31c43e284e28e5f1d843c0445d807a0452103c45d08a603cc2b985750a4215c410281ff05ea0bc41e980cf021600f4078820721cd138e7ff8b52840f00f41da872f040e05745ca83e9008e303c649822b04c2017c7e4919300562db404c82d488bb15cc2ba85210a52147c340845d09c6125c06780f1007e299c1e287f30ffa207c3c3845b022e1304329865707a62d34886838519263e2c60544e388ba114c25f80f305ea127222ec68101e614845b084e31186148429480f1007e299c1e291e30fe61ff440f878708ba045c327909a96c3147446180f1007e299c1e291e30ffa1e1c08b81b30c9e144a461c2f5176503ce2ba8573171a2f245bd858f11860f4c5d9800f16da2d842da868f0e561c7435e85210a523fa4340842b01e62edc5958b7310e221e440f87ad046e001422e84e10882138a5dbc20503ee12648f189eb21c62a025c6c8c307a62ecc2ba857316f62d842da868f0a4214a459691c9171a2caa461c5750ae62dec5b085b50d1e1cac2c7871d0d7a081428f81f70a3a04340af818711862edc07880ef17923c8c6388f8b180d2ede10281f716c204340c385730aea16d45bd815f0e56163c38e86bd0d1e27ac2908a67171f0f243404b618aea15cc5bd8b61237e2edc5ca8b8f179203c488b83d29793147c6098f8b19792f0e1798bb2971f2e3c5d94bb7971e033c5db852107fe1a048138bb70a4208dc1e94b738a4214a45b94bb7807e0ffc3404b61971e033c5b0803d07a52d865b083d2975b0fdc3404b61971e033c2ba857316f614842b8851f046e1eac3b38bb71f160fcc5b0815b17592ede2ba857316f6)) (q (ReplayFast.packedGroup 6 0x1b5c63940dd8a360372412c0f110493d1e5268f46a4c704ac2514aaf955e270a7f2c5830a993b667268e471ace37642ac8ed91fca08e276cc3c522be00ec6a64ed79c962d6c6ec4d8ba45a1a2c3478e8e9287254445e84c11285357e6af8d8a9d8f3b5c9318ed9054235d26afcec71daa353c1518d5e9dab0abc76a51f1a3e23bca777c6871ddd49967528feb1c0549360b88208a4732a2c54284c1136948d614282b48a133dac2848b0c9f5b017c926483f907e1fda777c55d007e3eb2437c86f246d2a7e91a8b0e94af297c1ba8a0294a32a7c91b45858b0a3bba03ac55500ae01d2527ca5114ae0ca452749ab94a226ac1968a56a45348a42019238a4c73b5c1518ed8945303bc66949bb945226ea437c86f0c09498654f8fb8a4bf29cc532832915152a7e437922e953300ec77f4a15953e28541ba8a98a47f005c91f4cfd853e33f27d6cfad0789344e1528d12a4bb08b415b525b9e1608c270dc55d1c3549668888d28a4af0bfc91582f8a4ab0bfc18782fca4a7157c7485251803a097270cc5590aa63862927c5550ab6158475f47b9853e1ee2926c58504b5492e2ba9014a49300d477f524788f22c324dbc9b70abe15847385245809211fc5864fa99bbe3ea46ee4daf82ba36ba405c6150c7910564058414a48734bc68a82a31a3d490673691111bd148fe013822f026a0bf291eca73141e0dd4535523b8c9e2d82716c5b11c5948e638d8729244937e66d0815b1bf101d601980749d3737040ad8e9aa3ff00fc77f4e2580ae015471251f38c5e47ca7d8c03d1a193b162ad82369c6b15640c647c3806a1f0c61249bb937628ba576ce3515d93a0e6f48e3305463a3271cce2b0546377271acec51c6a0a7c6f547b981261ee2704c95d23fd2bb67148e5f0546376a548ca91137d27163a08fb11f7526ee57683791541269e54889bb1389267e4cf89a69b17362c71c82a11c111a5e39f86970745267e196899e95a3085445e452f8a5e2b4419689cc997b39cc7418e69197a379291bc741074548d658484c113b548ce7349231a2223792917c7410c1148b67248e830d123a1a915c0fd026922ee19683291175474e01c90149453474c5148373142d18163a08604a4531c6c39492278c9e1ada912c64f0d7148464378fb8a3a70dfc1ba8a9aa37b2c3431851578e7e19ec330852f22ad424684889e6a3770cd48c991bca2f70cd48c98151064244bc8dd4cdf9f06474c7ab4a4d876e0ed42054a2394460ddc1c18a2894472bf41ba8a4c89d71b0c0cb84fb09d5269e5118327134d2ba614182b695c717f4571864724212b8e391871b0e02337c3238f4a95a314bc57149d793ae0c9c56849ff93fe0c9c574469b8d36133c8bd5223811209a234bc7ef0d2d488611682b484870164121520f8e461c6c288920ea43f04c40f0521d8262465a90dc5190cbe3c4a90cc273062609b290bc7ef2115485617b82f90c9204d2909c089221948462de85e78bce1532907c5eb0e09483621d87049e6717ac799520b899a3bca8f9c10908e1261e0928f5a92ff049417f497d85c647cc1b6495f92fe257c196832b12f925fe4c38967064e25fa904c5bd0bfd448e8918076a40f140c239849ea40b130456249d581fe126a4cfc9a30652267a4e5c9d50652272a901c31f04c20c8a1cfc73f073d2cee5178aed06fa2c42586c0ff02692b9e5a489f509822cea4eec73f1619273e4e7832913b92b5e5738ad6a193156c8644bef97de427a900c5c505351c2e54a870aa3ff276c1068a2ea3fb08b415c51fb812e025410451f98096030a8fbc5c5052d3db62bd858504e1020e10c812506963db40ee808300fa067c0d0802b045e0bda8fac2e31eae47ce0fc831e9fff0eec7ff51f182a2451419151ef804204d28f6c50309dd47ae02e81529de30bac778503f811240fa8f3c12b03094796095834b0311477e1158268a22f0cdc88b51d583e212e28e9c1ab052d47263c48168a35b07bc1d4503f869604ac81f50718e461c6c83851ab8792128a8cdc5bd0bd946660d182e306d9465e28681e0a32708ac117831ca30f15ec2d4504798f20df40ca9046a30314f42a185fe8d37133c34d517d85d60db28bdca950a99459e0248134a2a710e43814a9587760edc25a4a9195222a528a2c22f077618bc2a6504b8676412c1228846a2630d141d348b9916e22e42a648ff91fa23fc2a6512f85ce0c7a88bc2e71fb53cfe26691168e17052425d469b88c63cfa34bc69b0e161a5a895c4cd08c612d288bc4631de544361a58272a17f022413947d9897642fc25a47958d86065c3788795038d1e663ec8798a1eb08ec13550f181e22dca873c383142d438e0d2850709e9220e4418694a1af054419150cd956a0cac5494807827604f453147d1842625d2332c807208104fe1c686650fa204fa862cc1506ad2b9e196832715cd42fe0a58470a16f091419a826aa15b0b8c7ab909983f20c8a83ac13b061512ce32f84b2829f053c12f50618ae6405282fc70902a5196601991ac879b19641e6504d835e069c2384f0d8066321c02b8f0c8643054419050498f5a3b32820c579233540de0929042955f2abc55a503584220e0c43d483990721f9a802c1972092418203ad0b700e93bde77b8416a007019c12e43cd879a15ba7ffc465005501ae035825a9f371cfc10a8f9a9fdf140c230849a9fb3) (ReplayFast.packedGroup 6 0x24b401480a7004a006406188d9250e340c3c8843d11ea4cb632b8706a0530ed41dd865309351e467fe8779a656083c3bc81c912411de610787910ef240a449a5287a096083c7fe80a7126a248448a851b01960e2c0ca926912ae4cb40e4878f0eb604ec941d309117d3fb63a391308053236401492870a6e15142f68ffd1a06255c490932b06fa396a681c3b907764cc267ecd0319fa33ea014d2870bd600a43a283a903e64a0c7f68702a50700942a287230da20a6416a4feda5363fb417891ac9fdb1d141d481f32536007c012853f25ee3fb28cac3b907764652014c94d076a0ee40148447250617ac4ab52838a6e151494392690bd946b63a291ad1ead00a629b8545076a0ee436f928307720eec99680292663416427781ef265f1c5c1d44029a09600a42a48ffd05da1ce41a282f705f20e940868633041623643cac94712420df43ca532d87720eec898871709de4cae46c84fb128d4ca63a5875f00ed051e0a384b68cd719ac54a532782621282992c2e305f14c8e0fc81f103b94c860d29058a63f3b2c7ca531d843204940ee531b8436077298cc21921014c5e28584a0a62b15a498553138ca21aea20fc62b08e10286050841e8b7f16f42df8732a623188c17e5303a6060ea2987c3dd23e319dc8f8530d8bd2178c2a6530b9e9615342e182d48adf19442b7524f83e61c6c16a4e1988ca1272143c287056d3836394871b0d79192e9278e191c1a153c70546418c82192c2a6433f8e8e0cfa0a5c14b097146263a29188a6130d1c85e53078a5218ea982c55d1f2d3cfe1db83dd1e7e1532981c1f305ad4c065c682f688d30edc1ee814b097211a42a65207a40e128a8eac71923a94bfe2b48b8c836b0afc04c82b681db06d40768116a2c70d6c8b182809f4700fc7d148198b860acc5bf44b18cbe130409e85f10196113c40c84b09e6b3cd408942b1856237ac1558d74a1af19dc86b481d903a309297ec1652269443e02a910e905b20b43d552d589b64b527e5c66d1f953ed67da80e08f2f04ec3cb907486a30d4485e52fb86ea3eea0e4c19506fa0722802c4fb20091b2604886c8a04f00ec2ac90270471406e28f901aa5f310ec15f52f78666097297ac0c1057d4bce31482eca543389c71e835b1c89079656b89fa81cf011495040e181c2079407352f1871a04ec3cd52ef83ea080c0c252ed83f20db2815c73b032e13ec81552eb8196432a93bc74724ed45f636a917ca5d349f478f52e786660e92972c34507494b8e2a9913ea5c31444383433f867e19b435e52dfa3e6423216fc0f705bd168e2aa82328b3b16742d1854ca0bf417c10452dda58e0be2548d1f318c60be24d3c9a71521386e2a98e1a8beb18542fa52db8a7614cc2d452d98a8214e42d4528b845a4a2a96bc66d063d4b560448188a5a700dc0de80b2a5a309a4203826a934f0e644d352cf842a085c4b250f7a4de35040e08d68882b10548af480b8abe43dc40550138aaa321c8099184a043032481052cd83e20eaa0d6c66b096906a60d681a8a59708640c252c9a57a4acc27a4ff18de23fc41cf47ef835e1b6c1b646938fde1a4a963c5390a96196a962c5650cb54ace1dc856925654b0e94986230c3e080c25c41a9835200aa960c34f03114afe1a786b8a3db106c8f64fdd835e3f7295ec6d30dae153295dc7ad04714ae600b8027026947be00991eea56f15f4337854ca553146c28b92a890234a8c0df8811108213fa95ac7ad106d4ace2e0854c815f00ec05792a28b7320c443944198a36145c04985b908314ac628d8517163d20f6952883d09f94abe3d69126a55b007409a52ab8a36146458e52a990061d3440787f30826000c1e252a38a36145c95152a783ae410a27ec5170dce13f2952c51b0a2e16c4208510b8a36146488552a38122104a41ec7ff10794a8607f802aa53f015c1eb42df8c3a0b7a94ec51124f54a6e3a283a6a27716c420b50638aea01543f9913b0f5e418a764cec904bd4a6633984baa52b4a5416950dd8abe4372315c62b0c4e1cca94bc66f0e6618ac25e529581aa0a62949c6210c3e1cca90bc2170e7e485c1d1504f841e413a333c11d025a3e321d0c21706e60e822f3c6690cce15322f0c5e10bcd4a462d3834d04e54a3e3a383491e5918262f88608a15f085c8574f9f842e032c3a085f11f3d1a6632f84c10d3142be85780e4896704f426084b28f1b1e3491b46ff8b36168436645018e861bfa03dc66b097501e603d800100f10f1e1e3883f0a01161e2c38732a51b431c0158f8d00be0b5a945c22b05b14a2610b9260a50f0ee41da8446972b128c5ca849ca50b085c1d050fb8a360e3c2fc90fb05914a0e2f684468eef21fc3bb514f8ad2453c2f652818be6212293fc2ff05ee1894176527d8a6214ec2f6527b8bd61c1a93cc5bf0bd949de1a483a6a4eb142c3835273818207827e5c34f1f9549c61b9901c823308a462f4113823200140894a0586ee2812937c1bf038636a27f2c3b71fc92cee5038a7706fa29a2511ca2316753eb61668faca4db2d0c5a584fb149149ae54684fb141d38ce1508e329df7155c77d45858b8a161270cc5611c3149160eb92449c6b173471a49dd8e7a2772934c745226144be338912ea0eb0cac83a512b8cde44aa933c0351839445e33891169de31b5477843218cee0c82035c58b00d531f60a58c7c98e7)))) (q (q (q (ReplayFast.packedGroup 6 0xdaa0d7c1af06e11a56117822d1f0500a6390871900520db20b4c66102761e2c3e7887f02d241d434a810d2149219e2c082651ebd20a600c84d50c9a1c8437f8b608d330db41b485c716a112ce34c88290965212e34f86a70e651f4e2ba85550b291f362b085531bd11e36394871b0d691e26334858c873b1cec8d7839c8ef343dc6b843b78422083c4c24371845e08b436d8370876b056c0af8d2a84ef1d048d8401f842a1e345e14019803e006426a893a803f1de400f8277076e392413383b48ef3006400f8277076e39241a78f688d233f540fd88888a6f10ec0ec43b791e200641db84db0a6d0ede1db88be8c331d0c91343b78032055430c8f690b4e10141dac0190cf6007c1da83b7197918661928019003e09dc30c866b8b4e09ca30cc01909aa239a2a4c83b1fc21862287c7d30f4914163918702899f0e240cb9170895b10e438043bb806a1a421dcc7210e050c2e196816b842a48da00cc93b0032254a0a3c50b0bd64cb200cc3b9003225140a388bf076e0eec8468915065604ec2828947003e22b4109830b0f1205ac03784cd04ed0c2e456866b0a2e12b43e6875b099e0c2c0ce82db20de24821dcc3b909ae00641da83bb0a1621b21dcc3b9117d133e46c84ad115a065c335875a8773133c00c850f0f161fa41dc8edb0e7e0cb41d1450f803204f476d8657003e0ed41dd832d1786043498b45058a0a4652267c0190a1e0ed41dd8657264d0ee61068213114100967138dd90542359a00cc01f12ae152446c83b910ce0e1400f8867053a23640128019115a030c0568d868773135c1dc4147899e051a2a4c3b90a1a135c3bc43b98772236428683b911b204c44a688f512ae254c39b84ad117e007c1da83bb0ef24c8425084cd128e18cc4a288ff0d86197c425887f0a921a5247fc5190a2e25021dcc957117e254c456866b077223d44a64795865a40d21dcc737041a2f5425683b707720eec3ca89470a064164277818f03f21c8436084bd243625123cac737041a2f5425683b70776145c361819703da3f6442689150cbe24fa335c0cb126917e61be8f848a930c941968f5112590aee2fc8960803f12fc1dd801f076a24ec24d82bb0cae255a15dc01f07760ed425f8549028e0edc25b8a95117e19ac4a9893b09361274179810d0c660ee439084ef03f21b7c39b877905762364106836d0f2915262a4893b003e12fc1da83bb10db04ac24e48478be249822a4c945003e12fc2a490291275152645f84c112a515166ec91111c8d007e21d801e8a7f18743e4453781122932274c4070d750e7e1aa92d4803f25341cf84bf076a0edc205843900de22b449a801f1a06255a00fc9070196083c274801f1f6e221a274c20f019623d42a485370a8a14fc487905101ca23fc3b98f1b1f9e0b1a256c389071e211a1cfc39f0872152429b80250a8a14fc15f88ff052e3b1a255c7410c150e7e1cf88ad003e1d041c4893511ea163c28c84bf07720eec10b91b30196182c7cf8325080e21b44328165103622fc2288fc11e7212ac2568ee50eb61b0427484f7128d23d62f889348f9715543e5439f928a241c1db84bf152a1ca41dc83bb096e08040fc872109ee402432e81470cd6340c45f88f512a608341c6832b128e24d44a689570a2e065c2f886c31fb2212406987e5073e243a494c12b068e0bda483c8d90a1a24ea1cfc01f206a0e7c1bf8375120e3f544945009876e0eec8468914838f08440cb81c69fbb1b0c39d86f0828f0edc1dd81469f5f41dc63c4f8f82be299a717cde51c5e0a846b74f23808215847c790829da319b418e47c981ee0d6c17087c91e7539ce8e683be989b068c1b448b19f5e18ea22fc5190a2e117a454c223007202448044867a4620ed473444e785c60c7418d872125d909de4a6827709ce211e00f890e89cf0edc47883b50816169c4a988ad04ee0edc47883b50816163c49a84e7065246ca348cf2300ed139e49a890f122a46cc1228325065a211c76888be84ef0edc4788e731a56015c1da8e690816169c47a858f0be6182c433887f04ee22c489f88a90aba1a4213bc58f0be6182c4328f1b077239dc1dd8e7f18a231342a485370a8a14fc7988953209623fc13b89211fba251c2738ee50cba197c54a8944a0970ed4734829d246122a632e865f152a22a2799c7210e2e1ae2448c743244915e62709108848715e4121478f8e421c0215dd32b12ad007e496801f0576236218ac747074d0aee7a8834511e1072618a825c803f24b400f8edb0392245482588f083934a0c7998ffd115a255c49084f9126a0df40ca813b071a083c28d80cb25e21d6c0f688910f1e1f740e48ff9014e09d415d85cd21861ce44a64a4d8b4e2932799c5490a6e151429f88ff115a02b40d980250032030c29b85450bda25346ba85d512ad3b6e496926911e1340e285893a97ab0edc1dd813b027a245449fd08d128900a60f783aa803f22b4496801f005123d64a9873d12991de61da83bb0262127216cc21b21410b4e76782d8803f1e4410d801f0a7e0b4c973825c85a7086c1d28779004a3b6c0fd821b0a8a3e545ea871b1d960a64169479184364b923bcc21b074a0d140608f950e36086c1d2801f0a7e3b3c47a4029925a009400c8029014e030c7fe88d9250e340c3c88779127e007c29f87451e664a6c1d4872303e623d697b82d68f23) (ReplayFast.packedGroup 6 0x49c169838f045e08ac11688a5120223ec06485f3042e1d047dc8e291c4230cc3f2835d06be1d6c4ab8849026e254c47b41af824e008c169822d2039049e011822f045a03347c182d3114e0c2447c8923024e246c6ed8aed120e38a410b85cd088610c413d8279108e394420a8e54831f357414f8d4a8047005c0668fab0045049e0668fab002d009e09392728047252c011892b019a08bc1168f8305a608ac476919d04da06bc192834d066a01bc47a92370fd21fb43e7877b1226009c48f88ab117a41b41ad9074804f0b4c41d88ae8047005c11780cd0b1e008c32782fd05f204c40928325069a23d449e88e5031e0b4a011c58f05a608bc96c81af11ea008c17c83251256063c1178017045a03347c1929d125d008e49580cd0cae18cc96c81af11ea163c01392d9035e163c4a18022835f005c1178125118d008e16988f5165e008c0c7c5f304ed009e4a88697065a22f2011c8bb038a245a00bc017019a17ac92e801791fa009c0118017121e0a7c15280c31a95009e0668023002e063c0d787451f260c2406188c9019a009c11680171c5235740e181bd1c6236942858134835f063c117822d019a3e0c18488fb127e38a20c7c18f053a08bc11680cd1f06008c00b80c30aee35720c7c29d0046005c06188d706f2241a066c18f087a2f54066418f831e241c066418f831e033414e831d045e08b41c0838512763134467418f91660334169831d126208b40c79271124d063e18e8931042e0b4c06480cd053a0e3c1178023045608b400b81af06d20cec0d18949031e246406188dd0a2e0dfc0568d5b1af20c0c182916f0735071619383291181037e1b0827d06c5033618e822f045a228c0e28905019a23a41c1836903462322066c1e9038a241445182c50a9614e42a38541019a0d2c45c40cd866a23dc6ed88ad069a240c192873b113e0b4c110822b042a21ec3f487eb10fe21a40668f9b04da08fc2c7909d0c2e157c48082330be618143d185cf0f4103360378325042a21ec3f6877b0fd21e2c6ed88ad069a240c44f82d3045e088447b813b1f36059c11e810d01de430401e82fd0f461eac31987c50e961e14452861b019a045c06f926f073907a645181c5120a1cec16282d3071e08bc115919d0b1e07a445b821505763b4447b8901064e17cc91b8e4510de387c6168e3d0fca1b8c1838848857707140f488b7120a228c1178903065a391417b82f907064b1c09888c883d30b141159222838b228c16281c5233a08ac2038268838b0c941169221063a0b4c1c7822f066a0d2c1a681c503d21cec1c18ad111e2310445a88db119606bc1b583690276198446a86c1031e145c15d88d083d3029c16988c512b6085439f88b307461fb43bd8c88838b255411682b70b9a1cec568887b0fce237c43a86ef0de60714568887b0fca1f5c169838f045e18cc37082fd119a145c46981e9033a23c41b188b511b6232c09d8f9b05861d6a469c8d911ad233656881c5119a23c446548cd919a23c446d48cd90f61fa43c5822f0c660bf408684f9045a0adc91088f1116a242c46a813b178612fc26088d308c2110c24d41e9919a04c448e41c58e7608b415b85cd2442029c169838f045e084481a87ed0fca1f9c3c9887511be1bbc31982fd021a07140f4818f032a0da448889250cc24a0449148df845e08b436086c506d6247a463c34b05ed228e18e88fb061308b452642c5863a239446382d3071e08bc115822d11e6238c46f873b114638846198e291c7e032410b8921058a0d743f687e503da433c09b83090cba0c8c47048f595a224aa474c94111f5237e479837711c5231e479822f045a0da40d1831d11be23941c188c691bf0c7446f822f045a0da40d181af11ca23a4463873b042223fa19dc22f045608b41b583690e42426218ec22d149a0cec11782f905ee32f49638131063a14e40118547045a005c2f680c311fa23d46af433b868a23b218ec8ed11660c7448c8fed12b224a449a431d845e08ac19d831c926b23141098fed12b60b4c064822f045a0cac49a8927068a4a8249ac73d05a617cc1c7822f045a06bc1b5836912921b040c785171fb115de46680ad114d09f613e857692174b1c91f48f5845e08b41c2837b123e313446b42d392160b4c54a892a85a70b4c4858933045a23d486388ab0bde252c10b92eb1daa498247ac2d3126623f44558217129617c49759261014e23d2169c90b126a247c5b0892b06e60ddc1ba88fd12aa0b4c46b4cbda51e32f2494c22f068e400449492dc997b08bc1a4835305ee0be432992b8928708bc11590d7197a0cdc19c8942997b08bc11590d71efe3b444a14bd5845a2bb25b0c90b152b08ac11690c705a21c6c8124a4d856e10f49104961907e0efa169c22b045a144490780c105a5255e1af8305060e3c4a4a9c65d0645253606590ae928f029c7eb49458be229424a0c37711f124fe49f88c906ea23e249fc37306fe233249dc8fb12620dec48d492f920224bc1b98922926b08bc116836906d607ec391928a925b085c423492186ee4a1248ac50d026246aa487c22d120e10f45764907845a41e247fc22d056e0ad42e680a7200923d62e691fc91e3030491048e789f63f7246cc22f045a313245fc0c1057922b61178e3e863b0c7418d88a18e324b32444c7390baa1bba436c12b05f50dc61b481ef265e)) (q (ReplayFast.packedGroup 6 0x5ec1e484f90a3a1d745ca80e912263fac5d5815f007e460a3d8c17b0792241c5fa475d98a6101c3d88809000a291c3078b2d122610f43ae8b8919ee059401a8f2b1e4244d23d8c809000a291c3078b2d12261ec4203827b00761ff43b492fd17121a2c77f480982f60f2461e47b197521d76345855d116108d60b291b8800b05ec1e4800517ea32ac8af87fd0f5a1d748e28c230f622c9c11a8ba28f63471461185c122d233b23aec17b09f2126c24e82f3118900160bd84f90792127424d87f1040a1cac423817b09f20f2424e849b122600143ae82f310ce1ec45f88be717ba2d7c5c7803523811ec63d88feb194d1ec63d88c6f16e22e3c0b28057006644e441347b18082457c3f987fd103e1da45c792fd16d51d760bd83c918262f4c60682f322be301c3f9881f171d00160bd84f90792126c24e83cf05e60014788875d11f6232c653830304861ec43fd915f17e11d760bd84f90792127424d82f3195631dc181875d077e1fcc3d782428ebb05ec1e48cab0ac22fd2002c17b09f2126c24e874d0fe60014655915f17e900163a687f3100a208c17983cf0eba232c6378c75077e0f04292800508b51d76404875d0606090a489c7f1185d24462bf83e0921f129c47d912521c1242e5fa817b0932241e7f58caa920b1594356890184c63dea154cc5f019e15543e9885710aa1fec42f915f1922240465a88d30551240615686ed1dd2221447447f18fe2317c0bd83c911ba0bd41788bb3120a23fc23b8900920b13e45f38bdd16da154c1df803f1e29240e01f8f34920305ec1e48901170615547f48b73038232423f8c4030fe124060bd83c909f22eac5f38bf116da03c447ec03f23491fc60bd83c909f2147c28e88fd172a03a44808bab17ce00fc3f887fd0f0e2db408b490191fa23fe28f817b079213e428e8b95004203a424e91bf11ba1c940ff865706da30f48af804122221ff414e878711fe045c5dd82ad053e2f3c2268bae91ff444461a8379070a2bf247ec2f511b923ee2538f1091f300e486e48dd9116237247bc55f1fd123d623c82ef0c6123764db88dc91e7157c8ee48f1824200aa474cca3238a308246fc6150c2e237c5f848e787da2faa186c17b09f20c32472c51f0a3a31ec8d18ce091c70ab411987a90f4e218c42f863d0a563b8246fd1bf17b923765ed8fe9187923264648c2891b30f2465b488b879205ea382c4d509ae0d5a0bdc8dd11b205ec5a9870511bd05ee46e88d90e0a046411d8a7d111605ec4458a7d01123dba445c8d911ba222c28f864f09b9237646e870511b2237e08c8a7d047609b246ec8dd14fa314c28f808900d11c1638e8a7d11b21594445893909f21c9446f87050bbe23862cf830491bf2364323888a91bb2364327888a91b7317c08c906318491f2630e87c89117222c59948d989f21c9438e888b0e062cca445c88b147a147427d8b2891af014c99448d5819617c42ea8f0691a700f480a48d1840a07dc3558f610812060a467c07f0055233635c8068919731d42538c70911707fc27c81f703be030428e888b1556232c21391e91929232e465888b166613e40fb81ff03ba1c941c0837b119a13844678af3238a41fa466c7250e3a07fc28e8b0b15f63cb4177836c9117232c27c81f703fe07748d381df0182325c4668427087a222c3768b32919b1c7428e8ab1168e0e043758b0b119a338a467c1ff09f207dc0ef80c11556077438e8c950dd60e0466d8b03119b0bd479648cb89f207dc0ff81df0e4a1c7421e87048f930a7c3e448c9a346312a463c20503ee1aac3568186918b2fd46558c7719ba3c8c66748c18382325a45ec7670b0d138e02a805709c522ee30a8617194e22e68df8c6e916f467c4d08377134500a6199802912fa0c7c38b92cc916b177c2f2854a9167004c00d809f011605fc92648af808640c2456c12b258122ae32886430609229e2858068914b185c2ab86e90b6618f443887b50f8a458a451c55d0dce4734795489f8792111a44bc141030921fe2b185ec80d34244598406580d2019243dc5a10b360c122e4c0ad1fad076e2bb81da8147028c2e48296804746641718143004521be10c8f7103b1211e179831e8f670cdc81645e18bc20a2c8bf83048dff41347ab46f3832e3e0441c90348b33000400581148a8315042c0857f00da00aa240c62309023d522cbc5990a42165a2c3c03122c9160e2c185868ddf0224948401980324c2a371c0192629190600c86408dc3006498645e180321782366c01920b51a5e00c8ae281cf0064073459d80321672333c0192591186e00c92bc8c0b006495b41a9803206a22f3c019251915de00c90228a9b006437f454b8032179a2a3c0190ccd14e600c8fde8a1300648dd44ab803245ea23fc01917dd020e00c8082886300645ff44158032332a1cec01919910e6e00c909e86bf00647a5435d80323c9219dc019112d0c7600c8f2886130064366430780321eca0a1c0190285050600c8140829300640a4402b803200aa182c0190a990b16117822b06723b42161c73b12410aee1c188e684fb17cc255427b80760f0213cc383205508fe28f92c2847b158470d42218aaa32620f4c217246d071600c82c105a63e320d7c38d1fb104fe23f8508826f0c946c541278732267a066c519027d008e3908322802f005c0668fab045a293401188ad035e) (ReplayFast.packedGroup 6 0x11aa0bdc0b1064a001462c820503ee2d7c0dd818b17ea05940bd8bab0482125c4f3424182f62eac0dd8b5f17ea02c4192820503ee062c0028c590e3a147c39586b9180201a446f868b092a49245f3417b83762d7c5fa800518b20434120817b0a5a46fc4888c0082f72d7c05881bb17ea05941208be7006204345f8882301e23e843ae877f0a4a05ec5db424196be00c40dd8bf501620594192820503ee062c4668bf1040e1e043b08831221e11720ddcb5f016209040dd815b07ee19ec5f382e118be1aac600825991be47fa0ddc2410cf62d7c5d581bb18be1aac1fe8c0117ce237c924424191fe2d7c0588325000a3164102851f03ee06ec0c18bab09ba056c24382e083772d7c05880cf0b1e001462c810d001e2e2c2208be7103a236c3448c00816302c45ed41158dfa1a02058c24116ce02c4201825881632d9c0198241185e001462c80b1022a317c5d980cf02fa0c348ed41158d660ff40dd8bbe8163239c1208c2f16ce23ec0028c591132001462c868d0066001462c851f04720abc3d587850ede02c40d9850d01660034088815509ba19ec3598c5f019e4052058c00518b210cc11c87ab0ede1e142ad82af0066001462c851d08f61b7c2898475194e0ecc078848d194622a4058807102291236002842318b111ee11c87a710be156c4138fbf184216c48e28ca2861b19ec80a42e1800a31645f385531f422fc429691bf18024c145ee41bb800a06ec62c42598f86317a120cc5316ce30bc12082590a3e01a41a58a7c84b330bc12c84ad05c20bd463442e184820b840028c590e4a147c0ff830d13e205745d58bd10cae0bc42498b4117760db45df84b315f10c360028c5908f6211c4648c0117562f9c29682f102ba0c3223dc00518b211ec2498ce318022f4407884a70066057424644ad985e09640028c59095a1304342888b08f6124c6718c0117a203c42538033091b045459587810ec21232445cc2f04b212b42608685000a316442388c918022eac5f3852d05e20c365c18bf102f6208c533877f0aa61d341868c5e8d0b001462c83d905ea125467184a7111512b6170800518b21c9428f81ff13de057434282ef05ea12540988c9b06da300465b8a45095a2bda342c00518b21c9428f81ff17562f4432b82f109262cfc5dd836d177e2bdc259c37b222112b61bc911085c308140fb91e684b318cc617800518b21c9438e851d118a0964092812b095a144a12ccc2f118a0bbc08682590482001462c851f00d21254098891712262f745f38be301ee00d49338eff0aba1fcc3fc86870d0a1f1440f886305c22e3c87091790966269248bc8c50a3e0904034800518b21254464cfeb1879231646486330482081428f81f7030a2312488cbdd17562f9c0ae930491930904464800518b20f6428f820503ee0614034847b122205745d9491197664c1461e48c9a37e30a2187c5350b510966120800518b2081428f81f70a3a149430788df0c2e185448b8185123201a40ae890b04b211cc23d80e914ce22ea12cc917123205740198c7518262f2418782592242317a12cc71d03ee098c1d4835684831c9438e81ff0e560ce41a688c90c66244435a85250c1e237c30b86150b36245c48c815d1216246c63a8c13045e462c12c887b003a0904176491b8a3e14748df847324a2301a48cc51f0a3a27ca48bc00518b20f641778c74919319ec38e872b122e2ecc17a88c90d69245e1a6834f0cf6057448b86ad119330041fc88c8922f1c7439586b50ca626ca488c67b0e3a1cac31986b507f22442489c00518b22fc41ec8baa922318cc9248be7119300cc46448cb80664052464c51f0a3a31a446586170c2a2322466c00518b21c7428f872b0a5a11ec466490b806642e23f8cc5f02321fc489348ff8806317a410c82110e523ee002843918b1239e002843b18b1237607788fc91a33dec19148cb987a3bfc63448c581e601a245cc00508663162445ccb7171242d4595487d879201a23f8cf0b091b00cc601445d82f61312186c8fb11cd0aa601082988487001462c848911a10906148836e82f72fc42538240800b090c0bd88dd0932001462f87f105522f845ad8c808553001446e8119048605ec248849918be242c34782a917b50bee35f825c8487090c18691bf0fe20bea121c45d000a2ecc489815b18be033c0bd888b091a090c195887d07e622e4460c8d317cd22e60028c5f0aa6324c7f487f5225a2faa43ec00518be2dc45ad8b5e848705ec445848d000a244c62f845d1766056c1218c9310f9090e00281190fe61ebc121840507d62dda445c913176611740af88ff17e9117622e8bb3111605ec28e8657025604c48dc445d800a222c62f8bdb0aaa326487487ab01d21e145d6845c9117001462f8bdb0aaa05ec27c888b1182043465f84a11fd222e2460cbb3000a317c5ed891311161cac3f8871d0d6e15540bd8fe9196e1a2409589f691631ffc40f8b54908f211c01f803516b1211e5df803116e100162018004904f0a8c442445d88ba044c07888c090472fc48a38baa9013070447e400587da00123d8c13120851d760b290b4800b00140bd83c9193e3fac5f545bb8a3e2442002c91302f60f243f884f9040a147c0fb872b0a3a00148df831f0eba061c5ca80e90f6220245df8c6f02be27341818c0d10ce2dc45f3845d0e5e16ea404c7b10a3e))) (q (q (ReplayFast.packedGroup 6 0x27822fdc5fb06be3bc414c48a9813a03620ecc21903b1229e0b781770229226e1d283a703e64042036c3ed00d922664398ea28d33211c39086188527026434c8292912b025c061489195b20cac4f0458983f607cc2a381d8839316240e4488b840a17b2439c16502b6372a425c23b0e4e0b8418c841f0609211e32788378e861c0241ac01d0bcd20c60fd81f303b9209e39087170d6d1e0601a8553184a15cc5ce881d0e7a1e02411c1d5039e0452410c4cd20b91fc63f8838106fe290a3f8cb07070a28b23ccc64905fd08162a582048f2b15548a692af10b11e062a989988eff05fc0b883d08ecb41cc225c09d08951d8619a91188ebb03f401547338dce1bb473043d387a64302384c7090f551cae0d484f28e4b0294015471d8c3613ba384c0370f0a1dbc67741e595ae273c0f242a39bce38c41518e888de7157c64c46b3a12a393234ec149096d181630284b48d1b20cc26146858b623bda340c6eb0386284a33fc03d228518ae30d84f48c5316c41d885570c2a3c0c2eb411781e206fc01b88b10efe045a2dfc70d234516ee12c802a835706ac0d3802a8b730e540a281148b6f46848f94583823604a40e2452d8c0a1c2a28fc337130d00a617180288a3b11848f6428f851e06ac7fd82d48a2b019c031811489c7017402d8228898f15847cb44b383960452256c4d50945129e32486e2892b027c08a448d84363e7223fc33508fd121e166920088f70fbc20284ba88eb11d423d816502ba366223dcd1702be342223acdf91a3901962ad8232800b0014032446b800a22ba22ec0050b05112e00288b288930014425441f800a16fa207c005083d1026002931887eb001482f43db800a4bca1ecc005252d0f4600291fa87670014315435d800a4a4a18ec0051d910c360028ef4860f001460842e1800a18a2132c005210109660029086848700141ae4241800a4062114c005113508260028f5c840f001444a4205800a0c720ffc0050d3907de002830682f700143844119800a1cca08ac005041103d610c8c09030d033e2a586b88163001411586f50df2177c7ae830480b31544410863a801f3d5c32d4005800a02c408c840718be03d45fa40058162101c0028c590876045406784a7000a316402c8bb3001e0f645d0405980b2045406784a703ee317c64987f910c605ec0ff8c010d0e09620ffc05919261ff43d6823918d2016408a8c930ff2218c06784a7000a316488e843911c907de62f800518b214b407a8bf082f7001462c8ba10a5a46fc5d4911d172d045608a80b107de317c5f580f596b60162067c0f5019e1234623415980be09947e340f58a3e2c72067c00518b2147c225844902f6033c03488a70a1a0014102851f0a2a1cac28e8b3d13de2ce459f8a450d861cdc0cb820d035e2b7c07a831f064a0ccc58483890f2a0e0c7f887e50cfe212207ac20d0a3e147459c8197000a145416d82e315ee0e2c8238c7902b21e62067c15500b20f3c25f83bd0162101c62f80cf0aa60efc3f987fd0ff21d343c388331e220f6c2638229180a166407a86870b6e2f420bdc4bf0a3e2c94058871d0e56194c0bd4059917201646558119880a02c202cc059196e22ec05881ff02aa01fc08c8c9f0b76317c2a886870c7616e4265411983fe055402c84bf196e22ec38e872b040e132c41b88310f0e21cc31c92bf02aa046425f8005040a147c0fb851d167a2d1409584a7177e061c192834702261bcc587420780b232dc0588687080e317a0ffc059097e1c7428f872b03fe2c744f184c116461ad42d38a7a83ff016425f8cb7117602c40028c590e3a1cac28e840707de317c35a8c9f0aa21a1c4a781ff168a103c2118ca283ff0ebc31d887110ee1e8441a83d1098505ee20386b48233016425f8cb70e3a1cac08a8c5f0d6a1a1c5984059800a316445c805908762e6a02cc0b1080e317c0028c590a5a22e46538059092e2efc0788be70aaa330c648405980b2003c08ac4070161016645c80591956001462c852d194e02c428f810d02f60fd464f84a7022a1ab44638c8102be279208ac8b9000a316408680a703ee07fc28e8119022a32d20bdc8b9195602c428f817b00d206ee0448a7c82f722e462f80cf0cf6230208cc8b900b232ac0028c590a5a329c07891e319a62f9a02cc8b9023205ec007803700b10466048808f11d101660028c590a5a22e465380f101620fcc64f817b0232016462f822507661d2c3d1822117cd05ee20480b196ce09040dd80b102f6001462c8feb0486122c2438bbf196e056c103424382f63fac0dd8033000a316428e88b9196e157c11b87ab0ede10ec21c8423173632d465182af08f6024427280b2848305ec0028c5904823fac2198caa84831cac05883250e3a06ec35c820503ee062c0bd851f02ca01a47f588d9040f05ec27190ba837705ec0dd88b9120e001462c843b0162081c45c810d0806236c0078b9a840f001462c843302f63fac0dd817b01620c946558bbf0486056c3f841bb800a316429680b102f600cc120820709263fac0dd4207848212fc0bd80b1064a08140fb818b000a316429680330a3e07fc395851d00d222442898feb220206ee65381bb177e1d943c18206848312fc0bd80b1064a08140fb818b0066001462c851f0e56147424b80691122144c0eb8feb11722e6c0dd8c910556496a0ddd10f25fa) (ReplayFast.packedGroup 6 0x35bc73b8dad1d02045c73f4ba986be0b5a5d0cba11ad600dc6d54ba1a2222e6a016cb09053a094c199891d1ef2017c43390d31ebe022c7fe853d005a011c1768709a48210e43844b0984a6004c5cb8333123a005c839844d17422ea42f28745161246b498182eb06bd2ea6009844d091a11542b48439080a46ac5d1c77914792e8602282ef0bce1c6c3918ce6973b35cc6f482ab1cb92e6e01d8d4a972f0ad45c7c18f14a92c263a28013040e2c243a2891d07223de48698fad040e3ff41ed86f505f92e2e6ed8b899fd639423e5cd6b1bba00e43e54b83a4821c265c191110aaa35ac6d58e6b037e1c225c1cd4b1b2e37746f381bf16c120d641a913c96ef435c26e4253880a094a5acc4f5172919de4d5854484a710d44a1867704a62204497c9590a89094e49783950026005c7bc925516b20bdc2b480b105c60c643a4841f060a17b4129913c96e3391c4f9cfeb1bb124be19092388cef101c33b491d802a3d8a33bc3570cee005c48e892f0ad20bc415a85c30ce23f4c14e8b70925f005c33b85e306ae17a4338891d053a004c4978b7724aa0b8c173913d060a17f41f7858c923b19dc1ab891d05e20ad42f580170ad2170c3388fd305ea27cc14e808b002a2e0c034921d162a10e42128b950e1a288a5c1cc151de63cfc87f491d8cee178c2f4801706ae19c449789f324aa0bf45b382e7123a01a25bbc0170ce23f4c5b8c08b008e48ca33bc67714aa2bde6f28d6f055639624a1cde51ade39641559232923b0bf417292068cef0d5c4a183950cee177c48e85e5125e2bdc37c86f50cae191c08c80691fca305257bc35716e249540c78b67155d19de1ab83950e922bdc2b485ed08aa107c0c78677155d2bde1ab89f316e2063c555891515ee2c525b8c01306ae0e543b2844d05c60bf4022892f01161ca483449f387d227ca497cf79125d1f2e6ee8e410f96399a4fbc9f71cc639b46b5857323a527de4fb9110925f004c022808b0a720bbc7e944e38036138a058c5e5016117261bf85c8899f08442674019802e0062371c0170dc51b3686386cc8d2f005c34b44ab8cee12aa1cec01707390cee00b833a8daf1cf4497451d8dae1472147c0d5051d147e0a2851e96db021c0408b6b802e00aa104c23b0411133e28b84ce8f2f0e343cb4b67a61e30521cdd19307351c265b08ddd1ad61c247664b61a22223f40778dd693ef3fac4fb4b5f9c5e48ca0e7c1d5039e11aa5acc2e705ed2d5673591111bcd004e0098f00930f261c72c4b5381b204525a3cddd1cde0abc6b54b419b2e36c41578d40919b2c4c145914484572334115831a93672a04538832d13652cf65398a8b065a26d229cd1930a71274e196832913a522c66fd8feb1d3914be29788b096770c9c56d4a6f851a0ae2320c6410d7129b691c8a7d0e1612e41ef8ffe940f041408a4a05940e2812534ca6914be0ca45364a0796760e0c1ba8a6e940b284c5028a0696732ccc57983771605040e08a810323d5247e48f82fc965b0d9c17e4b2b829212e2593c09f05352c9624e825917292c8e4e18ab5065a2a82474c8e902312bde57b8aa0963b380c8888ea4962b376c8888e50933b26744df4b098da2113257dc21107452a5e1be8a96953b0dd454e4af9824a4b02367c6cf02312bde8738ab6938f0474096802a933b271c1c1899c95e30d5c60a8aae95c704a408d802a84131c9c1044adf802e077c0f080450aed2b660d484f085430a846904ad79aaa0a946ea429f85560a7c6b14ad583f202940a14a478d42291a568c5690cb52a5671b8d8905423812526ca4d1ac20a7c6a94a4d854a0aac6e940d381a643ea523c41f115523fe17188fe948b0d7432d4a3387b24a641824a2b807e34fa473d12b060a19cc4734a25847a39ca4fbcd6b1bba0a8471549f3982a21f24f8c5310a7a196a4a5c94b1d0127be1ef802a93cb0504015817b030d26662e3829486f70de44cc8a2506f628ca4e7c5c7023127367228dd9055a39324d0cb9118c20abc5ec499f9c7239ba4ccc373070228aa4c9c8b713510de61bf838506f22bc24c3ce85055a3792469c57511a5256e1ae82e105f9063e83c818f05560a946e8462d8c5a0be24a9c29d21f2254a4acce451ace0aac6ec42b18562376c6b482af1cbd255e6f28feb1cd125567f58e4692a7306c83e8b9092a300fc6cb494f8ab6494a4a5cdaf1a592526109896c919b19c418f48c9919a23222eec2010bba0b5a4a0c3ed097524fe201818891bf0d7446f431d863a09a2234cc1708d231f249ec6d90daa21ea49dc3071e3124e64e49205159524d653586c5151924c60958a7c925f1cdc5a5492b8aba158471a8e1c863b160418e49298e521c6c35c492782421272492c6d50db21672491c57f2531248620f85ec923f2c4c250491d8bca177c338491b899a128a48cc2090639245e19a827292270ce445586b6906b006c41a49118132419a483c8ab0f1923fe19b8fda91f7087c1ab8313022920d6008883491d3406c33983049123224458a48e787ba1632458cad511622c3a472c0bd009918c6318825908c6054a46fc3b30941236e36c830491b3135435d487390e6343c0af8d3a919b360467c815f1a0d23266c08d008ce319d43388304918f264c4b248c58c3623060d484f49117179444548bb8b860c1245cc405235522ce04f844c91630cac4ed48af870a)) (q (ReplayFast.packedGroup 6 0x21cc53288f91a79081669a815d1b7237f47f58e9f0ace0f9c241860482c713a42cd85a10b1e262c4da816502c62a244768a7b12ea3e7c3038a73151a0e443a382048c0f2a2453d8edf0efa181a4c5c4e907f22dc2102d2290c9e153410285df0e0123c609988f092c715d440e43ab9e3e0eac48ec1f11ee923e62428ef28c0f175430348dd80f63a9c5c181bf1b09234e51e8b0306ea2bca1d1d237074627745a446b58c9e1ad442348098ef63b7a103c543040d12064048481160e0df4575480989020e0c1ba8af48f97262c4b184c1131d19fe57f8b050982279a132ca17032a2a6a0eac68711a5073e2f985f1143506a674a8eb71d6614fc71d408b8e722cca03dc07b1b1e07046a2407b838606f46e140619a9e37bc6cd8e0111ba381202ec069246500b60d484f68047101c202802311f2017414e802d07f610ec21e867f005a10ec1fd802314fa194c251405d80460184202805c80c3004c016928f20cd0176016804301160184011805d00f6004c833891d039e07440ea82651e8610dc2138fc3172a29f2271c987246509960118013005a419c114832500de2cb2114c6531229073e01680430116016c27180610046017403d801320ce24741328c1904522e6c0e742298452447c53e4229805a010c045805d00b6004c833826509c63064030802300f624740e7c1150452073c0d28437087a2eaa271c02d008629d2011c3fb0045045e8888daa820304045034023805a010c04580230722045c271829d00ba004c00b8405087610f433f83a70e3229b4919467f85de0bd458a864b0eca19fc7388ddd0dd2238a33fd1111bae379c6f686170e662892236ceab1d5a1b9c7534117804600b4021808b00ba247408b83a5074e07bc38c8717080a10ec213847b09ea2e5423680691cfe36b47348e591d0203c44044117804600b43e5829d080a2c9421d843d084e2c543b2867f22222d846cb8de705e2070408b467f9bba36ac732867f1cd52d868888d971bce07045b04b25880a0e4401680430116016c02e8f950436073c38c8115246611ec0d28b2500d11f2e0118391005a010c045805b00be017448e801320ce3e5410d81cf0e32045413281a50f96101421e847b17572e545768aaa97430e548a5402380462e844408ed71c8d2e86011802d0086022c02f805d06360c84171840517420a745784ba1805a010c045805f0f9610f457686768047008c14e8405005a010c045806106ae3054578d2392465008e202802d0086022c030835700be004c00b9067004610f43e58aed15e248ca5cdc72d0e3e1af25cbc6d1060d1ade396871f0d6d2e0e6cd91111b752d7e2b4841f0dea17b246ec1bf11b92d667118e41121e399a596cb03165e263458b894d8e822532584c55321ca00ec8d446cf8e8a1b3a54cd18106b9291e66c8de88fa71f4c2aa919094670e54336841e8c1b18345194835808220d2515c7430e051c962bb87248fb31f640344a279b2a06f46e449f786ca26be8a082ec8893171c224490780822e6a0d8d21f036113a627486ba91f328ec53e48b98b8e2cb414c488ba22221f601d8a2a906b00e401e8d448d6b1c8438b86b48f97004c045805b183100b601682bf005a0ac452a47659bd644447374709a11e48ca187c53d061d119e0fd82d4836306c4233871c839326bc1bb89b8805b101401681c909d3194c53e41c9805a07242744535845a04245898289005507260e4829d086a101c29a82f105ea1c222f3c0170dc114d62038405005a1e341f78435123a004c0e4829d0cf6490415a85c30eca0114177808b0bce017414d807b06b21fbc29a84730f13183c33445358cd214d43e54765839200b433d8339080a0fbc20382b5053a10d43c6891d002e0bf4334860f05da0a0c86987890dc11c265d087088cd319a46a58ded15323772334d1111ad623e47384535a2223d32240ca2714860ddc51641c9880e00b420281c914761aec989864f08aa063c55541c9805a0fbc2028435002e14d4327874324761e340e4872d0cd212042e1888a8a6b247400b802d06720fbc202843524fa3d7c24085c321f21d9445589070d9a01141f48a7c890319ec24089f71a96373c7a78ddc8a631aa452342078a6a17b20e4c33900be07241038f5f247614c493c425b9d72444470a4253826e48b472586871c9d00b6129802d1ea24a6c12d8f6505fe4bfc17b425b84a600b41d281f103de0e9c38b8719123a101c202843508f6096c21c842516b1096e12d8253005a0e940f783a70e361c6448e8013002e01147bc808b0d9a018489e858d22fa1b8212dca7d04a600b494d83c924fa4ba4009840504b620d4214848116be1a3c545425b87de109420284390792247400b8f7900be3d7c12d83e9093a30542b48649094e11cc0fd862a906b226c83944819ae637a47199240885300942a243e9887222e2023c71b0d9a44f2016c407008e00b4584829d0026247400b8439080a10941f7923307d2011417a808b00ba016c2148c17247110a62f486e117524a6489e80690e1a11cc24d43e9853a2e849398779022e0bc45c14117a356282a023cb0904a6004c5cb85c3123a005c1f4804707fe10fc1e4808b00ba045c1778f651f2a4c7c38d8834822f0f242148bad0dc22eac60b82fd10fa120408b4bad8a7a4a6443e8f55022d2eae21485e90dc2451460b887d022f) (ReplayFast.packedGroup 6 0x13342df420f853a2d520d8c14f068a0ccc19282f505de06c490e8a7c8363043476e8439081612fc2f5829d0362095c008801b164a491c89e84cd2162083c58a8bd316aa19a434086171ac9083e36b8b5523721f4440341b1884a10e415a85e90bd6005c14e8ffd050a06c4370825511e229f20d8c10d1dba102c25f80170a7a183c12e8011003a2c94923912b036213c45aa820f0dae19a2107c20f0cd2201e40386610cbe298a403d1b9100e2a3458a86eb110523d66e791111c45083e4ba820f042626923c6d1111cd91c160ef8f53164d162e0e08a3915e914c66d091111b81129e01a803f1a110f865db9118829f2f6c159829d07c2053c2c543e1894e2f6c13a832507c2053e0a78bdb0b0a09b2253cbdb029e0b34136822d094e14c4337c4d514f914c62fe87310a621e32253c14f0bfa2f6c11686e1087217a4166826d059e1c8c394894d0cde1c1417384a711ea0bf2337c5c3045a129c337926306ad25361368a7c91bf0a7417a92730ec119be1738bae893f2f3c0e18a0e829f053c5ed82b3053a127c2c5cb15179e10e45aa81c3243a283a24fc14f14f90f8652d8a7114fe41b44b943d9940a2c520a7cbdb04da17ac159829d0b9a0c941a5834d066a1d241f084bf029e0f6490e8439162a2d545e78e0903862cfc5108a2f14961bac8ab43d984761c9c1168247050a092447886e10872237a0a7c3eb0e9209b411d87270b860acc116829d09ba127c2f4843911d225340a78b1507b22f4436d8f6b0fde2ce21eccb15097a3b4c5b0414f84761c9c29e814f07b1127e3a4826d04761c9c159822d053a0a0c12484390dc20f64769876087c30cd41a68bdb04da08ec39385eb0b860acc116840b0d7e162c0358283050a0b2c1f084a711e2013417e8535093d0f863a4829d0bd20f84370866f12b611a4096876189022c52035c76100d52f6e21e82b49187230c6434bd5a222398a5e9cded16a7444473843138a2a0c4c5a94bd1887207845d14bcf9a9644446b549639cba349c72889631c41118e7ba84630dc1291e35f825e947f2c64581898d132a4a2451f4907920e44445234bc9838a0b525e1c26d2232102a5dfce211a4e42d47284bbb80d60c8a575c1c30dd62baa5a1c15d1f412c2e70391111d51265627d8b4316162c7c4968994976f3cfc7c540278a1a009a426c5f310992cfe59f8acd0be62d2a282c71b0a0914fe8db82fc87731c641dc41a9963a14fc88881a8976742a41ab4bafa3e20c8c0a68f4692bb25745284983960a12e24c0ca7114f225cc8d98a7e92d7260c4b5837513012eb68888b731b752eae052814894831a1c9254a35860e3c7a516ca3f145a25ac4968a34947329045218a390dd6485a59ac23d0abe15547604b19960e2cd458c892d13212cfe59f8b1091a319c44684b778e3225325b0cb03147a0e0c5994b499de601a25a2ce0522223a9a0d2c1a509e12cfe5288b4a965b2ddc1ab4b2580224ab24a6c7210e5223a2445c38f2041186e5168a3f12d6253451a453f9c26374c708853f1be1003600692d287830d3c011407b80f6444444583c10ffa1dc430d8d9f1a7e1b246d14b058e421ca439688e896030cdc01145b78b6e2c4a4f0d2651a8e096a238d1f3262211c230dc1bd038235521edc2e311fe1c841b54367947a02b44c642a98b8e0d9c15483da89ef186c27b48f989b604fa437cb0315b60ca459842418482278447c4495892a21ba36dcb130db647ca24ac125092921be092886e8bb33bf42ec4495817602d40a08f5a813b027424a48f9848223e257fc0151e4d26a605e80b7028105be0b789a387a2410a457c8af1352268a457c37f115d2b3e1958ace95eb28b458084fb160d2bae6ab91111b252b7656e832716092b4e195832d15a52b562ba88ca8a6f14dc0ee49a9870226a2556ce611cbe1b9c72d462d8c5a172a518cfeb1a9525de3fc88631df525c64b88969070625da50fc0ad024f049c50f89a3065628c22bcc7ff0af129d61008ad4870b283c1c28a8c93832ab44e04a6d89f62d1250dcdf31fd63a5a0a5c2ed1626052a503c28b06dd278614583048b970be489b82fe851b026c14685ca93b302fc026499381b205ea45bc8b7132627841ba89d8876b3d1435283b493db04ac0c4493183ea080c0c5413f827e24c40c449e983e63d9a4c7c3f92465262e92c8d14876b39241da8dac827f04fc52a41ff845a07fa09fc98b086a04fc4c58437211d262e09f895691f3403c18248ed8a1a04c425148a19fd63452439c49f0946140c8d1481796260bda3bec4b5114212da397c9e90baa27b2352c16502be342a0ffc6a50c861cbc0ff83070b8a22aa397c22d0b8e21ea332c5c3031d18fe2ef83048c7315942d4460790f618162e285c703fd159e3fc86870d1914965a684c1167d13a60bd91668907083c4b243ab8c7e149431c41638e5e044a09fc13f02c62a2c53e83ab0cae094a1d5c13f1512058c545873d14fa2a342ea83c9081625d41e78a7b040b182440b8450827f26d40b18a8b14fa48e418784830cae08143458b3d065605940af8d110e8a299409983ab1de604fc383420582c626d453e92390906195c28582050b9a1c1a102c4830cae2454507820d25b62a24545873d11da12941028f1f0b0215fc4ba80ad087a401c6ac86651afd120e96d8a8911da2a2c9748a8d0baa0814345832b02ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73612e8f51039a097414e8b3d086a15120e6c8c5002e09742f185e909ba12ac06085eb05f23d443a481cd160a3b3c76981d3097a16dc31790fd0db645141ce85f51eda23a20e9c3f307e107361e981cd03a6047409684dd018217ac3a4862d118f4524134462d8bc617a4255823b0e4e145401582b500f60a24316891887a703040f083d305fd231621e921c915315dc0ef476196aa2c540e18bce8d9b2aa45508945156504be097811f00551a462e0887e8ce336cc74c81bf1af50fc61f882728bff027c47d45fd8b86337c7fb45ef94f2282c4b98a7f1502032c2f8873d209d16f65188d6a8b7717c44ae458d855204622c5cded1cc20aac6bb45719afa3fac6a6429f853e2a5229fc1c506be0b52128d06904a21ca429c45319bfe44447504509810a233a246c7191609121e49c8ae70f7a231a142c6710a1101ee142807a88970bb4147825e85c30be417f80fd24ae47bc8b380451fce0ad413482730b3e0c14175848705c110fe2028415880609ca1eec3dd09690fa6516899516310f4e21f814e82c705740b142d18a6a093c8a2425d886a053a12bcf1f1dda2eca11ec247091907567298e211cae243c71f41a781fe1a720a7c14f080e01820b8cb35047a383c2a88e0a82a73a9c7f58e0482172c545e986eb16a90186030814f02164c24011410b868a018603085bd0e62053c2f5810b02a6069c011817902fe060403f8085087210f42ff8171093a0ad400b844b115216ea0d3c14f010e02040a98061021616f42f58439087a17fc391829d05ea49cc17882b5162a3c3c1b68a2282e30f044f84153829e0a74030810b080a16f421e85ff136e48cc5e98571179e490434389070b2a377442c80392091042e0a7815302f217a4030801706be095c31280850c46022403f85fd0bd6060421c849d160209740b8873103aa042c0d388de84af053c0a98089030210e40bc84a314f9075600b802b08960b420a9c5e900c2053c00b835f1276008c130853f0872054c3118643004609845048405087a249c14e806905ea49cc4f08a3c82a7054c1e0814e82a710e40a7802304c217a449d8061002e0d7c29f85eb029e008c1308a09010e02042f4801706be17f42f7829d0b9a0c9420284250dca231403481530a620a74939825b131a162c51f4153823a2832030c14f080a0182083cd851fd6353a081c55322b901860a9893b087a10e42f4814f002e17ac14e92730782075417882b5020605540bf807f0112021498483370e920fa4324849d0dc2095c2c687210e5a112c01580e9020e0db4502806107a62e0a12bd0d504ae0b2c12c841487d329141c987608207075449d843d029e0ad417883c10872054c93985e30bd2005c2f5829d004609840408087066a0d1410f83e90c92127447386e10b1a1cb434888a91e1e040a348c29d0d9a1a440748a2300c22c2c2aa8bad16b623721f4c7490c1a29120eac14f0872054c939843d00de0c941f481d52612186e3bc861a83ab054c0a7843d0046098419a808701020bf415a853503a9054e49d843d0bc617a40a785eb02f2008c0408261008a0a741a68335068a0bbc0a9921d023a2db48bb88f596722c520a9c2b5002e0a7410f88f513aa048447888e71152054c04f9175022923d658691ef0d3a01a45b08b1c87830d341e045f58b86256c8b982ec83ab0a74919924111ea07548888d971bc637b401f85f4941b1c8c39482ef237928260438b6d050a0b424ead23511e126068f78b0d16551ee66ee8e651b561ee472041d59cda39c46ee81d51b55256e144894d85d22db249dc3ef029d18de31b82328a7f021c29f8c7d050a2db22dfcb2f0b7e2c0a08bc1171b2d247e23e90fe8f1336ec0ae8d3688d33b0c69441f78e360ea20a7c43d029e07dc14e921d08720d1438241f794fa0d140a7c14f080607dc33d814f0d5a178c00b829d0f1221ea0fbc1f70bd6053c14e8f1f087211a44f8921d0e0b2c5424fc49f16a911a60a781f7087211a42c7832524c626022c4c2d70b063f32234c1f7029e4b6c2b18eed053a0d5c5b38af083ef053c2d384690b120ad42e185eb029e005c2b1829d0b3e1b8430f859f0e9218340fb44698696053c15a82850b12170c00b8563053a167c370861f002e192417a804d08d20172306cc3922222f622c4c14f0bd6098c48f834b0b120ad42e1921d0e92005c2b1829d08721c1476981f507da183402e4589856a005c2c48285087249cc769907b023a01b4015491f8872053c2f582b50b86005c14e859f0dc2247c2ff8749162a2d545e99175179e1bac1d981c30936290a48fc5eb056a0a74141888394462c52403c6f512751b964ea84a28b7f4b3c528416382c601da0a7c43d029e0d1c023453f867631f4168c1c505a11236166841484ab054490584cd08c506c62669038819b29b45a6407b848e00aa023c0cd029e0d140d8804d00f63e5410d848d1eee4224023407b88720a742128b1500f6283a0d8c0cd056a053c1a285e305ea06c47ca821b023a04b438d86cd08721c120d8c5eb053a10e45aa8a0f151a2bac58a40cd829e0d1493b85e90bd610e421281b124e60334545420f923e1c3429f40cd868a0ccc76e840b047649dc14e83250dae083c12a85bf099a2c5403d8a09141a284c5088a030be21b9406645bf9dba27c432d84dd21fe400c30f84bc84ab0bf453e891f0942) (ReplayFast.packedGroup 6 0x18400b826f0bc622ac12a810b053a1d24306863084df10d421e825d04820954030810b13e24a4413782f7053a0ad41f4811d16da0a2447a43e98482018408589f125220204043825d04aa167c13782f704d608ec393821f0ce509be2cf826b049a14f42fa8bda84ab0904085825d00c215a47f68f51217a0e9432d89f1171a07c489782f7164a097c968424f8c8621ea120c10b14f904ae3a486308217042c03086490ca609742b4829d0b9a005c095903f25a208ec21c84350bc61b8421e8425070a0924127824d056a09bc04385f505ee121447883dd15b20a2436e82090e6a121c919412b887a10e490f83c907e1042e12e8403080a10f413980610912487c24887bc80c317ac030801704aa178c2f4810b0792135c0a7886d025621cc26985fa824712ac919410b94fa018412a825d011209cc1fc801700c20954044835104ba042c5ed82b31e72062413482730b3e17a414e85cd08721094091862b0b0a1d2412083e88217018412a825d01121052030c10b09aa01842b1859b0bc60f240a784390936451417c40618216135435d83c900c1042e12e85eb02161aec1fc867b053a160c307843d0cd1160e2cd85e6821710e42c183f7053a042c5414583887e19da27bc1f30402160c0c343e989020fa45a2442da6020bfa0c5c42d09ee144a091c21902463b4c454807f0315095e12b84b687c31d9c00580768387096c58e81c31b1a44446a9426f84de0f8420546778b4e1aea339d1ef132604d2333c1e11d9e047439246318ad22a6432d43b3858a0eca1d4c22d07510aa637482a88bff1ce446a45fb891a1a6a2f0c6d506d9027e04f89f68453135411445bf802e2ea22ddc2a711490f7633983dc8b6f1b64503458b87221b3a2b8c953134114c619a8b008a0b08bc3ae4463845a22ea226c2010c61037e38880de87b318cc5124169865605a21d9c66d12250ea62fd91f685af08bc42542a98aae238a13dc6950bc1077e2b48666820f10f421a82a904f60e44023843904aa005c08385e50e8a0ee428283a9023207c41848f7500d22bdc5554107841e077c12a8106855309ec1c880470872005c24d86e505ae177c2f287450772141436783a907660aa423942d7841e011c0118255027e10e48d592e905de0f6213dc047041e008c12a813f064a17341f98047041e09540118439027e46ac177827b02661b941ab839503be005c22686db084a118c1dc85310bfa41a40e282d70bfe23c2298c18f14ea2f245578bbb0975118e974927908aa18b41b58882889b158c1ecc62d14a9077e12a820f008e17341ec821b0872077c5c743d9804604fc192891507e5095621e8435008e083c21c814f04aa0e940f88a7d053a005c24d846315e109561078a7d008e083c21c814f089a17ac14e801707b2220412a8af0889b23b453e41dfa02e077c0d0844c87572adc55884fb142d029621e80a484f739a46b78e591d0e3a04721827b0aba1bac30b91cc870b158c470420f8872011c21a843d041e0e141a283aa88f711ec4a08272870b083c21e84350872011c2e683ab064a0fcc0238439086a10f410783ab064a173490e91ab0dca126c09982ef05a2063c31685c310fe0e140e285fc85a31d8416843ab92860eac555921d0a610eae5c589b70b1615c47f583bf1bce37643fc86eb0d16218c1d545718b6e3772298c9430ec22864255cbd30d1615121f9cb2f0b7e17c458b43858b86158c2cf826310fe1b6c8a282d70bf90b465178a490b7628da066c0cd14950aa648e8304841f10f421a84250872011c14e85e30bd2053c15a82ff05f20b441078f51074e0e9492b871703de021c27a827315220fb43be805c841f011c21c84350bc617a40a7843d056a0bfc17c82d10bd60a7400b82a9041d0b4624d91450b3e09ac126813305a10aa63a482f9087a10d47698915246601a47ba9145130507361d3924f0749011e1c280470722073421c83f7080610f41f984ab0666041c3a285050e06295431682a9031d12ae94d8107820e29521f9c43d07ee10e41c281cd07e30a743824385808e0d1421f410792ea0e1450780ad020d0a7e14f8ad715290f662988a1b11621a042b8404787d6011a12bc1f904022eaa023c43d008e07341ec86cd09ba23148f783f106ae0bbc0a8908d04ae491c1e58439095618b48888b1507e6285a1f8c2f924ae0f2c33b818f089a0b8c1f848dd88722e8a366c3d9039a17341e488c50916237419282ef1c12100c31686cc91bb011c0e686770b16100c5ce8a8b12ea1a2450780ad1acd231602381cd08721ef63bc8a0e87b30f640238a7c87b3097417c8047039a0f241ec888107920a742a243d98bd60b8c14e83d8808f10f402346db8a0a466a170c671038607046a1420f802e17ac2f185e904ba1d24170404788060fdc21c8047039a10fc0a7820f0db50fce5aa81c31ad5083e1778ba2808f1094201840508720f2426681cd043e005c0238917041e04cc090843f05de09b411d83f30e4e091c0e283f50056027c0c78761142d011e20184050792011c21f43d39a2634620e6c43d07a60734462843907ee100c0f082ef0db72aac316c4ab1fd616de72882ab1ad512ae6ed8ddd1bda379c6eb86eb0c2e28921f9c23b0b9a0fcc0c78979151e2ad44ee87bd15650fce2fe907324fa444a1f8c88112b10f4e21f88c514f9006693e82070031)) (q (ReplayFast.packedGroup 6 0x67e10c801703ba078479e8097033e010c467473589b6062410c8187002e02140a08f770eda136c1cf8219030e06241fd82b50366055439a8c09087214345298b4112062d1a3bec219030e07e429b476d89b6101c57c47618432136c092834f030e1cd47ce43cb879601323aed2cb0e6b005c4d44733899a102a392c4031cb11c8e01c87d28d6b185431d469980c218fe327863f0d3115362a686b489cb08e43d5876f0f461ffc01c85b10122105c7df80b309be139225acb7709691c6e0f98201030d1c4613080228963157c019823682ef46148a6918f21de12c489a416f82ee05ba382c55500ae1022381c33925ad1c060ae890280271dfc00946fb811e1edc3b6885f1e9202cc1be88848def100c09f46ef9f6a07a2375c1b516d91b8616780e285671c2c15989ee85db00ac12582ec8dbb1c643c7463f802e18fa36dc061057d1b5637d86f70c9e0c1c2d4454d802e153442346cf8bd64bd2366c055081115060fd819f0a8118c631883c48d5320fc1e246a18072440c8b544bb807200cc67f44b78ad6011c350440f897612dc38c872109ea103a350c4390d421aa42b4856b0ac61aec09f802324c62cc2354c5630d521ac604486728d5315a42b186bb020d1a862b4856304a51a6e2f885f315810fc68dc80cd06560fc234acc1504b91a0604481068ce709cc09f45e983c217a450b4143816e050a1d9c9250765197e10a84c10cbe0cb48ac466f8cee19a6011813e8c830e441ca88808c7f153441b46378b660a02318c83510f918b67d7888684fb484413e461b8e8622d42ef86408c1b157c31b45fba19a270a1fac21f07e917d61338178881300cc89141c5845a050414c8297038a10222f7c305172e2dfa1e9c51103c103661fc804680b7016c06c42ab886a011a150ccfd07a60aac15045c78b8e0a5a2f4c5e91a8e289a2f4cdbd1b0e06fc75744658b6211922ddc293034643ca03ac28903b63ea47f580751cc5161637587331d21160e74486e91d150da68e183688a7b2a5c553450f8b6638b2263c71b0e461c0225ec2b11166063a256c091227512ae2878844893f4b7c77c431d863a09ca0c6c92b0319121e00b83091455083e1078d2e89071c7c81944658aae218222ecda91bb639442638e3e882b15748e643f38e421c5c5af43f195ca288427d8ae087d3253c6f5854f1bd10eb608a8101013d0b3e96782cf042626121c2ce6f06f33fac6f543239ce238ac72085bb1cdd0c4e27d8a86841b083424142fb85160ada168c01702860c4c19142cfa59e276a146c2131115095650b8ab706fa2a6a107cd1f1a4e34c42dd8d22840b0a345374047841e011c12a8267056a02240308325002e0d1417882f5040a17341f942058ad2195c324927d0bda115495985ab1dce08145c58feb077e375c6cb8dd11bc21fcc07788fd06b61ed41bc8f3a859b10e448d42b58f9a37742aa8e6c856700842328b2a851337a47f58e6c84df39c47f58dec84bb2abc919425584aa083c02386470dea1be42b480170bbe0e14182820904d909560308207008e0d341a583450b9a0c9421e8439041e15a45688455243a063c168420f808e0d341a5820e844b0e047fa42059ca21ee4715418b831639aa0edc8a11a51062e7f58de6808f011c1e0804703161ab435186b103b6005c2a6915283b7158c33d806110fe081c49084550b8228cc1c98727187208941d68c6516c6306c621855d00aa499c01a80930fe61fe43a5886301d20bb486c8c268317011c0c5864f00c2011c0c586a10d5215a48ba8920838710e4515418b808e0d3c023818b038648ec21c83b88387011c01180610672173493e843d0872062c20582fb079e070c53f8a7912e6022c10241c38cf608a425682ef12c618b424f418b8cde011a0bcc179004505fe04a80d8808f011c12a826f03161be40bf81db100e07d410191ce82ff09bc12a818b038601fc0bc817f00de1bf41928657087a2b7c30d41db84aa062c137804708161be437a8569002e0bd432392ef04b9062e023826f0872498c0e18325002e062c037817f02f201fc042843d03b6186a0c5c04704de10e493180610b9a0a24092818a851309bc023843924c601842e68f3d263a062a137c2550386011c00b802306ae0e5408385690dea1be43238a350816097622e863e84ab018421e843904aa15a48a782f508aa48743bc818f1401095621c8047087a09549318a7c84ab018408382418ad211545c741c3838610f421c82f503c21ef20e1c347020d011e21e8046825737843e18e78808f070c09581d3008e0d5c1ca865705e2191c0588b2c8257070c3a28f93008e1bf47d5812a83a7135c53e41c380c210e4103927d0386135c0be81e111b9070e03080470ad2118c5c7418b8bde294a095c2f50f79046e2819054821701fc44b40618bd6018203dc20904bd018612e8061002e090409582550dc2189417b810b0252046c0448269048e01ec01580b90569042e085825d00c2005c120812b04aa1b8431282f70c42187c2f188ab072e1d2408c8bdb072e0b341678269141205ec08e821e821709740308017048204ac12a86e10c3e188c2f188ab021615a414e8f51074a07340f781f10566062c0e984350385074e25c81d30979070e26e8069038628f212ac59f049209aa095c24102160974030825504de0224377826904761c9c095426f886a) (ReplayFast.packedGroup 6 0xc3c962407d94fa05141168099030e2b8c8a882f300fa443413492c5048e446c2f084031e71061e53e90bf02fa08b430286430b3905160c3835b05ee010c04c8187045a189403f802b03760ba40a241bb82fa08b430341458132010c116807f005604240c384db028a42f47a18a23037600b6289842f005906ee39581c51cb5061e21685650376443453e41458182026481b8145030e10b20e2ca3d21362ca20c3c099030e419c2b2827314f9061e0a2915116fe026405e81c505d20bda0a2c17d013208b43288145043226a43b081250752061c2248298828b051404c904520ce4b04353869f02fa0cc42e289ce866305f43288643013208b414b835f0b1a0bda110c10d05f9060e02b83ba82b34a542df40b182fa02c20a2c35309b6445c7c482e51f960d540c1858102b20cc402f81450686005c27b82ff125204a40b9822117910cc60be80170ca222ac04286050a7d060e33688ff028a3e241a1830102aa19ec30c84db0d760bcc0c182dd1c8a39746d48ddb066200f425542dd86f60b721aac355068623e21aac3551f110d6e26d8188860715ac023827285bb285c54e853c850337a41568e8c80e70574039423f8c8e1954182422182fa02744f241fd869a07f2101c2b10ef205c2001c7df0fc21ed43d482330462148c001828083fb005c33684e7264a25f412686510c86236a0fac38f109901b6203806c83bf077c56989e683bf2b744f541c98ab615547464183843216d20c0c3b101221d4a0bec18118ca45d45ec81c918b615540be8bb1030630ac1788c2701de30c45b98cc3038231542208b9083032f640be8bb1007a157c0fa8c5b108a1ea44318203189243f461386170c761c9c5ec81df189e157c0c18c2b03fa05540c0890b16c507f633d81df189e45d439381f5030630ac11d8395072207f2101c72717b207d462d817d176200f442287a910c6077c627855f030630ac8ba823b072a0e4407886b521d219ec0aa81fc83eb077c62783fd22e9077e5ec817d1762157c0c18c2b072a0e440ef8c5b0de61eac3d485c70f0a218c62490fd184e03bc86c90e9112619ec0aa8b6304ce0d5a0efcbd902fa2ec42af803d108a1ea42e388631892447487e8c2682fb077c0be8c6483bf060c16e417d97b2077c2b881f50392316c5c88039030630ac393817d1482313a0bed1750e4e08ec1ca839102fa07f611f835683eb1c9c0e48c5b03be2e4433d872283930fe48ba4183a2ea0c940c18c5b03ea07240c18c5b064a45d438f872d07fa1ae20e4c18318b60c948ba8393072207f43558c4f040610045b1893102ca26c432781c91861080e0c18c5b0b4e07f60c18c5b064a45d40fac72704760ff42008269126219020c1c32522ea1c9c11d8203072607d40fe83910b1e0c0c613835b044209ac6189101140a193c320818307fe061a110c58f0606309c1ad8bb121fa312463285510d121ad443c87ad04422f621adc3250e4e08ec1ca839103be0bcc13585710d6e1b6c52743038b1e0c948ba830307ee2e6a181c3030e4e0b6c2c78325047609ac320812506b50c0e39383031762212c5d887270b1e0c9441f484b8b1e0c948ba82030e3e07d41ca872d07fe437c62781870d1e057c4e8483f8476080c0fa839504e22d8c0c19114829f053c15f44a989be12a20b1c03102c520de3a08afa906b15643bf48258dd23bba403c58906ad1f66693815d1cb10846108915486470c8c72847d38c2e105620a8c1c8f9b17cc16443558b4e136c1cf82f306a90f8601e86f321d20f843d5468581e23e4477d45c78f52218c3d5803d0c2a209435a42c5858a1a122bcc55b0af105be0ef816e820b171c7e8409f820a027a259c049018607440ef84b2889b080c226444b8036112a3d8c4bf0fb11d3e95c89808a7f005c29f473783be268a38ac8af133901ce2ac8b7b00e5140632685008d0b19b423f46618b1e09ca1c6c38d0e6e198438a435586aa1aea338c5a511c10b8617086711b0606f46db45ed8ad201842f64579812208e434285b1055e1a8427d8fbe87eb059420442d780ae1d3c87742a39df20b5c190417183c2285a095c7b1016e1f34248848f080605c426681df0f62025c04a88a70132006c2138405091611e421e821f07ea0f4490c8a550546490c4cf8e83077e1f0c09587f31ba215e46f147cd8f6210f42458099092249d43e6834515da29523e6c43f15da1ef62c18a588b0b0e948ea83a6881f00ac002814917f2103a2c1caad0b0a160a3dcc0b700551ede9758b168f1f15641dd473183ae1c1a241c43b0e0d0e5e133802283bf10dc61c81df17b223dc632423f87fe09b20efc2dd047e077c09282f306b71c9c1c983950722309c618830314ae298216ec2f5185508fe11f81df05ea1c9c1ca83911856008c5ec8c5b16c63df456a423f847e313c0ef839505e61c9c16e86ad080e24c46158c2716c60c0c0b289ac85bb08fc20381df05ea0e444988ba0847f077c1ca82f307260e5c1c882f50d564b6c88d8c2b1836309c618835b14d1077e0ef82f50e4e08ec46341df85ba169c3c782f505ba077c875917483bf005c10187310e3e07f439687b7047e12e449192c518c649140ef84828f6f01a4627478f893245d2363c443008d0b7617a90f50e4d0a6e894829a83331b1c16e81988eff07047d1476d869e1cd20eec219002e076484485091e79))) (q (q (ReplayFast.packedGroup 6 0x240028017006e012412c814107ae02bc20780f70729103e25f91d1015d0e5620780ae84b300dc05780950136025c12c82f3226610742208419194a0e54636441d8a36145c28c84f11635001601b8005016e104e01b80990136012405791ef082212641798ca51942307c6368be50f92323a002c3d7000a0f8c057803700921044207cca505e6103c6364411890a2c32207c395089100161eb8037002e00121edc4f125610f5e000803707ab10dc64e40f7881e318a004d2b1081e00040048bc107de00240008bc101ee0fb45e640f780122d5c2748bc707aa03dc0b28bb881ef02bc61287f3103e03dc1788bb4801300241eb83db02ca000420883ed1905104617a80ae80130f5c1ed8165001202bc17a8c8a87b7002400083db08220fbc6624411880e0f6e0048001170a0fb45ba43d787ae14648da915e87ab14641ea84c487af00240008bfb07da2fa21eac5170a3220bc419881f0ff2456c22c40098012069600083ef187d0026057800916fa2d748af87f3103e03dc1798b688013154c28c8035078a1fe441984c502ca1f0c05782f517bd00060008c5d221612ac000846b1962130c885400188d60004224880d10021072000c037084e0694000874d0fe60024401880f0a36145c9548523082100268eb8cd6800300dc213851b0a2e14641ed83d707aa00240008521078a1fcc3ff8413080e2de2261c803101e112601b843d084e112465944ab90061d3440787f322be06945fe92a522be2fb4213803688d710dc01b445f887600da20ed10b095632c20f5c437177900de28b851b163e146c01b8503162d00de95581eb006e0ef428d840f162e133424e41eb83d6146c58b41eba56207ac0578497090a124427784f10e4207e483292aa872b1eec07b41eb8a362c5c21280af090a1244955851b0a2e2c7c499851d083a07ac1ca441d815e15941e641eb8a364aac28b8b1f083a24cc1ef88f0806f2e4c0f5803708be146c28b8b1f0a0e078222fcbbd0a3628dc0de8c8e806f07ac22f803709f2078201bc1eb086600da0d6c395035a454201bc45f03662e4c5e58bf7006e10d42108cf319a20abc951876b220d117e5c9843308be11ac0df8c5688d7146c51b445f88be10845e292a3101a20041ed83e31781117e22f83fb16ad117e219842107f611aa0f5cb9303d60f8c1f583ef098632a45b780af0a320bd463f8be50d1e059489392b5099107ae22f8c9d086a331c21083f907f632e46628b75254620543d681eb17d112ae1ed840716dd117e61d842107f20fec22f8803101e4a8c622445fa2160f6c5c240f78c3a03dc22f441f8aa60f12057c41f015e06942558ba718ce10cc2108ba5107a2e7a255c437083d11269528ca0883f1124255841f006a13cc633855d078a1ff43d684b089e706946338bf709e62ff2255c449015e06942558c66883f112405781a518ce107c255cb99196632b441e84271941107e28a8449034a107c6798bf7008212ac27b441f883e13f45f9840516b913f60d28c67008213cc5c3840519d5107e0d28c6709fa2e1c5fe8041083e101c67a44fd98ce157427e451598ce157422480af034a2e9c5d284fd92c213f227bc42719a113ce2ae86a909f9106604d8099083113a601a803f16ad12ae8ec92a4889302bc21d8b92881f146c25592aa815f02bc20783f71875103e05781a518ce11246758cb307c60fe4663840f19e91126057851b0a3211242618c3b07f20fec6628b8500ae0f5c401880f231a108466a44c387c60fb46584449815e112425ac3e31875112663380af18a21a1c28d851908923274261882f0ffe46342108cb888933144207c6870a32442c346880483d70abc64340af881e07ac633803b034a02bc2248cc6815f1574057803b1e561fcc3fc874d1082442c65c842309fa3302207c1eb007606942078403080a331467a8b851e563c141ed440f877a146c28b8b1f081e4aaa0f5cc670aba02bc01d81a507da0fac60e81eb0ff233d466a884109fa108c67841eb98ce1574057803b034a307420f87f919d6333442084fd084633920d2c0610b9a1c4c28d851703d61c3c2128439163e2c8495589891552413c51b81a50957118458b4419983e1064650441f8a32107a235c51716f220445c04449983a3c14885441f8ace3072207cfef162d0f6e28d8519253d0e4645a861880cf019c125839083bb0fe476c410b8022006c08541d983b206840ee427ba22e0f6c13d88fe88032cec4f343fd8f9a3c7441b42118e7e1a4c10843f38ab63ef21e8c269027d0ec64d38a1f12bd0566124815882fb449c019882c80d709b40358272802705f400943ad82fa103a04ec17d01390ea60be86d4872b05f425a439382fa17ba18ec17d06390b460be82d0872305f41d6437b82fa208a1aec17d0c0904060be810086b705f4490435582fa0fca1a1c17d13c90cc60be8514861b05f4235430782fa107a174c17d07a1096e0be835c84b305f4429424382fa0c32116c17d060d061e0be825882f705f4121411982fa05ea08ac17d023103e60be8114800b05f40e589c703a2001203ec273086e061c2d392c50c3e18842b290ff171a45440c3807d045a0ba414e842d0092030490a8b2501f203ec01684f3038a100c23d806904b50ba60be8b7f22fa3bc40f781fb09d210b20ddc643037507fe74b91111be5061e0be81ff028b) (ReplayFast.packedGroup 6 0x11443058edf095e0b5a149c6150aae18a42eb85f710ba0c4440f866308b5075e2f987bf10d23cc4806922e834f4b6c46840638182018a08ec6870c19018e1498427034e018c21e8131023a0d3400b81d7039607440928049155601a4576809907590a4e031843d086e138a0d3c1d705ea04c415587310831018e0d38063024a137436386af0e62069c0eb834d0831069e060812a80c7134406081cb05de069c14981d70d8e2bb403182f5068a0f82031c2ef03a2072c00b8049016e052407c8125023a271c0bd806321ae0d5c201826c834f012400b81cb03a2151c07c80b70291008601081a68797094c5454085810a0f2c042875c8217005c0854369965e2c5c8d98b02808300d40208d14814302841b4427b84f623fa0b8c0a702e10b4e2f182d284a30044128447b824a1db20d0c1f903410dae36c836a88371d0420d420180820802226c4d911590ef60f8844c875f10fc23d42d7875e0b5a176c3bd0c6108be11782ec854f0a9c37d444b8042112a1d1c399074506860d08540896b0a24344826e835706ac79c427b8cea09ea259c0c10db512c62f9854889570bfc2439256894f02648fc4499887a4832243c0490db511d6414850b0a010dae145836a88d7302c592872a807700ec6428d1b005e3542046c08d01b90a0639f873d154506fe1408e5c82e3043427c81bf02e1118e2198202829b005c0a6445f813a0af222cc68f20c111262af868b21b612c21bdc68920c10b1e1bd87bf058d06ae03f80850355110e1db8a2e8863100c21883f910ce0fb423a8df51a2e369c01f8df7216644d2218c3f912a9107e02084a6807f00fc01e8f98883b30247ad441b8e7e1cec5a74203857e080a20cc5831505104e01e82ad22850f562b1827287270f541c9440fa6360d5a1f1c52d0e161a8c96d43e18e0e1ef21efce6f1b5639046ee8a291ad5010e02182be87b7156c15786a087af43a43d5800b117900ee01d8035008233ea05dc2bf036a02ec23f43218642093415143d593960cb4567439393ae2bba1c3c9b9065a29da112c5d504490d7e2a883e086371a1c01e86f3202a1ea4294886322090b561e4914e85a702e4537422d8f5214ac3aa422b8dce1bb4756420180663ec20fdc075022d07d67338feb1bc5013605d804c83d7106c38e406780c6019a0d2c049018248aa0acc12b02872bfc8b3412d80660fca08ac4bf169102c624884dc81070b04169835e80f71dfc6ee40759b2e36c41568da8800701d432b800314f90016058826a8007020c03d8075034a1bf422180032646011c2b48647002e00142ef8284800b1bd437c801700be177c11684310009000e03d807503d60564367864f022a07d400b8fab036607440e5804905e60bd407c814300050456041807b00ea06942b486fd002e07ec0f98201106202542ef82f5023a0a140bd831c810701d40d286fd002e020c06a80d7138e20c2041c07b03ea01d40d28569002e0f5416a407b802e01d40d286fd0ad207847698083022a0bcc0ac86cf1f5606cc32782f5025a000c115831b0b82092c33340038dbe269c9508e271c8a3764001838680bf09ac139805f00f5045603a81a50dfa04540f0415980ea069437e839303c2063c08ac2f3034a01d42b486f50df21b3c00b906f0bfa056408a83d58c8e0d7a0acc5c30ad21ca430f815908c50e4e21e81a483eb01d40d285690df21b3c00b8c6b1032170c837862508c60e4c12482f104d5069603a86570349000600081f4871b00041c6428d80020a321dcc0010f2d06be00081ae872b0004867437b80021e720f6c00103d90dce000875a866300043cd431f8002216a188c00110910b467d992eb04b31034053889e834b1b3c0d28aaa83bf0cc413441a58a22407c03a864f03d63eac12c81a523ea077a0d2c259034a144480f90710d9e0b4481e90f315d90b4612c80750c9e3eac0f581df83be273212cc25900ea3eac178906f17162c0c1b98af284b310dc0d2c511203e01d432781eb0d9e3eac0f08ed305620bd4179831f134e0692121c24312a23772121c041007a36aa0f5c511010506963598aaa8347072c0d184bc815f090c0114075815e25fc0578075002e4b841c8810680eb4b8403a81a5024a0f4a0d2c563020e166c2888486815f0aac97040758a2201d4363870680eb01d417f81d7023a1cc409282f90d9628ac0834075802e01d40fd81f3017a02bc8f0809503ae271c1dc80630a7102be05e8075012a07cc0fd8017015e075c177854707720b42057c07503e607ec8f04075815e01d402482fe80eb005c03a80af0aee050c07c81d105fd02be03a8017015e053605b89c6815f01d417e831105ca0dec83d80170f7101d600d814d06f61c1c36382ff018212ca01bc2b500e900ae09f85a70ce500162b2825b060900060158001006e00141ea8001000a331405787c317d1001625a80af000a0fac67487c317e503de0e08902815f00146288001080a0fac5ba402b87da00aa002c02b07da001462e40098b32161a002c1a5000a00240ae8b6480130014004803f0a3246d420f402b800230fa004c001006e12d41ea4005806e00240f58009006e0f5c00281d10056104c0b983e308322f945b7881500661eb401b843d1d8a32ca015c03703de012400b845f015e00ac07f839508560f6a057c3d707c60f5c05783950c4612141ef8f58800b)) (q (ReplayFast.packedGroup 6 0x5c18286230c3e45f40fc84b900d10286482803d0d5a18e496d857d01420ccc856812d13e10286356863925b60bc401e87ef0556100c2b28357028a0f2432b80a103360bc401e86ad06ae0dc4201863925b605141e487ef05ea02cc21d8099033a0a5c57f816b1eea2e520cec2f1007a1ab41ab83710132100c31c857f002e159405f83e32471066e223891f07ba48e201ec6ad0aca2404356803d034e00f41a286ad028a48e400b85650c920c1432b834505ea1ab415584031eea0f7448f816b0406446c57682b714a9051600b856500d212340a2823f0c8e067201ec19b05ea02cc2018397007a04b40d084810fb236a2096c2f1002e1ab4324867106ae435c91c403d833602cc01e83c90cae288c1cb82f50f1236a40ae8feb1a3100f62d5839703360bd405986ad0556100c8a886df03560a7401e8d0b1b2e04b46d8403d82ba3454697803d07e506ae555807513761f620cdc19b13ce0e5c05983c90cae22dc5df419b83361ab40d3c34525b5066e356819b068a48e41a28403002e02cc3568565091a069c0a283c90c920c142bf83dd210a247c8dc818a834f005c11f891d1e5d06762bf857b0b161ec20cdc2f505e202cc356819b033a068600b86ad080608fc2cf857f218a01a20cec56521fe22dc5c583e703a9066e1e48657116e11720b5c1f103ee17720b3c2ab05ea076c0ae81fa82c709dc34d8211039d02ce00b82f505e21ab4201856507f20fb420388e5016610ec99181630b52069c0d0840e82c706cc155826312ae07ec0ed8e2502c502ce00b82f50d5a0aac2018565232e0f4c87f81ad00d21c2201fc03f1b39024e0498003019d024e06781b301262bcc597927716061d044c68217002e2ccc59c86c505861fb43f3877b103621d40b381e7033a066c59481ab02d618cc44486f109fe210c86580e50ee200bc059416b98e605ac871840d1f662c5a0b5c6d3104e167453e4167a4ee024c59c8167131a2c0c59780a70f6d059e0498af3166649dc59c8b03131a0b0c3f287d721560b6c0b587e90f16033c59781c3021a075c4f38ed30e0610040b381ab1af5075e57986c505861f943eb836304ea1f9c43a8741042e13e411290c320162aaa0e1cb03131a0b0c3f287d721560b6c3f388750d8a2cbc0f084f921463d020b5c47b019f49dc5818b2f0126263446987b7012649dc5818b2f131a234c06783671556029c51e809315e649dc5818b2f25f61f943eb816b166640347fc416782aa085c1c48adb080204ec1b980db02cd06ae1a68a7c82d749dc5818b2f01262bcc4c68a3d25f61f943eb87ed0f26234c0b58aab06ce1eda0b5c64f032a17ac93d884709f21b047c381eb06c1024e93b816b01262ccc32786d10386211a049ca3d131a2c0c597838301262aac2ea80cf925a2c5a049ca3d110e1fac43487e710ea1f9478d87ed10361f8c3bd879307061b7c1ac8741042e0e2449b829d03ae468459481c50a26065c16b84eb04f2033c15d86c31c6e071c04980f101560a4c3ac416b835649dc4c68b03165e000c599821b07022aac030816b0fca3c6c0eb88be82d705540b5840103fa29f210dc98d162e032c93b898d1606085c5978fb90fd621a43f6881b0ef606cc3a0867b162e3f5c07285f1125a11442278a7d012200bc30585cd0a9e46141a6863f10ae2ccc3b785d50165075e13a82831e622b0a0d5c9e70ec228f426d8b2f24ee2c0c3a0898d002e075c561834f0356086c8358aab0b92032c58b421b927a3d0a0ebc9e716061d043b08a3d131a03242e48aab069e1a645998b61110e32bc3f580a703ad0836203813e83d70b6c11041a98b4e4c4a067c2d709d613847f940cd841a2522052c0610a99017e15583a5062a4a6c0f881f3043a018433480cf00be018433483a70e3249f4103810705aa1b8c06c82f304d6480c523405f802e017c030821d0cd2033c1e4843923561274311929b0ad2036493e92b303de07cc00c8455010e02041358a47019a1c64052839a819b005c02f8061043a19a41e48439235615a406c849d0c464a6c13581f3003249f4523833f256607bc31584552336086c151847315fe255c0c5828908521a3c066405f80c2087433481f3253606a406c8569229e0d5400c8747067e017a0d4c061043a19bc21a8b7112ae06a413740cf80c249a40f580cf020e036413941eb87aa08744f48f39067a006418e41a98d162cc2067c3d523be033c2f1802a819f06a406c80ce83531d1c1d640cf8e8e033a099c717074d036621e80d90b3e005c030843908ea0fb420385a70806159422f903f0cae487c17085ed08aa1a441798485026607ac12b8235155e06a211ace2f004a0a7c11a82a085c3018421c859f0b4e03642b2845f0cae115417085e9149a1c92170c40703c2169c2618a17155e0b8460a85fa8987009426186a512ca02b44d244c3919225944fa89a513f2278c10685fe88bf005c030845f229d11d600b80610b3e169c16a845f8bbe08fa1ebc55b02ba0f5c76241e38a1a030490f40f5824a03d20b9c1250e69011e326874309aa11d40f183c9008e186a0b6c125033d01fe030807f02e605b457182e908bd12f62d1916d218237120bac175043d116e009906683b304940ec44198be649821d9c4e705c646641268ecb0db20eca1f0c5a714750eb62a586bc85af221c41c84ec8527032c1b982930be2) (ReplayFast.packedGroup 6 0x2bb2004c385033206746f583f91d1a36c46978031108a1eac3c2876702fa0024742417d833a37ac1fc8d2f1d1a06640be83e51ce906666d8819d1a5e05740cc419d87f60e120ccc3f71d09063e00784030cd1054e6f58ddb0dd237b2088c099129a43ca083c075130e057c4e6400d837a1e143b7800d0221023e72383fb1a4900be2d9808f005e01dc994875f0ec61ed43d082a7033218da07ac64f008e0014383843b0db60ac455540d5801e0892066c4cd056502161a0831c804304a40424015802a0082056c01b04a1022e0aa80cc80cf0a740d1405f848e019a012c55b047208b47df4019876e08042214007838a12040a94005803202b404580610556001421f8006800b0aac06c81ab0009001e02f80190bbe0aac21c85e5004a03d4056808b09361b94003859f0d0209ca003c9b70dbe09dc12b91450c1e189c4ab826f0c7a21c443b88790f8a1fec3d683bf1bba391c7208449046e34a40038039010202245b683011ad60ef405b40258792022a00cc2ab0032017c21f80ac8033022c06a84cd00c20f2425b8455004a0064030927d241203d43a482ab015a035404584cd096e0c8481f852e81ab006404580ad207e01841e480f50b9a03540838957059e2abc0ce8a9f03ee24e2083c0d5011602b481f83c901ea2b9c4ab40d5815a0aac21f401981ea1d2404580ad00c20f24103927d0556078481d81070ac6036419d801906b6091c06a8679058e0b32083c0ad0556018404580f503c240ec3a4903f0792081c93e81d504e6021c0838533060e14fc33c8121099a3864222818e820f02b404580f5207e041a0f0d03f0b86041e2f6810683ab269c2a240f5815a022c15583e0819f352c6f48ddd1612377a056c0cf015a018421e8240804b0aac2e680250a89033e0568657011502b6030808b055602b410684d709aa041a056c2ab011610d446c8a8b096a2dc2045c0cf07d602b4067806108061014555808b24f20c0c53e408b815a024c21c8425019e1014201843d165e022c21a82ab0b9a08245998367162e2cc487181e10be2182459484dd10d21b0c24f838d15b502b60f5843501ea033c2e6843d080610141f58209015a265c4c485f103aa0edc4c2837f24c108262e68d6b1ae633fc3c08d6c83d703d400180cf055617344b68a4903aa28bc10b87410806101451b80cb0be218244968f0714a221941528f1b060a3cc45258a1d0652283c0f58a2081eb018455540cf81ea10d4030843d0556033c104867704360fb4203823f06ce2aaa11fcd6b1ace35bc6bb8d6d19fe15740b281828437094c5984209855604fc20386bb0795033e03080cf229e1be402f8355086a10f41558a7d01b21ac4968892f04122704332823e819f033c07ac061000603d4049914e81eb0aac21c8061087a03d433781068147028c10d436b836a05aa1b4c2190a6d0d868888dc486b345f42db825686af4954427434385f205ac17f433f9512283c5398fbb0fda29ec4048974867b0b2c1ce4201842e25b201fc41f040200fa199d1111a52388c23486cc802f005c28442b3802e0aca03fc01700fd011e00b8046863b005c1d94021802e008211fc017047d093e00b824e8613005c23540bb802e02ea182c017072100b600b802c85d3005c4e342e1802e19c216ac01715c504be00b812e850b005c14242c7802e23c2161c01709290aee00b869c8547005c59542a1802e0d0a14fc01711550a5e00b889681cf005c0734293802e1672140c01708fd05ee00b817a84ef005c1844141802e05020a4c0170291095e00b8304846b49ac543422588060f420e1c38b038507d684984f480f7045c5aa8b8b03ea070407890f100f508860489107036616c43f987f70ffe217c20b84a9191902de05b821f05d1087673786e91ce1086e38681051332414a108c1650f1d080e2b0870083fb04943be41fb802e23047e180d083f30e3c16341f7870210620f5c24504d1079e22889c50156174477141e1824a10720ecc2b52482164c42b88590ff61eb41e284571bb9075e8b682310b4600e46c841d585564a6a0e7c4370db5070e0ca81ec835b0abc27241ab8c8a081a0d3c2ab057d0096012843d1c9906861a6879e833f194c476419d8a4a27e20cdc74105022a920b7c273151505660b7815882d7121c282416780c21baa0b1c555260e232a0a2d13308de0be2096c2011d9902ce3748fc88143100c1fc8956807b05746d3400f801e0aac97c800f0aca1ab401e834b07520c3c32d849305ea0bc415584030876055422e81d905620f7c50b91111b2e06f46a5400f8806003c17a80a10c46149a050c2f5007a100c0cf80a105ea003c2b286ad007a100c178834b068e195c1e485a9230e12742be84d301660a740aa845d16aa045c0e08a0e8167055457f847308ba1d2478b82dc81430bd41558202801f0bd41fc80a1007a100c2038f3d016616e4356856505e22404155834b068e067c101830f25b6461c403800f22362e2c15b8aed142902ce01e8403080e3cf4356856505e20c942c78219043a0d2c187800f17160da44b540a1807a100c2038fcc807b00f41558403130e263a01ec0b305e200f448280a104ce0d140a283c90cae04b41b58b8b02ce1c520a2c03d05e21594050859f068a02cc3568325080618cc2c781450a860f0c007904d03f238240348b03165e12e432e8162828b)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c0e6835123f2419c821807d04e6100c06a40f981a20e9c1d2871903de0dbc4888b5104d214ec4be825e81ef1b443a2849881af385c8888eba819f22444e989fe817b012c92085730d1e040a051c1b500cd02360428405009604dc0b09233011a44447388e6d063636aa046c2431b2e37b46ee815f183a1fe441984ca810b01bc03ac9f3011d019e0d69130809700140cc80850baa2cbc03382b1053a2bb404c81990096033c04285d5037a109c03a82990e1a03e203ac29d00ce079c158808d01ae012c0678aed017a066404c91f9014606f406a849d00ea034404285d50a763d1c230926d129603da06ac49d0c46003c0c780d505c2091414888168147019c158843b033202142ea8aed0096033c14e80a301f349b472d82ad1bcd019e06b8199010a175405e8aed0562012c06780f905ea019c03e8a8881f3066404285d5165e02344c380750366035c0cc80850a1a0f2407c82ad0dda379a07ccddb1a4e080c728408d80ea035c0cc80850baa02f41588437080606fc597843b07d611dc0468ddb1a4e1e54729408d83320ab404640d780960ac4576829d0046035c48881110b75035e20282b1053a2bb4488804b0046020406b809916da066404285d5130e03e45978ae70a1a0f2470c40f9809603e41a6802281f30ac414e8aed1222012c0118199010a175405e89cd1ea24b4412281e50ca62cba06bc2b115da0264174408585622bb404c804b053a0214011891101020ba4042819901ae0ab41fd8b8a81af0ac421b80851bba376c1588aed0132012c011819916da03a403a88350876379a042c0bd05622bb40cc804b019e0a740428403001e063c03e806700ea041c1e489fd0ba607ac68a8ddd14ce002c3c7408581ae02f402580cf03ce0bd44e68f5104e60e1c04289b881af012c067807501ae261c07c8d1502ba27e207cc199055a044c5c540d780ea02f415884370332035c244847703c202366ed8ddd1bce02346f140d78096033c59940bd85622bb404c8199053a07042ab80d700ce01d405e8aff23f2090c07c81bd0942128c5c582ad1bba05b40d1862f09be208207cc2b1053a02f4576809923f207040cc86e9171502f606b850d01ae019c1588aed01320a7417e8437117202f44769327084e042431781fb1041019e1588aed0132012c14e81e702fa04ac033811f03a204bc334817b03bd035e1588aed0132066414e80d703ce05f495389cd1ea2160c02580cf0e5e2c1c196808481af035c0e081990226090c0f58ddb1bba378c4bb8f2a81af0ac406b843703ed035e1588aed01320a740f3804902fa4a9c07f814500ce07445b581491522041406b80f883ef0704158819900ea2cbc2ea82fd23e6137c21d81eb034637720f5c19903c30ab45c441c1833239841568dec8347376c6f381c1078d05b679587f910c647740f04113886e0ac2025c1f7000a0ac45768099053a012c833843b02d9012e0fb8005056210dc02581eb0312003c03a819902aa10ec07b404b83ee00141588aed013207ac14e81130312012c0d1843b09461c1c1a387f11715068e0f581f702263cf41b4404b809647e410c8296822707ac00282b115da026403a819902aa0a7483381b3086e090c08987830ff23cac0d18ddc83ef07ac0028075056206640aa84370876100c07bc2b517160ab46ee80f71bcd07ae092800503cf0a74158904515d90756734868b1ce1033e0ea800500060a7406741d5800a0ac4002829d0006079c0a1807503aa062c5c581c1000628f20f3c1d5000a4cb20f0cfeb1bad075600281bd88760ac2067caed094e0ac2017c7e50fae1fb43bd883b191200bc65d40bb814e409c067408580062d3419281bd000a000c16c8b4b16221d041938a8d15ca169c042866d216e2bf405d8acd156e0e8478e9056837b000c4cd82291321007e19684c1027a197c8538757003d06b638c828081db03b437484150662184c308831e82e705cc07a8a8c82e705cc5078173003219ec544815512ea29cc1c18fbb14f61fb42f892eb125a206c0f3833e83570fcc88885b11cc905be5ea8dde820749045e785950206216495d8ddc82c30fec1fb86bb04a605ba078c0c904260ee2046c0f110690096155808d080a0092046c2f5011a17d474783ff16b639c2046c2ab05ea253c0cc80391a6205f40198ecd0f561e9c3fd885f011a10ac2208e7d0b063ba2046c86b1ce100e60128039033206ac0468b53084210cc73e85791d15023617a83f7033202348138d28811b06642018273151200e425d9027033208e43d287510f4e217c3d587670f461ffc24884030ab639b4300808d1cca16c41ed8579095a176c0d984a91cd502362018e6d1c8e30dc206808d07d6398a046c74d0446015c8779135231e3c3409e8161019602340bb41ab807212ec0cc855b19fe3b343d587fb07ee21ac6b5403983320abc1fb85bc804b0fdc0cc8feb1a5200cc01c8e6b0dce00947328f0903470ab4728402583323fac01c8e6b0dce109c0128d6a80733fac01c8199087635ac0cec1ad0846399201cc4790916123c0cc85571fd639ac73386e70c2a202c31e803910f235ac3d6812b053a08ca0ccc3791cde06641fd8d2e8333067415887650332108473d41999bd606647468c870f561dbc3b2819d1aea00cc2198e890d92397a0cec437070906661fc838482fb018c024829d1dd6) (ReplayFast.packedGroup 6 0x12f43d187af068a098415592f51fd60fbc10f8e690db602e45b6806d00b6061c0808b591cc501c62528e631e22388a036c2c11fd6398c8208e22805f0fec202806f00ea101c7f5804b24660fbc1218e6308b239b2014c2c5049a0b4c14f4017867a0a6a009c06f00ea0aac0e480130046005c074815502f20fec121804b1d9a3cdc08b400181aa00042598a0e800300bc5468975009629545448739136a1f4400f802f11de02a404585f30192031c0558071150e1b0c0008a6b005229940d7806c800303242f9838f0e720df400080e50ee61dd478d87d7072a0dcc43a82c90272037a038c0c9071e23bc3e88a8901ba29ac49a800101ca1dcc1b980b114f900061be80c90be60e3c39c807101c61f043ee888f00020b2406fc89d01bd038e3c981ed02ae17e206ec0c9151217cc3e891a104ea07e409d802914c902ae06488eb11de26d43e88a89032e06440c98195150e29ac8d080af0f823c6c3bd886501c6039486880ab036e01c43a587a30472376a063c0c9151217cc0d987d1000a13e411a8a7d14f602c40638195037229ac071877323423c6c05740c781920e3c06e8259051902c609d813d01622992054c01f1ffa29ac1be80a914f902c60d88a8481530f245c54057814e1b6a00fc9b514e608540178a8901b62a344ba88ef11d6283c44383830fd21fb43f5882b0ef6206c43480c7151629f41e48a7b125a4bac2288edf0162173c2e880a901560f3c2b9805700de163c399801f1509031e01789b501b62a345398a0f110e1f9478d87ed0f260e0c0258a5511d625d410a8a8901e6299409d80f7015e46841898a8704f20b5c0e384cf1fe602ac08780c70196060207bca8d110e1fb44ba8a6b0386032c53d40f38672024e04980eb808e28ea06dc04b09662952066c1e90fca3c6c15b80af84ea0a0c798808a805f012c52a814714f9009e04c802f004e29f2017c09100320334057809900c206645458a731512012c0458975151a23ac4778a0f070600ba066c04b03a648cc1e48a7c815f024404c808b028e25cc03080ae805f03243a0827d250a1a3c2a7859120da0ff48578055005d02be00182b704ea2a24539874120da3cc492f8f1b04f61f9491e92848133012c04c80d48123024406a809b8136024402589c2813702440258099a07e2aaa048d309136a27d44b2808b0192001436d8345056e029c1d2827504163f8a045c0db14ba024455e808b1fda2b2c00282b705160d444e4834500524b9455c81ef065602148be80ea812303cc4e4804b151e024404c8acc812303dc10a8ac907122b2c4bd890d12120cb418587e90fda1f943f3878b0f261f8c40d887501f228741c18ac3019a2b1c27d819705ae09e405781c7012202ac266809b1f8a2b12066c97b000a2b2428180cc81f3012c2598a8e81ef03dc26a8ac281ef29742d381a1158503361688abe815f13ec0e3810d015d022e04593091391022e04580f91599022e02580f7011628740aa8a5d02062a3c5618105127244c436d8719017202fc066410595762b24565837d032a1ce43628a5d000a1b6c15b80bf04ea028c1b18ab902d21f6a081c74722622972079c0f314b903e69348a5c81ef1e4452e40f3a07e2b0a075c2e104e5036e0258a8e8187012c0a984372222087458a40af89f602ba04cc147158501b693b8a8a80c71b6c243809900c60b5403f814113d201b2031c48700c6026402383f9018618e4208857f057648e405040c395160a740914063824a030c0e581d10182018a061c005024a0afc33440b18be2204a023c407000a011c15b85a70ded011e02381bb05fd011e06180470b4e100c058813f0096166c2d0800507f249dc0cf844d0a8a48cc4c5816505f2012c15b8b15116e0d941ac40c38b4e100c09f84870096166c2d0800507f24bd493b80f5018648ac58a8f3906b21202061c2f90163169c201813f000a093c1ae82b6807b059401e403b85aa062201cc6d708362c3a012c405004a00ec02580b107ee0fac0b791110a8a15cc6948c870066404c38287a306f619ec0aa874d17a600e487640b18806009468a8dd900760fdc1f582b51bba377c612857300ae1fcc40e83bb0e9a19ec344815521da37b401cc4a50161009601d80390806012c25f810d064a0aac17a802503320fa46f68bd71f4e101468a83f707d637746ef8041077e3f242b980570fe61ff43fa85d90a5616bc2d885ad0e9a1da43a886030c6a43b433e92e302ee0eec18884af0426472201dc403009637a41fb878c807300140cc848b009610141fb843b007200ec6ee8d4b04fe1ff43b884230442378204bc325012e091413840b380962aaa010c0b3004226ca059c325016610140fe4021864a012c09880c309ae086401087b302161c6c1508f77149d030e02581e3135502ce192804b0a3e0b0c52740af8d8613ac7a084530c6603ca04dc0db06e6055c07588d6812f09cc440409584b6190c3a44063861a04fa024c04900c6030c04d80051dd602541a2845b05de0bd402581990a1e10dc1078323162a02cc5e940958092018c0618095112a056404b80af027d025e898843b00c6012406180f707921c5c08d8745012e012c1d58255168903de03190bd0285018e0318f50812f025c06ac04b14a9025e1a28f51068a03548219045012e04cc1b740d5868a0bfc1a283a70e2e0d1421d80f701f2)) (q (ReplayFast.packedGroup 6 0x36006803300b500360198ec50f52218c00682f5003e0aac025802b084e10ec03582a91d7a3ad41158f0880d700247498ead08da23ca015c01f001a00ac0a7802500663b143d1874d04c6007c1a5834d07da01b2015c0330056109c035402b801a007c02580331d8a1e9c42f82f5005600942118e510f1a39c43748ee10a5616c408e8eb28057003417a801f0556053c015406b8556003402582f5003e030c0d5400d800e007c01f8ec50f561fec8af800c80b74584762400d801a10ec00f8e5100b6003400f8e6b0826109c732400d800e007c01f8ec50f561fec2ad800d1a4e0bb4003855b001234346998d0501de330a006cfeb00d6001c00f803f1d8a1eac025805b02ba35ac0068e5080d701ac00f804b00120bf40a78d6b1b5605c47358e6909120672035c06b000e007c01f8ec50f561fec2ad8fa480d7409c6a0405b803e36aa026c007003e34a2024c2ab0331007e21b82ab003e0bd40d384330057012c3838583156d007e21b82ab08c5004e1fc8dcd0842004a004c009086e007c0258005057e2952014c0070312000200fc009086e00241fc800704e60aac1778462802327b4098821e8013012c003802900220aac177803f080648cc00481db07ae045a008c01f000200a40088007080604fc0c482f3000a011c1b58ae9061e02b42e5401f8052012c003801f05560bbc1788263031a0ccc2018028803f00a40258011000e09a412482450806007c17986250aca03640c4825700b60a1c589843100560c542c28aaf014100ae201804b000e00ac4d3401f800a00a4008800704d2092400f85a500b5007e025818d04661ea44318029080600440038269048a01241a891e5003e011c43740498022001c1348245162600a417f804d0806012c035831500921614557870880d700440038269048a012c0c682330f52218c01482ff009a011c4d3801e809b00440038269048e00141b54029809a00a4026800501aa00440268001096642f40258ae9222248f4728405b85d6095c041829108ce403a026c00704e60bc4155802f809600ba00fc5cb0c1e07fc8888094803704242388c0f1625004600882ab000e0bc4177818d0096006c026801f06ae0cca026c4030022006c014c2ef05e2007e02580072222262c1378dab1cda0d7c0aa80008037012c00882ab05e206341778007066a006c00f82630665007e0038bc28037100c008800705de0aac178818d009604b43d4886304da01ac11d808b1712012c888800703320a240ed826f1cc6058c4468683118619f430980d28023004406d8011003612cc09880b28037001c139804b0806062400d83b51385006e003827305fe03642b282690b020044026801b011e027c15b401b86320c5c1408285016a29ba008c0110036007685e80008037004400f8155004e006c01282f3008e1aea00dc011000e00040aa818909b6009a008c04b000e09cc00d82f30806004404d911100290046003801b05e609cc201818904d21604312856504ae0364025802904be112c008801d045e0bec0688ed9008e269a014c04b000e006c179803f04621e9c42f827304d21604312856504ae16ac201818901b20b6c1718029142e06641da855b137e26f431685da8053001c00d82f304e6100c0c482690c4a01c200dc05b0132016c17f800704e609a42c08029000a097c00d80a880530bfc094800704d200a400281b50131016e17f800704e609a42c0804b00b6001404e825f003602ac024809081570014054c0fd0151027602582ff00b600140c682330f521f541cc800704d209cc180824b06d601240ee832f004a012c88881d480b70bfc07e800704e609a42c0804b013a097c00d805b000a02a406889a71db102a615b85a5014b027c1ac89ae813b0bfc0038269264a0b9c1258317013a00141b5804b043e1cdc5918ed8813b0094003827301ea3ccc4948293000a087c04e82dd03321cdc6b490271ca10276102816a812349dc04582db0122462404e82750b1e2acc4bc85f31e623c6c4328813156d027676391a1142e25e45498ab513862ac40cb80f0812349dc04582db0b96150c14a80911d8e25e45498ab504ca03c204ace9f111a3a82047c25f06b2007493f4071862e093400385e713b200a405c82bd043e027202dc0070cd5005600a8d251a72057c686402986320a0200acdb51d35004e2bc8dc6800f001c04c801300fe001e1fd80070026000400a8345009201bc7f5808f000a004c012840707de192c0258199246602f473140159fd600040408007002601bc014805b011e0054012804b058e03ac05b89a702a2097202dc0050096004c17a802e8053012c0038aab1fd60004003804b002600940378131080e0fbc0eb8d6b03421e8c3a6806d04c2023c34a83b0802b05340a140078002018497a80810026005417a834502ea1b6c0b38119024203fc07d83fb084e10ec0bf84f124f62ba400340158002018497a80810026009414e8045002e0fec1f78029026a005402e402980c206d4163401780c24bd40128047147602947f68677035238347a1826b026a47bc9158095005203ec15b836d002d00be7f581991ce20aa458a4013805e016c1a580d5005e016c1a58407064a004c0d3405b805e0f04203800104c2012c02d840507f60fbc25e87a30e9a01b60258feb00e2097202dc3fb00021014017804b080e) (ReplayFast.packedGroup 6 0x6a006c4a3085e00bc035819900ee013400284648007000c00680151ea10036010801d001a000c1a48fed06a628ec7b24021801a007402284050006018403f8001226249a436d808102ce06d438c871701ce04843a78069005a00fc18481c4801b00540018061053a003400e8405011a42f417b8625253649dc15b83a70086008c21687190146256c2b6814b00b9005e9848000801b000c00a8061002e42f400682b7003a008c040808705ee06d4033895b0155007600a82730006005400e4017802a000c054809d00f24c240308799079a023c0004015800e000a009c071007a016c01a890f0055000e00a8003039e008401284870026003435f80170001008600a8021001a018415b81cf000606d417f82f70ade0004321929102ce02044ad80ad05ca02aa010c013000500560018015004201fc13981728043000c1cf8173002b0d3c001c003010a009c01280710d1e00540108325001a08ec000827300de018424392f500622c34915802b00b600a41808ef905be1f2c33f87c70ea212c42cb4029864a00a2018c003064a0084013800104e604840b34027800600540108325000209cc0378405064a003411d808500d601c4347815f13be27ec25889668043055400a9213004d0056001801500420094030829d0332021404892f500e200043478099012e257c1c9812700de0fec1f78077006a02ec872804901c2214442a84270ee61ed442f802f0fae32341138ff88043000c00a802100020264437402180c206640018325002a0034042806b01220f34000827301321014046895f03ca0e4c03886490cae180c0af868f011e02b406789df018a0ae41bb8946802b018400192130042024491e8008801b09ac000400380a2073c006803300c2005400181b50062009424382f5161a01c436e82a300d100c600486df00c2192c03b8199053a090c035803105e2016c07791c70efe16c40328423005d00c60d3806109050056042800d00c2005401282f500e201340028687166d005603581cf00ee02140308199002a0bc436d805b001203bc01c401580ee01840cc829d009a069c0189233080a014c00a8036806301ac03b804d104a0022006c14700a2018400682f505de013402d80050792185c1ec8076801b01840cc8085006601ac0068023080a020404387110a6201c401e85750062013417886db00b6002407783c900ee00e641a803788760192018c0610d0e016430a86170056016c29a82b6801b01840cc80850a9e00cc14e80530062025403883eb07ee0b3c01c803500ee15cc1e28037011607643f987fd0fea055c300874d0f0e1d448c780cb0106015c00640838062020c0768008812b014c018815d079201dc1e28a670ffa002c3b48586806712cc019408b80a600d40c180768067014490981d300c2055490986db086e0adc053833714e6022c0378a89004e1bbc019896f12d20dd4004408b80c20adc909815508163b740138033001202845028095098d006e00d808a814b0b04052409b8582026a013c2c1004d025e04b808a800b00140a940ad867a022a055c2c1053502a60e6808a81431624045409f847a022a04ec89b0115026685b808a812b1a5c045409195d2022a047c39d011502160028de8810700145eb407b800a37d203cc2cb011501de0028ddc80e300146f2406d800a37f2035c0051b2d01960028de680b700146eb4053800a3452028c0051bb101360028dec809300146a5403f800a385201ec0051b9d00d60028dde80670a0c045402f800a3782015c0051bc500a6297808480330b3c559819b156a2a4c4e18169205e2a8200ac03511461b9c2958fc880270d341a78000801b463c87791850196422c3bb86e0801300146ed4007868a0d1c0004005800a003400980070012009409f81990ab6006400a80b9001a00040258007222248cc2a28d2907ea007e027803a802b00340098007002a002200cc009086e00340038013002b009415f813e8013066402580152222001c01f800d0012012c03287ab0f0a00040aa8e41239636aa00ac00d00260fdc01440138026003406a4013857e004c21b82f5005d004e0068001057e0d3c19b8347017e06d40a083250096002400382fd001e10dc25e87ab0ece00540c2820b001a29cc15f80c1056e00040aa8a890096001c1d18feb0fca34a40098f1b015e01e200ac2bf00120bf400780c1086e192c0068001068e29cc544832500962e2c21d807b08ee188c00a8a05019a25c200ac00d00121bfc91e40138c960034539800700320e8c3f487e50f9e004c91e8d2680271b341c4800d1516102432c805100a6085c84b837314be0654501400d801a001c13983f900263fac6944013800a00540098033001a001c025802504e608c41fc87ab0ece3fac06b8e9f25fa0fb4758401580663b143d58767009200540068007003e0fb4139401f801a012c01989570a8a4bf40b74015804a004e019800d009608c43d58767003e004c00a8049226a00ac7f58eb107da3afa00ac03d1131004e006801f00260054019804b04621eac3b387850b3201da00ac03d02b63922009c01f0056004c019800d000e012c11887ab0ece0d847f58015226a0fb46df401387f210dc21980128093003400383f904e500ae00680070cc1007e006843e8027004c6a4400d8092007c003800d1a4e0ab4864401f809a))) (q (q (ReplayFast.packedGroup 4 0xc0258687156900360058335069a000c25f832500960062005c0510126000c0258b228007000c2038003002a167c005800d00223d4494d85650806011c1fc8061053a4c2489886db074a0adc0da87190e2e01f40f781f30c92023c7b9809b03ea0ed42438497050215141f8818a80230044005800d0006018400a8f510b3e16949848269090e0adc25581b505f2028c09080a5013d005600b800a8023003417f400b8016101c001400b80c20054001800d008e0fe40da840300360044005848725ea10440cc805300ee01c4108804f058e0454437400b8006006c201806107f20664029807700e201ac2ac8f8f00160842008c003001a100c03082b705fe004413480628023003417c8061036a0d0c17f800308061b6c15b8015034a004402f80008037003402840158006003449f801507f201840da8199004a014c03b80710076013c108401582aa000c00683f900c201d4036807b080606d400f878e801b001c001840700c20034001800f07f200161778077009a001402d80410fa50036006840300050036001800f07f2003403082b7031a16942cf833505fa23340ed806b00ee255c5a1802a801b000c20180010006003c1fc8a73064a018414e833705fa0adc36d8275001a2cbc035819900e201dc0298009009a1a14039802b20da) (ReplayFast.packedGroup 2 0x360018aaa8017000c5574009800a135c00180b2800b002c155800d00e200241fc800f04c6099c03b804d007a014c93380550ffa1da42c3800500d50026001800b00960aac008804d00120bd403582f1001a01c40cc80850a9e2aac32b8095156e09841f786ed002611f4032401180160d340068071010a)) (q (ReplayFast.packedGroup 1 0x12c000800f074e1c641d281f1062a01c41d7800a800310fc00040058006012c0048005069600444f6800c80230224002400380060352007c0030cd1) (ReplayFast.packedGroup 0 0x60004025903f001900060028007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26693 : (runProg 6 (evenMask 217) (s26693,get4 s26693 0) p26693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h48 h82 h88 h90 h94 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z5057 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1860 100),(R Z6232 u82 82),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2860,(R (R Z7238 u82 82) u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u100 Z177 100),Z3861,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1048,(R (R Z5296 u20 20) u42 42),Z1048,Z1048⟩,⟨Z2170,Z6456,Z2170,Z2170⟩,⟨Z3079,(R (R Z7557 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z446 65),(R Z4302 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z5733 u42 42),Z1341,Z1341⟩,⟨(R (R Z2373 u38 38) u42 42),Z6719,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R Z3225 u94 94)⟩,⟨⟨Z611,(R (R Z4842 u42 42) u72 72),Z611,Z611⟩,⟨Z1515,Z6015,Z1515,Z1515⟩,⟨(R u113 Z2624 113),Z6977,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3701,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z5123 u48 48) u112 112),Z811,Z811⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6312,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3980 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1082,(R (R Z5369 u48 48) u112 112),Z1082,Z1082⟩,⟨Z2187,Z6539,Z2187,Z2187⟩,⟨Z3101,Z7651,Z3101,Z3101⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4500 u48 48) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1392,(R (R (R (R Z5832 u48 48) u103 103) u112 112) u120 120),Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R Z6782 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z646 79),Z4909,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z6080,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2687 100),(R Z7048 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R Z5176 u42 42),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1968 102),(R (R Z6368 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2992,(R (R Z7491 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u102 Z293 102),Z4114,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1129,(R Z5486 u103 103),Z1129,Z1129⟩,⟨Z2252,Z6587,Z2252,Z2252⟩,⟨Z3124,Z7767,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),Z4676,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1429,Z5862,Z1429,Z1429⟩,⟨(R u113 Z2533 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z690,(R Z4945 u42 42),Z690,Z690⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6135,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2732 113),Z7132,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R Z5236 u20 20),Z1004,Z1004⟩,⟨Z2110,(R (R Z6394 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u63 Z3025 63),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4202 u20 20),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1260 u26 26),(R (R Z5643 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,Z6668,Z2300,Z2300⟩,Z3183⟩,⟨⟨Z582,(R Z4740 u72 72),Z582,Z582⟩,⟨Z1470,Z5968,Z1470,Z1470⟩,⟨(R u49 Z2551 49),Z6941,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3352⟩,⟨⟨(R Z722 u94 94),Z5011,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1817 u103 103),(R Z6188 u82 82),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2788,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2788,Z2788⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R Z5065 u20 20) u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1864 100),Z6248,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7246 u82 82) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u100 Z187 100),Z3868,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1057,(R (R (R (R Z5307 u20 20) u48 48) u112 112) u120 120),Z1057,Z1057⟩,⟨Z2174,Z6476,Z2174,Z2174⟩,⟨Z3086,(R (R Z7562 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4353 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R (R Z5739 u48 48) u112 112),Z1357,Z1357⟩,⟨Z2384,(R Z6731 u82 82),Z2384,Z2384⟩,(R Z3229 u94 94)⟩,⟨⟨Z615,(R (R (R (R Z4879 u48 48) u72 72) u103 103) u112 112),Z615,Z615⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6028,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6988 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5134 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1956 102),(R (R Z6352 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z249,(R Z4028 u72 72),Z249,Z249⟩,⟨Z1086,(R (R (R Z5393 u48 48) u103 103) u112 112),Z1086,Z1086⟩,⟨Z2193,Z6551,Z2193,Z2193⟩,⟨Z3110,(R Z7694 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u90 Z499 90),Z4512,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1401,(R (R (R Z5843 u42 42) u48 48) u112 112),Z1401,Z1401⟩,⟨(R u49 Z2515 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z657 79),Z4920,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6100,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2695 u120 120),(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,(R (R (R Z5187 u48 48) u112 112) u120 120),Z950,Z950⟩,⟨Z1989,(R (R Z6378 u24 24) u88 88),Z1989,Z1989⟩,⟨(R u90 Z3001 90),(R (R Z7507 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4126,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),(R (R (R Z5503 u48 48) u112 112) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6600,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u79 Z550 79),Z4706,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1433 90),(R (R (R Z5869 u48 48) u112 112) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2537 113),Z6898,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z695,(R (R Z4962 u48 48) u112 112),Z695,Z695⟩,⟨(R u102 (R u100 Z1749 100) 102),Z6148,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u113 Z2745 113),Z7163,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5247 u20 20),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2125,(R (R Z6400 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R (R Z7526 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R Z4234 u20 20),Z406,Z406⟩,⟨(R u90 Z1267 90),Z5652,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2315,Z6679,Z2315,Z2315⟩,Z3195⟩,⟨⟨Z588,(R (R Z4751 u20 20) u72 72),Z588,Z588⟩,⟨(R Z1494 u94 94),Z5979,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3359⟩,⟨⟨(R u15 Z734 15),(R (R Z5039 u42 42) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1848 100),(R Z6199 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2798 102),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R Z5070 u20 20) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),Z6264,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2914 49),(R Z7267 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1064,Z5341,Z1064,Z1064⟩,⟨Z2178,(R Z6496 u94 94),Z2178,Z2178⟩,⟨Z3092,(R (R Z7566 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R Z480 u26 26),Z4422,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1370,(R (R Z5749 u48 48) u112 112),Z1370,Z1370⟩,⟨(R u102 Z2394 102),Z6747,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z619 15),(R (R Z4888 u42 42) u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6046 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,Z6998,Z2652,Z2652⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5146,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u102 Z1960 102),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2961,(R (R Z7407 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z270 u38 38),(R Z4044 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1096,(R (R Z5408 u48 48) u112 112),Z1096,Z1096⟩,⟨Z2212,Z6559,Z2212,Z2212⟩,⟨Z3115,Z7739,Z3115,Z3115⟩⟩,⟨⟨(R u90 Z504 90),Z4550,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5848 u42 42) u48 48) u112 112),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z669,(R Z4926 u20 20),Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6114 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,(R Z5197 u20 20),Z960,Z960⟩,⟨(R Z2002 u40 40),(R (R Z6383 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z3006 90),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4158 u103 103),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),Z5596,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2276 100),Z6615,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z4714 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1437,Z5922,Z1437,Z1437⟩,⟨(R u49 Z2543 49),(R Z6907 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3320⟩,⟨⟨Z708,Z4989,Z708,Z708⟩,⟨Z1782,Z6168,Z1782,Z1782⟩,⟨Z2764,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2764,Z2764⟩,Z3579⟩⟩,⟨⟨⟨Z146,Z3842,Z146,Z146⟩,⟨(R Z1021 u88 88),(R (R Z5261 u20 20) u42 42),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2134,Z6416,Z2134,Z2134⟩,⟨(R u127 Z3057 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4240 u20 20) u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1318 90),Z5662,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2343,Z6691,Z2343,Z2343⟩,Z3200⟩,⟨⟨Z599,(R (R Z4773 u20 20) u72 72),Z599,Z599⟩,⟨Z1499,Z5992,Z1499,Z1499⟩,⟨Z2594,(R (R Z6955 u24 24) u88 88),Z2594,Z2594⟩,Z3380⟩,⟨⟨(R u79 Z743 79),Z5045,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1852 100),(R Z6212 u82 82),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u63 Z2814 63),(R Z7222 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z785 79),Z5086,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1897,Z6292,Z1897,Z1897⟩,⟨(R u49 Z2927 49),(R Z7290 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1074,(R Z5356 u42 42),Z1074,Z1074⟩,⟨Z2182,(R Z6520 u94 94),Z2182,Z2182⟩,⟨Z3096,(R Z7639 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4466,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1382,(R (R Z5822 u42 42) u103 103),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6753 u82 82) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4899 u48 48) u72 72) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,Z6063,Z1606,Z1606⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7041 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z889 u26 26),(R Z5172 u42 42),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6362 u24 24) u88 88),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7442 u94 94),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z283 102),Z4060,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5439 u48 48) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2238,Z6571,Z2238,Z2238⟩,⟨Z3120,Z7759,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4658 u42 42) u48 48) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1424 90),(R (R Z5853 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2529 113),Z6843,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z680,(R Z4936 u20 20),Z680,Z680⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6123,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z7116,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z965,(R Z5207 u20 20),Z965,Z965⟩,⟨(R Z2104 u42 42),(R (R Z6388 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u90 Z3011 90),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4176 u48 48) u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1181,Z5607,Z1181,Z1181⟩,⟨Z2284,Z6624,Z2284,Z2284⟩,(R u127 Z3165 127)⟩,⟨⟨Z569,(R Z4726 u120 120),Z569,Z569⟩,⟨Z1447,Z5960,Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z6920,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3326⟩,⟨⟨(R Z718 u94 94),Z5001,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1788 u36 36),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2777 u38 38),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3849,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1026,(R (R (R Z5285 u20 20) u42 42) u103 103),Z1026,Z1026⟩,⟨Z2166,Z6436,Z2166,Z2166⟩,⟨Z3068,(R (R Z7543 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),Z4266,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5696,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2348,Z6713,Z2348,Z2348⟩,Z3214⟩,⟨⟨Z605,(R (R (R Z4795 u48 48) u72 72) u112 112),Z605,Z605⟩,⟨Z1508,Z5999,Z1508,Z1508⟩,⟨(R u49 Z2610 49),(R Z6960 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3395⟩,⟨⟨(R u79 Z747 79),(R (R Z5053 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6220 u82 82),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z2826 63),(R Z7233 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R Z5060 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z6238 u24 24) u88 88),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2870,(R (R Z7243 u82 82) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z181,Z3863,Z181,Z181⟩,⟨Z1051,(R (R Z5297 u20 20) u42 42),Z1051,Z1051⟩,⟨Z2171,Z6459,Z2171,Z2171⟩,⟨Z3082,(R (R Z7558 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z447 65),Z4306,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R (R Z5734 u42 42) u48 48) u112 112),Z1343,Z1343⟩,⟨(R u102 Z2379 102),(R Z6720 u94 94),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R Z3226 u94 94)⟩,⟨⟨Z612,(R (R Z4852 u42 42) u72 72),Z612,Z612⟩,⟨Z1516,Z6016,Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6978,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5125,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6332,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2946 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3982 u20 20) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1083,(R Z5370 u120 120),Z1083,Z1083⟩,⟨Z2188,Z6540,Z2188,Z2188⟩,⟨Z3106,Z7680,Z3106,Z3106⟩⟩,⟨⟨Z496,(R Z4502 u120 120),Z496,Z496⟩,⟨Z1393,(R (R (R Z5833 u48 48) u103 103) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2510 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z647 79),Z4910,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z6084,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2688,(R Z7049 u82 82),Z2688,Z2688⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R Z5177 u42 42),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1969 102),(R (R Z6370 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u90 Z2995 90),(R (R Z7496 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z294 u72 72),Z4116,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1141,(R (R (R Z5490 u42 42) u48 48) u112 112),Z1141,Z1141⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z6588,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨(R u63 Z3127 63),Z7768,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4678 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1430,(R (R (R Z5863 u48 48) u112 112) u120 120),Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z6889,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z691,(R (R Z4948 u48 48) u112 112),Z691,Z691⟩,⟨(R (R Z1735 u36 36) u38 38),Z6136,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),Z7133,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R Z5241 u20 20),Z1005,Z1005⟩,⟨Z2112,(R (R Z6396 u24 24) u88 88),Z2112,Z2112⟩,⟨(R u63 Z3035 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4206 u20 20),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),(R (R Z5648 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2301,Z6672,Z2301,Z2301⟩,Z3186⟩,⟨⟨Z584,(R (R Z4744 u42 42) u72 72),Z584,Z584⟩,⟨Z1471,(R (R Z5974 u24 24) u88 88),Z1471,Z1471⟩,⟨(R u113 Z2568 113),Z6942,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3353⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5032 u48 48) u103 103) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z6192 u82 82) u94 94),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u102 Z2789 102),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,(R (R Z5066 u20 20) u42 42),Z758,Z758⟩,⟨(R u100 Z1868 100),(R Z6252 u94 94),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7254 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z188 u72 72),Z3874,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1058,(R (R (R Z5308 u20 20) u48 48) u112 112),Z1058,Z1058⟩,⟨Z2175,Z6483,Z2175,Z2175⟩,⟨Z3087,(R (R Z7563 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z455,(R (R Z4354 u48 48) u112 112),Z455,Z455⟩,⟨Z1364,(R (R Z5743 u48 48) u112 112),Z1364,Z1364⟩,⟨(R u102 Z2391 102),(R (R Z6734 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u63 Z3233 63)⟩,⟨⟨Z616,(R (R Z4883 u42 42) u72 72),Z616,Z616⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6036 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6990 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5137,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1957 102),(R (R Z6354 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2955 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z258,(R (R (R Z4034 u48 48) u72 72) u112 112),Z258,Z258⟩,⟨Z1093,(R (R (R Z5399 u42 42) u48 48) u112 112),Z1093,Z1093⟩,⟨Z2197,Z6552,Z2197,Z2197⟩,⟨Z3111,(R Z7695 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4538 u48 48) u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1404,(R Z5845 u42 42),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z658 79),(R Z4921 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),(R Z6104 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,(R (R Z7085 u24 24) u88 88),Z2700,Z2700⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z951,(R (R Z5188 u48 48) u112 112),Z951,Z951⟩,⟨Z1990,(R (R Z6380 u24 24) u88 88),Z1990,Z1990⟩,⟨Z3002,(R (R Z7509 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z309 15),Z4138,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R (R Z5504 u48 48) u112 112),Z1167,Z1167⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),Z6608,(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4710 u48 48) u112 112) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1434 90),(R (R (R Z5870 u48 48) u112 112) u120 120),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2538 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3317⟩,⟨⟨Z702,Z4979,Z702,Z702⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6155,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2750,Z7165,Z2750,Z2750⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5254 u20 20) u48 48) u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2130,(R Z6408 u94 94),Z2130,Z2130⟩,⟨(R u127 Z3050 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4237 u20 20) u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),(R Z5656 u42 42),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6683,Z2318,Z2318⟩,Z3196⟩,⟨⟨Z590,(R (R Z4761 u42 42) u72 72),Z590,Z590⟩,⟨(R Z1495 u94 94),Z5980,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2573 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3372⟩,⟨⟨(R u15 Z739 15),(R Z5040 u42 42),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6200 u82 82),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u102 Z2799 102),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z5072 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),Z6272,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2917 49),(R Z7278 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1070,(R (R Z5348 u48 48) u112 112),Z1070,Z1070⟩,⟨Z2179,(R Z6500 u94 94),Z2179,Z2179⟩,⟨Z3093,(R Z7578 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4454 u48 48) u112 112),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1375,(R Z5750 u120 120),Z1375,Z1375⟩,⟨(R Z2397 u112 112),(R Z6749 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4890 u48 48) u72 72) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6047 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7000,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z5147,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2965,(R (R Z7408 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z272 u38 38),(R Z4046 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,(R (R (R Z5412 u48 48) u112 112) u120 120),Z1112,Z1112⟩,⟨Z2214,Z6563,Z2214,Z2214⟩,⟨Z3117,Z7743,Z3117,Z3117⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4634 u48 48) u103 103) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1421 90),(R (R (R Z5849 u42 42) u48 48) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2526 113),Z6808,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3263 127)⟩,⟨⟨Z671,(R (R Z4930 u20 20) u42 42),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6116 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7107 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z961,(R (R Z5201 u20 20) u42 42),Z961,Z961⟩,⟨Z2083,(R (R Z6384 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u90 Z3007 90),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4166,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),(R Z5601 u42 42),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2277 100),Z6616,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u127 Z3162 127)⟩,⟨⟨Z562,(R (R Z4716 u48 48) u112 112),Z562,Z562⟩,⟨Z1439,Z5950,Z1439,Z1439⟩,⟨(R u49 Z2544 49),(R Z6912 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3321⟩,⟨⟨Z710,Z4990,Z710,Z710⟩,⟨Z1783,(R Z6172 u82 82),Z1783,Z1783⟩,⟨Z2766,(R Z7197 u82 82),Z2766,Z2766⟩,Z3582⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3843,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5264 u20 20) u48 48) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2135,Z6420,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4250 u20 20),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1324 90),(R (R (R Z5689 u42 42) u48 48) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2344,Z6695,Z2344,Z2344⟩,Z3201⟩,⟨⟨Z602,(R (R (R Z4777 u20 20) u42 42) u72 72),Z602,Z602⟩,⟨Z1502,Z5994,Z1502,Z1502⟩,⟨(R u49 Z2597 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3392⟩,⟨⟨(R u79 Z744 79),(R (R Z5047 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1853 100),(R Z6215 u82 82),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2815 63),(R (R Z7227 u82 82) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),(R Z5094 u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),(R (R Z6294 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2930 49),(R Z7291 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1075,(R (R Z5359 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2183,(R Z6532 u94 94),Z2183,Z2183⟩,⟨Z3097,Z7647,Z3097,Z3097⟩⟩,⟨⟨(R u90 Z488 90),Z4470,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1388,(R Z5823 u103 103),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z632 15),(R Z4903 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1627 u24 24),Z6064,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u100 Z2681 100),(R (R Z7042 u82 82) u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z5173 u42 42),Z917,Z917⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z6363 u24 24) u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7448,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z290,Z4070,Z290,Z290⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5450 u48 48) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2240,Z6572,Z2240,Z2240⟩,⟨Z3121,Z7761,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4660 u42 42) u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1425,(R (R (R Z5857 u48 48) u112 112) u120 120),Z1425,Z1425⟩,⟨(R u113 Z2530 113),Z6876,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3268 63)⟩,⟨⟨Z686,Z4939,Z686,Z686⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6128 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2724,(R Z7118 u94 94),Z2724,Z2724⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3808,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z966,(R (R Z5215 u20 20) u42 42),Z966,Z966⟩,⟨(R Z2107 u42 42),(R (R Z6390 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3012,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3012,Z3012⟩⟩,⟨⟨Z354,Z4182,Z354,Z354⟩,⟨Z1235,(R (R (R Z5634 u42 42) u48 48) u112 112),Z1235,Z1235⟩,⟨(R u100 Z2288 100),Z6628,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u127 Z3166 127)⟩,⟨⟨Z579,Z4730,Z579,Z579⟩,⟨Z1452,(R Z5962 u82 82),Z1452,Z1452⟩,⟨(R u49 Z2548 49),(R Z6921 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3327⟩,⟨⟨Z719,(R (R Z5008 u48 48) u112 112),Z719,Z719⟩,⟨(R Z1789 u36 36),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2778 u38 38),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3854,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1027,(R (R (R (R Z5288 u20 20) u48 48) u103 103) u112 112),Z1027,Z1027⟩,⟨Z2167,Z6444,Z2167,Z2167⟩,⟨Z3071,(R (R Z7544 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4270,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5698 u48 48) u112 112),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2358,(R Z6714 u82 82),Z2358,Z2358⟩,Z3215⟩,⟨⟨Z606,(R (R (R Z4809 u48 48) u72 72) u112 112),Z606,Z606⟩,⟨Z1509,Z6000,Z1509,Z1509⟩,⟨(R u113 Z2621 113),(R Z6971 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3397⟩,⟨⟨(R u79 Z748 79),(R Z5054 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6223 u82 82),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2847 127),(R Z7234 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R Z5061 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z6240 u24 24) u88 88),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2881 u24 24),(R (R Z7244 u82 82) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u100 Z182 100),Z3864,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1052,(R (R (R Z5299 u20 20) u48 48) u112 112),Z1052,Z1052⟩,⟨Z2172,Z6460,Z2172,Z2172⟩,⟨Z3083,(R (R Z7559 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z449 65),Z4310,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,(R Z5736 u42 42),Z1355,Z1355⟩,⟨Z2380,Z6721,Z2380,Z2380⟩,(R Z3227 u94 94)⟩,⟨⟨Z613,(R (R (R Z4855 u48 48) u72 72) u112 112),Z613,Z613⟩,⟨Z1520,Z6019,Z1520,Z1520⟩,⟨(R u113 Z2633 113),(R Z6982 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5127,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6344,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,(R Z3986 u72 72),Z244,Z244⟩,⟨Z1084,Z5371,Z1084,Z1084⟩,⟨Z2189,Z6547,Z2189,Z2189⟩,⟨Z3108,(R Z7692 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u90 Z497 90),Z4506,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1394,(R (R (R Z5839 u42 42) u48 48) u112 112),Z1394,Z1394⟩,⟨(R u49 Z2511 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z4917 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z6087,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u100 Z2689 100),(R (R Z7068 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,(R (R Z5179 u48 48) u112 112),Z948,Z948⟩,⟨(R u102 Z1970 102),(R (R Z6371 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2997,(R (R (R Z7501 u24 24) u88 88) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z300,Z4118,Z300,Z300⟩,⟨Z1142,(R (R Z5495 u48 48) u112 112),Z1142,Z1142⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z6591,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z544 79),(R (R Z4680 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1431 90),(R (R Z5864 u48 48) u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2535 113),Z6891,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z692,Z4950,Z692,Z692⟩,⟨(R (R Z1736 u36 36) u42 42),Z6139,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),Z7134,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,(R (R (R Z5243 u20 20) u48 48) u112 112),Z1006,Z1006⟩,⟨Z2113,(R (R Z6398 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u63 Z3037 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4210 u20 20),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1264 90),(R (R Z5649 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2302,Z6675,Z2302,Z2302⟩,Z3187⟩,⟨⟨Z585,(R (R (R Z4747 u48 48) u72 72) u112 112),Z585,Z585⟩,⟨Z1490,(R (R Z5975 u24 24) u88 88),Z1490,Z1490⟩,⟨(R u113 Z2569 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3355⟩,⟨⟨(R u15 Z728 15),(R Z5036 u42 42),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1846 100),(R Z6195 u82 82),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u102 Z2796 102),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z5067 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z6256,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7255 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z199 1),Z3875,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1059,(R (R (R Z5309 u20 20) u48 48) u112 112),Z1059,Z1059⟩,⟨Z2176,Z6492,Z2176,Z2176⟩,⟨Z3088,(R (R Z7564 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨Z459,(R (R Z4355 u48 48) u112 112),Z459,Z459⟩,⟨Z1366,(R (R (R Z5747 u48 48) u112 112) u120 120),Z1366,Z1366⟩,⟨(R u102 Z2392 102),Z6738,(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u63 Z3234 63)⟩,⟨⟨Z617,(R (R (R (R Z4885 u42 42) u48 48) u72 72) u112 112),Z617,Z617⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6040,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6996,Z2645,Z2645⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5141 u42 42),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1958 102),(R (R Z6355 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2956 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,(R (R (R Z4036 u48 48) u72 72) u112 112),Z261,Z261⟩,⟨Z1094,(R Z5401 u42 42),Z1094,Z1094⟩,⟨Z2198,Z6555,Z2198,Z2198⟩,⟨Z3112,(R Z7696 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4540 u48 48) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1413,(R Z5846 u42 42),Z1413,Z1413⟩,⟨(R u49 Z2520 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z659 79),(R Z4924 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z7090 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3496⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3773,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z952,(R (R Z5189 u48 48) u112 112),Z952,Z952⟩,⟨(R Z1999 u40 40),(R (R Z6381 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3003,(R (R Z7510 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z314 15),Z4142,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1168,(R (R Z5505 u48 48) u112 112),Z1168,Z1168⟩,⟨(R u100 Z2270 100),Z6611,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4712 u48 48) u112 112) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1435 90),(R (R Z5871 u48 48) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2540 113),(R Z6905 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3318⟩,⟨⟨Z704,(R (R Z4987 u48 48) u112 112),Z704,Z704⟩,⟨(R u102 Z1755 102),Z6159,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2753,Z7167,Z2753,Z2753⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5256 u20 20),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2131,Z6411,Z2131,Z2131⟩,⟨(R u127 Z3051 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4238 u20 20) u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1287,(R (R Z5659 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2319,Z6684,Z2319,Z2319⟩,Z3197⟩,⟨⟨Z593,(R (R (R Z4764 u48 48) u72 72) u112 112),Z593,Z593⟩,⟨(R Z1496 u94 94),Z5990,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2575 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3375⟩,⟨⟨(R u15 Z741 15),(R Z5041 u42 42),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6203 u82 82),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2801 u120 120),(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z5081 u42 42),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),Z6276,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),(R Z7283 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1071,Z5350,Z1071,Z1071⟩,⟨Z2180,(R Z6504 u94 94),Z2180,Z2180⟩,⟨Z3094,Z7592,Z3094,Z3094⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4456 u48 48) u112 112),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1376,Z5752,Z1376,Z1376⟩,⟨Z2401,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2401,Z2401⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4894 u48 48) u72 72) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6048 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7027,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R (R Z5165 u42 42) u103 103),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2986 u42 42),(R (R Z7409 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z281,Z4050,Z281,Z281⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z5413 u48 48) u112 112),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2236,Z6564,Z2236,Z2236⟩,⟨Z3118,Z7747,Z3118,Z3118⟩⟩,⟨⟨Z507,(R (R (R Z4636 u48 48) u103 103) u112 112),Z507,Z507⟩,⟨(R u90 Z1422 90),(R (R Z5851 u42 42) u120 120),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2527 113),Z6827,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3264⟩,⟨⟨Z677,(R (R (R Z4933 u20 20) u48 48) u112 112),Z677,Z677⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6119,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),Z7108,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z962,(R (R (R Z5204 u20 20) u48 48) u112 112),Z962,Z962⟩,⟨Z2095,(R (R Z6386 u24 24) u88 88),Z2095,Z2095⟩,⟨(R u90 Z3009 90),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4170,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R (R Z5604 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u100 Z2282 100),Z6619,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u127 Z3163 127)⟩,⟨⟨Z565,(R (R Z4718 u48 48) u112 112),Z565,Z565⟩,⟨Z1440,Z5954,Z1440,Z1440⟩,⟨(R u49 Z2545 49),(R Z6913 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3324⟩,⟨⟨Z712,Z4991,Z712,Z712⟩,⟨(R Z1786 u36 36),(R Z6176 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2768,(R Z7198 u82 82),Z2768,Z2768⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3847,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,(R Z5266 u20 20),Z1023,Z1023⟩,⟨Z2163,Z6428,Z2163,Z2163⟩,⟨(R u127 Z3062 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4252 u20 20),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1330 90),(R Z5692 u42 42),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2345,Z6703,Z2345,Z2345⟩,Z3208⟩,⟨⟨Z603,(R (R (R (R Z4780 u20 20) u48 48) u72 72) u112 112),Z603,Z603⟩,⟨Z1503,Z5995,Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3393⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5051 u48 48) u112 112) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1854 100),(R Z6216 u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2820 63),(R Z7228 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z790 79),(R (R Z5098 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1906 102),(R (R Z6296 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2932 49),(R Z7292 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1076,Z5362,Z1076,Z1076⟩,⟨Z2184,Z6535,Z2184,Z2184⟩,⟨Z3099,Z7648,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z491 90),(R Z4486 u42 42),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1389,(R (R (R Z5824 u48 48) u103 103) u112 112),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6759 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z634 15),Z4905,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),Z6068,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2682,(R Z7043 u82 82),Z2682,Z2682⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R (R (R Z5174 u42 42) u48 48) u112 112),Z934,Z934⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6364 u24 24) u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7489 u24 24) u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4106 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5460 u48 48) u112 112),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2241,Z6580,Z2241,Z2241⟩,⟨Z3122,Z7765,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4662 u42 42) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1426,(R (R Z5858 u48 48) u112 112),Z1426,Z1426⟩,⟨(R u113 Z2531 113),Z6883,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z688,Z4940,Z688,Z688⟩,⟨Z1712,Z6131,Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z7123 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z967,(R (R (R Z5218 u20 20) u48 48) u112 112),Z967,Z967⟩,⟨(R Z2108 u42 42),(R (R Z6391 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3018,Z3018⟩⟩,⟨⟨Z364,Z4186,Z364,Z364⟩,⟨Z1254,(R Z5636 u42 42),Z1254,Z1254⟩,⟨(R Z2291 u112 112),Z6656,(R Z2291 u112 112),(R Z2291 u112 112)⟩,Z3175⟩,⟨⟨Z580,(R Z4733 u72 72),Z580,Z580⟩,⟨Z1464,(R Z5963 u82 82),Z1464,Z1464⟩,⟨(R u49 Z2549 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3328⟩,⟨⟨(R Z720 u94 94),(R Z5009 u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1799 100),(R Z6184 u82 82),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2779 u38 38),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3595⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,⟨Z1038,(R (R (R (R Z5294 u20 20) u42 42) u48 48) u112 112),Z1038,Z1038⟩,⟨Z2168,Z6448,Z2168,Z2168⟩,⟨Z3073,(R (R Z7545 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4298 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5704 u48 48) u112 112),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z6716,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,Z3220⟩,⟨⟨Z607,(R Z4827 u72 72),Z607,Z607⟩,⟨Z1510,Z6007,Z1510,Z1510⟩,⟨(R u113 Z2622 113),Z6972,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3399⟩,⟨⟨(R u79 Z749 79),(R Z5055 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1858 100),(R Z6227 u82 82),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u127 Z2850 127),(R Z7236 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z755 79),(R Z5062 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6244,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7245 u82 82) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u100 Z183 100),Z3866,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1053,(R (R (R Z5303 u20 20) u48 48) u112 112),Z1053,Z1053⟩,⟨Z2173,Z6464,Z2173,Z2173⟩,⟨Z3085,(R (R Z7560 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),Z4312,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,(R Z5737 u42 42),Z1356,Z1356⟩,⟨(R u102 Z2383 102),Z6726,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R Z3228 u94 94)⟩,⟨⟨Z614,(R Z4857 u72 72),Z614,Z614⟩,⟨(R Z1525 u26 26),Z6023,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2634 113),(R Z6987 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5131 u42 42),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6350 u24 24) u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2952 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,(R Z4002 u72 72),Z247,Z247⟩,⟨Z1085,Z5372,Z1085,Z1085⟩,⟨Z2191,Z6548,Z2191,Z2191⟩,⟨Z3109,(R Z7693 u94 94),Z3109,Z3109⟩⟩,⟨⟨Z498,Z4510,Z498,Z498⟩,⟨Z1400,(R Z5841 u42 42),Z1400,Z1400⟩,⟨(R u49 Z2514 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z656 79),Z4919,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6095,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u100 Z2693 100),(R (R Z7083 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z949,(R (R Z5183 u48 48) u112 112),Z949,Z949⟩,⟨(R u102 Z1975 102),(R (R Z6372 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u90 Z2998 90),(R (R Z7502 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4122 u20 20),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1153 u24 24),(R (R Z5499 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6595,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u79 Z545 79),(R (R Z4696 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1432 90),(R (R Z5865 u48 48) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2536 113),Z6896,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z694,Z4951,Z694,Z694⟩,⟨(R (R Z1737 u38 38) u42 42),Z6147,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2744 113),Z7149,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,(R Z5245 u20 20),Z1016,Z1016⟩,⟨Z2115,(R (R Z6399 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u127 Z3045 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4228 u20 20) u42 42),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1265 90),(R Z5650 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2312,Z6676,Z2312,Z2312⟩,Z3194⟩,⟨⟨Z586,(R Z4749 u72 72),Z586,Z586⟩,⟨Z1491,(R (R Z5976 u24 24) u88 88),Z1491,Z1491⟩,⟨(R u113 Z2570 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3357⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5038 u42 42) u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1847 100),(R Z6196 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2797,(R (R (R Z7211 u24 24) u82 82) u88 88),Z2797,Z2797⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5069 u20 20) u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,Z6260,Z1885,Z1885⟩,⟨Z2912,(R Z7256 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,(R (R Z5323 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2177,(R Z6495 u94 94),Z2177,Z2177⟩,⟨Z3091,(R (R Z7565 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z460,(R (R Z4356 u48 48) u112 112),Z460,Z460⟩,⟨Z1369,(R (R Z5748 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2393,Z6746,Z2393,Z2393⟩,(R u63 Z3235 63)⟩,⟨⟨Z618,(R (R Z4887 u42 42) u72 72),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6042,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6997,Z2647,Z2647⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5144 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1959 102),(R (R Z6356 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2958 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4042 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1095,(R (R Z5404 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2204,Z6556,Z2204,Z2204⟩,⟨Z3113,(R Z7723 u94 94),Z3113,Z3113⟩⟩,⟨⟨Z503,(R Z4542 u120 120),Z503,Z503⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R (R Z5847 u42 42) u48 48) u112 112) u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2524 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z660 79),(R Z4925 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6112,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2705 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨Z953,(R Z5195 u20 20),Z953,Z953⟩,⟨(R Z2001 u40 40),(R (R Z6382 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z3004 90),(R (R Z7511 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z315 15),Z4146,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1171,Z5587,Z1171,Z1171⟩,⟨Z2272,Z6612,Z2272,Z2272⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z4713 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1436 90),(R Z5872 u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2542 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3319⟩,⟨⟨Z706,(R Z4988 u120 120),Z706,Z706⟩,⟨Z1765,Z6164,Z1765,Z1765⟩,⟨Z2755,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2755,Z2755⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨(R Z1020 u82 82),(R Z5257 u20 20),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2133,Z6412,Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4239 u20 20) u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1317 90),Z5661,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2342,Z6688,Z2342,Z2342⟩,Z3199⟩,⟨⟨Z595,(R (R Z4772 u20 20) u72 72),Z595,Z595⟩,⟨(R Z1497 u94 94),Z5991,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2593 u82 82),(R (R Z6954 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3378⟩,⟨⟨(R u79 Z742 79),(R (R Z5043 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6204 u82 82),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2806,(R (R Z7216 u82 82) u94 94),Z2806,Z2806⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R (R Z5084 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),Z6280,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R Z7285 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1072,Z5352,Z1072,Z1072⟩,⟨Z2181,(R Z6512 u94 94),Z2181,Z2181⟩,⟨Z3095,(R Z7633 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4462,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1381,(R (R (R (R Z5819 u42 42) u48 48) u103 103) u112 112),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z4898 u48 48) u72 72) u112 112) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6052,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R (R Z7039 u24 24) u82 82) u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5168 u48 48) u103 103) u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6361 u24 24) u88 88),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2987 u26 26),(R Z7440 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 Z282 102),Z4058,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5414 u48 48) u112 112),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2237,Z6568,Z2237,Z2237⟩,⟨Z3119,Z7754,Z3119,Z3119⟩⟩,⟨⟨Z512,(R (R (R Z4657 u42 42) u48 48) u112 112),Z512,Z512⟩,⟨(R u90 Z1423 90),(R Z5852 u42 42),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2528 113),(R Z6829 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z679,(R Z4935 u20 20),Z679,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),Z7114,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z964,(R Z5206 u20 20),Z964,Z964⟩,⟨Z2096,(R (R Z6387 u24 24) u88 88),Z2096,Z2096⟩,⟨(R u90 Z3010 90),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4174 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R Z5605 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2283 100),Z6623,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u127 Z3164 127)⟩,⟨⟨Z567,(R (R Z4720 u48 48) u112 112),Z567,Z567⟩,⟨Z1445,Z5959,Z1445,Z1445⟩,⟨(R u49 Z2546 49),(R Z6916 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3325⟩,⟨⟨Z715,Z5000,Z715,Z715⟩,⟨(R Z1787 u36 36),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2776 u38 38),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3848,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1025,(R Z5267 u20 20),Z1025,Z1025⟩,⟨Z2165,Z6432,Z2165,Z2165⟩,⟨(R u127 Z3063 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4262,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5694 u48 48) u112 112),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2347,Z6712,Z2347,Z2347⟩,Z3209⟩,⟨⟨Z604,(R (R Z4783 u20 20) u72 72),Z604,Z604⟩,⟨Z1504,Z5996,Z1504,Z1504⟩,⟨(R u49 Z2609 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3394⟩,⟨⟨(R u79 Z746 79),(R (R Z5052 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6219 u82 82),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u63 Z2823 63),(R Z7229 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z810 u72 72) u112 112),Z5116,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z1923 u103 103),Z6311,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2940 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3911,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1081,(R Z5366 u42 42),Z1081,Z1081⟩,⟨Z2186,Z6536,Z2186,Z2186⟩,⟨Z3100,Z7650,Z3100,Z3100⟩⟩,⟨⟨Z492,(R (R Z4498 u48 48) u112 112),Z492,Z492⟩,⟨Z1390,(R (R (R Z5828 u48 48) u103 103) u112 112),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6779 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z645 79),Z4908,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z6071,Z1629,Z1629⟩,⟨(R u100 Z2683 100),(R Z7045 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R (R Z5175 u42 42) u120 120),Z935,Z935⟩,⟨(R u102 Z1967 102),(R (R Z6367 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R (R Z7490 u24 24) u88 88) u94 94),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4108 u48 48) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z5484 u48 48) u103 103) u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2242,Z6584,Z2242,Z2242⟩,⟨Z3123,Z7766,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z531 15),(R Z4672 u42 42),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,(R (R Z5859 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u113 Z2532 113),(R Z6884 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z689,Z4941,Z689,Z689⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6132,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2731 113),Z7128,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,(R Z5235 u20 20),Z969,Z969⟩,⟨Z2109,(R (R Z6392 u24 24) u88 88),Z2109,Z2109⟩,⟨(R u63 Z3024 63),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4190 u20 20),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1259 u26 26),(R (R Z5639 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,Z6660,Z2295,Z2295⟩,Z3177⟩,⟨⟨Z581,(R Z4738 u72 72),Z581,Z581⟩,⟨Z1465,(R Z5964 u82 82),Z1465,Z1465⟩,⟨(R u49 Z2550 49),(R Z6935 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3351⟩,⟨⟨(R Z721 u94 94),Z5010,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1800 100),(R Z6187 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2787 102),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3598⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3860,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1046,(R (R (R Z5295 u20 20) u42 42) u120 120),Z1046,Z1046⟩,⟨Z2169,Z6455,Z2169,Z2169⟩,⟨Z3074,(R (R Z7552 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4300 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5732 u42 42),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R Z6717 u24 24) u88 88),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,Z3224⟩,⟨⟨Z608,(R Z4836 u72 72),Z608,Z608⟩,⟨Z1514,Z6008,Z1514,Z1514⟩,⟨(R u113 Z2623 113),Z6973,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3412⟩,⟨⟨(R u79 Z750 79),Z5056,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1859 100),(R Z6228 u82 82),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7237 u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26693 ok26693)
