import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s31845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 7453367412465659838520) (lf 57349)) (node (lf 1269903) (lf 1135043458626453624) (lf 1269903) (lf 1269903)) (node (lf 13758931085) (lf 1062954524547579912) (lf 13758931085) (lf 13758931085)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 40133852274697) (lf 107212852920336) (lf 945863680062013508) (lf 40133852274697)) (node (lf 10994736874783047434250) (lf 1134990677303099416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709622509721) (lf 118760074936356) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980599003) (lf 8707745985290935238668) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422773267) (lf 107212853608476) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136281) (lf 138550679928886) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 105015977672764) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 891794097865015316) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007049) (lf 918841538850160698) (lf 119309428007049) (lf 119309428007049)) (node (lf 1728707) (lf 102262098100282) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 12818743388) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277107) (lf 7453367402570055188518) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335431) (lf 3178861) (lf 945857082992246840) (lf 1335431)) (node (lf 6510092321) (lf 13690830864) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 909832137485139980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896983) (lf 118756383358984) (lf 7986896983) (lf 7986896983))) (node (node (lf 5033517067) (lf 123156241842192) (lf 945864779573641286) (lf 5033517067)) (node (lf 1941693) (lf 123155772080156) (lf 1941693) (lf 1941693)) (node (lf 104576584825608357357895706) (lf 118760074952742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 118756651991052) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182728842672787832836) (lf 12215148598) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 15033172032) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 1044942872669577284) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 6936723459416915230756) (lf 3244301) (lf 3244301))) (node (node (lf 10537361547) (lf 123156241842240) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 1135030259721961536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 630578720796672008) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 7305793452179133595690) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 8707746011679214305340) (lf 2483200005)) (node (lf 1315106069256880132) (lf 136347495432208) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981902380672499858) (lf 860280997248581652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440295481) (lf 6789140486433576091660) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9887797105876965343236) (lf 107212584779800) (lf 1044953874362597450) (lf 9887797105876965343236)) (node (lf 11289920813158002606098) (lf 12482723886) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605901) (lf 860288695843356722) (lf 68725718605901) (lf 68725718605901)) (node (lf 974959) (lf 8560054943508725055508) (lf 974959) (lf 974959))) (node (node (lf 10268893319) (lf 14362632278) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 136353133035596) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 945866985240674378) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 7748515306650433257508) (lf 3473693) (lf 3473693))) (node (node (lf 51131384569877) (lf 1008918477656555596) (lf 51131384569877) (lf 51131384569877)) (node (lf 50033081294923) (lf 8265105227498765598796) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726093) (lf 7305649318299359805448) (lf 15906726093) (lf 15906726093)) (node (lf 3457353) (lf 828760194145517618) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 1062952873400959036) (lf 9597689991)) (node (lf 1368201) (lf 113259898847256) (lf 1368201) (lf 1368201)) (node (lf 12617996332616565440534) (lf 1044940126843371540) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315186360) (lf 828739303424589836) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154239495) (lf 878301993364799516) (lf 127557845188700) (lf 3154239495)) (node (lf 30239992635415) (lf 123151745286190) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 882810542673657912) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 7305757411287486660628) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345582600) (lf 16913031292) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564859) (lf 138553095848026) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 1062964973599031378) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 1044953871812460580) (lf 3227943) (lf 3227943))) (node (node (lf 846763051944411276) (lf 1117010368419266646) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 51132458688581) (lf 860277697908342792) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 972878683709046792) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424597) (lf 8560235103986494619698) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 8560172056890246201400) (lf 90119)) (node (lf 1564823) (lf 83567178874896) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 860268902083624972) (lf 1695823) (lf 1695823)) (node (lf 1126035163082014898) (lf 7748524298456525225992) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9740205143287027277830) (lf 100066497314832) (lf 1044953873959944260) (lf 9740205143287027277830)) (node (lf 1053944578863022218) (lf 927825093638864920) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123159866687640) (lf 1062954526426628132) (lf 123159866687640) (lf 123159866687640)) (node (lf 16846250203) (lf 972888579582279692) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 1335342) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242404376) (lf 113262180548666) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 876611) (lf 105015977869372) (lf 876611) (lf 876611)) (node (lf 3285391) (lf 972892978165727252) (lf 3285391) (lf 3285391))) (node (node (lf 7969822186296669536392) (lf 981886984287633466) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681079912863791333380) (lf 112155286896704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093924) (lf 127551134302271) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211577) (lf 1044926380800540710) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3342701) (lf 1062968271664152632) (lf 1597579)) (node (lf 1335331) (lf 15033171984) (lf 1335331) (lf 1335331)) (node (lf 15034073292) (lf 118760074739724) (lf 15034073292) (lf 15034073292)) (node (lf 7986667575) (lf 1044909887320719368) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624254603) (lf 138549404860432) (lf 1044953874094161990) (lf 13624254603)) (node (lf 25841409253391) (lf 837755297430192156) (lf 25841409253391) (lf 25841409253391)) (node (lf 1126021967331868874) (lf 105014501474342) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792886373586534460) (lf 8707908114877520871436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 702645114753925252) (lf 12482797626) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550600218) (lf 13690830920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 107759924928580) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 7748434241857140441124) (lf 3408145) (lf 3408145))) (node (node (lf 14698111123) (lf 138549404860480) (lf 14698111123) (lf 14698111123)) (node (lf 127007486173319) (lf 927853678659469384) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930667) (lf 6789068426640514777096) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 8560172049193664806954) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 8560181066288524214332) (lf 13221568645)) (node (lf 1876133) (lf 6715317487938654404632) (lf 1876133) (lf 1876133)) (node (lf 6241804357) (lf 882810540257738772) (lf 6241804357) (lf 6241804357)) (node (lf 70926621024313) (lf 8560027917512914272268) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10537246859) (lf 927831143637172248) (lf 111058459787338) (lf 10537246859)) (node (lf 133602945163411) (lf 13825065006) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389402717) (lf 891817741525762098) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 801722105317441556) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 15033720928) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656064114716) (lf 123159127523406) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15906676933) (lf 111063492952138) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 882795694703280164) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280076) (lf 1117004870861127756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99739700883462732043010058) (lf 8265105228598277226574) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980484301) (lf 6936723444023752441864) (lf 16980484301) (lf 16980484301)) (node (lf 3244363) (lf 8560136024794692288562) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 107212584542232) (lf 7748524331441874059332) (lf 11208351879)) (node (lf 1515685) (lf 10201464856) (lf 1515685) (lf 1515685)) (node (lf 135804250415315) (lf 105013293514772) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058409375531192) (lf 7231970430594467725324) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 113259295359110) (lf 89620667236380) (lf 1062977062656868444) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 119852807815214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 118759604346936) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 8707709960891962720276) (lf 8658034801) (lf 8658034801))) (node (node (lf 101715094462601) (lf 107214598111286) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806492703664705601592) (lf 16643981424) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 14497079388) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 1044925281288912932) (lf 3195179) (lf 3195179))) (node (node (lf 270351) (lf 119859854573658) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 860288693024784392) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 828737106011947016) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3473751) (lf 1044932977064902706) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 891813887463702584) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 85766739034128) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 860278797688422412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389599349) (lf 891787500795248648) (lf 8389599349) (lf 8389599349))) (node (node (lf 83572078723204) (lf 10939269136) (lf 1062957271447470148) (lf 83572078723204)) (node (lf 1941675) (lf 85766739181596) (lf 1941675) (lf 1941675)) (node (lf 136354476007576) (lf 860285396503117862) (lf 136354476007576) (lf 136354476007576)) (node (lf 2072701) (lf 909804098328018956) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 107214866432046) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 12483166266) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 945837293393559572) (lf 3482023) (lf 3482023))) (node (node (lf 1946378259) (lf 102265521045562) (lf 1946378259) (lf 1946378259)) (node (lf 1026932878448541828) (lf 136347495497792) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742763) (lf 129750157590623) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 6936804527508742930474) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3441009) (lf 101162855137336) (lf 1089541)) (node (lf 417827) (lf 102258876825616) (lf 417827) (lf 417827)) (node (lf 6107619411) (lf 1044940126306500620) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 1062924286635638792) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624369291) (lf 10939990040) (lf 108859436531782) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 1008892084880932892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956382669815962) (lf 882810541734133802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910140) (lf 6936714443421567451156) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85772108734596) (lf 548928) (lf 85772108734596) (lf 85772108734596)) (node (lf 7010609527555859234970) (lf 15033172040) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 118760544919622) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 7231952429390097743908) (lf 3522833) (lf 3522833))) (node (node (lf 8043618171440365453450) (lf 119859854393416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575395639430) (lf 1117004865827602504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 7748299118475156291592) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 909820591002435626) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 909830486607085628) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 8043483061248158040088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5570600981) (lf 909832138022010900) (lf 5570600981) (lf 5570600981)) (node (lf 13872528070710259417144) (lf 6789203536828359393292) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13758603405) (lf 981891931351760920) (lf 1044953874899468370) (lf 13758603405)) (node (lf 1089973376418857106) (lf 917550) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057693) (lf 105015306584114) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 7453313349478921994260) (lf 2056431) (lf 2056431))) (node (node (lf 7896026202252887867526) (lf 1597552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139100906021021) (lf 119861129461846) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 1062960575552520266) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8560181053094384680996) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186389) (lf 1008919577168183374) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410416455883) (lf 105014367084580) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211047) (lf 7305676339897124077576) (lf 7584211047) (lf 7584211047)) (node (lf 3490125) (lf 882803389674061874) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 112163272884259) (lf 8707755023276515573828) (lf 13356032135)) (node (lf 1908921) (lf 819738699897421848) (lf 1908921) (lf 1908921)) (node (lf 135804116164807) (lf 860288694903832612) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 8707709956493916209164) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224988445433233416) (lf 927831143905607708) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010591510958326464662) (lf 12214337590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348640) (lf 101161445851192) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8657969217) (lf 972885281584218132) (lf 8657969217) (lf 8657969217))) (node (node (lf 101715631349909) (lf 981891933365026870) (lf 101715631349909) (lf 101715631349909)) (node (lf 1597507) (lf 981884780365217846) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 129756868477023) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 7231952430489609371686) (lf 3326251) (lf 3326251))) (node (node (lf 188431) (lf 123158389456992) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 891817738707189768) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 972880882732335112) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 1062947376379822130) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 909828285973217336) (lf 1335429)) (node (lf 4362346521) (lf 12214255632) (lf 4362346521) (lf 4362346521)) (node (lf 13893197967) (lf 860290892316508172) (lf 13893197967) (lf 13893197967)) (node (lf 8121147507) (lf 945830694713180168) (lf 8121147507) (lf 8121147507))) (node (node (lf 2885787659) (lf 113260637044752) (lf 1062957271984472132) (lf 2885787659)) (node (lf 1548453) (lf 10469572636) (lf 1548453) (lf 1548453)) (node (lf 51133398212635) (lf 882810541465698342) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889492541) (lf 945832895347048460) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1220629) (lf 119859854393390) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 13690830912) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 118760409915460) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 1062930883168403476) (lf 3227913) (lf 3227913))) (node (node (lf 3959644179) (lf 112161125400640) (lf 3959644179) (lf 3959644179)) (node (lf 47834058006599) (lf 1117004865827602496) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 6936606350433440595976) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 828755796099006506) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 7453367414664683094076) (lf 4630585349)) (node (lf 1466531) (lf 112155286831120) (lf 1466531) (lf 1466531)) (node (lf 63227757748243) (lf 76973599350796) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559947) (lf 878304192119652376) (lf 945866978596896842) (lf 15944059559947)) (node (lf 63225878470707) (lf 1134992876326420508) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555816989) (lf 1044940128319766570) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 747678909788897300) (lf 1056879) (lf 1056879))) (node (node (lf 3691175955) (lf 589891) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 117661435084876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 1062958376529264710) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 972880884611383332) (lf 3424537) (lf 3424537))) (node (node (lf 18143888187405) (lf 138551552344136) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 1135020364117164104) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590604) (lf 666607519426314248) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293511) (lf 1044928579823796266) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 1044953873423073340) (lf 2617319431)) (node (lf 15503646887) (lf 102264782405656) (lf 15503646887) (lf 15503646887)) (node (lf 7852498965) (lf 118760074805268) (lf 7852498965) (lf 7852498965)) (node (lf 141303956185305) (lf 7231952416195958210572) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1140973575) (lf 1135014318682636312) (lf 115456506298450) (lf 1140973575)) (node (lf 65424767508531) (lf 102258876825646) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718491165) (lf 105015306780722) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958111) (lf 8560117993903508357140) (lf 1958111) (lf 1958111))) (node (node (lf 31337759285257) (lf 16644595832) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 138552827412566) (lf 532543) (lf 532543)) (node (lf 7986798663) (lf 118761350226002) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 945846087875969060) (lf 3309861) (lf 3309861))) (node (node (lf 6936696433977169445004) (lf 981902379597906006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634004080183119200394) (lf 860264503768612872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 801715508247674888) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 891810590539431986) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40133315338247) (lf 123156241842243) (lf 8560199085085080240196) (lf 40133315338247)) (node (lf 1400875) (lf 927825091357048856) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 891817740586237988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255266875) (lf 7748515293456293724172) (lf 8255266875) (lf 8255266875))) (node (node (lf 1204243) (lf 981891931620196380) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821465) (lf 882810542942093372) (lf 17248821465) (lf 17248821465)) (node (lf 17249018081) (lf 7748524305053594992660) (lf 17249018081) (lf 17249018081))) (node (node (lf 119309428007061) (lf 1135014320695902262) (lf 119309428007061) (lf 119309428007061)) (node (lf 680003) (lf 918834387058524214) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 127550328922204) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 7231970444888118886438) (lf 3506479) (lf 3506479))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 1319063) (lf 1319063)) (node (lf 15906480331) (lf 118760074706952) (lf 15906480331) (lf 15906480331)) (node (lf 7986896947) (lf 846751504521461768) (lf 7986896947) (lf 7986896947)) (node (lf 3178845) (lf 846777891189915704) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 7748515317645549535288) (lf 90117)) (node (lf 1564827) (lf 702645106632753168) (lf 1564827) (lf 1564827)) (node (lf 15906480269) (lf 1062924286098661384) (lf 15906480269) (lf 15906480269)) (node (lf 16846315731) (lf 8707745983091911983112) (lf 16846315731) (lf 16846315731))) (node (node (lf 9739988966106397196292) (lf 13086605328) (lf 8560235113882099269700) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 918817891968155672) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 136903762043033) (lf 105014367060004) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980598971) (lf 882782500563746828) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 1116999920441557020) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023577) (lf 12482773050) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 103360469106748) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 7748542319452104507412) (lf 3219847) (lf 3219847))) (node (node (lf 6789122479188201341064) (lf 927843788759089210) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 1116994970222854202) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 7785406556) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326259) (lf 972885282792177702) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597575) (lf 3195245) (lf 945857084602859576) (lf 1597575)) (node (lf 10805813401) (lf 13825064976) (lf 10805813401) (lf 10805813401)) (node (lf 15101190349) (lf 909804096918732812) (lf 15101190349) (lf 15101190349)) (node (lf 7986896951) (lf 1044953869933412360) (lf 7986896951) (lf 7986896951))) (node (node (lf 9597722763) (lf 10939662352) (lf 8560235114981610897478) (lf 9597722763)) (node (lf 1941645) (lf 10469900316) (lf 1941645) (lf 1941645)) (node (lf 138003407855819) (lf 105014501277734) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 1044912086343974924) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86321931657363) (lf 12214362166) (lf 86321931657363) (lf 86321931657363)) (node (lf 67623924949035) (lf 917568) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 1062957277017636932) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 6936741473815424745508) (lf 3293453) (lf 3293453))) (node (node (lf 12550643867) (lf 10939662400) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 136347495825472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 8559919828922833928200) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 7453367404769078444074) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 882808888842813500) (lf 4630814725)) (node (lf 1315106069256880132) (lf 112155286896656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089988771729391762) (lf 860285395295158292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621122665) (lf 7231862344203410636812) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9887797112474236461066) (lf 107212584845336) (lf 1062968272872112202) (lf 9887797112474236461066)) (node (lf 11289920815357025861650) (lf 524334) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398229021) (lf 860290894866645042) (lf 51133398229021) (lf 51133398229021)) (node (lf 909407) (lf 765693308298412052) (lf 909407) (lf 909407))) (node (node (lf 12282175639) (lf 14362894422) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311901) (lf 138552156323916) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 945866978798223434) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 972885282657959972) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569869) (lf 1008918479804039244) (lf 51131384569869) (lf 51131384569869)) (node (lf 58829979639883) (lf 9298122895628379537484) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127590605) (lf 972867688592605192) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539273) (lf 8707691962986127622194) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 103361878392892) (lf 10134560903)) (node (lf 1908903) (lf 117657945423896) (lf 1908903) (lf 1908903)) (node (lf 12618104422856248672278) (lf 1044916484390510612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315055288) (lf 8560117989505461846028) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 129756868477020) (lf 5301985295)) (node (lf 65424633258023) (lf 7516717102) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 891817741928415288) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 7453331363877431509012) (lf 8658067569) (lf 8658067569))) (node (node (lf 84122774184073) (lf 878304194132918326) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 15033303136) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 1062964968028889170) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 118758262603812) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413179532) (lf 1135024766928781398) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 59928551710789) (lf 860278797419986952) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 828737104401334280) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359063) (lf 945853786067976242) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3539297) (lf 8707746009480191049784) (lf 155655)) (node (lf 1564815) (lf 1008889885857349648) (lf 1564815) (lf 1564815)) (node (lf 61028197556295) (lf 666609717040283660) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 972886380290555912) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9740205143287027277828) (lf 107214597963792) (lf 1062968272469459012) (lf 9740205143287027277828)) (node (lf 1400997) (lf 1008889886931681304) (lf 1400997) (lf 1400997)) (node (lf 1117015867454570648) (lf 105014367256612) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16846250171) (lf 909804096717406220) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 548910) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058732695576) (lf 117660227125306) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 942147) (lf 103361878417468) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 945837291782946836) (lf 3293443) (lf 3293443))) (node (node (lf 7969822190145161576584) (lf 981891933633462330) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125907840311429) (lf 113254932742208) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925227) (lf 127556167565416) (lf 1925227) (lf 1925227)) (node (lf 3277113) (lf 6789203553321033809962) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3285391) (lf 118759604781112) (lf 1335443)) (node (lf 303139) (lf 917520) (lf 303139) (lf 303139)) (node (lf 1835214) (lf 118756651819020) (lf 1835214) (lf 1835214)) (node (lf 16712130803) (lf 74774576070664) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476787339) (lf 138551552344080) (lf 1062968272603676742) (lf 11476787339)) (node (lf 61026049810471) (lf 9150422815860589019164) (lf 61026049810471) (lf 61026049810471)) (node (lf 999919527894007962) (lf 91267250511910) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140754468946156) (lf 1044912087149379596) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 85772108734610) (lf 13087752250) (lf 85772108734610) (lf 85772108734610)) (node (lf 103916399648923) (lf 13825065032) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 909835989198389318) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 801730899799851044) (lf 3440913) (lf 3440913))) (node (node (lf 12550627467) (lf 112163272884296) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575865442498) (lf 963882476215304264) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129722712141) (lf 6936642379230459625480) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195205) (lf 8560181056392919564330) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 891816088097570876) (lf 10000375941)) (node (lf 1368103) (lf 702645109048705048) (lf 1368103) (lf 1368103)) (node (lf 7852499027) (lf 882786897200971796) (lf 7852499027) (lf 7852499027)) (node (lf 13872528070710259515496) (lf 6936723446222775697420) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 112710479093899) (lf 927848735823216664) (lf 1044946172009840714) (lf 112710479093899)) (node (lf 837769598262853778) (lf 14362001454) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321693) (lf 909832140035276850) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 6936804515414115024916) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 15033983072) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656265465884) (lf 13825343566) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15906676901) (lf 111057050501194) (lf 15906676901) (lf 15906676901)) (node (lf 3473695) (lf 7748524313849688014884) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663780156267462668) (lf 1135019269370642508) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99740291179273090748661770) (lf 1117015860944175200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413930598604) (lf 6789167505832317108232) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3260747) (lf 8707709977384637136946) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355835527) (lf 89620667195420) (lf 972886384317087812) (lf 13355835527)) (node (lf 1351817) (lf 136349643374616) (lf 1351817) (lf 1351817)) (node (lf 119311441748119) (lf 860278799299035172) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 7453331359479384997900) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 107212853280796) (lf 127551134302300) (lf 9346855575561)) (node (lf 101717107957911) (lf 136347495497774) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 118760075100216) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 846758101591228436) (lf 8658034785) (lf 8658034785))) (node (node (lf 119307280507017) (lf 918834390481076278) (lf 119307280507017) (lf 119307280507017)) (node (lf 96718788228421268288241696) (lf 16912449648) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 14496292956) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 1062939679798427684) (lf 3244331) (lf 3244331))) (node (node (lf 778273) (lf 1117012567442522202) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 860290892048072712) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 7231970428395444469768) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490135) (lf 97864320254002) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 8560181064089500958776) (lf 1106053)) (node (lf 4362346525) (lf 1008892084880637968) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 860280996711710732) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121131109) (lf 972888579313844232) (lf 8121131109) (lf 8121131109))) (node (node (lf 1138699) (lf 13086818320) (lf 107759924904004) (lf 1138699)) (node (lf 11476967565) (lf 100066027552796) (lf 11476967565) (lf 11476967565)) (node (lf 1794139) (lf 860288695038050342) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 972892977628856332) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013756563) (lf 13086818350) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 118757188665364) (lf 3383707) (lf 3383707))) (node (node (lf 1946378251) (lf 107214866874426) (lf 1946378251) (lf 1946378251)) (node (lf 125357547602052) (lf 138546787188800) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255266859) (lf 5460866824533992112136) (lf 8255266859) (lf 8255266859)) (node (lf 3178813) (lf 7231952432688632627242) (lf 3178813) (lf 3178813)))) (node (node (node (lf 872488965) (lf 3457393) (lf 1044936276405190712) (lf 872488965)) (node (lf 1351843) (lf 102259413696528) (lf 1351843) (lf 1351843)) (node (lf 5839151123) (lf 1062954524816015372) (lf 5839151123) (lf 5839151123)) (node (lf 16577880279) (lf 6051198665889813790732) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 10201096216) (lf 8707908146763358076998) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 1116978477548437532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510321755) (lf 882798991828877354) (lf 6510321755) (lf 6510321755)) (node (lf 139105000063164) (lf 7748371182666264117268) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1237015) (lf 1597504) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 917576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 108864469696582) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 972878685588095012) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 123158389325896) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 981897974504865864) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630988) (lf 972858892499451912) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162439) (lf 118758665060394) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 945859282015502396) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 10200924184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7852417045) (lf 909808494965243924) (lf 7852417045) (lf 7852417045)) (node (lf 13872528070710125199416) (lf 6936777489418304241676) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 918820095354028164) (lf 1008913529116033048) (lf 118761349611602) (lf 918820095354028164)) (node (lf 8929061901273685835922) (lf 16643981358) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369933) (lf 1044940128856637490) (lf 8389369933) (lf 8389369933)) (node (lf 2056383) (lf 7748461254658811691028) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 16643981347) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 123159664394326) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 1062960569982378058) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 891802893958037540) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 113262784806990) (lf 88521223348365) (lf 88521223348365)) (node (lf 113813212455051) (lf 105014501302310) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 8560054936911655288840) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 882803391284674610) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 112161125400643) (lf 891820486144081988) (lf 7305658333200028598407)) (node (lf 1908873) (lf 837753097870065688) (lf 1908873) (lf 1908873)) (node (lf 118211661586583) (lf 860290893927120932) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 846753703544717324) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784716) (lf 927848736091652124) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 12214403126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 1044940129259290680) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657838145) (lf 882786896999645204) (lf 8657838145) (lf 8657838145))) (node (node (lf 119307817394325) (lf 1008913531129298998) (lf 119307817394325) (lf 119307817394325)) (node (lf 565315) (lf 918834384642572342) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 14497079412) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 972878685722312742) (lf 3359023) (lf 3359023))) (node (node (lf 778255) (lf 1117015863829921888) (lf 778255) (lf 778255)) (node (lf 59929625468941) (lf 909832137216704520) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986913395) (lf 846751502910849032) (lf 7986913395) (lf 7986913395)) (node (lf 3440987) (lf 7231970454783723536440) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 8707773031077955321912) (lf 1597573)) (node (lf 6509830169) (lf 12482723856) (lf 6509830169) (lf 6509830169)) (node (lf 16040714439) (lf 882810539720867852) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 8560235080896750436360) (lf 8121147495) (lf 8121147495))) (node (node (lf 5033271307) (lf 113262784528400) (lf 7748542346939895201862) (lf 5033271307)) (node (lf 1351821) (lf 112160655638556) (lf 1351821) (lf 1351821)) (node (lf 67626072694859) (lf 882796792805621798) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 118756651794444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677893651) (lf 123158389325870) (lf 1677893651) (lf 1677893651)) (node (lf 67624059232307) (lf 13825065024) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 107764958068804) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 81371645837332) (lf 3293449) (lf 3293449))) (node (node (lf 6107127827) (lf 112163272884288) (lf 6107127827) (lf 6107127827)) (node (lf 98531217821735768226848834) (lf 117655261069376) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 7231754255613330292744) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 828755797709619242) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 972885284268572732) (lf 1409392645)) (node (lf 1351717) (lf 113254932676624) (lf 1351717) (lf 1351717)) (node (lf 102158438020456222074355730) (lf 860277698713649172) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 7748299120674179547148) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559941) (lf 83567178965016) (lf 8707809069770579001418) (lf 15944059559941)) (node (lf 63225878437907) (lf 9298140883638609985564) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241869901) (lf 1062954526829281322) (lf 6241869901) (lf 6241869901)) (node (lf 1056863) (lf 6567806583544469602324) (lf 1056863) (lf 1056863))) (node (node (lf 5838659603) (lf 1597512) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 119860458373196) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 1062958370959122502) (lf 7315693605) (lf 7315693605)) (node (lf 3473689) (lf 846766896073637924) (lf 3473689) (lf 3473689))) (node (node (lf 33537319477269) (lf 927853686511222860) (lf 33537319477269) (lf 33537319477269)) (node (lf 1477237857281687560) (lf 1135030259721961544) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13429788193594314358860) (lf 6789140484234552836104) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3342663) (lf 6936804531906789441586) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 1062968271932588092) (lf 4764803079)) (node (lf 1035927981061849222) (lf 10201071640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852302357) (lf 118757188689940) (lf 7852302357) (lf 7852302357)) (node (lf 141303956054201) (lf 7305739392490930634764) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3154255887) (lf 107212853067804) (lf 8707908153360427843666) (lf 3154255887)) (node (lf 31339772698647) (lf 4832362542) (lf 31339772698647) (lf 31339772698647)) (node (lf 105181121531399715726917660) (lf 97864320278578) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1958079) (lf 8707691946493453205524) (lf 1958079) (lf 1958079))) (node (node (lf 10330320810210796666888) (lf 16912449571) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516155) (lf 123159932829786) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 115461539463250) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 8707809048879858073636) (lf 3326245) (lf 3326245))) (node (node (lf 720662262378037388) (lf 1008923975214694486) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058123378647646346) (lf 630578720997998600) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 7231952413996934955016) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 7748542335944778924082) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40133852209159) (lf 136352529055779) (lf 8707773037675025088580) (lf 40133852209159)) (node (lf 32438747488267) (lf 963853888912883736) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798002144061472918) (lf 909832139095752740) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 972885281047347212) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 1008895937198424092) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 15101272225) (lf 909832140706365500) (lf 15101272225) (lf 15101272225)) (node (lf 141304157634784) (lf 891794096254402580) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 101715631349897) (lf 102265520652346) (lf 101715631349897) (lf 101715631349897)) (node (lf 1614019) (lf 102259413745722) (lf 1614019) (lf 1614019)) (node (lf 62129454227529) (lf 129755190755420) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522863) (lf 7305757421183091310630) (lf 3522863) (lf 3522863))) (node (node (lf 1319055) (lf 136352529055856) (lf 1319055) (lf 1319055)) (node (lf 13758980237) (lf 105012488011784) (lf 13758980237) (lf 13758980237)) (node (lf 8255332403) (lf 7748515291257270468616) (lf 8255332403) (lf 8255332403)) (node (lf 3277149) (lf 8707709980683172020280) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 972885284000137272) (lf 155653)) (node (lf 1826971) (lf 10200743952) (lf 1826971) (lf 1826971)) (node (lf 130305886822541) (lf 105012488208392) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 882780301540491272) (lf 16846315699) (lf 16846315699))) (node (node (lf 9740205138888510980100) (lf 1335312) (lf 945863681672626244) (lf 9740205138888510980100)) (node (lf 12550758539) (lf 963853888912949272) (lf 12550758539) (lf 12550758539)) (node (lf 136904298930329) (lf 90166329573412) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846315739) (lf 8560181039900245147660) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 5570453523) (lf 5570453523)) (node (lf 1405158271937331224) (lf 12482838586) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942183) (lf 1044940129527726140) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 909808494763917332) (lf 3227907) (lf 3227907))) (node (node (lf 7969714099905612644488) (lf 927848738104918074) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5167980613) (lf 1135009369000837178) (lf 5167980613) (lf 5167980613)) (node (lf 16712016103) (lf 1062977068226936936) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 882796792604295206) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3244397) (lf 118759604584504) (lf 1204363)) (node (lf 15100813469) (lf 14362001424) (lf 15100813469) (lf 15100813469)) (node (lf 15034073292) (lf 945860934504169484) (lf 15034073292) (lf 15034073292)) (node (lf 7986798679) (lf 1062968268442927112) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403029131) (lf 13087146000) (lf 8707809067571555745862) (lf 10403029131)) (node (lf 12684927117) (lf 136349911810076) (lf 12684927117) (lf 12684927117)) (node (lf 120410684874907) (lf 1044940128051331110) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 1062926485121892364) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86321931657349) (lf 13087719478) (lf 86321931657349) (lf 86321931657349)) (node (lf 67623924883483) (lf 16643981376) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925315) (lf 1062957271447494724) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 6789203550022498926628) (lf 3326221) (lf 3326221))) (node (node (lf 14698127515) (lf 136350381572160) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 138546787516480) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 630578722407284744) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 972885283060613162) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 972886383780216892) (lf 9463472261)) (node (lf 1315106069256880132) (lf 136347495497744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089990970752647314) (lf 860288693830090772) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122617) (lf 7453223273088327909388) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9887797112474035109892) (lf 918823944382414872) (lf 1044946171204436042) (lf 9887797112474035109892)) (node (lf 102816619585683) (lf 589870) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 846774592856358962) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 6789203541226405904404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429659287) (lf 14631067738) (lf 14429659287) (lf 14429659287)) (node (lf 1423172670715281436) (lf 117661569302606) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15638241477) (lf 118760813355082) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 882795693092667428) (lf 3522845) (lf 3522845))) (node (node (lf 85835946946058649289785356) (lf 112161125695564) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 50033081278475) (lf 9298140910026889052236) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484325) (lf 8560027915313891016712) (lf 16980484325) (lf 16980484325)) (node (lf 3162443) (lf 7231970451485188653106) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 1044938475428446268) (lf 11208302727)) (node (lf 12416508041) (lf 119856968712216) (lf 12416508041) (lf 12416508041)) (node (lf 12618104422856248573974) (lf 1062954525352886292) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1121531562716496056) (lf 8707691942095406694412) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 13892706443) (lf 878304192388087836) (lf 14496464988) (lf 13892706443)) (node (lf 65424633258007) (lf 112155286896686) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843423) (lf 909832140437930040) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 846758099980615700) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094462613) (lf 100066497396790) (lf 101715094462613) (lf 101715094462613)) (node (lf 70922862567481) (lf 136354475212896) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638257831) (lf 115461539659858) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 90167738859556) (lf 3326247) (lf 3326247))) (node (node (lf 270363) (lf 1008926176385433690) (lf 270363) (lf 270363)) (node (lf 42336231399437) (lf 860280996443275272) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 8560117987306438590472) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408215) (lf 118759201931314) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3162467) (lf 882806689819557944) (lf 155659)) (node (lf 8191210140627507527822) (lf 10469212176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 860277698176778252) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131123) (lf 891787499184635912) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268778631) (lf 102265520603152) (lf 118760410087492) (lf 10268778631)) (node (lf 1548459) (lf 10469359644) (lf 1548459) (lf 1548459)) (node (lf 136354006220952) (lf 90167738884132) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846119099) (lf 8560199054298754662412) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 1597486) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 119859250413626) (lf 12416639129) (lf 12416639129)) (node (lf 942115) (lf 891820491177246788) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 8560235087493820203028) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161560200) (lf 1008908582051905594) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 125358017388738) (lf 123151745351744) (lf 125358017388738) (lf 125358017388738)) (node (lf 8255283307) (lf 127551134302303) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 6936777505910978658346) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3375473) (lf 1044936275599786040) (lf 1597587)) (node (lf 319523) (lf 16643981328) (lf 319523) (lf 319523)) (node (lf 1835212) (lf 105012756447244) (lf 1835212) (lf 1835212)) (node (lf 16712130791) (lf 8707908112678497615880) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624270987) (lf 878287699444989976) (lf 118760544305222) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 85766739329052) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1126021967331868826) (lf 860285396771553322) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606910140) (lf 1062926485658894348) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 83572884127876) (lf 524323) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001394393267) (lf 14362001480) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 909835982755938374) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 801730901410463780) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 113262784528456) (lf 14698111115) (lf 14698111115)) (node (lf 963883583311200390) (lf 1008918473160097864) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930661) (lf 7231790284410349322248) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 7748542331546732412970) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 909830484996472892) (lf 13221601413)) (node (lf 30239724199943) (lf 702645109585575960) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241804309) (lf 891817739512496148) (lf 6241804309) (lf 6241804309)) (node (lf 13872528070710259515448) (lf 7231871351402665394188) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537246853) (lf 963859940656201752) (lf 1062960570519355466) (lf 10537246853)) (node (lf 1089973376620322978) (lf 14630469678) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057741) (lf 945860937054306354) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 7231952420594004721684) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 1335408) (lf 14429642887) (lf 14429642887)) (node (lf 12685107357) (lf 136353267253326) (lf 12685107357) (lf 12685107357)) (node (lf 15369543845) (lf 1044946177043005514) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 972886382169604132) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736230924) (lf 963883583041880142) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291233316286277107722) (lf 1135043453861691504) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 6936741458422261956616) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 846774594265645106) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208417415) (lf 10939293760) (lf 891820484533469252) (lf 11208417415)) (node (lf 1908901) (lf 138548666662936) (lf 1908901) (lf 1908901)) (node (lf 135804250415303) (lf 860280998322323492) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615731) (lf 846753701934104588) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143082815497) (lf 918823944650850332) (lf 129750157590620) (lf 18143082815497)) (node (lf 100617327796375) (lf 138546787188782) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 101161244287032) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 7305793440084505690132) (lf 8658034753) (lf 8658034753))) (node (node (lf 119309428007063) (lf 918841538581725238) (lf 119309428007063) (lf 119309428007063)) (node (lf 11806492703664705601568) (lf 138555109113976) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 127557845901416) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 6936741474914936373286) (lf 3260715) (lf 3260715))) (node (node (lf 221207) (lf 1135026965952036954) (lf 221207) (lf 221207)) (node (lf 59929625468997) (lf 882810539452432392) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 7305757404690416893960) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539287) (lf 8707908135768241799218) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 891813889074315320) (lf 1138821)) (node (lf 6509830173) (lf 376848) (lf 6509830173) (lf 6509830173)) (node (lf 13893198023) (lf 860285394758287372) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250681444) (lf 8560199052099731406856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1006739467) (lf 112161125400592) (lf 8707908145663846449220) (lf 1006739467)) (node (lf 15906349227) (lf 102265050841116) (lf 15906349227) (lf 15906349227)) (node (lf 51133398278219) (lf 860290894061338662) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 945832893736435724) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161240211) (lf 112163272884270) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 138550948364346) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990885) (lf 945863686705791044) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 118757188861972) (lf 3178761) (lf 3178761))) (node (node (lf 3959660571) (lf 1116999922454822970) (lf 3959660571) (lf 3959660571)) (node (lf 1026932878448541828) (lf 963882476215304256) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181262891) (lf 6051162634893771505672) (lf 7181262891) (lf 7181262891)) (node (lf 3244349) (lf 7453313361573549899818) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1062950674914705464) (lf 1409359877)) (node (lf 1368227) (lf 1008908577555300368) (lf 1368227) (lf 1368227)) (node (lf 7718264915) (lf 1062926485121916940) (lf 7718264915) (lf 7718264915)) (node (lf 16577880247) (lf 6789068428839538032652) (lf 16577880247) (lf 16577880247))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 1044943972986585158) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 981870486714122268) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555817037) (lf 118760074985514) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754468831420) (lf 738671708923527188) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 3691192343) (lf 589859) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 16643981384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 108858027245638) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 828752497564123172) (lf 3293461) (lf 3293461))) (node (node (lf 15944730714125) (lf 13087146056) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 1008919572671742024) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749317144652) (lf 666607517815701512) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211591) (lf 1044928579018391594) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 945859283626115132) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 83567179055128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7852499013) (lf 945860935041040404) (lf 7852499013) (lf 7852499013)) (node (lf 136905775456473) (lf 801717707270930444) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1171471) (lf 107212585173016) (lf 1044950569250947154) (lf 1171471)) (node (lf 1499191) (lf 16912449582) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 1062954527366152242) (lf 6241755165) (lf 6241755165)) (node (lf 2023663) (lf 972878684514353172) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 16644333688) (lf 13745439023113) (lf 13745439023113)) (node (lf 138551150198940) (lf 14362214486) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 111063493148746) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 7748542328248197529636) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638229) (lf 1117005970372755534) (lf 103914654638229) (lf 103914654638229)) (node (lf 120410282221707) (lf 105015709261880) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 6936777487219280986120) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 7748524321546269409330) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1122313) (lf 117660831105059) (lf 972888583340376132) (lf 1122313)) (node (lf 15637880969) (lf 83567716073496) (lf 15637880969) (lf 15637880969)) (node (lf 9076798002144061571270) (lf 882810541331480612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255332443) (lf 7305793435686459179020) (lf 8255332443) (lf 8255332443))) (node (node (lf 1224996691971784712) (lf 963877533110681628) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 1062954527768805432) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 8560172037099036901396) (lf 17249050873) (lf 17249050873))) (node (node (lf 101715094446217) (lf 107214598438966) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 963870381587365942) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 14496464991) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 828753597075750950) (lf 3408175) (lf 3408175))) (node (node (lf 86441664369572614215221262) (lf 1117015865977405536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12249124504285601103884) (lf 909801897895477256) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679251) (lf 8560136001704948105224) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 7748479288848530505784) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 909828287583830072) (lf 1138823)) (node (lf 4362346513) (lf 524304) (lf 4362346513) (lf 4362346513)) (node (lf 13893165199) (lf 882782499154460684) (lf 13893165199) (lf 13893165199)) (node (lf 8121147479) (lf 8707809033486695284744) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885902347) (lf 117660831105040) (lf 8560199086184591867974) (lf 2885902347)) (node (lf 1941669) (lf 113260167282716) (lf 1941669) (lf 1941669)) (node (lf 104576584825608357357961290) (lf 909818390569893926) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366077) (lf 1044953870201847820) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946329107) (lf 136352529055790) (lf 1946329107) (lf 1946329107)) (node (lf 33539064422427) (lf 14362001472) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 107758515617860) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 1044916485195890708) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 113260637044800) (lf 6107389979) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 1135024762163740736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 7305541231908302716936) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 7453331375972059414570) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 882808887232200764) (lf 2483134469)) (node (lf 160531180961796) (lf 123151745286160) (lf 160531180961796) (lf 160531180961796)) (node (lf 133605092909203) (lf 738671709124853780) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 666609716838957068) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 42332338626565) (lf 89620398735384) (lf 945866980207509578) (lf 42332338626565)) (node (lf 11289668611578869858322) (lf 9298275991627431346204) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8389369947) (lf 105014769909802) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 6789167512429386874900) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 13691543628) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 123158993305676) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 108864469893190) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 7305793448880598712356) (lf 3490073) (lf 3490073))) (node (node (lf 33537050976269) (lf 963882483530252364) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477237857281671176) (lf 136347495825480) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 139104127639757) (lf 6936714436824497684488) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375433) (lf 7231952437086679138354) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617434119) (lf 3408255) (lf 118759873216572) (lf 2617434119)) (node (lf 1368229) (lf 10201137176) (lf 1368229) (lf 1368229)) (node (lf 1531287651154952212) (lf 105013293318164) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 136904835801273) (lf 7453313345080875483148) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5301739535) (lf 10940022812) (lf 1044950570056351826) (lf 5301739535)) (node (lf 65424767508519) (lf 113254932676654) (lf 65424767508519) (lf 65424767508519)) (node (lf 794719) (lf 860290895269298232) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 828743703081713684) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345598996) (lf 16912769148) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516151) (lf 14630649946) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 115455097012306) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 945846089486581796) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413228692) (lf 1008923977362178134) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8634058124478159274122) (lf 860268901815189512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 7305739390291907379208) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 909824987438334002) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271621) (lf 107212584452112) (lf 909834884653596740) (lf 13745036271621)) (node (lf 58827831894059) (lf 1008889885857677336) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 909817291058266148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 882782498953134092) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 12214730806) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564909216) (lf 945860937725395004) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162371) (lf 8560181044298291658772) (lf 3162371) (lf 3162371))) (node (node (lf 119307817394313) (lf 107214866546746) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630403) (lf 918836583665762362) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 129749620613212) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 7453331373773036159014) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 138549404860528) (lf 1564833) (lf 1564833)) (node (lf 112713566560397) (lf 74773166784520) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 972885280778911752) (lf 7718199347) (lf 7718199347)) (node (lf 3318163) (lf 846777892800528440) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 882806688208945208) (lf 286725)) (node (lf 1237135) (lf 819738698689216528) (lf 1237135) (lf 1237135)) (node (lf 1062962225558880396) (lf 74774576095240) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16309182643) (lf 7453376393276635529224) (lf 16309182643) (lf 16309182643))) (node (node (lf 9740205143286557491204) (lf 1597456) (lf 118760409890884) (lf 9740205143286557491204)) (node (lf 15772115115) (lf 1134990677303164952) (lf 15772115115) (lf 15772115115)) (node (lf 136354476007638) (lf 1044940127917113380) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315707) (lf 891789699818504204) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 376867) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262908952) (lf 112162668904506) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942187) (lf 1062954528037240892) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 909808496374530068) (lf 3252619) (lf 3252619))) (node (node (lf 7969822190145161576596) (lf 963877535123947578) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6778626117) (lf 9298276008120105762874) (lf 6778626117) (lf 6778626117)) (node (lf 16712016101) (lf 1062977062656868447) (lf 16712016101) (lf 16712016101)) (node (lf 3178809) (lf 945847188998209574) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335435) (lf 3309933) (lf 1044953873154637880) (lf 1335435)) (node (lf 15100813465) (lf 14630469648) (lf 15100813465) (lf 15100813465)) (node (lf 1687756) (lf 945832893937762316) (lf 1687756) (lf 1687756)) (node (lf 7986798647) (lf 118756383555592) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476770955) (lf 136352529055760) (lf 118760544108614) (lf 11476770955)) (node (lf 1062952877562298508) (lf 138548935098396) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 138003407790235) (lf 1062954526560845862) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 76973599326220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 702645114753925252) (lf 12483584058) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 16912449600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 107764958265412) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 6936777502612443775012) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 136352529055808) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 1135043453861691456) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 6051198663690790535176) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 882798991627550762) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 891816086486958140) (lf 10000343173)) (node (lf 1351813) (lf 85772107743256) (lf 1351813) (lf 1351813)) (node (lf 8929206034056095482002) (lf 860290892853379092) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 7748371178268217606156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887797112474236461060) (lf 918841536568459288) (lf 1062960569982353482) (lf 9887797112474236461060)) (node (lf 133603213631667) (lf 13690830894) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321741) (lf 882810542271004722) (lf 6510321741) (lf 6510321741)) (node (lf 2105595) (lf 801722103706828820) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 14631329882) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656265465914) (lf 119860592590926) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15638241445) (lf 118760812568650) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 8560172045895129923620) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 112163273179212) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385855918146) (lf 1117004865827897420) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906676941) (lf 738665113464373256) (lf 15906676941) (lf 15906676941)) (node (lf 3195211) (lf 7305757427780161077298) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355786375) (lf 10939293712) (lf 7453376426261984362564) (lf 13355786375)) (node (lf 15637733513) (lf 123155503644696) (lf 15637733513) (lf 15637733513)) (node (lf 119311441748167) (lf 1062930883168428052) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302006923448) (lf 828739305035202572) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 13892706439) (lf 89620667170844) (lf 127557845287016) (lf 13892706439)) (node (lf 65424633159703) (lf 117653516124206) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827035) (lf 945860937456959544) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 8560136008302017871892) (lf 8658067521) (lf 8658067521))) (node (node (lf 119307280507029) (lf 107214598045750) (lf 119307280507029) (lf 119307280507029)) (node (lf 11806208975238779568160) (lf 138553498501216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 115456506323026) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 8707908128071660404772) (lf 3162411) (lf 3162411))) (node (node (lf 270359) (lf 119857707090010) (lf 270359) (lf 270359)) (node (lf 59929625469003) (lf 860285394489851912) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 8707691939896383438856) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424599) (lf 118759202127922) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3195235) (lf 972886383511781432) (lf 548883)) (node (lf 2214830105) (lf 85766202163216) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339946054) (lf 738667311078342668) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389566579) (lf 8707754990291166740488) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268778629) (lf 107214866432016) (lf 1044942872669552708) (lf 10268778629)) (node (lf 1400973) (lf 85766202310684) (lf 1400973) (lf 1400973)) (node (lf 1117015867454570648) (lf 860280998456541222) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9298289549712696230074) (lf 8707773006888699510796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 107214597963822) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 123157785346106) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 891820484734795844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8707809040083765051412) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 112163408068740) (lf 7516782656) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315742795) (lf 129755190820972) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 801734199945347114) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 1062950674377703480) (lf 7158066364012550996100)) (node (lf 352291) (lf 16912449552) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 76972190040076) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1044909888126124040) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476885643) (lf 107212584632344) (lf 1044943972181180486) (lf 11476885643)) (node (lf 11142328850567594852390) (lf 963856087936139292) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1126021967331803290) (lf 860288695306485802) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468946108) (lf 6789140490831622602772) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 85771907383428) (lf 1335360) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 14630469704) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 945864786217418822) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 6936804524210208047140) (lf 3490065) (lf 3490065))) (node (node (lf 14698373275) (lf 117660831105096) (lf 14698373275) (lf 14698373275)) (node (lf 1035941177349128326) (lf 112157702848584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722662989) (lf 7305577260705321746440) (lf 62129722662989) (lf 62129722662989)) (node (lf 3293509) (lf 972888581595545642) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 8707773033276978577468) (lf 11074183301)) (node (lf 56628540203047) (lf 7895909108658213191704) (lf 56628540203047) (lf 56628540203047)) (node (lf 7852417093) (lf 891794096455729172) (lf 7852417093) (lf 7852417093)) (node (lf 13872496543863466164280) (lf 765688910251900940) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 112710479093893) (lf 963877532842246168) (lf 118761349414994) (lf 112710479093893)) (node (lf 1089971177395601554) (lf 15033172014) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555702301) (lf 118760075051058) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056439) (lf 7305739396888977145876) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 917571) (lf 14429905047) (lf 14429905047)) (node (lf 16980091067) (lf 138552290541646) (lf 16980091067) (lf 16980091067)) (node (lf 1062977070777794724) (lf 1044946171204460618) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3522847) (lf 891802892347424804) (lf 3522847) (lf 3522847))) (node (node (lf 86322065875085) (lf 981897981551394894) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 105013293342740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 7231889363602151653384) (lf 7584211051) (lf 7584211051)) (node (lf 3342667) (lf 972885283597484082) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355901063) (lf 13086818339) (lf 8560181070686570725444) (lf 13355901063)) (node (lf 1515657) (lf 819738699360550936) (lf 1515657) (lf 1515657)) (node (lf 119311441649815) (lf 860285396368900132) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615723) (lf 8560136003903971360780) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035172900632860393480) (lf 918841536836894748) (lf 1062977063193772136) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 102266795671606) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922204) (lf 105015709237304) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8657969249) (lf 7748515297854340235284) (lf 8657969249) (lf 8657969249))) (node (node (lf 88520954912905) (lf 927848737836482614) (lf 88520954912905) (lf 88520954912905)) (node (lf 11806492703664705568800) (lf 100060390490166) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 129756869156972) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 6936777503711955402790) (lf 3309867) (lf 3309867))) (node (node (lf 221199) (lf 123156241973344) (lf 221199) (lf 221199)) (node (lf 51132458639373) (lf 882780300131205128) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 7453331357280361742344) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359067) (lf 1044932977870307378) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 972888582535069752) (lf 1204357)) (node (lf 2214797329) (lf 4295344144) (lf 2214797329) (lf 2214797329)) (node (lf 16040714443) (lf 860288693293219852) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 972892977360420872) (lf 2023543) (lf 2023543))) (node (node (lf 1812045835) (lf 112163272884240) (lf 1044942873474957380) (lf 1812045835)) (node (lf 15906201741) (lf 10469507100) (lf 15906201741) (lf 15906201741)) (node (lf 67626206978123) (lf 846767995786592294) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019261) (lf 8707809035685718540300) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161436819) (lf 117660831105070) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 589888) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 945863680263340100) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 1044916484390486036) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 1135014320964337722) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 112157702848576) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 6789032397843495747592) (lf 16040960235) (lf 16040960235)) (node (lf 3277117) (lf 972878685990748202) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 7305793462074738245692) (lf 2483101701)) (node (lf 1400995) (lf 4832362512) (lf 1400995) (lf 1400995)) (node (lf 6107586579) (lf 105012756643852) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 6936642381429482881036) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155085) (lf 878301993096364056) (lf 1062958371496099910) (lf 1155085)) (node (lf 32439284424723) (lf 1116978477548503068) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057755) (lf 93464864456746) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 738671710534139924) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 1335368) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 16912449608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 1044943978019749958) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 828752499174735908) (lf 3375385) (lf 3375385))) (node (node (lf 33537051025429) (lf 136352529055816) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259986953) (lf 1117005965339246664) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408012) (lf 8559955857719852957704) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227975) (lf 93466273742890) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3539325) (lf 118759873019964) (lf 1105927)) (node (lf 12282290311) (lf 100065759117336) (lf 12282290311) (lf 12282290311)) (node (lf 6241689621) (lf 945837291984273428) (lf 6241689621) (lf 6241689621)) (node (lf 136905775325369) (lf 6936804511016068513804) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140973579) (lf 1116999920173121560) (lf 1062964968028864594) (lf 1140973579)) (node (lf 31339772796967) (lf 100060390408238) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 97864320016434) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 828743701471100948) (lf 2023615) (lf 2023615))) (node (node (lf 31337759301641) (lf 16643981379) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 111058459811914) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 909817290856939556) (lf 3260709) (lf 3260709))) (node (node (lf 103914386137229) (lf 1135020368882270286) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410416439435) (lf 107764958093380) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449927727) (lf 801715506637062152) (lf 7449927727) (lf 7449927727)) (node (lf 3457359) (lf 891810588928819250) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271623) (lf 119859854393379) (lf 909834883042984004) (lf 13745036271623)) (node (lf 1044936279761125512) (lf 918817891968090136) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8191327264458147414166) (lf 882795693293994020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332411) (lf 7453367388276404027404) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224996691971768328) (lf 981874339434151964) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651826838) (lf 113261912113206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585337444088922144) (lf 105015709433912) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050849) (lf 882786898610257940) (lf 17249050849) (lf 17249050849))) (node (node (lf 119307280490633) (lf 1116999922186387510) (lf 119307280490633) (lf 119307280490633)) (node (lf 614467) (lf 1135007169977581622) (lf 614467) (lf 614467)) (node (lf 62129454243913) (lf 127556167467100) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 828753598686363686) (lf 3457327) (lf 3457327))) (node (node (lf 1319067) (lf 1135030262339436640) (lf 1319067) (lf 1319067)) (node (lf 13758980293) (lf 945860934235734024) (lf 13758980293) (lf 13758980293)) (node (lf 7852679219) (lf 8707709954294892953608) (lf 7852679219) (lf 7852679219)) (node (lf 3539291) (lf 972880885953560632) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 972892980581646392) (lf 1204359)) (node (lf 6509830161) (lf 589840) (lf 6509830161) (lf 6509830161)) (node (lf 16040714383) (lf 891817738975625228) (lf 16040714383) (lf 16040714383)) (node (lf 8121147447) (lf 945830696323792904) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033385995) (lf 119859854393360) (lf 972892981521170502) (lf 5033385995)) (node (lf 1548429) (lf 117658213859356) (lf 1548429) (lf 1548429)) (node (lf 104576584825608357357961242) (lf 945860936248999974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 1062968268711362572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946361877) (lf 138551552344110) (lf 1946361877) (lf 1946361877)) (node (lf 67624059232299) (lf 14630469696) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 1044942878508122180) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 1062930883705405460) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 119857706909760) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 123152819290176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 972854494452875272) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 8560136020396645777450) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 8560172059089269456956) (lf 4630618117)) (node (lf 160535408844834) (lf 7516717072) (lf 160535408844834) (lf 160535408844834)) (node (lf 1089990970954113218) (lf 860278798225293332) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 666609718449569804) (lf 2039929) (lf 2039929))) (node (node (lf 42333143965709) (lf 83567380529176) (lf 118760812544074) (lf 42333143965709)) (node (lf 11289920815357227327522) (lf 12214255662) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6241869853) (lf 93466273767466) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 765693306687799316) (lf 1007727) (lf 1007727))) (node (node (lf 10268893331) (lf 13825761358) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 13691125836) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 108859436556358) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 7453367401470543560740) (lf 3391773) (lf 3391773))) (node (node (lf 51129237020685) (lf 981896882039767116) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 138546787516488) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 7231862342004387381256) (lf 16980484331) (lf 16980484331)) (node (lf 3424585) (lf 972878686527619122) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 1044938474623041596) (lf 4765048839)) (node (lf 1515687) (lf 112160387203096) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 81370236551188) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186392) (lf 972878683977482252) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3154239499) (lf 819744752848519196) (lf 1062964968565866578) (lf 3154239499)) (node (lf 65424767508503) (lf 117653516058670) (lf 65424767508503) (lf 65424767508503)) (node (lf 778331) (lf 846777891391242296) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 7231970434992514236436) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345598984) (lf 16912449603) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 136354072559706) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 1044950575089516626) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 118758262407204) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228684) (lf 117660831318102) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1679437) (lf 666607518017028104) (lf 1679437) (lf 1679437)) (node (lf 131407344877774) (lf 7453313342881852227592) (lf 131407344877774) (lf 131407344877774)) (node (lf 3391829) (lf 909824989048946738) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133315338245) (lf 89620666875920) (lf 972892981386952772) (lf 40133315338245)) (node (lf 10994520702000933650442) (lf 83570400428056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 136904298930391) (lf 945860936114782244) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599019) (lf 8560172032700990390284) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422740499) (lf 89620667564060) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 118760075132988) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 8707754996888236507156) (lf 3187075) (lf 3187075))) (node (node (lf 119309428072601) (lf 918836589504331834) (lf 119309428072601) (lf 119309428072601)) (node (lf 1663171) (lf 1008908577555349562) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 7785381951) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227955) (lf 8707709970787567370278) (lf 3227955) (lf 3227955))) (node (node (lf 1269911) (lf 138551552344176) (lf 1269911) (lf 1269911)) (node (lf 15906480325) (lf 1044940126038065160) (lf 15906480325) (lf 15906480325)) (node (lf 16577880275) (lf 882780299929878536) (lf 16577880275) (lf 16577880275)) (node (lf 3375457) (lf 7305793459875714990136) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p31845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c480b83770a5a0f8c1c487a90dfe20343ae902b0a32145412e912b1ee615d402c825523060b542fb916322ed45661169168a25714b40038de10f6611c480b83770a9a40141dc854b20520f8c1c487ab0e0620648b585828f6700e401b917d200911c623885170a261ecc1b98375200a403c1fb841507b11ece23880071bc214b428b851322ca40142a68f3307ee0f6487c87510dfe1ecc8b78415076e403a7dfd1790ea91d9e3f1885b0e6d11c68159159000e37840548e5f006602cc7cb902b0a5a15342a48f332052164487c87550e0e2094812838f8d360fcc2dc4007a056146428b85150a2233ac003801d004a024c1c785050a0e14342fa85f7203e3efc8c490050a9a3ccc8959017016602a47cb8e5f007a45b43a886ff0eba1d9c1418261062e3dcc16982d504aa017c80783b108e611c417b512b800e46248959004a3130e0c8c4918ca31f1e043d4518d8ae609ac2a7518b8546397a1c7c38f20524626815854922b10e3e815838f1e6615348acd1592009461e34e85b8a30b145c28883ae871f169c00385730476153c895838e9dab2084425880c871f405c8c080070152397c01e80b31f2e16442b985a70476153c115801d002a14b428b85110aae43e43a886ff101a143c1ba900f075e0f4c1c74007a056001c76a84592049460e1bb858f0a1d458e2fa85f7203e045c7df4007800e146428b902b04d63ccc8b19005009200bc07c822b0a5a144c0858fbf0bee08fc3a886ff0efa0b0c18b918305123e5a8c1c26b1e6608ac81580070a32145c8b19005009200bc0858fbf0bee14b42a49029047e1d4437f810d203e20341bc85910a1e155c8c0c2611ee508fe115823e848b08ac01e8244a2f7163c2da5163a05645ec0239162a2f7001c81585190a2e00bc22d8ed5089e043480f42938b2216d2120c223030d001e12082932052001c7fb917b0a9a401401f82a51cbd45ee1208f33007a397c1499029000e0a7c7fb42938a96152479980432009001e1498f970482019c807855500ca3dcc02b801f000e3ccc2a69005007e0a6c72f40078b22000c116902b0a5a146428a823f0ea21bfc3ae87670efa0954141800705aa0c5c1698fbe852709040328f73045a14b41498f33008640142a4902922f608fa149c2410a9a401401f82931cbd45fe1c485b90f5a45e641e8824848345e48ae80651ee608b42968240a2f3019c8078057003e45fc802917922fb15347995179803e015c033900f22fe40142a490290ea21bfc406875d00ca3dcc116855506ea40ac29685190a2a095416a917d1f2e16448bc850ea2ff1d4437f87b30aaa0dd481585170a2a0ecc1d0845f089e110c80f517d80ce403c2aa87510dfe015c3ac870d0f5e1ecc1ba852d22f640a42a482970b8e401472f83b3073e0e2420483e50b6e405a8bdc067201e15540328f730ea21bfc3ae8057045a095416a823b101a0dd400985730a5a145c2d3854f22f6143c2c7901707ee0e3a8bdc01f2056146428a91798bee45de1678fbea2eb1ebc38691738eb243e28b8c04b01a545be2048415201e155402d839ea2db14b487c516b8aae45a612e8f72a2cf18ec0a782f4a2cb4564815516388b63b523e2c7c510961ea28b0c2731bc144ae2a490290b1e0ddc815852d0a2a024c01480252256397c1f590250d36453441086ff0f8a0f342498495088a407a895c029002a44aa8afc7c510961d428aec26b1e65456e01f822f0a8209028acc4552049455e0b7816304194556302868d05a1454e29f8244a2a318ec0a784788e671d5c4158732a29f03143e2884b0e3d452e0268390908f1944098c73d1012211a095c131002e04aa2ddc5890caa196436e45b786fe452a27fc5bb09fe16da8a6c58f07ce16e28a5c5a501660f62083c109020e083289fc5831c6744fc3ae476587fe44f235ac1cf03a6032410681070ec91ace35986c70d691d9611a80d3005e073c0e98e328e1f1c3c3b251498ec61ee63fe87b8a24b44943b351478d8a17b442c914590b620b28a1c84b0f8945061bd83948f031bfc3d94007800e00143c0513f9096205a89ec37b071d44ee4258766a2731a842dc5137804a04ba89ac7b50f8d44b62c8912ca267051410651318aaa0e7a897c70310311e0618c85f705851c2638487808f6b1c0c3da512d904216e2895c401071d44a61e58e438f9a1dba2a3c039006e00cc01885471c92390a893c5b90f8a44964258820a2471b8c2f6475f909a1d7a890c545223f0dec2008390a23b042c09747cd8e1a1f32724c37b0725151e2a38e430a8a392288dc84b0eb944663ae884b0f0d1dfe3bf9117907a1daa88ac10d025d151e2a3854d1cfd444e4029111906a1cb2887c149029a00ba0a3c14b028e00ba886c141027e00ba389c0db01e90db61ac836c8e23175437784df01b6087c27a87ff100a1c4c38887ef0e5a20cc25080f307d617aa885c10b059d44260fc81ff03bd441e883900707ca4062883c3e907de4002882c2230286062a881c1a1034a0f6a880c3f1207143fe11a80230a3e096a87ec1fb0402077a87dc4550892408a705c3b30772382a87cc22b048143de11a851d058e096a87ac431137943ce0348e3380da08326d3c04b025d36566ca8da7006600dc7194da79b2a369c01e8d929b2b00d401d80411b29438e8798e9f07de438a879c3f107da3a6a878c22106d5) (ReplayFast.packedGroup 6 0x1fbe42d87ee8fc7216c3f147d390b61f4a3c6c85b0f1920ae415883a8ff720ac3fd479790561e5a3c5c82b0f151f2641e87c88f2b20f43ca4721907a1c823c4c84d0f112036425880c8dfb212c37e47dd90961f72362c8610d89217643286c490b32174362481590c61b12409c85f0d89204642c86c48a1f2044287480f901e143a406c80d0a1d1d3e40a850e8e9b204c28741f58e9a07d23a5c74b03e91d263a781f48e8f1d240fa470b8e8e07d2008c70b00211c1638280108e031c0400846fd8dfa0042193c35b064d0ca61ad8328893f137c24f446389c2118a230c4e108c111962708464881f138c207441389c6104a1e4c37707910f361bb83cc878f0ddc1e344f389ba13ca277c4dd09dd13c626e84f0a3d708848f551d786c2475a1c9c37b07250e561bd8394a36313a48d851c38702470a8fcc21f09e91ece37987b2a35716548d551958c0e4652895c37f225547de29d8244a2ab08e48aa516b86fe45aa38bc3750e2d0e461bd8390a2970dec8a5511f809a447a8fac5451c91139e028913c884313ac21044a989ce12a21c6c37b07190f761bf83dca21708e488542f386c60bca17bc36305ed0be61b182f8887f0e0421f433986c20ce2199c36106650cc61b0833084b708d412d42cb84720b2a167c239059d111e1c0844688830e0422043b186fa0ec223ec4e908f911ee274847a88f313a423c42f186c60bc217ac36305e90b4e11c82d2859b08e416642d184720b42144c23705110ebe1be83ae87570df41d543ad86fa0eb21ecc37f07b10f6e1bf83da888b0e04222447589d211d223bc4e908ed13f627284fc8963139c25844ad89ce12b2255c4e7095512be27384aea2070dfc881515189d245420f1c23903c5459e1b19166a243013489051f382ba47c6401873990861ce28f7c4c923b51fae40487ea8f0b210c3c251ed834607622b6c56d0aca19828f5c4dd0de613ca8f4c6f30996047c6d0918923c1478e19e91e2a3cf479c229844f1de1479e784845b20fd479634086ae88870e0422151e38996476a8f0c213067a477e0ca81c683cf1bac27091d908621fbc3f8885b10a61ffc3f284f303ce118a8eec6eb09961d166d082151016071c3d38744a3b708848e351d9833a19ec218849ea3af1a0c19944f789ba13da1c9c049072547561b1814305e1474e4018841908621026d0c4dd042a132c2794d93a3a636840e081c31b2536866da81bd1b41474e6d58d99037e37ca8e8c3e307e23a428e7cf1b2126114486c51cd8d921b3c35544438c0e110a8e5c1a1019207628e4ceeb20aa11448214443822e110a8e3c4dd0de613cc40c836c866b0d8419a51c583ee07fc0c147718f321dc21cac0530729470e08684448ad315b42b486dc858308c416051c18446060a8dfc381021a110a8dec381088520762aa805b0b06021c40e871b8ffa1c6a8ddc37d0ac60eba8a2c5ed0ee745143b951b981b60aca387c55b0bf20b8c28782550e1e205219bc361066d42a61b08683066d42260d181de9d4b14cc2c14e8f845e02641414e8b9d1642241db906a9d170ee41da90a89d033a2c7408e7d07c63a92740ce8b1d1e0f8474051b781320fac8944e8f87ce3a2e7478e8b07da39da8dad1b5236e2bc41818afea36f0bf41808b24a36b29ac52b82ff14b546ce37186a4a363051423c512986ee165489491aaa35f0fa41f29090a35b07dc0ff8184a35708bc05082828f5f1ff43d751a983ee07fc0c547358ffa1cd28d3ce191c56113c6ff51a5a34a11642268e1ea34b38642298e2aa347146c28e868e8ed7150c2b2916e8e5b087c37784dd0baa0d7c06d83170ffe201442d88350e8e1dcc42c872d1066468415980f301ea17ac2f682790aae016404c80330b2214bc141876f0ed61ff441e870b10221d84008850f04aa04e431181f50d8a063c3358336a34317541af80db056120be4288853105d467e373836a89eb137437784f48d6b034406486b500d200ba8cec537233700dc87c51878a6e461a8ccc53b0b2208bc04c8245050244ec3a85197a2de1bd436e477d81420a020c6c84b0ef906260c481f90319465608b844685d30d7417451938dfe1eaa3d9c3590f65464601c8388859300bc0a382c905e946363cd918b90b61dca8c4c8010e7f214c39f5183828a062a8bec5ed22ef45143e9516f8cfe19f4295516d8b3e177a8b5c0a907b145960f780f2a2c71a0435851598baa17b2895c0a907b53b561a986b2904b137411087b309ea20663d188079012201a3d9c22106dd0e46028839083c7181c08b82ce83c307840fb81e28ebb143c76a85b8848714d412147178aba017c1d0470da1f21c1e04287038ea61bfe42687168cd301140694007800e409c2a2854ba2ca4012238c3e52315001e0038de10a963ccc3d98471202e14b43348549205243e43aa8707104a1bfc8a690248dff19a42a4902920561a6c8124669800e37842a58f330f6614b487c80071bc240141dc87b308e2405c1bb852d0eb21c343d7838907c240922d9c409084d152e0038de10a9a40141dc87b308e2405c1bb852d0a9640a41f183890f5a1c1c412858f0cd21d742d946698a5a40ac0038de10f6611c480b854b2052153480283b906ee0f8c1c487a90dfe20343d58703103245a411685572306182c2c146658cd21b24332475da2b2152c81480071bc2153480283b90f66)) (q (ReplayFast.packedGroup 6 0x185c938525184960bda5abcb5f09022d5c2208431070a42028c8c82d0bd52d963788b2490cb28b493c8b69104a2a945a680d112ae2db44328b2492af17243594953834642a2412d19116ca2da4516821f154a2b4c06d8b2525662d0441280b701e6444440284c723f120965a69109098e17541af86ef043e13745a6895712a647e441291c70ffe1cb417d918b16264684425831f0496204430b82dd24a11c460ce867b0e214ace377821f03660f7c95984f6a56b1b2436786b0a56717543ff88052316444441991a125221fd42f585ed01321644019852f018a16e4958c72510514a0e14482a6a3232d945b48a2d15a62c94264821f169a255c4a991f9238e1cb494144c18de22d342d88673067e49f42609190a55f18cc36e52ad87824aae2ec8410a5531a1c19a92a78c021b72952c5d905614a8e2c192a1a25e1d4a94fc7cd0e994a6e01f80c4a52f462c8d052938d160cda432c6f1154a08945168b4d10ca0db48449283867e2c4a8c8d19103bd2a96552928316821354949928325362db437b8b69145a2a945a080bf04222d3456980db01e61ca439f8b250de24a5c94c8b130b4e1a0c358529d8dfa1d4487c529b96d228b45528b41017e084437185b115a64a6606d85d522514a5e0ca833d039148fe1a1923ea52b48140795293945a2a949418b4116ca2da426780bf042247e4402911101e6036c569529181b603ca941d28315494a3e268928d8dca13ca941ca2d25062c945b48211169a1bc44329225067a0d0c5898b6d0b924a2e34192898dee1ac2941ca2d16ca2c941088b4d12ae254c5b4925716da4a0c19e92891625495e1a19256a5132b4c06d872d23f2070c25c80f316be1c9c0d7918b250f42a4942c27923414a0e5168b650422132c8e352818ce60ca2899c4e9226549fe373927d86da1a9c93dc83b0f3948d60928123005d48ae3f38464969b2d34516520d8902460a5a6d20d06a62d345a08b6906762db437185b1164a087491a4b4da4562da419d8b25145a1bc410e8b4ca4f308745925277810203d25a6d22510cb1e8441987a30fb21cbc2118b4d10c948ae9158353241949d60d29232a4e704640ad520fa41e17aa915cb6d16ca0cec516821f24562c92938c24b05f60bdc8da520d96d2483451652478baa491a906caa504220cec59292270f461cbc3a1920d168202fc26a9164a41b0cec5528b25244e1e8441987a30fb21cbc378927116ca08445a6920ca4e32da455286ef042a0cec592922724df1e8c40384f6a4db013489e52478de2491a935c7390e5549a60f79248a4cf020407b9265a22613da931c0f3234249868c58726a4bf081c0c1525d844e13f292dc14705ed49660718412a4af084c26891c6a4ab1a3425852538c5204f4232525185ee2bfa927c14305e9486e2e9921a969b108c59a8b4d0ba6493606e8413076e17b2925c0db24930db491180f2a48f489c90885eaa48b07248ffd1ff01e5490e0a182f6a3b347642795165a2ca0722920c549071948fe373836ca47b0694257523b8ba6104291cc56f076148de0cb84c50ce2128291ac36d0f3a1e8441d88330bd61afc26986a6a4670f4425752318a7648be8fb922d9f7e16e28c4c215231148ae26491c687a70f4c05a5229906e17b235cc1af0d1a12ba2f7c11f038d17a62f786b90bd1489e10992258de20db2911c72f0f454886379836ca43f0efc2035189a3f246240e4521d900e1de290dc0dd0821486688880f4a42f20cc2f652158392462427952138ba60e6420952118f4a20e2907d20909ed1cf639e87a287770e641dd520d81ea03dc06e80bf169a108c5a0520b89e648264038836a40f43c407a52058fa61c9a901c5d90565480607a90f10bd947fe8888740a3fb19c424f51fb840e062a8ecc6a7237320ec40051afa3f2467e88980f48ee31dc43a75191834a2d7a8bfc06100c608328a9c0110e9944c60fa8814a25303cc2f590f18e6220e2432cb4d10c7037407a4861822e181c168485f8026007c097472d86c21cb235ac04b0d690b261b182c890b70dcc8bf4711896a1c420f3c61d03cd1c3e116870e903b0edc40e470d806e1c321c7c537071d20961ac882490a7137c8ec485187d646ba426c0a12251212e1af91b88ed708d43b5484386b2467a41ec37323211df62ca877c906b0dd489848098082454a3fec53f21f1090e1158242857b08c415e423d845608f21b7c35906dd0ac61af82b0850708bc1414281845e0a021e7c377079d1fd610e871287370dd41cd43a186ea0e8212ac22d04a9094e116825284a308b412842b386be0aca156c35f05590f2e1bb83ca856b0d7c15a42af86be0aba13fc22f04fd0b0e11882c2857f08c415f47a786b243c21b5c35906d50da61ac836886cf0d641b3438986e60e221cec37507390e7e1ba839e87470dd41d1443b86f210ea250c4df094110462718410893b137c24e47498f4e1d223d2c7a70f491dee3d3877a8e631e9c39841f5901207d23a1c8090e851f4640487d08fb320243ec479990121fd2397c8090e5d1cf6404873c8eb71e643ad47258f321c9238ec7990e391e0e3cc878280231ff400847238ffa1c8a419c83510651f5e41a87d68f8320d43e04777906a1dda3f0c8430fc11f9e42187e68f7f210c3df483b90a621423f8c8530fe11f7e42987de8f1f214c3c7481190b62042385c85b0e15) (ReplayFast.packedGroup 6 0x2c929b4c75b21f12c962aa83b700b61d443ac87530f021c6c8978835010e02142c0821701ba17845925367806e1d44121536586c217ee2d280b3051108c62aa805b0462164487c87510eb21d4c3c0880d0e3644bc41a83a10bfa17ec2fc80870b02160c2e992f70dd21fac40a536380f60e341b193618a22096c009913ca52b4a542c1535f8b2220329aec26300f54d6e2ca83caa6b3146c1ec52a38a6a4a8c1214a07940e0bfc50453578a7e362a9aac78110694d4e0088758a6a30d8c9a7c56f00e2096a675cceb1ae6191c6b6534d8a7643e47df914ca5db026c97680c4a6971004273534981220074069534790521d6c11f5345954a071a9a1c09b26831d6499fc72301894cf62aa839aa677119c99cc06707614cde050859507994cd604d80c4a667005c01280d2a6631d5c4158614a64f019c04853258a8a0e32991c36106c632a608b860705a5328e2cd85ca9943151464ac0492281324602891f4991f32640604c6b880a450261fc003000a0a0c3bf82c297c720b42f642a58ef6217203dc2a500f631ac1358be300664c9a152cc3f00f631ac99182a519520d8436986cd0b4e328464a86ad0d3a2c9c608caa7067a2c52152c07b18d64c8c1b18361259232449928c8f00f631ac0d98ca90b224cc41528c11194602641f9838f25620312998c5a719521b4c1b086cd192a1ab434e831916294cae04c80c4a64f0a6c6084e8f8b223a3a992c07b051631aa650c07b053231aa64cc7210ea901ee03d827119424cac64c532183b206f4653ca97152a0cfc5534ca58c7e0c52650c07b194209bc5f14ca180f60d8c6508315194a14d49928c91006e090c3ab882b194e39240288c3f994630fc22c8ca8994f18fc2a48ca9194e17dc30a869b1945328603d8ca9194205e49938c3e99270edc2aa805b074101ee649807b265632649988161264232943238ca8a6634cbc990c545041207f4990532f8d9a1b5c330532d87661554752532b99521154651532988ce46fa64fc46717a7158c1d84a57821a04b216ccaf314ba0bf458b407b86c6324c8da86cd0dae198403d8031008647d464c407b992632a41b191b50d9a1b5c3308a57264e30fc9928c910bee14fc31f90f90ea21d5c415861500f64c7c0238c99025a113c0868c9e80f7324c9928c9104562f4c1b18be300f62bcc0408a1880f70d841ab82d905fa2b0c4988b03162e2c8c15b867300f6175437186c50dfa1ddc06f82b294af0d8c8da9325192217dc29f863f17a60d841ab8a5b14ae29645298a6905b21754378827317c600dc87c875710561854339833f26361b143cd877706da07a4159532788b2328a992c36106c6078c9648c9f187e114c6545323853a329a990ce49263e01440c1531f8a8a0e4a98ec5d50bd54c6e1ad867310214c660fd820125994c5e58b833f16094c563789249843a4922989c7a510b910f628e83af087a11f251dc221043e28ea953c605254d1a9e33986a6a623010411e530f844e051427e86c908f54c3630e864aa557038c95552d1843e037496884f6a617021c381c70321f112b60d7868d09594b0e37292c2a6131be433153078df24bea911d22306dd4c160ca93038ce60c9a980c34f21514bfe37b85c9069e1ac297ec6e5096e13ca97dc22509f929ae10f8a6aa5f3087c27b52f7826e187423152f58eb61d3a979c5d30bd51d064198740a5e3053c23e50c79d02214483b83f1218d4bbe08a81110419430e8618e9f07ca422a871d0e3210d4bb626283cca5d70d840d1820ca5d3068c19b482581022092260d0f709810f4e0d080e507a50ba609e82e8a5cf20443cd836ca5cb014409652e386520db4970c78f0f39254e1a88952a443088491052df844a422296ec21d23421bc48c5879b06dd4b6e10886e3017e28b28c8c81123214596108872f0e86459296cd11301e525564aa80f2a5af016412a52d58102057a947c215251d4ace95981c6a2ab1b3c8aa82f4a5a7011c04852d188221f5e3eb8804a59f03441a69088a59b03440ec52cb906e17aa964c10b05954b1e0a7847aa58b051423d52c389e64b068dc86a4a3b31b948ec52bf87020dfc25542e98c520ba295ec3d5035a12ba95dc01f024d48ae91587d4a5731d243ed52b780ea03d2902d20501e94ace3a187908e8f1ce43a352a982f204aa94fc0590aae454a94ad12f101d4a0620984110aaa4a7c1e6527985060164008876ea4e344bc3d552338da61ac2345c68b050e0cda5b6c36125512da6023917f005d2d968dc84f296bf012489e4b578e721e7c1b74b4d8d0248ca5a0c1a503bd2cd63358336964b4a542084b1384f20cda57fc8330bd12b4e3f8880083930db40e48aa58e861e8a535c0dd01e528b62d8929890cb06544324959833e0684017486586824a02412c13502bd0586516927902c11f0e39887c282c32da45b2816115a5130617682ce82c321945a08b69154a20941128a2d169a2c9426081df02c2069425d8b5e92ab44443a544c18baa036c1af8b4d12b2255405b80cd01920a8c89480f30b621c9c8888b6d23161e8437b91630d62212c1b78b5f0d9e19ac12582fb09be204416e925b15fd05864128a2d154a08945b4886516822cd459285d506be2d340f091092112077c08c8b13034a067c2608b5f16da137c33d86f709fa139c5ab8a6b01021fd439587270e72462c40881611096))) (q (q (ReplayFast.packedGroup 6 0x90c3a887590ea61e0438d87af225e34dc6638d0d17ae4cb43d593230aaa0e841cf938f0dfa02142c085831a2a04ec2e9840d042e040c37481f525953efe38e8d1b006e027c202853504ca0f7c1ff840107ee34cc66a8c15199633442c7809b21f21d443ac875522861c8c8bc92ec9a674dd403d4d2b8b220e3a68dc07b26ea027c9bc807a95af3efc2da4231876e4e3a04fc265013e100456b809f23361c74202853504ca0f7c03d935107ee43e411887510eb21d5460f8d2b1a66450c39191791a354bb61e680c5098a4532118c07b04c22b5c8cd871d080a14d487c823117b21d548bc87590e461d448a18265013e0fdc8cd871d080a14d41ef8bfb17e6346e8a6858f25d908c638e919b080a14d487c8753225e1d548bc87590e361d443c0855506ea099404f83f715ae0d5c1db805b271e160c1d081530c7e117c2708231091a35a46a28cb5229a0a343508cfe95af346c8cd871d080a14d403d935106c634e42aa826118020edc02d936721f21e043ac8753073e1c6c89780850b06160437485d31a5e097c56b8adb05fe33d268dc09f07fe099204fc09f23361c742028535045601ec9a883571a3601d487c87510eb21d4c3c0871b0f5e44bc69b8bd71a1a306c99687ab06ea15549c79397074202142c18217026e1bf40758101020a1d243f692f69a37466c38e84050a6a43e48cd871d080a14d413283df00f64d443ac87af26ba4dbc03d409fa33601ec9b6936f080a01ec9a88d0d0aaa2f5c05b871d0a6a09941ef8357076e016c87c87510eb21e048a1871b07420e7c9c78085042e04dc06e840307f6348c6888d1b12aa163c24c809f07994db68cd871d080a14d487c871d080a14d413283df00f64d443ac87af26bb4db41c4519b80f6098438e8037007a010c1328bed08022f62202c07b04c24d745ff93a5080a4eac68f8d370f621d6c8cd871ca7574e942008264880b1c7411d935d04ca4e4c29d84051b094e969ae93a51b0a4eac9ae871d047609941ff9392a7574d749d28d850e3a2ffc01b90f926ba09943ac87af1a6e0ffc68f4d378e3a00dc13283df1a6d4e969ae8c310e3a2ffc01b826507be14ec9c293a51a9a026c9d587510eb21d548a1872322f20f3406285b9098a35da69bcd3707114eae38e93a98a76466a9d2d35d270a1c74618853b17fe00dc13283df26ca32e487c80990ea21d643aa913b0e4645e414080c10b6a16e42ea86e3228a212a9c2c5910b1e32e49b28d4c8e3b01ec13093850e3a4e945f0803318194e169d293850e3a09949ce93a896e32dc401c803318352dc65f6803f17b11c765b8871d04ca4e949d4c40118e92dc603d825d16e1304e6099365184144d62aa858096e344d46068c8904ca1c7463a83df26ba321c03d935118f24ea4636859107ee31ec10186d3095e320c04c822f0a5e15541b1826104be2f84638805b076e4eac38a871f102e20849c7932b0b0645341818301098a2dc29d5c3750f02203437e83a10be210e407c845f088e31fa9d4d35d190e14bc13283df26ca31ec04d8c83051a31cc0e186a1274f0314958914c80cb019469853a584ba01ea89ac07b04ba44d2996cbed00b6343289ac71d04ca0ffc63a4b6fa26a0f2a3d5cbed076e34323b7c76f0e464caa38ed35d00f61c7412e8c868e3b14cc13283df00f64d441308bf107121eac89787b10e3a0d8c12e825f18f22f84638805b0aaa4cb49c7937d06062dba69bd35d00f64d441dc83b51a6d4e8e34d934ca7431a849a6539f863232c2132c07b04c609929cec04300722f829cdc52305114e6607d80fd18de4c8c63f53978132026c65893651a21099603d825d04c94e563dc874c8ee316543b891aaa6fb00e43d887ab0e3a44bc04383011d492fc61d983b917e14d8e9be8d8e84cb4d8c1329393a72614d42998c74a727347c2a08c8684cb4d8c132807aa723146c2e5538b87723a929c2c26100f535b61b0836302160b4a698c04702ee0242098c13102b934be98e87731095313661d845b191509961328c75190e0d8c645938b02c2191c6408c71062a05e45fcc45b187509969a886cd06c61b5c5fc8d371a1a34f40218d310c7e197c330826517e20ee487c8753225e3a94227845b0aa234bc626825b021a05e4009812c9a634d441b181610c8e34c4671831502f2116c6264bf9a70a2fe46c5938b2722010c87c87590e364e4c1da8bff1ada05dc22d8c60a727054c22d8c611ada05dc9c78bfea7230d8c8da831519e54e2e36686d704be19825fcd38b04ca2fe431f937f80864dfc87c4bf98766010c1b1831502a643e43ac871b271e301422d8bf902f22f729c7c05b010d4e2e1d980430d9a0d8c36b866102c209849c5805b21f21d6438d808702a646d49c6ccf708aa33ba9c5cc050c8e2fa29c2c6cd0dae347c693938517da099467086612713191c0b053878082056498553858aaa0d8c01b83b700b643e43ac87530e3644bc043858302a618fc8da831519c14e0e9c18c8a994b054c652538388aa320a9c0c013003e04b29bfc753225e4cb29bec4551af54dee9a88cc7199231bc66a804304862c949bcc26117cd4dde59290f8a6eb0d841b182cd0596147400f825aa6db0ecc1dc936ca6e7114463040a7814e0a229b8c09901814dbe1308beca6db09845f85175a2ea0e229b5c51b04b52c9601c83b70eb21ebc41e83f107c6) (ReplayFast.packedGroup 6 0x1b2c36886aaa7f31bd432f53f7896a47e29fac5d3277d4fce4298ad309e10e562a68394a7e34eb49f7c7b90eb1014e2a680531c914fb601b8242a7d7042c9f4c04b02594f9e01b805926154d7e117852f26bd49c60e180c49d4b49c4752481d806620729f2c1b3025d4f8e8a19378a7c30ee441e53df82ea04b29bec3b926f94f762ab8580a6d314d49b453db84421bcc1b7881923d54f4e9e98388a5730ffc3554411a5721042932d26501e913ae24c84972261139627284eb08554f6608582d0a7af48242f548138c96210440953d580be15741cf4c6b809a152463551d3a3a619428a7d14f07994f4e3d8872501894f460288e48a79f15241c853cd8a46111a9e5c10b02594a9607192a4a7930d4c0ef53c7842a4f169dd84f2a2a703f42fa91528e331c8438c53c38de2174c10e93c1a42e0dba9dfc6ef23f24eee90485eca76f03049dac7210e09485e90b87a0a763043422051958702465297dc06707591aa637286a8a4d31bdc97d41c989b202fc10886e3068649a40e4527d8d1a06bc19b52398dce19c493e517380e248e2832c30d05ed3e2693885809e0b017c129417f809210bc8d2817e8fbb1c8c8b9417f80a201240bf46998d0212a22d2c59b07b110ee2d283da868b0e34182c04d0092014c0288031002a10bc2a4838b0a8a3c148d28155802a00c4782844d08a63a9c00a80311e0a11342298f65002a00c4782815508a611348764155802a00c4782844d08a605542968305006243e43a8914327664322182c0310a5a43e43a8878108a61134289801507b210249d6936521610556289852d0a2243bc7b48eab02aa38ba0dac09b07d603020aad1f70eae1e5c3ac87350ea208ac07e803106f206d47c48059012e1bf404c80951f7236346c48031002a0a2418b828d20ca06f41a28121069208640aa81590d3207d43d1836e836b004c8fb87570f161d6439a87510fba08ac07e803106f2096c16a825f206605641828121060e084c37681bd036a0db43cf87a310821e6432586bd0c3a186430d843b101a163c2504f059e0a3c742258f16812f0de408180970df93c16782817f9b72112c6da416d82fe05b41064f058a2614b49d893b51e0a3adc78383d921f210243a88781275a10547804f058a2614b49db93bb1e094ef60d284b09e0b112c78253bb87b243e43a8878108124eb422584151df54ed69da8f1f2773112c78c53b5a76a3adc9dbc44b1d694ed687c875122864ece2d99378a76338fc2258e3ca75f155c02c8252a6f3026c2c79378a75b15541db805b073d4eae2ab92d6a74b15541db8582a6f70af487c47018ebe1c029bcc3eb07954dde0a9845f0c7e12329b6c3f107114d9e36486aca5e318ec97853658a26144420a83af262300741ec51278136163c1f5912707951e5687c83490f2a1d52624c35125bd30fe01e80371b351c2614281ab0661140608282c3262243e2132c7090a0208fc3a8913b031a0992384c2bf187e1c243ab823c857b1d7c3a94265857e0af4283800d0505029e053826518914d4629f85f721f20b04988c18d0ea1312614f8c1a84cb029c14f826497ab0f8c6194bd18eb62f3e2a0804321f1029e0538cf9152b311c22d8d08814f029c60d826584ca3022424c3e30b1e16e23a7c07b045a0d84127824d0e9e1bf42c580930511099622d8c36814f040468680a71892343466380fb00822f5c03d822d06c20d5c1b1828f19620c644948ac116062bbc15482e1049a4c443a886fd143602749a841bb85ae0c1a053c0a71886116c66c40a78376029c22d828f1979029e2a0804318824d9413280a718a231942c583e321f21d548bc918718d106ee2a0804300f60d841ab8363063243e45608b0315de1d443ac82a905c244ec39a81bb179e0a8c50d8c65043a1644141809d12a906ee18c836106c62bbc03d8ac105c60b8416b82a9049a2c0c1b9822d06ae03ec37e809d03762f549a88a1a8377116c1b08b030376296408f8a9501a22c1c1c28b048377054c189812102c206ec9ba47838f4a2122080cd0d18de04042fb8c8a82034db46398d0d18de31d4606936718e20a3c636831904e24e4c1b9807b06c22b041b18aef05c2093c1548b03181a2f4411683570546322450d8591043a25540808782a64f0114993478385861e0c3a753758dda193442487a506dd4dbe376836ea6db0a7c6065367981a31bc14f8c7300f60b5c1b0836315de0c641478c6ca6bb0d841b18aef15e20cf45495351843a25529a4c415084d2fe66458bf918e94cb615186aca5db09a460b52cba236094a8cdc51d0a2a16227dfc045269135961ef80d29a6f150c2c44d3386c20d8c96440a786c2029a693c5b12251346e03d824b04ed345667b844f19cd34361b083632592167262ac0671a61167620293230b3a31542278c689997092c03a82768b3b101422d859c8e3b005c00f80908b3b4c8c2288d64880b4c8c04fcd1506c20d8c964809e84cb0d842ce80a6813f349c2298c4880f701ec9ba8ccb1f7e027c38e84050a6a08ec132807b182a100c9bd4ccb9f7e346c04f871d080a14d4132807b26a23434665936507f234cc6648cd5198e32b4592915a9997027c03d9375199534367df871d1a3600dc04f84050a6a01ec9a88d0d1a66332466a9377198d343604d83771f7e1c7468d803700ea027c2028535045601ec9a883570b4e)) (q (ReplayFast.packedGroup 6 0x1b660ff8207016a44322d0c6db0db2168414494a70156083283dc21f24293a0630884c92585214674090c710a20fcc1f7907aa42b02fc2679214a9bb218497854db80be0952736c0bf098639b22f7c4d70bdd0eee040857d0c3a04dc1dd54d983f213f2a5ec6ed2979535e2408186941f08641078a0ea9ab088427b54d38b8a14aaa68c83b0d45045e08b8444a99f37a41da900ca99b058450e83031409532e17f8abea99328740b082ff1431511602f9444a98f011404854c5945e0d0c50643a7874e01caa61c019004e034aa60c3b3226952fe46082ff116d52f63708ba0a977403c81383b32009269e4d382fd12ed52e61f083ef1d19529e05794a6a96f1bb41b554b5821a04a2554c33f155152ce2d890eca96316c48ec54afa9322c8aa56c6eb0dda2e7aa55c05b0e1938868438e21076a429aa54cb37166212dc597547d89c251f2a53c5a105115296010801d0026095c0a3807296eb04dc09a8b748593503c16454a386062972124c2490a9d528637686f11779527e5b5834315452be630e8af8a93b14e4a15549b951a0d0c56a549995460cf4588548b8db61b4436c86cb2915525e84990eb076642c2a4ac57d1c52524e85783b5211d524605280a30419523e009801501d1523603583ae9d1718741cc8e8b08c9522e2b4825aa9130ee46cf54878c8e43924cfc2370472267c719897a838f0c0c0e344ad870212b44f6548586022afa4b3c61102612306460830112cd520e3ec87a2a19b159c8664843873213dc3eb92588f07084c1a188430f061932a40c51d0a46177a0e3c11f04320d0c26b88430f3e1e8c39c8743038d04c609a861f026151fe30e9312a8fb187498d547b88fe4b1aa3cc23504720bca0e3c1c702b921663f888588bbb135c9828341032a4aca2afc55f0b11176e2ee85da8c9b1b84308864ca3e347c40ad5475829e51d49784e71a09e39c48205477a05240141f88e5ea8eb181c17c40c78afa031a915c04b0251427623c8475029a0eba7a8c38106fa11d27a3c2390702181c29540c785fe031a35bcf51076a3d1a329c0dd2455193e32986b70c9d381e703909d0772419aa39c1a5088951c60d281daa8df0854507546d87e639eaa2ac47b28aa11d2a35c11f151947ce10d813523e551a6071922b827a48aaa33c61102c148ae1cc86292455519608f81caa76b4ed4062413182621932a31c6eb09ed47ce8f984f096cb053c17c46a996ca1aa2a30c13d08c5517e08f8aa28bcb15f42f24f058e2e3c12a2ec6e528b71324279522ba456104aa2cc13716a9515e1c283bca8ab05242225453870a135473e54518dde13daa27c6ef09dd509e2be94269d1707c42094e0b9d16382aa26c3b9076e3cf2a25c61f06021942a13c6ef284e13daa24c74702b9511e350869d20611a4e3498810a88b15741d15443835e069c2224707806e4fb41db805b0e0d51060a782f6a59711fc33350b3a5961d42716ce2d212a0ed48595175808645d2782c55d1e0950e608994388fbb00f43ee9370818700f43ee80c2a157389484583b5215507368af83cc8397072c0f281cca87f06548ee41c783da071a503c161140e0c0450c543d82c22bf41808a68a3a71bac8e9543b8c3e4c4a719c1af067138be3c1836a908f187c42388248b03155c9d78e330b01388e591942f16c5382e7118e0b1bf938467088e2f07663812a1cc32b05a150de04091a6a86b3bd4a068f1ca58b187c09a9130907b086c27b47b987c620f238bc7630f721c5a866c41b00e20eba7a9c01521993d3624092c49b8f371c1da8f528f7b370c7a183b51e990eee1cc83bb08ca1f8c3de45e58dd21792a19c39908c950be110942e824f041c0935071876e0ee48385431a3d620643d3542f8de649bc3d351d3a3a613da063c61f0ca1030e0638003018550ae01c942aa85b019c8dd542b810a464e8c9883c8bcb187c2f28651285321044185427900a20cc2f24e6b9cd60f8c7344e7187ca39c2866c01d01213ab684c90cd07ca3ab2a12c067075d508e08982ce9f133e241c4483f907e193235ac2350d691c0e01b87028a0317f4280477186ee1dc2933c21724cd0b2629382c890b714e442d53f389664fca938c09924e12c9629c8b249a5f1754697537f8a664dfa260c06d0981209610b8824a4970874925540b8226502a467c215119d4ffe10f93fe97e3010487c48498a7221223d5cbf10f554ab607192aca523087494851c7843e471aa10c5412841503e0a5940ea0cb050c8324c3f808630fa987c481261d4c161a09304a5ff1a0c97f523f842648fa5a0c22516814836113920c8efb08bc3be4809845620223d3c6f30f4d50860218388a7c314cc9f0428181321644140541f820e04baa0ec04702ee04b2963c63b258d506e2af85610db9434627987d70825430686090e1092a4342a0cc51f0a2e1622a0bc06f075950560ff81f903b510f600f81490879504e2b383aea82301ac106540f84ae0bdaa06c45508b63c5a132c07b19e632e4669831905ae0992381c7030105502e102820328134a9c168540784320572a02c23506fa15bc8b748cf897213ca466c8cd119e14aa501c213043a0864501504da80a0fb41f1904ca80b40f41f39038a8072a5c08f8a5aa8030cf4550524d8ba603743d187a10e5e1f64419924d01e9176e2ed852aa7ff036c96c91f8a7fb03742e98412a7f7) (ReplayFast.packedGroup 6 0x1a14344852aaa971584319852aaa9311546b54c5b88b2316aaa3c6f70d5d1f1601f95330f8a0e22aa2c4e309be02842ca83ceaa8718bc32f55418eb647daa9fc26b17dd54f62c8922caa67138c26f9532aa770e8c2ae8263193554e600f91bcaa6f138c26f858f078d4cf627184e1267954d61368c8caa67026c1e45531821a00baa97c2731b1954b689d809d0506066437e552b976e0db410c8082a89b17f4160537d8b1e0f32879c03301093ea63dd875b27d93e862ab80590f524df488d92d69b9f174c26593c68113120c0444ae981c62ba221dc0b3087537060388dc09b8b43cc12d4dbf9f423ea41db8dce8d6f36fca2686b69b8315bc1d74dbf9b8a36fc1d98dc088f718dc23d52b3a8ce2cda432c195256621922ffc6030bfe1b727a0c44b1e8154a62278f58a5833a9c74184491d311a8e33884bd0d45480e96084ee8f1f038c90147678de61e3a0aec11f02ba1d9c23155278c5a18ac29555198de21fd48789158aa2b0dbc0f8879f0e724b525abc21d05fa2d5c41254d38b7e534a911c21d244550a6a1494be862318c41889308a403087406e86f10ba64802a85c3112485488e91180f4a5ab085c96a473d8e7a4b0aa83c6ef25f10f5e1eb8420a99f09cc332548d8dea1aaaa3fc6e925f2200c40288411066192ca3ec6c10bd933ae6758160811711cc03783b0811318bc23d400181160004044509d8a22145484e9455088a007c1d7543b8ad61b72973d1ad03b546c6a67901499331be424284fc977b112422a90dc972319fc3554b5184be542a522c21d1b45258637886e3174d20762888e4880d708940688a45177a4b3c21184fd0df21b2436f926902a625840ef833b00d62d44a3f881d17222cca5a8ca45044a03445de926909fa1b7c36486f908464b3c4b0806b03be0ceca3f8b5102c101ae112842309fa1b3436386c922663d348d8948d00d6147407492bd23852c362ea94be95cf0c348824961977a07fc0e881a512c2062c17d830d15ce05845868b6b145e2c9c64c8b4e961b1844973905d163e0cfc58652e78c2212f48724ae782c2287c5998ac5162e2cdc5828b2f15e60d7c2ea821d06de19cc26f943a92c306840d281d103fe0234130826f05ee0584a8a92e7246a0e047a88ae712c14b9e497894d124224dc49f82ff193315f49e14bbd83b65054a8c91ac948b54345224bb7843a0db25c8d31725ce2b125aed1f715d732649954a45890a03441128423259e2d7419d947d02c120765c88bbd176e2bac52286e70baa08749258da306da16b43d187a10e5e1f6441987f524b220742f6547d890a1204a3f86e116a22b1459992e7aa0e2c1459685d528fa1e6a5a8c6e10c222d445618b1d2a222c8a5a8c6e116a24b9c5688e8b15914b9e30e84e106b21b84a888a2b16222d2c10e86730bb24b9aa88c57d0baa54449864b5196aa28945a88b4496bb120424282251682077c0cf844116ba51fe0b08b4f166e2d647458b6a968f08745a34b5d95ce05825a3c6f1168d2d4610e8b47a49a0db2573cae70c222d1c25e90d920c610c4585833f16392d1e5ae8b471d162d42573c6e115ce2ccc98b835f0baa2cbc596950709be19c4a3f5507962e287c10e92248ee717541598773297d432e86590eb092a4372a5fc6e9297d2ba62ec92ab2a0e0aca573caeb0c222b9c5749525897a10c486c42a589c60d7c2ec82a505653a2e2e986e90afa17b441888370fce3a2aa91d22301e554860a181828e67010487c87330241547e1398271030554763f58e8b8fb23a2aa8dc57d0ca154661378186aa2f174c6d15515910a221c91a551381ba4c52a88d4290bd9194e2e98652aa1f12f430891ceaa1b0d4c4ab54df8dd2537aa85c26103054b8e12f82f88f671bb43c7c2210f651dd637885d50eea0ac40f481ef25c51dd63ba918b0f1e1e6c19481e52449542695292ab2a0f1f643bc5505845601649a9d35304794f1e37793c6aa07439c1db90acaa031bbc3728ba48983043c26041e78966079aa5ec6eb2979283e10b8a0ea95b1ba4a5654758c7651d292cc5d924b110f6319843ca9ff1a0491e54418c765102275c4df09d510462718410a9cb5394a2854138836504a85fd0871d360f9485f51f1843647c2a7ec9df086227a2a7dc5490725513e0af873d06cd4f5e37793d7289d482e377920b0bd553e614e86aca42348449614f958b1e16447ca54f78ace106c2ef4da3a42248926cecd9d0766368a85ac3b9076a42d2908d21115794d6e050935aa9eb11542248e1ea9e73d6475a84531ec953c629e8f689da73b3476e844f1da5408ea78845b08a2408aa78d00d08a6400aa77d4ef1b5a36c42278db8a9df53bc22d84511c3d53be70284531bf553b602c8702a9d71244243814508f94f1637793c48e1b016438654e9a21a062a30ac5f50c29045e3038116a9cf15043ee54e58dde4eea90bc6f1242e489a098c3010261538e10c8303258553869778440a9bf51442be93baa97f15f42f649a79182269aa53cf0b089e3bcaa11c5350fb94b0e378836ea2eb15048ba48c1a97e0c0c4605209a41217a2937c21902b51ece93787b29d0b0ed4742520f8dde483a40cc22109ef1bcc27b881924414a8e36586d50cc148562ab92a28bcf1bc42f38b87a422489255ec6f10bd5269e4d388d695572af419f834315552af655e833d170d431e19b94230665)))) (q (q (q (ReplayFast.packedGroup 6 0x8c1bd801b11020244040947128fa37fc2288db4a8fb11342248daca8e30dec1c08db11c32115c6fd546388624202a2fc1a5257d51361c293baa7bf134c25d89eca7770dec1be939fa11e37fc9cbc3b720d94d96535926125494cfe840924121ad4c86301843ea62749b427381daa55f16c4905522f8686329a913c22328e13a0619f8e80a4131b742518d448b4b10542d25205869a47b28eccd8507e230c2353c33f0d4d3cfe1f883e51aa139de268821523b1391673b8e45007e3cfa73bc03d008639da8ccc0b107b90f661fb83d8a2c7165c2cc86dca28b171c2e0852aa283517c534512595fa29a417e8b229d273a4c2278ea0a15b011c9ef4f898a66155c7c4502390c2459a1a2c34522793fa60a2862f090611e23ebc7d72a0d3f86267920a9fb704d45784fd7a31e50827eac21f28c53ea62fb955e96cb18ec5b24ea587723a949f0476f8ede3a3a795c6f709f93ca602d83790f021bf421c8c929da7016c2aa8379006614bc11780990b22203c3a687b5002210cc6494ec78ade097c8b3825a9baf1054a0b4d7387be10b26b7c4151b8105561f8815507e63f426a2c5ff088905561f981551d8e0f7c27343d9a6ca10548a08013002a4d641d74305882a0eba0aac3df02aa005c89e41559ae635141f98dd71a8a0f7c08c83eb0b4e02dc9928155071a144c1ef839526ca44f400a830507b23f842048d6e82ab01d41ca8fdb071a055489e4dd787be0e548de8fe508ce375c9928fe89baf46f422f8f2b1fae3ea46494d7387be14541c64d6f9e523f546b4cfa92759356620493ac9a8b0f7c1f98b5f1bad348e831845b20793446318950a99ff132c9ed4cf98c3a546a667c211017e4a62663c5d5228a468265ac33d244d179618085e499030bf49084c598b7244948d54c29a9ba459a3a7c74f19fe30a46678d6f19f232d404c8cc71902316401e8d110eb21c8c06283f31ad134466638c81199e47dc6b74cf98e9e0a3467f4ccf8e9e344262cc74f19fe348c3a78cff18b230a614f8c2898b3331c640853b06c21d3c67f81b306aa31646b4869107e648ba663c74f19f131661b085910b1e32d42fd8d448e9f331c62c836106c635cc8568c81008214fc8b190f90ea21d6c7698d6f0d3a114c58a895f16022b546ac9323199e03ec2fb83190e9d3b4e8b18ed32045458e19d90ef8da61b3435750ad86761b4c36694f90536408e6638c5906760d840fe8203264230a2663ccc7001e014419d86d30d9a07f41018d7320463564086812f09fa35a435781df0d3e2d9c26380d116851d3e3a78cb4a04735cc2258d689da7331c635800e9a4f026c0e183e90189348e1508d6e9a3f150c2e54d11854233fa663ccc71ae533e614c8cfe99c3148c2224cc788aa35a2274c4e9255d32c63718d2683d314542e540f7808e54c2078c0f103d203da328c6e90f3e1e84420883328fa19423efc4f308ba1f7c4004c758d061bdc624835108061ac2569c0dd240a4ff2250c4f315a6128260dd20923f12fb60d291630546077a333c6310ccd2f5e2ea89a78dde4eeca83499ba0463b4a4b3d4671685231e08b92f0918b231c462802e929f05841818a5e92530f7c1bd82bb10a1248e082944c8e0314d411f45f98b360f6a2c9c5850b0e14aa290c9a7133627244e5896d118e086437089668a33148428c85888ab7150429a90088a7b14e4299853d21dd101629994f0863742b483542bb8a4a145c2e542538a36144c2c440ff8c620bd204fc95903b101763808252801f101463a807b045a2f5c1b0835706c6027c0078ac115de2c0c49482d705c60b841268ce104e209bc9c98bed14362c4411f8037043a036c96185d525ba1bc43a887a30f3607d440885932a59003e04f840518ea017460d803d001d0176147829f273d003e04f840518ea0d840078319196217ec148828f1a22348c60d858f07d614ec8fb9397245e1d641a0933e801f003c1b1835700f62f5c2028c75013e0174670822d19f20a3414f82a11962306c6918323272e47dc8cc87510eb20aac38d80ff05c6093437e893104e209bc68f8bed129e178c989952a81ff101463a829f18364e5c03d8363124655a2007c36306ae01ec5eb840518ea027c02e8ce1045a003c15b82bb157e03fc67c828d053e0a846588c1b1a4609f429d91f70ea220342ab82711a3d03fe04f8363056e2bc436986cd06760c6419f8cb116020a44356405d85ae08f455f8af10ea2446c0c68a1915fa087406d85d50de20174160800b033203fc12a81f50e92156c3d1885d06362eda02ec0db043a141433b85f904aa1b14408885d00ba1e6c3bb8749176e0c74158409f86c20d8c04f8cc6aad354141378bec880b1014663807b04d2338416b836106c62bbc14c828b273f4e7c67c409f9952027aab3c4152859559601d81bd01892b5e29d8ad723ed282e10c821d141551a62ec9468aac7534c35655618b2216e2aafc55705ae160c40b911b031a095400582c0aabb08bc04c86fc8d531b9435450ada15a113c84f555b87fa013406952a18a6a4fb495093a4a16742cc87c5559834a08940ee47f1897a214a3f2c7f10fc906b62b183aa835306b40d45557828a52de1118184a4f71a9493d94b68f070bfc3c15555835e1a3419a55538f4a0db20d4c1a9005d554662d8d6a908f0c04423554f954a0daaaa6c56308f949560d792548d13) (ReplayFast.packedGroup 6 0x31e1dd837d070210b406389f113d2079c25989df25e225d449982ff28620cf4a868900818f10b41ef956b0d220d6c1dd8371018e21dc4f2887b09ba246444f85d5043e541c5eb87ff241e15d42bc88110cee19e43ae40c7aad60d6c1dd84df0cf6031c453443588625182063d56b018e19ec26f835b0776079c259888b0c3e10d440887ff289510d62ea8882818f067433d835b043e4fcc1dd95070ffe1fbc10f84df07be1a4425984a1093e10d406388750c36187c40885d5122d186ea83880510661ffc1b88903102217ac9df861b0b1e15e43ae40c7aa0e202c3ff821f06fa0e0406389031022185c23e81330e92036c48749038baa243a063d5070ffe187c40885d52a0e200c4208913018e24ca453ce15253a1b1441994bf136521ee1be83810c3a187ca6843bb93920eec4fa84dd06fa0e044fd956b232626dc3ff8977120627ac33d8995136e0eec4fa84b313f621ec48e893323b60cec45389d586e21cb24e4c35f123926de1dd89f5120627ac259956b09dd240e4db945f120526de1dd89f50d3228041c0837f24aa2654339835b13f6464cab584dd06fa36843ff89779022185ca758e88878302fca2943bb936e50641dd8a01078227aca2f890309ae235e016837b00360df41c094972a36542c0948177234e4eec1dc83b520dd0f061dd8a01283226dc011837b06fa0e04a3184bd13aa278446b94972a36542c6989437114d0eee4db869913d6518c4ea89e10d3227aca0c89b713f6464c011801b06fa0e041e089c91c5202444bb92f107750f061bd837f09760f041c290769c53235c4db802306f6006c1be88a70122020484d8e0d9bfe38341d98e28a137229c10b80dd026a0d7434c89eb09be12fc4818c75132a0674208870b092a1cdc939947093c30df41bf83812aea27841cc843121360f0485089c9097e01ac4815463a83226dc011837b00360e0421189c909760e14a2680912aea518c4f055958f461cbc3fa5593876e1192ac8c6eb119d563e04882bcab1b1ba4a88558786fa0e0430e9586ab1725a42be8974a5eb0dfc1c08811263619c497a558986fe0e043398671125649544a3506b86fa0e0430e861f20d522de29385170a4a147c1be83810c3a187c46692f1116d55be10f919e9087176442155319c2a4dec94e857d102538561be83810c3a187cab74e098e4e03ba703c4e109be27621ddc37b06fa0e047038e1507320eec704958901022294a9888a6ab130dec1be838111ae2354a98c57d292a12548514e0986fa0e0470684951c110eee44f89e911a20eec4f54e158a4e145c292837b0a3e0df41c088cd13c222744ef89d9010215f4a9894949c0f149c28b85250a3e0dfc7038399119a278444e89df010215f470a4e0786f60df41bf8e0692530dfc494557386fe0e04ab951df8682477a4b7c37d070225bc97889cc91170df41c0888aa3fb066c8fe557f86fa0e0409b81352afd561e30f957e921f0df41c0890f25e2245a470c37d0702187430f88e0a9a3276497889708bfb534440041058bfa0412ac2c22303b207fc0c355838dce488a9bdc35f12354c161cc9258a5eb279492a898ea5c31bc42f6529d8baa246a917d23f126541461f29050a1874d145db50bf817e4ffa853c98724aa27622cac09b0b2a0a0a83ad2e12609081610286dca0d7249497889429d273a4c73d477f8c620bca161d11b29b50416082831905861dfc8d54fcf83460cc27d2c22b007a026c94e4f83845614ec2c792f521f13a26a8d8e8907020dec83f844b21193a26a8d8381089211548694e2187be385e014801b01a530469178c108f7b430c3de907507d639ea6cfd0bf1b3e41d41f48e7a9bfb0a7c20347bd87c61ef26cfc3e107de3a223dec3f11d110c6e2c783e30b690af61bd837d07020c6c15e82d506f60df449d8e0b04c609c4293802d1bfa0ed48028f8305ae0b3c7e742bd9c2e41ac1bd837d1276382c13687bd04c6367c01b83b51f06536c15e823c9c2f41ac1be837b1276382c131837f070238848558dfd076a41d483f8f8329b6421c3b184950f9a4cdc1488fa49bfb0dec1c08dfd1c2e113c7134e21a0d60dec1be893b1c1609b43de82630702429c6fe8e1708923882853c53b06f600dc1da8f8326f6536a835c37d0702427c1bd906b0892429a7d0cfa127c156064d784312ae11ee629c87b8a327175448e4e25a326021a709c6cf0d8e198a6cfc37b06fe37f470983e307ca38941518d9ea9b71574a6d51e7a3ce423478a845121a555fe4bc92f113c555f636886aeaaf7036cabcc21f01e555de05b80f2a5b3087c96c84f2aaeb05141be8381090211daab9c8d124aa22e2ab8c37f070225f492a89b0aadf25cc97889dcaadb4bc44b6488b91164bc444e544b8dd613baa14c8a5112615f444d85d306fa0e048378399113a4bc4a14930f085550a644588930afa1ba443e9429289542be41994bea0df0dec1be8381215e41bc22490a2aad755ac4fa86ef13f555ae37486eb13e155a610b92c491c3238497888f48d330dfc1c0869891032204475555f81ba0f941f8923b22ee4bca64cc22719313d46317847f1ea154c624a8e1aaa570dec1c090072042113c818551b86f60e04a6e550b86f60e04a7894f9a102114c77954f186fa0e04a7883b32142114477d54f1a1aa114478b54dda19e421c22790e4a8fb03442034881915a)) (q (ReplayFast.packedGroup 6 0xe0485c908107c6435a1c3c4bb018e149c016837d0702169c151829d093610c41c3898725e20b4a24dc37b06fe0e0485c908107ca3a521c3c4bb07761ba4063837b06fe10c4400835d0c3e126c7ee90771eae39141c385008937137c24d84a9122120061be8381130e4bc44b146a7818e1a9a3f9d03d089e414a3f8c6cf0d5d1a9e1a7892a8a431844a5944b1a11e39fc1f49078895317548c8436b8d4e46e48f541e79d5a474483e83eb1d05031e1c080c70962134c1dd861106f60dfc864909307ca0f8c96082a321d9031e1dd84b106fa0e04254945f06d626fc30880c725e254944de40c786d612c40f384a928be26fc06383bb06f60e044b6861f098626f4aba950f0232148239fc21702610dae0f384a906fa0e0430d92f100d6517c1dd84b1126619cc19f88c106d6087410c887c86d71844370836b24f61e7c25e884110f61932254c1e7077612c437084a911c224cc19f873f115a0c0c10c8e2f0c991cfe25488db095223acaba88f509620eec30886e12a2224020f3c1e709520eec25887f111f9079ea2f873f28be0eec25886e10ce6149c18b802d0052149430884c903ce0b4c1448feb1f6e0c6490147f192661e9e33982211d011cfe25883bb0ce6279426f873793e2184437095311365130e21a87e50fe1079e1be838125e2381c1dd84b10dc219cc1ad81e713ba38544f287f10f32205494e89f083cf0df41c092f112860eec0f38946896312a406383bb06fa0e0448284b125e2278c26189cb0c3627e40f3945f13d9186e035889a8987031c1be838109624bc44f184a9120a0eec33d84c313da079c429843113f21fcc3f392f70c36236233dd45f27bd12c625884c3818e12a4a2f89048963031c4bc84a9120a0eec26189f913da216426f84b12b0e0d6c48f885710221cdc26f84b12b0e0d6c40a87eb086a278caba88d9137255fc18092d51155130e06389ed09be12a448284b10776561c1ad86eb0966512c48b87fe89630dfc1c0866b0cf64ef44f644a992660eec06384c3104a12a44fc82150dd60d6c42a84f30ffe202c3d2891d0cd60dfc1c0867b13da12c40ff81f710021cfc1be833d23d21e9c8f082ff11b20bec08c8979030e4bc4243491d8dd61374ac3835b122f204448f88578baa27fa254c3bb018e2094254885710b31ba44ff44a986fe0e04335867b095227b242bc0c70986209442b842313ad215e063882513fe031c41288ab09c60eec06388252b0e0d6c2e988150fb2065410880dd226255fc46c957513c6484c4dc4855ab0e0df41bf8381097e132c4f689f9257e12a421181ff0d9e19ac4eb89ff08fa138c2e986e913c62054a8e89b8904b135c06383bb068218440d9831706f60e0441283552391209633983bb0dc20d0430886a510aa1d0c08c91e11265186eaba88831371130e063861b0ce6130c4e5461b818e186c3a3c4d509ae272a30dc0c70776130c4e586e10682184435288570f4a48ba261c4c3018e24a2261c1b31c2d1286826904f20820f8483040c78d32031c25084c307760d6c33d8747033a12fc30d88250cf6137c1ad89b5135e1ba42e9861d10b2214a412c4a10e8e12fca0c81b311ad186e25f94190366137c1dd802d06f6006c1be838125e255d430d8129023e2094a788ef291e726ac44b81b3005a008c014801b01222314094811f116f02046da47478986102406383bb084e50643a3889b00d6240447588f50afa0e64837489b8046006c246958e8e8f031c1ad84a10cf6130ca0c819d09be0eec1be838125e255d430d87471049222e37488478afa211a412c9b5112625a437485d301ba55a23a3c02300360244204835b2852037410b8081110225d409a83010e8e2092440c37b06fa0e042be94951c02112470d47f786f60dfc2e4947c8c37137c1dd88d5116e230c37485d30afa451a261c4c3094219ec26f80c706b60eec1be83810fee21d42118915138e26ac2ea86e90afa186c8a34875877623cc44d89bb00d649a424688cb135a274c22f86e90afa211c4b747f789420eec011837b06fa0dfc1c087f7097e274ca0c89ad0afa5254860908f1a6253c23fbc4c30942031c1dd8423122a271c44b80db0baa12fc43a89328987128406387f7283200a41ef801b0366034c26183bb06f60dfc42885a71102008c00d944d110655d40484881936a244c44986e9199d1fde25084bb12661284063888124d21fdc1dd86ed0046006c1be83810f4a1cc4445848d25e22304048941906de513410c88c28fef031c1dd84a106fa0e043fb8853122e4bc4aba88c1062a54aa48bc883135d243e10c92c2914f10c44e6488b86f60dfc1c09575110626bc2188913112642e484083e52521220e1dd837b07020e1484094fd283215f484748818942031c1bd838110ee55d447a843121020e144754877805a006c094888090eb067433d84df06b600b4011802900360df41c086ed04260cf443a89bd25e255d44b692c5118921d637688532aa61fda30dc61d0c3e55b44de44a1877627a437480c706fa0e042508423113e50644d889cf0afa41bc1cc89d925e255d44b8884711a112864df84a10c3627a41dd837b06fe50644d883850afa41e41f3908e8c3727a41dd837b283226c41c2857d212912864df85a7126612844f483bb06f60dfca0c89b1070a15f483c83e9211d12864f483bb113e1ba410e92991231) (ReplayFast.packedGroup 6 0x15ec396911111721fd4948833f1d4a0edc89390668d4f0dec1bf8407084d0af606e80c71ea224ec499821d0776149c28b85250a3e1cbc3ec80f5242601d415e88cc8d4710842154501847e140418342bd890a0af21c3c5d5070d19ee36386608cdf1bd4330461b81ba49922f2c7f524c2212a280c7890ea512b61dc8faa87770eec44344a9867648821ddc38102a600b4011837b003604b4048893b010253ba1c3c24b05650d4631882f685771b243f8429780723892063c297070e0aec06383bb06e212a4256898110e2270c44b83511faa245439689c6895b1fdc1c344a989520a5c1c380c711ca1a0c15d88ef06fa0e0474485c929d60d3c9b344a9870e1a6425684a9052e031c1dd89e512321cdc4f487472ae112b614b80c70776263c4be8993111e1d1c48844a9897e506446b8297070e0eec4d9889310de26d448995910d4e275214bc387018e00b4011801b095255d425688b92ae60a5c09488ad283212fc04888c329e24eea256c3870576031c28084ad1355140625495750046006c0488501070e1a641dd802d2832179414b812910ee047c30d89e9114a12fc45b461b86f60df42be949508923bd22f2c0c70776264c30d888e8a0312a4aba8387018e0eec011801b0a02506404885e518ea25f44c9888f1172186e04088808bcb12a4aba802300360244a0c837d018e0eec016837b025221dc2f2957311aa230c25f94948bcb031c1bd837d070251c408f8ef91dde3c2c1da84bf2ae114062549575070e0aec06389810cf60a5c47784bf11e50a5e34186f7052d12a615d83bb06f60e0425485e50a0226f448a89c7283226ac374857d2a22420c22a90d48a030aec1c3869907760e04211850110ea273c4e99419097e15f486a45e589520e1c34c85e50846229c4e744a9870e1a6425485e5113653f4a0c861b00d60eec2be80c706f60df483783991106227447a8933097e480403a94948c37031cac045e5857643d433d44a9857612a42f289aa852f0d446248953052e1ac22f2c387018e12b697f897c89530e1c15d80c709520e644c392ff137912a6204837d0702427c246842707020df485083870d320eec0359419214615f44f484bf12010e1e06383bb06fa0dfc1c083870952265c92a89ed095a278c21889ff283226e42be8399214512b6254838106fe031c4cb925513da12b448281970cde27e41c384e307760df4978957512f223641ae81350602083c08f944901ba22aa256c66f095227e415d89cb07760df41c0861b00d64bc446c89ff12f222ac3748847137112a606386a309ae227c254867b095a1a8c26b86eb070e031c1dd837d070223e44f4861b00d6174c978957312e21794ab846a389520eec308880089530eec1c384e30dc219c430884bd1afe1bac351884f10ae12a420588110c3e215442c44ad8dd60eec30886e10cde0e1c27180c706fa0dfc1c0898f26f6385492a89e5097a1a8c858884f25ea102c25646eb8dd612f434a84d707761844370838709c6031ca0c9571113e21ec4f485d30afa3624409489f86fe0e0492a945f11c91cde1bf8381113e495444746eb8776184437587370ce22006063837b06fa55c4a0c94968e6f1cdc1dd86111afe12a41c3885708161b8427180c706fa0dfc1c086a5109e204430e861f1002495443d889b25e221661dd837f07025064ac590ca8e6f0eec308873710ae55d4460867110b123061c380c711060e64ab8488386fe0e0485348598e6e0eec3088d7f09520e1c42b840b0dc2138c352884f102255d415d83bb005a0dec00d83810c3a26f4035812f239d215e1be90b08e6f0eec30886e10cde0e1c27180c706fe0e044c7937b1c2a49544f286710d4a213c97a85d912351bae1dd866f070e138c34b873710aa0eec30886eb2aea230418a90308dd70eec30886ea90ab0eec308837d07024bc4375c0c706f60df41c090d92832525cac0466f87762154264944b0ffe1bac1c384e312660d643379589121a1764408466fa0d60eea290c66f0cda203a1c3c3bb0a420e1c308885513f10e1e29080c707760dfc1c08387131e4dec70a89f924aa1b844f889b313ca4a742be84df0ce2451a1c3c38710ab0eec48f88ab13fe26e43a3c57d17ad19ee15d80c706fe0e044c09255137d0e1e1dd84c92896200c42086eb0a423a241dd837d070253ac243861725e2192c32683872b15148629080c707760dfc1c0867b0846274ca0c89d7130a15f430892552196273a33dc5210576031c1dd837b06fa0dfc1c089811396495430889bf283212f4a4b4521857626ac280c423135912b61bd837f070241dc85c844f219112a61bf90c8870f0bfc49942bb9ae60e041bf80c70576264c92a838713d212ec44189b4870f0aec1c0837f018e264c92a89e90976008c00d9575136a5064048944c85770f7c1dd837b06fe0e1c15d885109361484147829f06fa0e0424d84a9018e265c256843113c64bc4293802d0a02068c16783308a030dfc1bd8e2110a1126e1ef874709a619ec48243878a020a8c42a84bb070e126a42ac699128d20968838e60870f0e1c341850105420a4449989530b4e0eec25d84312a8e0df41c08825253a277447e92f1042625cc17f9210904b4f6c9eb82ff120514061c383df06f60dfc428802900360a3c4a980d2870f1a64063837b06fe262c1c38851053e1aca254c37b06fe))) (q (q (ReplayFast.packedGroup 6 0x188c29d875c90cf48843d1823904663c9c484824d10fa13740f2835f045207d409a813905b63eec44385a70b920a8c729827104de00f47e48dd50a6a4fb4381875110ce21cc37e4887847208cc7938fcb0a7608dc15380b70de609bc6ea92490e05220e11c8233046e07948eb88e710f622444d186ef20f626642e482a7016e132c8c4488192120aa415584dd06be0c8433c82e290fb088410a88e68cf31bcc37789a2899f23ec2678909134222844f780db2629133e0f28233046e02dc15385c9138202fc450419d833a22840ce89a111f6133c4e08239046e07948eb898d0cee242411a80bf2986392c15589ef0d4e32d2267c239046a2d944ed84e1042608dc0f291d7131a065448485c91142036c26787a3176e0d9c37682fb0efe27ca267c1e512120d7c11c823503ea04cc33c419d847208dc0f291d70466133c0c7887b0e0a172415380b724421e8c397887d11c621fc0ce8a6b11ee2d34478487d831e08e411b81e523ae06540cb888d131229ac5a689828e0b08e411b81e523ae1c144bf819511d91c1611c823703ca475c43d86f303de1c1492491db017e0fcc43b487b92f6065447348678de6492405f88768e0b1c140ca887e8e0b08e411b81e523ae238c34c897a838b08d41198f2104723dbc0f28691045208dc1ef85c9054e3dfc05b85910a76071443385b901f601048bc8704899f079443485c9099e476c47389a313321bbc83d889090ef088443b8908899f079443485c90b4e24244378221099e21de42c88fe899f24242679247138921be47384cf133121a635981e490b317546d14679a56a0be2170c90901b60d7c11c82351c96394c17089548cef21a433b89a111f6242445089ef2342463465a467790d2242411982370cee224447389a301b6084437791a10ef2462c397882d01e621bc98e4677921208cc11b82210cee21fc47f80db0baa46843bc918b0e5e20b4079886f157919de0f28909047208d411b833d032a3db47c692210f36462c3c683290d7e19e433b82b101b6038406f886710b21a647c8889505ae172444492b505e521a611c823703ca475c48488e3131a25ec10a888d01b626442ea91a10ef21a9c403872f244247e40e180f290b308dc1198f2304723e3411a8f6d045209c41378f9f1b9a155c29a80370e9a203c008875f056e4b5a3fbc7a306cd079648481e505f621644d489fd11521754378821d0fed21664978859043a221242cc92f0dce079417d836f10d2216444248698e1e242242cc6a712991fde353836e8e1f17544a646a78f4220cc3d1872f121208cc11b8abd10de4a420f2c1e5125d0b9e33586710ce6267a0f2c95d03ca242411c8235046e1b9c3fb88851282253410e8bb709c217543d1879b23160b9c0c7887706620bcc42c892685cf242444280db06be08e411a86a710d207d20f2c95d047208d45b2892f0e1e0b9c0f286e70fee0db43cd8877a31608e411b818f066224241af88851242253449391a10baa19cc190881110960b747dd470f847208d44ae87f7198a325c66f82d712410b9e4ae892f047208d45b287f705ce084c91f87a30f36462c353c90906be08e44428921129a036c2ea81f505660b8416d8fba85cf24bc3fb86e7047208d45b28909110a24844a688dd176e1754353879b05ce4c6c49342e78f36462c3d1835f01b6087442582e703e90c9e193870f06511fde3fb86a70686237243ac239046a0c3c3bf4871807e4caa437c5a7016e0a9a387c27d0e1d21a609982f08113051404448598c2e4c6a171c32305c20b8c898485781ba488a42ac891111a0cf443f40c7843a1bc406348538de20874926923e909f0874961484796ca1232400caff10891fde497895d067e249a3f8c21d2a2d1e2619f8bb68e8f1f9442944c38c52130a39bc239046e0d3c8eb46eb8dee4792353c239046e0d347e74699899e476a19cc1af067115ee37692228a4f0e643e987e308261b04a19452588ce45ca28fc0a922e1145e8c783888a0318b42b844f7a67e3a541f590b8893700e442d443586822c9a19cc239046e1a3419c44338036081c07280e7031603dc0c343bb8de24f021c0cdc91ef60ed47bc42bd857a37ac1db903e857b0ed41d98df4818f4934961401b92a224cc37882bd1d12006c063894b1276221c486848501b622d41bfc08124450df610c873d280d0dee2429268857b0af44994371876e3ffa188ce630766396a15ec01b0ecd01fe6ee83b31bc900b61da83b92025008e24283108037254449980230442514440288330de2006c2f685d51219006e00d893b0af615cc1dd80c70c7e0dec1be826104ba43fc35b82d50a01006e063801b1a222494011893b12660884a2888052222200c3f380c70702006c7f4890d1286221c3fa813d0c52564a014c6290869008e74480c7003612144a5401b8046006c04889330776235437882fb115e21f42ea80290856232c15e8779106e1e3c55e85ed0496169c2b9827705361a9a014c3bb10fa22bc49988d50de224ec0638527005a008c28b80290a4a0dc41bd851f00360e04204837f1ea2108c46688c5070a126ca268dff210215cc131826d00fe10c42198cc71f0a3d14ab9827b2a09126e24d84bb0d3223421bfc933077621f410e88d5115e175437888691276031c31f837106f60df41bf88d3085a13dca6a8bd7241e0f7c19d88050aee) (ReplayFast.packedGroup 6 0x476c91082211b461e8c3cd87a10fb2462c41992ab254a0dec1f3852f0ab221fc25c8233a66e450c89640a183ca067419d80a123de2242050c94d03ca24242ea821f0466483c4ce890901b6028426886330baa4a3c3ff918b056601643c6821f0dde201c0d985ad09ba067419d835f21a20dd417388150d4a065419340a19212175410f887701b61bbc4ce88232452242406d85d5043e21dc4118779056646842d485ad0dde137405087db0e6203d4079805910da1e42050c90901b6175410f887710461de415991a10b5216b437784dd06be08a490d93fd06ee028402f8879076e1e4453593ff0e4e12dc34a88112502188c310871690f3087c377861a8f231e440ce833b12120d7c11480330ede4cac339871f102a54b419348238b52087c403872f0fb24bf407a80f30066486c04d914e8e33201ca83423383ca067419d881883cb24244a685d5033a0cec1af822903ca221406d88230466274443c89a113ee138c3788a45262a08745db8b470b6216a43d1879b0e5e1f648c587f524364ff48d082b30e3200cc02c809b0e6e031443e81f4846722144a681e5033a0cec44d823311e1226e411894d110a226c44ec9090baa067419d895d125e24f42d88a44913701ac442894d126e24bc484819d06761bc45db8b470f46232439780810fe921f6a96871e904707940ce882306a623c2411c885129a07940ce833b0ab208ce4738b4711d10796442890901b625342ea819d067608cc11a81e50d2224bc90b86f1148a4c545db85730a5e02fc05d87a30f361cbc8c587f523420acc03a80592ac2155c13b8821104e208c88d871b225e095416a879d168e24fa3cec583194a021a0f2c1e503660d540ce4737826a04dc38b41e583661e7443e873703c921f60ce834f11511e764428691036607960f2893e8d4b26744bd873703c915661a9819c867303ec43e41e59212176427188dd042225740ce833b06be0d54497831706721b9c91f89450f461e6c3ce8671098a48e43cc87d92316204441d86a50a6e48dc92c92a50ab217cc0f248978cf20612037c06f2821225605f9164912721540ed488f844647140ec488d9ff23fd42248ff29113039c017488783e2057a319c21f235d11d623a92c70c660b3a1cfd395073d220e5618b1716362bc4a348b1c910330a46e0944090fb08ac9a9487b81ba04dc04085271c111c6607a80f300b600cc04d80870e32031243bc4cd255d21d610b808110e7481ca5f486f80a2295a38bc71729b5159e2b3943a8e8f1d1c014401b80364512435c01b29a503de00d80f68b27006c2c948698036558a344c01b0d11219e00d954a8353006c0d4409f8036027a42ac01b12b11f1600d95268f13006c92d4771803653a236cc01b0db11dae00d94a48bb7006c2ed470f803648d2382c01b16d11ad600d86b48d8b006c3b546bb8036465a353c01b22dd051e00d81468cf3006c88646778036443a017c01b005d14ae00d852a8c4f15f498645ef8432513a102c20304090dae373836a8a531b8c51644cf843a0dba202c6e70f110dee2ea92e086bb01c476343258dd233e2191c3e50f89093e294824e85cb1bcca6a42e1807a1ff2164c54108090ae61108a0a856f1bcca80427d86ba4b1213dc20f0bdd093e31a82c883cb08bc3b8402b8056006409641c5890249a20cec1c5125e242411c8235110a253410e85d50d4e4b0c17d819d124221d48ea816129c622c20cec19d03ca0bf417f88b106f605820e2c949110a253410f89090baa036c11982372a0e483c40285a7222255dc153419d91ba221412781c503ca067437b88690b4e09ec13e91e513cd09f6923890884f721a42d38909049e071492382a3038a079473685c91389093e0e281e5047208dc8eb887b1346093c15186b2849f08440f28909046608dc15385a70b92266466780bf0d761ba417089a510ea25920e2c239046e07948eb8927067a24ba0cec1c5033a239c11c823703ca475c4d0887d13462424119824f054e02dc42a84cb27fd093e48485d50b4e1724437920a838b08e411b81e523ae067446e833d124d06760ce84cf038a237c4b286f303ca242411982370d3225ac2e482a7016e492c44441c5899e21f433b8239046e07948eb824f11c609ec4bd8909038a0aa43798239046e07948eb82330d3225fc2e482a7016e492444641c5847208dc0f291d71212488434c83250f4625fc0f780db01c2037c3a181c484f708e411b81e523ae24242ea8990849f24243878239046a093c7b7867706460c84484827d099e21f426e835f04f60adc15986790ef21ddc0fa82e50d890ade267887d03ca242406d82b70b4e17244cc887f1fc2228a15bc235121219dc07182331e4207943488027046e0a9c7bf853b056e16e4410882922861d6c9ad8bcf1efa556c7bc42b7846608dc15380270032359213dc239046a093c7b782b7057219dc1918321121209ec13e84cf09ba0d7c1198027046e00643799221064a1e8c3cd80db01c21d0c40886270e0a0a9c7bf8d65046a08cc790853b099e21f433b81e50d2208a43ae886b038a21ca382c23504663c840f282290b4e172415188771c9600f434c8873276d0c96910918d0565093e33b890904f609f4267887d09ba0794348835f047208cc11482ab0552093c4408f2711061bcc910879b10ce1c140ca832507be172443588111f96)) (q (ReplayFast.packedGroup 6 0x10f6165843d059910d621a8b02935326a46f949b194b647cc57849af867a2e12474c3eb11d126b68e7868729f126ae54c8b1706862cda33bc67708ce01ca4d4d05f1e764a8482345fd914222da279c6e50bfa13ca4d2c3b3205913a627486dc8d1f0694101820503461a3a4d1c6ed06d1268673383f3206115a603d8568933f0ddc7c1499d833a077c0f0804710a926660ff80b5028d069e19b81a711ea0cca4cbc1a911b90a9607182a48bdf04d42f746378c6e15c24cac04b1155264e7608fb908b23ed21fec3fd22d5264633c802f020e061a4c7cb3123b62c5a4c6c98d1cd505ee037817b041926361f59100931701cc42a49898c720bd24c3c639249d261602887649307007c20e80e8930318e417c497f95a22bf45a5946916a925f6a358a5292f71154766497992263d4a2b6c56d0cc218c412d468d8d1a38ca347c8bd0d1d25de2ff91bc92eb408c8a849739d3a191c750497180de0ec24b7c02501d11e0e30f878292d325a46ce83b91d0925b628e91bc92d7050403949699cea39fc1db8d9a8293078c0a4496588ae230a343c8c308b6473a2ccc5990d0e14aa274c4e90c6e14aa180ca6706022bea4b1ca1d140a0bf450c495d87720edc8349073089641b24accb8d010229f24aac21b1411250628d894092a322848de494f9cce38d44a6c4591cc1252e4a5845708b240324a5d00708b640c24a4c4551dad251e22d8459210d25164a28ef51b6e0ed477e4945928a0ee41d98dae928b36b41db8eec8c7318e431a852a8b47168c36e4943a3e220f24a0c5230c7924fe6e18f6107723d0a48ace6f122a39a249ecd971cb20ed472d493b815603a249bcff720b2191c82e4933801e2fac1dc8d04925f38b48388e030766383a256cdbf125e12b46e8492f87660ed46e9492b8f8a198248cc16702e6083215ec2bd123240da494ce9d291239ea493c6470a623ea2492c6af0d9e24862b886a6923f18c43304911922239ba177c24b00f6229417788bd0a55247681a902f08b23b6a33dc6cf0cf5246e7a78f3d08923d2a48cd049077237b248bc223226524561dc8d988d771f1435d446f8806109a0bdc46f075905a60bd816904190cd63438334922705ac0be820c9223191c739490d90aa0832484ca05023e2832482c6a70d55090633c824092070584a428a5292030bfc0b042d583821a8455342c385aa0b0a47fc03b037e026c47ed341047923ee1a882f70ac2162247cc53b0a7e3c7a0e6c58f039923de05880ad11510cbe195832f054d23d645282ce91e7129c478c5a307b923be35084fe91db164462c48eb8d1212ba474c09b10f9239e43086b923290f560d483d50169239636e86ab06c20d52471ce411e6a06fc75741ab835623860d3802e91bf37c41da904491a7012c0b1816f115e234c06981cf1139237605883da91b707ec92f48d986c6050c10648d781ca10aa46ac52717c5234e05088af00961c3c06948d1844e0514a6b406d80da01a410648cf8926111a466d1d52882110a465c0250259232645588c5839e0832461c8c3118a3c4422a8eee918b11242258ef69187529c78d40af815e0832460c3130311139629d823e80df1394037456789ca159a093c4e5024d22f627291629173139490448b789ca35120b6c4e502d922d627294e091631394a0448af89ca52422ffc4e50bfd22b62728dc491571394a0f48a989ca455a453c4e52835229627292a69147139497548a189ca4bba382c4e50e09227e2728b6c913b13948bf456989ca15a235ac4e50d691aee27286ba8b7713942dd410789ca041a36ec4e50db90836272820c9137084c19e954f23c122661119415030d22463e28662818313940e78126800b003400280c0910b1be423f954290ff00f401d8eae90fb47dc01e8c8e90f7157440648798ea644bc89a486d963a0e6458d482387e245d23ebc69d10b51e761d991748f23004c95d4731a2763a3a38cc2d712451c5e9e683dc8ab3156455c46a5929e2c6234ac4450cfa1aba33ad13d071a004c8c2461b842e21ea2f3c0d103c116f636a86cb0cc515665548aac893318a4a3044758b7a170c3e2414988ea052423b42298baa179a050c885045202840ce833b12ba0d4c49788dd129a126449e842310322522114c229110a2534348889c8453028421188850c3608742ac82288c372534371861b100e516c4a4461b833a0cec3d19225125d156610f8217134201ac45e44b98d021aaa25bc6e30b624c7224cc6f1033a0cec48480bf2495125e38f932a878b18bc33143c3a7da00dc3a887590ea6446c38d912f27560b543ce42e782aa54f48fb4229843e084447d41e581b618ca050c19d067625340f282e70fae20644a680a105ce26740f2821f1212175490d93fd096e4ab490789090ab20f0c1e2837701b608a424b91f90c664ffc9fa87ff0066016c29785550fde16e43ae88210cea54b4794849e892f24242ac821f0972125c24c861b14d6444440294508c370ddc10f890901b61bbc26e85d5033a0cec1af8bd728a2186c29787ff0066016c8c5878d10221dbc19382b28ab30f1410f80db0dde17548d093650ef2462c403872f105a13cc46780f5263a17b4019852f274d12de173894d0142267490d81e512121bbc2ea87190ef220dc8d0931d0bda14bc11983e707d64ffa173c891014222a444c81e5121225342ea819d0676) (q (ReplayFast.packedGroup 6 0x392a368ce03187e0b2487c87590e461ebc3688ded177a4f845bb8df52656349c7d146d1a34e1fcc70293e10209122e138826f2552122c368865b0cae0a4415082a3104a38944238e291c8611fc4cc82bd126613ec45e94f70bfe25dc4c189509333329c60884d7164d1b4624592a904e209bc14882a10546168c4128e2502c21b4418688471c8615f457e8b6b16461e0c55148479a46329c4db89aa8da30a8414892a9104a381c340c25f0ae3211c18a448ba55209c412f826f05420a4414e82a30b8a17242df848b104a10b437b848109461aba245d2a900aa0674245865b0cae27e436886d30d4e1a042b8882508ce3512245c19d0922122c18a848d0dee4bc43578e450d4d248635786d11241128e34093208917381c0ce831506c618e417c8b6503f2081c4cc848b116a128caa349b79b2638cc4db83b91e2e06f47514b779d06112c73c42c9859214fc29a909695db0f7c1f483ef0b4a40e2543cb9315da2efc5bb89d1150d380e70b8e031c712bae4b486b71bba12b461f8aeb05c1260e01289829c9717fc8df4e339be640f41dc905e977b2ef471941059fa23e9c840810520ed391624683a5084d27be4f794dc9c872cdc26b8a989c733d047a44e33a106112c84b4abb89a6135425d8aba935f26bc5c94e179eca54a47a24e05a1d6423c22790d48fe71fcc8314dfb9e7645d481e4deda9ea37ec2258e0493df27bc22a8dec93df27bc8464b3b854238bc14882a31c523f3c11181df034a2cec2e48b83096712cc2648b609677385c59d84b3167938be82e8455207513a60a284790d9213a252cca5914da0cfc52d4b8396da2c821a3cfb321ca4f6c7f28347063218445c14e2da3ca1a521a3ce9b1f663d7c87293db1fca0b8418c87570f2e0d1a712d27d022e3892714ce29098e132c2648a9b0b922a9a714caa109ae13545b385c91679389619983310c06510a691cd231dc938862ea92109c37423c75183e521891a8e1fc86a289d31b3c36a84e89c2f131c25d8b5a9c0f381c08b4e1583c242249ec4e118dde34ba707ce271ec642348738e09877245d2703d27d10c1380e22a84491eb9380605f80f09bff4524a6d4df5a656031404d8f9c9be31b3c36a86d709d123762cd88dc9bdb112c83f49978b3610644cb478fa43a1e3a6f2cb3110322c5a6e6cdcd111d377670890b520e60edc84b4c75874a121a44fc16116420bfc57d4287913e0a1c63a40ab815624626e9c2272a41374631c92429b9b03340648679238102be05580ae9b9305846e2caf305fe2c5a63ac89f18e9033e06780cb0cf1370e08588b08c5f18bc965432b86560bc21b8c92f12d20fcc1f8939e80ff0eac1d6851b262100b61b8802d00fd36fe57a8b0716722cec2618b42917311a445c43a79bc20e9c802410f803e03a40874db78102087c8cf883c9b5f0fec28f4dada88e40d434f902e829b0fec2cf912a81cf05340734beb97d6301434e8c009b432c5ca518160874f0ed480740e781ce0e9a4a5d4c5143925264a58ecd12923b721b8d00906e2376a6cec2071331366e056820c9acb35946cd83ef07e240ba6cdce6507da39826c4c16116420c0c53344f1a22613c26bfd33324551e2606680c90f1135ce45780d29acb402c80383f31cb135162ff843e850f0a1c29548df91be40ea67cc0130761337e80291751e652aae7f991751e5d270e55589c2990337046404cc583fa08240c54cb58b222b5a64bc1fb23f5323e2b18970990351041d594170ad60bda63ad2930a55316631c82f298931ae408b4c29a5e645dc9fe4be3a80a1b725e5c5d5241d2e3608782d0970b52b45e54b6d961e0cfc5b349c393862e0c1a08ba6864b210419245678ace0ec2346c68d051a55525b4d317166d2d3645e8d1e95675234516d3fb1241276e58c8a9b06862d0a41dc83b23650bae175832b041926de4db8e7d038238e24e1caab156526de0e181bd1de5159e8d185668c5307fc4ed415d8c5210c40ae49ad85a25204458410f821e26da461c107025920964d688c308b2270a333c6f90ccd0f868838825145a0f8472e4aff96621d9c58b4a0193824bc24f1c59f07b5168ea1a8a0113c5167e2cf85a28c13182400d4ab986060582554c511272129ae60b83f119e928b68838e5894173e047c283e91c992806a1a940d08ae43aa4ffc6bf24fd27f637a892a93f710549ac942493f31bd435749f7a37a479a169d39b05a527d636786c70cbd27ce21d95550bf527c636a86d10c12176a4f7c44921a527b629a80c293d70d0c5bd49e983fa07624f3d08722ea3d7a4f2c6cf0da215c24f1d09708b2423a4f0d1a30ad107a629181e893bf03ec4e949dd81363eba3bec77d1c864cda4edc1f903b110ce0fd843293a308644e8409f833a027a0aec20f02b9276629d95608c4f1ba431349d7814200ba2b4c24b0ad113de1ef84f693ab0844861405d845a01724e9c3771f4914362868f2893a3175464049cf845e54b20aec13702b921961a08864939b088c97349cba10e423422c8ef0939349f48ca49c796ce2c841a18aa0938b0bd4a3c81469313262411a82f0938711344b290849383181ca218860937f0bc417b82390c711e26a3c8788937b2bd44808b189377401c80883b51bc526e684990b1076a38aa4cbc997041926de089820c936b26d41f683ef186526d66bd83f1185926ce5909401161d) (ReplayFast.packedGroup 6 0x553274fce9f21c53a8617e8af49cdb2f4c7364e9f9d3e51b484540f1a22603c274fc3ef07da3a7a35dc5430d7634da182c56306093a7604691a89c3301ec67b81bb19b12dd601b930a815704940918237005e2154055463788ce18da2f7c0810bdd05fe0bf8e1892bb37b44ae88f2950b1b048e9446b88d62542516c6ab239a28b2538cb75150a04f45384e9b8aae095274ac4b911e21aaa70dc70f030d195e0e8865689632cdc59985b11651129e70d94b90961081621080b1094e081240ec3ad0756004c40e4e8981364df26eacfc51baa0ed47e34e31a13238c41da90b68c9f15f432748c7918e459a742c40124d93a0e11a8071005d380e0ce8e028e8f12fc3a34e819b924acc7fe44a7894e0f6a73fd4411a22121a73ec57d11e5280650091669cf70ffc9204e799be211f273ac53d1cea425c29b90949ceb14bc29890989ce31b34919490192022bf24c6c98d1ce139ce7398e7f1d520fb47514e739ce642541f790e89ce70fcc1f8908e8e2f045405884a50e2d39be8168ed9037e398a736d17304ed39ae7348f670a6e3da2734c5350a6214bc7b549a3934619462be86508d27178434948f5857223d270ac2b91c2a085c51e4e658342440c4a089e29c2b0ae447a8a7c82934b1c0a44a878eb6456a4aacafb24a62d4a47ac21f12a91a3e54388f48c7b18f43474a039406292a5e4c4dd09c2138c5e44e059c0a37422b4c56904b5238670a8b208e130cc438488e09caf3fcc1f78e569c0b08e44c34bbd82461ad24b2c96516ce134c59e4965898e13245a148f3977a38121e1c53507851a1e8128e5f07de4012259c4b316ce12f45ad40c1840603021e9c9650d0d032e06583d28c5f1be431745a587f216921adc0b111e50c9e35e832685c70d6c17148d58ba6235233bc0130ced0e7e108924485df0dd41cf42e78a760b9a11cc23905dd232602588c8818307dc0604869833a21a22f7c2fd0bdd1a1e1c1868692cb0e0c4b248eb91d614548df45998b324ba272ece450386070471a4e539c7a3a9c2298e9491fb00f447e4e4d90aa077a722cecb1ff206fc72b4e39a1f64032719cd9d05e9044e16782cd022642a26cdc8dd1b3617e2566c30d2a4112ee25d8acc931743f4884898b03bd1ad6125807b0d6910a636c84289c5f3cdc8ba900c994f329c0b04e1796862c6419f8b069be31b246f84e15843e2872707c21f28dd380e2cc83369bdb37b48d34df5809e22aa653cac30606294a624cb23060629a261fc10507fe49040824bcd842202fc894489b897e226a5e2cc4910c12e8e3778ba2977f50e40ed4b77897e2f1259dcf1321ca114c86748eba76206944754af9aa06389a576c4c90fbd07560ea81d1113916862d08420924311644904aeba08e417c1d9903c956b320c0df8c3a950f0d841654a6580ce504a4e8c9d1154508fe2fb9331047d15ee06d857a93a32a3454b8a4713a22a4a30fc61f15f1289e821904b076a37e2505c6e9198d27ae26984d5154d279e2ea8ace8bd71ba42f549dd8976135455a496f90be22ac4b7812e938708949674347868e410a13fc31904fd04b6096810903bd26c606480cd005d26be06480cd04461c3c44b4999960a2c5c19e8a98930745cc8a8934e91d746fc9d8851d11d524fe0bc93ca925310d471288249243115476f49159dd6115c82148bd840207ec0ec4147859204b40a3810b05f115662ac89af117a27aa465c361086922f618b83410ab110d66088435194d22961b18b6528ea106c45248898baa2052423d4bd0dca1bbc5e646d981ca2222368c6cb2af91a7e36c81848caf05941064347a0a239ca164c0151195071629f933121f1045e2ab90b2820b0a84151834703c204640d9810504e2097c1378291053a169c17d89ef022e38947038657038a0c4c98389f513f22e0c5b48e0b085626c420a82c8838b0a8c150825f068e04144f782911c0e195c0f0826f033a0c54111812503be069442a93b12386039c21581c500d607a232bd10916ca0be43648982868f0414138826f05220a8415189ef022e3894a578347062627d409589f91332211a1a3c2a1052227bc71281170546169c32b85c9068e168c0b086e90afa2a645628a1f199e2ca21a3c2a1052227bc7038e2505f604ac0b88f2b068d195e4d58ca7138624a42be81c321c10d1e150811705220a741518b3b068e26ca31dc5c908590b26707863b125224fc61f82c921f21d64391932b13ba031231dc9e70d3e2a1a245d1c313dd045e7179056820b09c412f826f05220a8415182fb091607840bc8117061e196c32b89b705420a4431f82a303c206cc14e863b08fe08945a0898303be042409680130062080c45e8fcf0b4e1b442b381b316ee2bac1c282bd07be440c258810512ba37b2368ce03059243e43a9912f0eae1e5c3a8911b040622f40d081b30d22172449086a72206154470182c90b4e1b445bb8385141612c42bf8a270fe62bb448a4a27870a0d2c08286f11bda12ec96b8a6516ae289a5bbca5d158a2ccc58b89d115e518ee244842d07be0fe457f8aeb08ce1b4208bc1e102f2442418a8491091a08945a0863b16ca077c844811708fa385429184f929ee502a353c19d0b8a1a9c35749b7a592442c30292e89363131c3b389b0924306742e28920930707840ce810d1c5a4ec48df81a50a3a14540f4860303be23ac93a81fd22da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38e481848eb91d64084227900691d743ec225900290cf33641984719a8ce336a105c0b726963db4433820b02f21d3a105c20b2696003c5e78751031a0a7c686807b009644547bc8ce719861c6466e420b90ce4d2c0078bcf0eb21c6c14f8f6b0da60a8c9448153033a010c03d824b04120d8410586cd03fa0d8c025806b0246032427e802f283a1204213805700e6105491e88eb1b7e37b41c2808690cf4d2c007807b06c6012c5e787570ea61e2c8978ccd10ce09c452b83151bda23cc31f85572715219e9a58d0d001e0d8c0258a5727d237b468a80f9236a258c43382d90c7e020470c4ccda7020242433c04300f6113c4338ccc99cf33f4666807b1ede339a7bcc6d30d9a4cb44654f6f85ae4d727b6c29b02013dae9a586d30d9a0a8c14f86ab001e0d8421680d11ed310d468484551a0133ae0bb8cea9ecf362c34e8d849eaf4e146c24dad9b5a3ff47fc869b1ff53cb69b582889d9305dc72ac71d25c9376689f93aa9ae72c9c1a98a9699b7058458082ff164d33661b081f70402068c6fa4cd784b23742665c06b084d26be05089ae936f36e47b18f008577088c4db82bb0626061c11180a1069a48148e580cd0cf126de189812502460aec0d1836104461c144db88a901460d3487e49b799960aec882834d136d332e111836103460aec0918125050a1c1605087050ee126de0d189b706610aee79481a306c2028466582bb0446068c1a692cc999712142154b078db210aa15dc123024a0aea4fec1a90889172e4fe85ca90032004325489d8afa036ca8c8ccb0ee50cf658c8a9b067a2c1a43cc5930cf505ce0b981671ae51a161f8949c818300f40e285072461025e44e8f2d19b203043ac87af012e3f4c43c83df2842335c6ec93e1076a3fbc7f38fd919b616ec7f184491fd516ee2b1810d2652119c22085150d0a06b420d85ba99b7025c7648fd299af03043ac87af113a3cb404b8fd310f20f7ca1082731fde0ecc7f38fd900ce336c7ab4879913a3cb404b8fd310f23fc406087512286335c72a882327663f7c7b38dd91ed23f641d982731fdd3da606087512286335c72a88791fe24ecc9a48fde9ecf0ed49a48fd89d933b2466dc4571fd5335e43c8ff1051e3e3c2c8889d1e5a025c7e9853b01821d548bc829f1f9a3fac1f69138812f025c7428e5482ab10045af409782aa025c5af8dd882ab21e47f88155113a3cb429d80c10eaa45e43a8914307ee3f7c7f5809b229a3cf4262937c812f03043a8914310f23fc49d98fdf07b2025c7ec487981821d447b394fb1bb20ffc1488f8f22860a8c72a84270812025c7ec83d91fbe4d6c1f48fea812f22747968cdb19ae025c9928fee812f025c43c4f679ece0a8c72a4f679fa60a447c780c10eb23d9c1508fcc9ecf227479680430e463d9c9388fea9ecf0fbc7f540c1913a3cb40608e55007a08f2060c0c11fde22747969121179e3f4a060c89d1e5a14d466c8bcf27da090c1228bf11fa637640188e551d92100446980c101211fae02381772969025e9f687510f0200dc29a822b06ea155402d870725423d8c9d68c9301da03ac37485d30c3a04dc04b8837102a4bcc2c68155101a19b491840978fd607d404b846290f314d49f683b710f13d8e29a83b700b62dd21aec56f00e20d741d8489d8532227414d8e549ec30d043d6489d913a3d840aa8f629ec30a2c7b04f63853a3fc27b0cf8f00663f3414e8ff100a63f4c29c83410f5a4f841368fee913b09ac6ec40c18f22018400980c103a622727afc1bf1e793d5e6988ec88683026488b872122f23a3c06283412ac125e605889789ea316442c78fb09c4f389c84683b921cd3d3e4308b64887b2184978843c9cef19cc1a08e769e871db43cb83489e8316442c78fac85930b248e547898c621e2488483509d070a6ca3b4e7197da3b52716c35319921aca6f8c26d054d33e6068842c99931724096842c97db172492049e9840627a25dfcbbf03c12f8e1c6913d0a2233e2096c12d1da9267614d827692f71aac7a18f448d6325ec76e412d825a0d4c15181e0829b0b5c664412d825a05341fc859b220649a427d82a3279111f61fb84e6829b04b41a9926909f61bdc5f68e710d624ad40a6867f03be440c2119198825b04b41518ed485771b6448c412d86a61acc1a9926909f6077c0cf81a121fa06742e4812d024a05dc387842705763a0c3688420857717241a9842724d213ec37b898b07521a9a096c35324d213ec0ef819f1c5a0aec7a7812d270244240ce8e4d133a1234027851904ed04b61a985c50b7e49a427d81df033e38b410191090576067437b812d002612346f8847d28262f8a096d26906a613ec096498b833a262a15dc35305763d3c0ce86f70d661abc33085bf1e813d3e1a9950d0d66139c0824f4ba5c60c52624c57d18913d1633d86aa9e8719fc7a0c67d0b253cfe64092f09c5b1bdc7164f3d807a4d0c1224f3ba6564ac4ab04f2fa37a27ba389c21f0e253ca6242842c9e4f452c64a89cc9e4719444274f21900a07c490c4f0b8432187418193749dfb036c2ea88749deb3204a3d4ef3842e020437683032a2a488a778c0dd10c6149c3934eefa9f60412776c59105053b1e01f93d29d8341d491f4ead970e0dea754c6f508ea198a5eacf3f17aa3082753c00f182e31c4a738cae90cf0b5c9a845198a32094c2a18d3710ce) (ReplayFast.packedGroup 6 0x327e0078c3708aa30b25f3cd3306762f9a3a0c3f105260a0474788712ac2135c37191df0e8245625f3ccc502a6003c2a0857300f637b41f88be729da1f745f24be787e2150402190f90eb21c8c2b98c9f17ca2fa45f38871042232d264fc8230a82010c87c875907e21c8c08c8573076a03b42ee8cb51a2a32bc6718c9f10e206cc42f45dd8a82010c87c875907e21c8c3a8913b195a0b9c74785dd10e132d603d82d7196937b6007854100f60d8c5ec8c15182e53b416b8af1043a32d2491c00f1b6220bc5fc8ded0a82010c87c87512286063488d8d3305420f3e03d8cd5180233d41da82d70e9e34e496b89230a0614146b082c1021a119c220800d035a124c2048415079e35426f6d175054226d25fccbf9001d32d61b18abf15e23ab457e4bf984da4e0a5b8c467035920be417826d17f120be150800f04da029c6d8827316e207f4104951f04e20cec2b98e0f105e0a346f6482f8a8209143aa91790eb21c8c3a8913b06e621c46ff8cb505023a3c4ec85d50dc6135c41785ed08b620dc3a1820f23bd37fe6ff807a9c1f150403d8a6b07e230046328059070a4e1a417c541048a1d548bc87590e461d4489d837300f621c44178dff9802319402c811d2ab920be65a82811d1e27642ea86730dc6135c2f6882f236537b60078c419882116c65e4dbf9b1e116c6324db9801e29ac7534db1816e082c13680a699c303ec04b49479676116422690d2894b272c4a3845721c9067e0cf84a519c2440a673c31911d921ee1ba887a85671754159400ba6a2002c12a4997a39a4fe21eac3d507d60f8c1f3908f1d0a3a8a1eac3d51d1a0fcc86248f584d60622090c15902410f56742907907da4312013c02707a9008600e80209193082c46441cd8a76073218dc5390635234e10588d28e231bdc25c421b8992086a311c5c916510f5e07283d68b573854276c4ed11e912d6034893a893b4fdc3ff918b234212d49ff880510661bbc98e87111d1e445c2d585d50bda14bc425822d0aae1da43af80db0c664eac1af84dd100e205431187d3255a46dc3f7849d06f2143a462c1d304162312494c2211c1d22e619d892886430fe44cb42e386420b8a0a3d4791c6500ae01581468cef22e44bb4287833a0a1a0d3c361034d0f5600e83d48043008433b4c69833a393211fc53f047d1a9e35386b2972f37fc9ea47e5893e1f9497b41338ffe462c405835f0e920acc099925096f33204963421b84364a32504c3130cc90e7e06d80bf032a0e7a449c0512229083e1078211042628223d8ce530f6205f42268e988f63112c22c8e3a8f3b112c6d84649a9e6192475b844d1eb9192622584591d65177e87b852b04b20b3a2cbce5d1c8a39840de8ed684530874114456b8b2e177a23bc47908ee15ac1d7463798d604122fcc223112512f617e837c87a72e5c5e382ff16f105f678a85f91dee18dc78f817d07da3c6a0bec3d31d6e36fc2fc8ef70c6e3c7c0be8db902623c741e9826d1d6d04c602c80390a724f841dc85570f523e24a1582971d4a446c2f1821702624eaa1e9ceb907a63c1c2fc8ef702fa36e401c86371e3e0ee41da8f1d1e02158c78d858f0a7243e43a88755228645e44248825097a119c1e3840907550f4e0be8db90bf23bdc3248f1d0f3a0ed47808563082a0eac23383d28f3b17e477b86371e3e14e4a1087b10eb61e741fd82451c7d1e762fc8ef728421ea43c0817d1b72192478e84270812105478093d519cd05f61378ded1c7e01140508f1b0c6e17e4139826b0a9e3bdc634879d1e02019ca63817d02d622bc0178ec31c72107445084491e213b0e1358eb71d7317e48ba8ef68f3b09ac75b82731e3a17e43ce8ef69bdb09ac75b85f91dee18dc78f85391e360734783826b1d6e09cc78e85f91dee45d41d988251e02119c20a92fa9b7f097475c4637853a18dc1518e3e8c6f18dc6dc8eb71bda17e477b854100863b741488ec321f21d443c091430bf23bdc2138263081236fc75c8f01076a4f5276ec6371b723adc2fc8ef71e3a0ee48ba83ef1e3537b62018e3f07f23c1c04d8f1b07be3adc1508eeb14cb070c47e46498bf2382477b463784e63c742fc8ef71d6e150477782a305223b7471f8ec3048a1d443a98781228644bc1308eb91e2a18dc78083b326fe53049ea9175143e1924aaf463784e617e45328dbf284a4bec31b88249b7f17e477b8409082a3c1c1f2935a8bf33dac6df83f71e0e3c6c1ff8f1f0bf2448471f88f9039936fe99285f98bf23a1471f4495892a0f9c11945f98bf236e46df8f0707ee2d7a6dfc5f91b7209ac75b94fb1e3e47dc3a891431e3a14d46df41cd87d6026c8fb81cd0b1e0fac79e84c5246126de9b487ce8bf33c746f68eb727da1d643918e851c7e26dc78f80330bf137b64db829d1e3d26de78e852f1d0a38fc03a80531d6e4fb43a8878122863c546f68f01136e4a849bb8c929edf0f7c89e4f6d87ee0e527b5c0531d6d38e61398f1d0856234497d8f010766392477b4ded87b23c1c6dfc3eb0b1e026c79e9231079a131478d45f99e361d9400a854907fe0a847758d271e0e328c2fc86eb08591cfe2ab8059006e090c3a8911b04aa1d4c89787590e3614d41dc938b010a4f749f386e90e7d339e1318eb882ff05fc86a83b72141336610081fb03b533368b3823928810bc61fb93248297052c17848eb91d6)) (q (ReplayFast.packedGroup 6 0x9ac00780a7041630c2007c005020a04bc0058bff04d64e4c643800f016e00fc0dd8bcf0ea21d643aa913b0e4645e408091d91b0a0a3465c87dd05824caa0ddc00f0016001422d8d8a801704bc005826f0411002e0ec800b04ca07640058c71025e2fa4007810119ea208c1d9874f19c6019c6988c4508ae33ba080c2a10209002e08282a103b2002c0ec850505a6003c3a78177189a14140ec82d3001e00fc082829f05261d3c0bb828d0202054c12191750ea21d643ab857d22761c8c3c58dbf0b3a01ec0dd8cad05ce0264776932b1d820c2a149c9b5001d040601f807b0aae14cc3a78177020215fc3238c8b04861d643aa872322f2310401f8293265631940df8d7a8203207c40d875b22f22f3c644829318d9002e03d8557001e343408080a70086090c1058751186e305488d82d7001509fe2c89230849b4e0469841d985320412097c1050532003c01c800500f60d8c9c9812f1a1a0404053820b186230dc60a83b9124e4f9c90a8ca5182d04be007800527260414097807505a601ec1dc855700b20d8c15081d919120fc47528ca5052d08ee0a9831483b301ec1dc818d8aae01641e1412f816e01ec02c803906e6321c09780ed051a0a841228cb923b236143a887590eaa026489d955d0e4645e4062811d0e8104be05b828d054232e48ec87dc820b001403d824b0476063403a8277020a04ba0c6c00f000a04bc11d829103b20414151829118e233cc6578cdd182e010c121875122761e040c6824d26463452126c09900f6330418c827f0b2a0a0c672850707f20afc213824d0812105467183b310690996053820b182d076611d800505f64e4c00781d91a0a2ffc643804321f21d440c68265265e00140078363236a4c8c6af83cf26e5099665c82fb00f6334c13282d70632141c15f41d98476001417d800f05a615442c581d919d6029a0ecc1d9079f05dc3a741d9816e07f4101836303b20f3c6e485d70afa05822ebc07b06c20d8ca578cc305ae2bf21e7d32303fa080c05b81d906c20d8c6e48161079e15f4a57458b85f60014997455185f614160028363265e46d21e7cc4708a233f2169c0051a3508ee14e812f800a003c03d812f1a1a0b4c1358101014e010c11d42d3825e3434002800f00f60b4c14d8c31182a30dc5ec83b9124e4bb2169cd0d001e01ec08080a7273a08ee1058c31182a30cc61b82a70aae17dc13c899f182504be002800f06c202dc09785fb05162f5411d82d31b0a32247048c0085a7003c05b8bd5007e0b4c00780b717aa2f3c8ba87590eaa24cc3919179079e35341dc8bf2879f01ec04d858f109255948c38f670e7e2faa169cc8718f631cc6458be10772163c3eb423b801e04bc145936304de003c05b83610bf62f54002823b270a321c6c58d050d3a48c211dc005265e02dc36686d30d5a08ec1e7816119ba191c684423b801e00fc1b085fb0e9e01ec2ab804702ee0b4c11d8c731a1233ec307899e879f0d840fe820303b210d2169c363000a4cbc11d869d236a33da11dc00f016e0d842fd8bd5007e08ec8ba885b0b1e31ea11dc00f016e0d842fd8bd507660d840488f5300ce0a2463c858b246104be05b82a704d602dc153800f007e001429e86cd0da61ab41b9807b045a04bc1f8823b17fe2f946028beb0aae164422d885b0eba2f743a787ab0be217d49948bf684770fc401f8361047632e46c58d050d3a3cec0d9843484770fc401f807b27c23e843d6826919ba0d04657412f816e0a9c29e86cd0da61ab403d83611b0a363c6008d0719760ee404c8435036627a47638d3319aa249c1348a6a800b09b4097800518e636c40fe820303be43bc465412f800a36c403d836106c604bc60c8d0d182a09c460b82d726ba2bc4577833f1c5a2c02097c273025e08260078c0508aa2fea097c271025d05361b090ef086a3402097c00f000a0d8c11d874f22ea04bc6d8938d029a46d4369836103fa080c4fc81df1ed1053600783b5000a0d8c1b08bcf0eae1e2c3a89143031a446c03a819d04121b4c0fe86d703064b241e7814d1a6e3ca41698608829b01ec2a88563029a4b5a169c36106c64b240a9807b0da618fc24184851e5206ec18593b10856172493a8c11198508ee097807b001e1504002836106c60e149f3870d02a602fc4e88e2d04762da466e423b86c60b62097c00f000a36c411d86cd0da6169c03d882307e247dc3aa91790d5a1d5c3c587590e4601642a0804306e608b409785dd0232141404080ed0bae4a6c00880f903220b4a2eec1fd040607644658a94825f1c8c1b9807b045a00540498025253600440d9811d119604bc62342d384f247dc3aa91790eae1e2c1b0836305120b4c2c5825315ae16e431f86e309ae3864432918713aa2c0a2ebc3610bf6024c04d828919f6162c2918253230e35b431f8e188a0b01eca7680c302a606cc095423b8b4e08ec0028db1054d09463c88304800b003c5fc8541008620bc138826d04e643e43aa91790eb21c8c3a8913b124634cc08c833b1b6215cc1468be7193e0fc4128800517ca21c49b882c184221d02002c00f0a82010c87c875910460fc43aa91790e461d440c6911b2276169c0028caf1b7203b43a0425187e2150402190f90eb21c8c65685dd10e208449b8400580f601641b182d725ae094428185050bae2b5c160800d000a23f4040921714dd) (ReplayFast.packedGroup 6 0x145a645dd800a25da2ebc005171916860028c8e8b3f00144f1459d800a25422cac0051359162e002859e8aff00142fe417b800a05ea2a8c0051321151e00289708a67001448c4505800a244a25ec005122d01b6002806c80df001403744af800a22da0b6c00502d90ff600288b4879f001445843c3800a22ba1bcc00511590d8e00288aa86c300144544357800a229a19cc0051141041e00281068657001436e420d800a083218cca71175e2e245b984bd15050c2e35b8969095a09fc49741db88ae076a173c005290217fa087c005135a009408742d3842e49da089c11323ad0b1600a91368583098468842bfa9be15f454242ab8422084c51c42a99d422c62149c005015e2642132c00504462432126c11f14bd08ee00b82c51389082e1878ef480ff105403f4209a9362b0a101c5fb0b41000e18c853b0d4216441a487930f2e44ec3ab8283000643e20ecc0410f2906ee1048ee703763b7c8908e371dca06ec76f82091dce076477482031d6207341788ee28413080c75881bb1dbe076477482091b563b941058e3723ee07343a88ee30f020fdc1ec8ee1041f16cc9d6420b9dca080c75882091b5600dc0ec8ee90a7606ec76f840104861d443aa878122f2452c289817d0d36453477183d907fa356477042098412080c75881bb1dbe0764774840107ee38dc77181cd1dc908260dd8b5f1dbd080e0dd80531dbd07f61da94aa83b711540be41d99cf63b7c0ddc17d08aa3b920c6c08d030505365368343148d04be5498af106862c02090c1ff0655045e10b873d25a903f681d905b10463ce2041c35f111101ee2ab8dd8809b023404781aa800b001408b804d00921d945af812f080201ec04183df072614b407e8459191503f607e8d511ebe30ca07ec4591aaa073461b407b80f6020c61d81fd18c9013607e804d0106346a08bc0fd009a1b3436b866101fa35dc0268cef2712360203dc04d01fa020c03d824b04ee00141e78e548107014c002404d84d201341048083022e09bc602411786c206ec6c781170b22163c65e85fb1aa9045e1b0820b186e04846aa81170bf632f2090c1cd1b01045e03d812101fa362c01b8059022e0aac15493ed0ea2446c9d58781000a0d5c6aa83d91a7a0dd47b18707275a273c09a82170821020e1048121009a03f4041826f17fe00dc0dd8d851eae43e40908005227a1d548bc80fd07be16e434d8d76810709bc104804d0416020c5ec803d0ffa1d548bc800506c21d946008bfb039a34ac5f985fb17c9020e10582090242013401b874f031a0edc107808300f6155c87c87510eae1d4c415912f0afe07640dd814d000a1b4c1018e49227a14541fb84af03fa05e48e181db1a8207346ad41fd84ca30220ecc00500f608b41bc85f50c2a203422585a90eca35ea0a6c00518ca34e46b093d10a2a4ca2041c3b70e9e00dc03d80590aae04849f687510eb21d4c88d871b225e4ebc229857f029a020c0a981db03b2047c4f641db800a307c6128467227a1224211881c83b33dbc002414d8baa0bec04081d914b6213c10e92110f461cbc0a6929083b30c4c0b0414d987e04640fe820303b60764097814c841f06341db82090e9e01ec02c8121009a15f4321820f27da1c0c3a8911b27564ebc17d823b16461ecc2678b630f3e12043f3925316a908ee0028a7f0f66133c54587a30fb2496454484232279083e31f836304750636104818d00f5082e7428004841308241058c3b191611646414209981a322c07e8c870a6201ec2ab804d000a08b40dd8c8919060fcc34d81d907ee31ec1bb858f089631fc9918c6f0bee1d720ecd13d000906ee3b28004824303f429a9356809b00140288049009a00c407e807b045a06ec61f8121264604bc0ec8c0d17c230ec6448c7b1916321c735939918de0ddc04d858f0bee4a7a0ecc12f26460014024804d006201ec0ec820f0412301461b8d55012e01641bb809b0671083e0028049009a03f403d8c331b0a300466a8d511cd201644ef420990121d548bc853f01fa083c22c82091aed083e99183df0a0e17dc2dc869b19a1082603d8557006211644cf800507ee35220ecc00500a200c407e807b18c205f46328c430aae17dc4cf812f18a1048600280510c92001402681bb006230fc1fb8051024207646168c37274630820ecc005009a01440dd8c3f03fa0fdc090820303b6053636686d30d560d8436d86d711ca053421a81cd19f506ee0029241002a0d841c6851305121b6c366800500a2013436981fd04061b5c0ed88e5054d04866c78d6108a6319207ec27103b2082429d81bb000a03f48fb87590e6a1c8c107932507be04bc090824d04cb31740e68c50849b14ec0dd807b037e2fec6a48059023a274a090c03d018a3cf40068ce518a204845f9412f87ee001207ec1d9041204bc0028c2d182e03f46488c0881fb06ec0978bd9006e14ec002815901fa1ccc26b82f1269a308207ec0fb01fa30549918c24841f3244002420983b204bc0028545041230cc9e882f1264a31946a883df11fe35ea104c00507fe4c920ecc1bb025e15cc1368be10a8e01ec0dd8be100b204bc60680050a8a08b49e882f1264a30ec55a8c7b07be4e641bb809b276906ee98f8004825f44840024105841e283c5014101837e3cea053c1770499003e046808f005d002e0d98870800b0014097800b17fe))) (q (q (ReplayFast.packedGroup 6 0x106c1d485ff02960e4c42889671c2e418c82a844920850e4e0f4863c859b00bc0bc815103a204940508855034a068c0e7820100d6139c0bb8167090a04b403982cd09f20ebc4f08392875f00bc0358151034a1214240817709f20494050885504021dac356439390a20f841c98d371bba4e242534393a5662da41a342cd92ce2ca470b8a26847f0a7413b4151814201ac0178123024a054429941b19c563d947b190b082bb213ca4193fc81cb088c05091cb112d032610e9522805f0574046815d00d6088c21381b101ca028411e8187113204fc02280c9005d08f6050812502c60992072c2230142081c03080e51c3506c6137815c833f0284047808d04c9057e050841d00ce09920aec06b0446057c0ae84e72aae46b479385110a8d0576035842702be105464c812d02ba067c0d88e271b3e259a0d8c15f033e32644e6822309fa1b1c0358427082a48f48cd848a82bb01ac213815f082a067c0ae88511651057664c812d15ce30fc0ae419f844602844d780c9019a01bc0e7889682bf057c4e694b7028226ba0afd30f00d6088c21384fd0d96139c4f781250142048c36c842104464ec40cf83d70cf208320aed2b31b9240aa0a8c6d9084d051e03783ac823b020410b8803100a1ce4888815f03e20b4a07dc4fb02f5025e29d922d21f101e604b86f71c92005c03c85c909720eba03cc12d059a04ac27880790dee014c32480971c92005c00a912101420f7c34885c925fe1aac9fd8905079e19fc11f84231d2a03ec23f8315236a0a2439a40fb89e21614246407980f20a644ab40798dee051c03c812d012e392400b843d002a06c437b85c90d5627d404b88851c92005c00982cd084613ec0ae8151291e083203cc12d059a04ac04b8e49002e10f41d7864904560e4c382911f0f6200c41ef869102c21a7c2e48957047a03ec3ac875522f20a342a2811f121204744598079017200422a2c17d11f21c4c9dc8f0e887b172438843af8dee12bc2e493fa859b025c050812d0dee0f7c1138c99084610041fb83ff09fa014c9e88e49072612e43558481002600543358683103a4c841668a2d0f62014c324816104961a4456687410c3e3cb4441897f04be1c3417f86f1157e0a9457b42cd8d6604b437b86ab0d0612e411384fd09024c843d886491932108c1ef8691159a1d040b0833b051a09c4386888312fe532417f8b4715ed040629d810084ff287c58b8b332a262caa11fc56513022d9462c81f909fa197424641478d064ae2080c5371e6d03ee5238d731de6283204bc5c30dee0ebc359829f051a15140a3861527f612e42a6852d07be1a4404b80fb044e326421183f709fa12042fe864902021cd4a64870702c225fc17f889d157d040637b822709fa12042118c9906760bec2bf40fb8d660a7c14686f727f612e409683df0d22040417d831504de18fc4428d950bfa19243d88705047e43e40be875112fa2424a01914101f601e404092dd11665572080c6911e8a46d448e8101129e21fc79d827f11c504067cc8f9b08b23af204bc5c30a2a1bdc3558683075e0b34359829f051a15140a3861527f612e42a6852d07be1a4421e8f45012e46d47928f8b1f863f047628e51007a040204bc6f70b861514296854d0d6612e49fd8615028e1aac1d785150d060b3421e8f45012e0a7c14683df0d2223441fb85fd0c921ec401e873521f21d540b091790c8e1c4c7f6443d853e0a3419d812d0dee0bec137843d044e326421184fd090215fe0b08883134625fa21ec3df062a22142fe86490f621c1421e8081084629843838b4714d110f648487dd1d750ebe2e186f70d56185434191cd0a2a14442bf830f04be0c3439e82d1003e108c1d78861087a1234278473d85f215c4a6c45f582fa1cf422585f51d7e3c6478b8ed31df51cf678683b71df11c168d2817d0f3a36d22bfc5450c2a0e2c37b85c31e8a1aac34191cd281e1c146e9873d03f20bd4430857e8e7b1bdc27e848d08462202382c2610e091a7e6d0816115322cbc5828b1714ba1bb408f889a82bb0c3c33d41478b861acc37b86ab0d0604b414f828d0c2a12e42a6838b0a8a02841fb814705f61cf4137815d062a089c34f84810e832cb454c8b2f160a1d1c579415d825a32644428b2d15322cbc579815d14b91cf62a2838b0a9a18541fb81470846170c35986f70d561a0c14f828d239a02846ce873c8e7f287c5958b1727862cca39ec25f05f22184087857f89f613c64a38b3b02fa112c78441478846170c35986f70d561a0c14f828d239a3d142788147021e089c27d8da1000d13c62e186b30dee1a441ef8f451b9212e4211828d0a2a0a7c9fd91cd0e7a17f4257857f08ce009400f80e909e11cf632487358e1a1ec230ac38b025a04ac11384230c291c4eab084ff0afa264a386c91d1f2a48c2383cb1b162e2c8c578865316391c1683280908aff108c84e44f18bfa15fc27d945482d313c43894005800a05a2381c0051185049e00281268dbb001438246db800a23da2ddc0050b7505ce002817283ab00140ea46d7800a25e2057c005015d1aee00286ba85d7001417540ab800a02aa32bc0050cad11ae002846a8da700144ca46cd800a37d2356c0051cc919de0028d9a8c87001472544e9800a13a230ac00512dd0c8600283208c13001433b45ff800a370a2fec0051a89159e00285668bef) (ReplayFast.packedGroup 6 0xfc1f8844f1aba07540e28bfd03d62eac5d6847f176107ae1da83b91a6a16ec6bc41d59a3a101c0378d35038a2ff41da8517078d071605087eb02ee3d4c0ea80f680cb017c02b805309c632148fb87510f02450c9bc8d4b07ee0f641788b5f1a6a35e49d68bfc80bf02c402b853709c61a6c22a844b08b2019402f8d1718ae11f48938d4280cb115434d853709c6316c68c84e707ee449c6a3405f80ae0fcc058869b0a6e02dc271805f038a07ac62783d900c907ae271847d27a2145499491271a5907161c984e109ba343c625806f08ce101c9d88bc10e222f0a02fc3f30d3614dc26f84dd00be312c08681c518ee07cc26d87f90f0207aca9f41f3809e4f920f5c05b09c613849d683b2838b0fcc34d803d0d86138c0f581f309c247dc91887510eaa140c283878122f207141cd83a309fe002402d887310f9017e271805300be0fdc23e82f116be30f46318d6917bd017e271805f00cb449c629405f80a6138c648805f224e31f202fc4e3007a449c6a7805f193a01946b48bf480af0e4c05884e309be13841fe8d251ae235f422584591ac6319c9e8847d1922139c28a8d531b0e0f7c994809b079234ec3e385550f6a0e8c64980571a62300a037c467082a0eb45e4871709f601ba1fec0b1072611546be43b3aa7634821cec46700fd0e4e14e82a301620e7415180b107fa4904148839318ee307401e83b287270a4422a8c2f072632121fec0b12482109c2168419082e0ff468e844f01f635746b5810d09f218221fec4550896346468b84f909f60ce4304439d85220fe41ff839d072630741f2c455185d0e4e01e83b308aa352c1c98cb6876732cc689839387261ff21cecc7708aa3212133c47f0df20f1207dc45508b6317a058c2671b220e7420184e304ce36441d983fd07ca355c21e80b11a7e301c1da83c70f021ea4a10829d191902c61ec85a5082a007405680b1084a46ec5d480fb1c4d100e2018d28887b100c69483ef1b05106e54387ba88070ff413392411b210f961fe82671b220f949208d2887cb0ecc60382671b220f94a9987cf22861d6c3d493e11b1a09b41488c8d22b632fa1fec2671b220ecc60383df07fe34a41fc8d57080630e4a9991430f524f846c687c70f6a0f1c69f8d830892076c6b385bb1ae90ece1fe83b318710ff613382a31b210ece1338d9107660ff46ab94fb1a5209ac646854100ce138c26f809b07ca0f243e78d750eb634c45f8817c87fb0ecc1338d9107f2169420a80ad0162109407d8d7487670ff4a978d3f04ce3644a7d8d2907664cf43c087a92842099c6c894fb1a52360c1f7839d854630e21c9d15f2a89099e1c9839d1aae099c64684150836169c27184df09ba2ecc5da87111772360c35082991a150e7620d8267191a10f4694853906460e7221ec26700a6323220dc267191a09b420d441f87f627ea20dcd8d04ce323420d8c070772107a1c9c267191a34fc1c9843d1b1a0ecc20f443d84ce54d220fc0531a510e4e1c98c070837099c1fec26b19190e4e1338c8d07260e7614d8c388727138c270805b073a1e043d487b70f92099c646803326f2355c1668f6d1a510b3629c936c84cf099c1668d29072630e41f883fd1a7e0ed47eb83c687fb0e4c61c82cd1a52208c1c98c3909c60ff41d48d5687fb099c1668d29077236342b18d75082a0eac6c184670892359a1c9c2cd1a52099c1c987510f02450c1d78d5707f60f1c9a48d3e878f138c270805b076a0e721d7c3e32a6d0e4e9d48266859b0b347428c38859b0b346c683af05e2355a166c26709c64fb43a8878122864eb49bc8d3f07b2355a133cc07078e0ff46c6931f1a520e4c2d384072ace34fc13382cc87fb0e4c61c83fd1a520fdc6c181cd1aad0ff61ef8d8307fa1d643d7942103b60ecc6ba8c551a7d0ff61c991f718710f1e603952f180e0e4c61c83c71a520fc48fb87510eb2450c3d795332842355c1d98d3f1aea27ec1ebc0ad0dad0f1e1c98c39007a14ec6508d8d078e355c1ec8d3f00be0984655405f8aaa138c270805f21f24fbc1d143c7872630e41d7c4e307534de4aa087ce87270e4c0aa8d2887270e4c1f68d8287270e4c6ab80a907f627ec69f826722e90e4e27184df0b1e0f8c1e38bd10f9d0b361398d8d104630e4021853921f245d43a883df07c61e046ab933d015227ec69f426789c613841d98d8d04ce32ac02f855d07462f443dd42038fa61fbc20986bf093d05fe04082d324d6056a0a8c5d501b616a42d684dd27fe18cc8fc80330ffe462c3c691a105661dbc995805926361c7c4e78326827f228c2eb406b9b8e3d22017c223199604fc017806b07524c4c10081a302a23a14a0a82cd227a0e341018b5f030614542969241068a4c941ca848109f20e4c242812d03662efc5a881530e0a05fc32443a9844601ac017848109f20b341c98151104905fe0bf92b327ce3e1a0bfc64903021c143d881530bea05fc399845919c10e4e1fe85fd083e109a166c151244e0a7caac417b84d20a9a09fc02f0902088c09f8201083a051a09fc02f00d6120403f84f902a204b411182cd041a05ec03781dd027e106c2ee84ab069a159a166c02f09f2120409681a3034a159c0a8822300d6004c89e83fd104905460178481090a01ac11180a102f2049427381510402069442a83fd059a45cc0e881a3039e04b427c807f084e)) (q (ReplayFast.packedGroup 6 0xcc116855500b60dd42978581275e3c1402e85e30ec61d8488d875f02761c6c39187cd22f2205c407823121e64cd49be85b9274a188421c8217032219c427587e48acf001c88f440387ee100420145318a6200cc1fb83ff204a405c814869b229a209c41487230eb6349c9f68ff705323cca29fd3ed072a3cca080cb750a7e040481a454d88fe4c1a173c2e7237d152610f8b6b16662b44534945d01b6444c1694539966228a45678b6716c6299c06d912321e20b4a224c52d0892252c10489c717ae527a224c81908922a841088a288a5b28745918ac317ae2c82224c819159e3ab45b143e9a82a47021f3ca97151a2a8c1e7c21d1d590cb659f8b191d5a2b1a0e2c41d03890bae17585d6822b0454a3942d586560cb41e741c18892437422c8f0c8373429486d83b71c390556936924109ce06e40aa81c1068a437c1ca8f5b0a7e3a5c78781bf07b214e485d41c1837205541a290d68373119c5f1415596be0e549368345264a19d4204838d0a2244f400983b108ce06e429681551c8e0f647aa8f590d36449a0aac39524da0d14992867508120e34288913d00260ec423381b909ce36541ec87b10382055478141c1a6f21f3c3ad89b710123c320dccf5d21ba3a6470f93ed07b21d449f190bc82ab116485c404180824e82015c02b062900ee53485b114d900d625e803b006a05544a6403b84c24c7ca7d8075097a00d40e0853f16be0f7c1fb803b205e3d7c80d403b897a00ec40487590e4606e499a8459203106e625e88090eaa45e43a891430a7e00ec05b81bf037239bc6768f752032155c2c788e9133e4de48bd92310be6218c2f183e70e4d07060298035097a116479a4035a06212f416a8ffd038200d46f494fb1b5a40d498f90330a5e3a1473389a103c200ec79d8a9b1f360fdc145901d039a3cda16ac0351bd212f4818826b1e6e0104a7d9035053e0a3473389a11f3606fc5ae4035806a014c79b4035897a00d4818854d1ffa070416a83e9203a0f6480a85671cce078454d83f30a9240d22b3d12118d640cc3598dad076e2cda1f4d03107d231ac81a8dad26990fa681884bd1ffa070473381e107d22a6a16acffd206212f420083ff03c240d435982d48a9b40c42a690332242399c178901d264a0ffc0e690348a9b40c425e85350ace4054742854d27da40743a883f70f02083a2b3c3d9203a0a7c2a6ce67037e14e61f48f3c897b159c71a857f1d9a00fc29c85a51db2153425e45a584da14e22bfc0530a733b5c35885671c6a3abc76b8e7b1db6073476883f71cf63b6c75785671c6a3b5c0e68ed107b23b3c8fb87510f024c9476c8539041e36a22a4c54917da328a2b3ce85129115361dc854c8acb2dbc9d6454d84d636a22a2c0a10a22146c66b45399db62d7c1fb8ed11dae07341358eae897b0a7414c829b05163b6c7658e351d7a14e425e83f11ec112f629c83891dae25241f98e851c6912e625c84bd149914de2cb8a9a8a2f510412c8ccc8a0756541b6439381420e4a27fccc92569052e12b814a89c704dc10b80811de11386221944103c5137e02a841f0255049e299812689bb1bdc92e44db8f224b4a25ec11f14b912e608f8a98894f0fc429c87590eaa1c8c8bc887109ae5582078c0f11fa9129637680c8893f005400e86db0121122e19586890b3d11de814902507e6397a037c04b00de35fa032c8d300ca3efa227c0cd00a91126225844d02f910f611388d8883f14cc282805488073ccc81290291cbe073480b43fda226541a041c013003a007c36e9380806f00dc0414133806e04ca1f3c0370d250b8e01b82e287cb00dc89843c9806e204a13ec03704f90f1e01b931a876700dc3a541f5806e07d21d7c0370e150ea601b8748874700dc42e439d806e20521cdc03710210e4e37a897a80c7018c969437f824a0992191c14304c907ce0eb86b283d71b64017842a83b7248448a41d5939612940ed8f12838b11dc1d6415f82ca05c446440fb96d23f3c4d540d381424c9c02280d2815302a420f40d38cf219a4017815f0849019603292d281830bf41bf40b1890604aa02fc4bd024a1b6202bc85f005e4e0201bc057018230bc02b80c1006e302c22c80b0806f030402b8037184e02c42258c2e806f017c02b8393018230d405884df09ba034c607803717b62d7c1ef83f7185e308c34d953718561f2c3f587fb0366136a069c05300bd00de02b80c100be0e4c61a80b1006e034c1ef83f7184630bc2c7869b012d034e273805e81833a1402f406f81a605940b883c280bf015c1c980b100be01bc60e8d251a3a11642258d191896345c14d8c7701821d448ce40c18f02450c0608d1307ce54da060c10d07f636bc1ce86b51a1e030464d406f80be015c1c980b108aa113caa48d7d185e357414d8c85233a1d443c09143078e0ebc69a806f1a95017e02f8bef1a3a015c60e80b108b2112c68c8c4b038a345a02fc0b100be115422780fb2a922ff46ae81c59a621fac032c06300c2231202fc0b107ca015e02b80b109c6017c03295492aa23474273805307ee32141d48d4a8183138c270944480cb0714032805f0162015c29b8d1d01f60fc42278d5d03aa2ff4139826b04de35e46428cf10c8e03020eac3f103d600fc19183891a961ea40378781078e34d20e2c06500be02c402b8537016e0e4c27084dd0d3a184468e80fb1a06) (ReplayFast.packedGroup 6 0x519c6ee8dc481f30bec02382470026071407c827704b618b40d640f9885a066c32a86590b0e16140e280510096006400a8485084e03e4095817d1c5a17dc42841c5833607f413185850b0e0beca208d110cb215cc31880510096046400c8015084e03e40958e2d0f1217dc19d885114422b1c0e2821d065907f631882fb035b06b433041c594ee28e45ca8b89042e036c0dec13702fd06d61098221043a0ae40928a12835b1be4216419b885a1be417d8051002e16f41e285dd13dd0666109821d1419065e2df85c50f8905f61548a5e827704941aa41399c16122424686f9123d04768b98e0a81f3105c24540f78dea11d4195406382c6018a076c26f04e64a8a042c085215903ae3fa8ac881a7123c0034091823a4be2043c9370cca0582042c3130e3901160c4819d2b0a0114120405d83c2364c54d4049833a4c641324043825612e425e40398922001a006c12b280612f2005d46702f9001e00383df0015001e8128007053e3fdc1478f97054640a40428f330d422764414875b09c9001e005805d000e0a347fb82911cbe0f7c81380851e6640a429d8237007a00e46f082430eb21c8c0218067009202440a9800d097a05bc0b180af052603dc0e24049807237840248047200a12f422b902480870f7c042840301d900360de9565001a1cca003c0391bc2001c1399026800f3e5c04380431cbe00e46f080072052034c1ef8c9528ed034e2c8808515ae3cca043ce5f1f2e002c02190290b220f7c0428f330a6a00f401c824328461d443ac875522761c8c995821108060d0404b8e8f0502401466f867301b60dcc253857701ea4d7c394860f1075021601c826b1bc1010e01c8de129f6152a005c0391bc2001c0438c95200a109c005808520520174a5d841508e2405a005c087007237842138273000e00e46f08c95200a010c20490272976105480b80d320520a8c14882a11cbe3e5c7fb935b109a1f3c18b872500160cf2069c0391bc209ac799858f136e0f2c9bc809301a6397a043c087200a03e401c8de1084e03ac2a0915c81d7102402183890f521e048a180eb202e4d6c7cb8291051e40a49d98e5e81d700e46f08409082a403c9ea9180808700fc02180ea81f300e46f0800701f2325480240f98706021481482a30d0d03b6a5d8cde81d7397c14d8f32810f00e46f08007192901768b0803980ba00e481391210a9502161f6902480bb397c019808500ba3ccc73d9005179e1d643918e7b05423fdc1488f971cbe1a1c9389024810b017401c902701da40a4a3b900506e60174799822b1cbe00cc01c9027000e47dc66f87510eb21d541da914322f2098c8078f7300b2021407580f9202e163c04d81cd063621249bc83cd0022174c891819b010d03e62b18589082a10ac13381ac81db100c9924087886e080c416408580ba3ccc72f902923ee1d64391853b006600e481394ed036a054c80b82f1200a51dc0fe80c3023e403c0d982510979017601c826d204d00e6042902900ba3dcc0038039076e0ee409c900f200a405c6e0911f0812397c9bc8033136e021a01cc0ed01f200e4029900480730214814852f00724f843d6829b05160a6472f8f9706823fda07cc0ed010a04ec74140ed810a40a402e8f731e664fb43ac87af01f204ec8028b250f7203b209dc085000e447c23b40f980ea021402e800719be447c2018e5f0722290c0c480eb17122b945d78a830566463448740eda01e35bc80b408784ba3cca042c08500ba45a2042ce7b200a0ee4799805d1ee64fb466f875107be1e0423890171ade083c807405d8ae601d41258277010a017414e9028810b092c2b98075010a08fc8144085849615cc03a8085133a397a042c08501d603b404340858066405c09c805901f202140cb871480bb163c02e4087806614bc02c8ce9202e04e409d81970e2a1d443d48817010e4fb41668f33200a0f648078737051644d47cb85e106ea00cc297855700b208b404c8591253e143c1779117082206647474197a02e04e42ab878122364ebc0cb900507b2403c1ba93ad26be54220cbc37310464d7c799828b1f2d04ee01980b70b4e33a4283813b200a51dc7c485e1046104ee80b852f00b20f64807813b0bc24f742c088170bb24d5209dd01707b2403c1fb8ce902761d4429f413b8a16141c01980590f02446c9d68c931d364ebca84813d139e104209cc3b70772403c1ec900481f300cc80b8059010a1a1438a90050f02446c1ec93af201e4eb4a8492ab01321f543f3813a80bb03e41bb852f0aae01641168ce904fa143c3a6880f0e421f248bc87af0ebe16d49f08e9b0bc240142b38e5f0066026c02e9379266a00440da937d01ba104c108819702720ea43ed427d81f214bc20585e10b6a209c3d793e104f903e61f580f91cbd102e674823104fb4014125857300ea09dc2b38e5f072a14c481542318aae0ee4752827d093503e61f1856720090176297822d076e33a4019809b07d601742b280e30bb208c407c881710424e9413e85b881f317c402d83750f02450c37e850d19264df407c901f08be233a13ec6190cda182c370839b107d08c61f5809b006614bc116855500b60edc1ba887b0a1e4a7c40792950eba1c5438f87c90ebe1b8411890f3266a4df474d8217032219c413e413b80b61e0488d850d1926126474d405d81360fac2b2840b081a)))) (q (q (q (ReplayFast.packedGroup 6 0x6d451b81ad97ae541c2b981ad0ffd06d6123804705f601ac09280f90276038c377813909da06cc1ef8031143e066e19f957b02fb541c5e587ff0ede4a5a071c2470096011c035812501f204ec71682fb02fa1bc4071819b01b604e40d781b505a606f419d81cba5be2da20dec17d048e011c17d804b00d6049407c813b01c638b40cd81af0de2036c09c81b505a62cc20dac33b14b24b7c53341af81b608743788bb71d5a1e6c2b981ada3160e1c13b419b94a62b3c2a6842315962b142718ac881c728540be8125140a091c0258051008e01ac009812501f204ec37881b307be0bec00b82fd1452286437c82250a9a108c31892cf1cda289450f859505ce288c07182f282fb05f450e40e3826e0e6407188d504c6246c4f6896882fb03e4092806b02fa29545708adb0a9a108c56f84e315b905f61238051008e01ac009812501f204ec31f8e2d05f60d7c2ea817d11762a0445f8a7d14ea1b8c37c82250a9a108c9678e6d14f629e41738a73073251a49828673123630a418487d9073a14ec2d487870c421894406417d81b6091c0258051008e01ac09280f9027638b417d8119002e085c0be81390dc62e845c9854d037a2e720bec21701b60bec07a82d312b20b6437c822508464b3c5c585950efe03fc125910915d20a8490f41398baa1c9c397918b106e04e4159413b9c5a046409d8a7f15c628fc5d2821701b605f45cf854d171e06f45cd417d947e036c10d880522220b4c5c7413b9c5a29a410c8ad11456036c09d854916c504ee2a68b33037a2d5207cc12501f2048209cc24b04ee15cc2f640f9824a329ca6680db00d60bec0238051048e03e42b9827704960acc3bc88070276089496791b505f6108c6d08881190204e209dd5071b1103e60928013236a5334653806b05f6011c0288247002e03e411292cf02763684736848d0272466c797413ba882459c131886111e503e65eb8d8880d70bec025824701f204ec2b9826300d6049471694cd236a329ca20812102fa0d340d1868b1a3e0a9c13c8cc7141625820bec5d506be05f40b086e9164e2c0c58e86110ce618741e4417d843a3ab455c8a5882432c8c55c8a6881d3175406d852901e61cbc41b837b0bda1ba45d3406b80d604ec13182fb025603a492180fda3aa18d49ec40e9827615cc07c81192992080c074833b01fa044e4808b2281fb036c1e78a971632084426a80bf23fe072a074c0f91b9203e410194c901b601ac00b82cb0276098c2b9804700a2012c123801504a60a2494181b50b4e05842b180e9067a52bc2ea86e9179a2a4c17f8a9681d30e045138dd50c8a0b5c1f38af5199e2bf2035c13b04c603e402380510096091c00a80fd06760a84146834f025601ac101857304a6466c885868d07b6214454d82ab033501ae17d8031002a004ca20812123aa050c163811317a605f426f80e90832214454d89671c6201ac4dc8f5109ae025a0bec18b044e10b2089c2fb2882005c79780150026137c0748b290832214207ec13b04c603e417d804700a2012c123801302fa04ac0d681130522263421d85b713e60c1420c81af09c2107c46f80fd1d25044e15381b51552466c2a28112835b05f409d82630ae603e417d80510096091c0d692430a8a1b24367863510d2252c0b081b504f226ac1c289eb2126519c1048a0b16d506d669b82a6835b15cca648203035a09e41538d371552466c08941ad835a06d41088a9684072b0ca658160836b036c0d68a97017e498c59141ad86ca331c480417d96522a6c07c813b04c604ac1558ac70ae60bec02380510032004c129817d033651046e8924317a6150c51392b512cd066e58c8ead07a505f6131817d0d9241944de417da336276c341835710d104ee07c82fb008e0144123801304ee04ec12c817d033610b410981ac833710b409d8203028604940be82fb008e091c13b825901f2014402580170026089c9068e6d0426066c14881e9237a06d493e820f12ba26ac9598346836b10d415e8161153206d450f42138dee1a9a101c2031c5a04aa101c17d05f6011c123827701f20144025812b040636842169109044a2d04107885103d24f648e1835d12b9083e33b843b054d080e025817d02564224112842c83fb006400b80130a56177c19a41b5817e24420bec42d02fa0a8409d82fb008e091c07c80510096004c0d6819b10a206d420a8c80836b0dc46d0419b85f6011c028804b0026054c092920d1cda066c1b892b3036239ca0d6c2fb0d4a259c9068e6d1bba2ca20bec28d05420cec07c82fb008e0144025824700261a441a78353025605f49068e6d035a0c2c59441ad867604640cd81ad06e2528454c821306da1e8c3a181cb23c202fc51941ad83360cec1b88aad06e22dec56d839f146d066e1b884d5153105f608c817d033606b426a8aa0835b04640d681b5038a1e8c3a18aa10396478405f8a34838b0db49128b84835b2dfc5588ae1073e28f20cdc17d098e066c8ed8a9683371a64263819b032a47745d18744833728c456c90bf170105f654d8b3d02fa132c8ed8b3c82fb2e64a1f8b7c827710b417d8047048e09dc009825b269e522c07c8051002e00540cd8f2d027605f437b86eb095e25746e4413b8a36011c028804b002a0a8409d87110d2237241ed8851061504ee09d91b483374d3c0be86f70d0615a20bec16119b6) (ReplayFast.packedGroup 6 0x18fc34884c916d21b9408c802f036601b42778805222220cc038833f143a2384561852d01b62f2c25b85770c661a747528aec80e32c0c50d8ac1044255ec3fa84b7006605f2036cb23067e2c42010c02f16421b9c348800105762e0c5878a290246049405080211a222bec034848316622d4c2618b6316b62d1c0d28b490db214ca034c00100e62822010c001057600bc5c180211641017e1bc8e9d04b50086125802f14522b3c06d8bb70f36462c1598b62800300bc010805f01160004036816100e22cc4125802f00d228744708ac328ce1324a2e80db0d5213cc3ff833b0cd61afc338867323162c7c58182b5034a2c4a034c7670442092c091812501420bfc04182010db201a449d809328ce13243d386a909e6286c19d8b3481270884a3384c90f4e517435484f30ffe0cec33586bf23164ba44258ac08107059c092802f0446028429982651146069412b8aef09660daa038c02f00420584a5e806d02ce022c1258123024a02845b38b2701261b643b3826504ae336a036c06d0446460c0414001811602ac000807100be01b42d3815328ce40546f4805b04ba040479b40ab80be00845c9805f004200bc5dd87670003022c12580210246049401780a10166095c19186d900022d9c4238093969e28bc08e8ad48003028404580b304ae1c3c0928323015a048c36c806d220a02ac5de824b00e2017c010802f0002032c42394670142095c3878125064602b45de85a701260f7c27381e68127028412b870f012601cc08c81b301ce03d208ec78f25f103d6264845d0fc2200c27740e78b4e14f476340cb80be00bc5984001805e2cc40398119005e054c42380e728ce032c7438eab1b4a393c1108a3b06ea15542978001045e290450b86ff0c82148415240e78232087c065d46709923a1c7558da51d221f7c02d852f07c60a5a059c5a700be00840398119005e532444f821f108e336ca3384c928ba1f7c402853d2222080c06d9579299200bc44f83f1043e06cc0a98ec70012025414b80f4811701cc010806d00be01c413b823f0536020c0a994412566014c6e49015206a399c73a900d1bd2016c1f8829680e3017c036802100e604641118083028a460c23692b300e20bdc13b823f1b92014c14d90351bd240cc7bb900d1cce0fc4098408380be01b4017848715ce3724003405f80da01cc02f807104ee0a6c029823f005e10ac2168415080d01c68b9814500e1017e036802100e600bc02f848715ce2be438c800680bf017c9e885130a22139c092876500da01cc045827704462ef4041837903a206840d192828107051409180a104ae231c38791552579017e0368073011609dc0108123005e088c0508083005a37740b384870e32095c50088c70e1e017c8aa92bd0849022e0398123024a00bc050805304ba382c2158167090e1b64073826480e3048c09280a100e2370436c837e8107460c08e406d805e0284046870f11ae08f2010c123024a00bc0508021011a2c1c11e4021804244140918125005e028473f848704ae2154055805f12a62202010c123024a00bc0508083090e0084036805f085501b624380a110aa039c2154021805e121c9a7806d0402074427f94eb00421aca036d34f02ce088c050853300da0de438785110a3614740568e7929fe470a041c073044646a4041818b2306001c6e4808b1cda39c4705408b80a6382c04589ee80e701cc09291f5024600bc11180a1085a10ac06886d9041a19e406580b302960a54203414b805e01cc111842d01a2077a039ce2d046e08040ff819f0142049442a81a503a247d4017822304e2098c0c580730b76052a11bc1a5034600bc259857317060adc29684ef100a20cc11b833f16d6456456a423796224564560414b89661fca010c223014204940ff819f03421dc442a81a5034607444c28123005e270408a844102961474241802108ce34dc125842d0b4e1a8c368823716d22e0c01682b7047753241018d2f022508de15e8e80846b27bc4c284f0831b020416987c3077904460a0818c804f0054013408b8222022a118c025047506d610381b4845b0c342a2422ba5d2068c3028330843708d42ef42138da22492107d1cd15650816100820483fb1bd47a241ed833a16620dec19d0e1105ce025817282e305c432b41b583f211aa045c47312da022a0cdc4b70a5220b405b918b250a0a9a09dc5b109a604ce4ff8da2822f1334a5840f98102560c0f8811681c72a6c26b8b76814b48fc1a18aa504f5028e30c839a80a32a6c095824d097900c655c8a6c800b19a405180a51f7e00142828006803338b40188ad5142a01ac092824700a2011c00c80f90276038c0188a530dde20f440587a502660cec17d81b505fa101455f8ac103461a2c0cd827704b207f42e38248836b00c4561419b84c6164c163877e826748845614031848e011c09280f90276038c71682fb033600c409991ef1439066e51782fb0267036c0d6403180d6049407c813b01c613b431f83df023200c40f880db0baa0d7c3778a05107a13244018807278a4f5c39c86970d3a056c1ce87df0aa63a92018c247008e01ac09280f90276175407186ef09da18fc0d983df05f604640188139036a06f40cd8a0512c620f4318813309922f2ca7281ed0d3a15dc4a18ea50fbd06f617d81ad143906d6123804705f6049407c813b01c6)) (q (ReplayFast.packedGroup 6 0x28406742e781423742170c0a1130d0b6e050863885af028449542cd814210ca00dc0a100350afe050886a857302842c941a9814206a215bc0a10f890ad60508770855302842ed42a78b160f74211859e839b4ad417b405d854e37ac02e8e7b1bed01761538deb00a60a9c6f5805d07ee37bc1548d991be607346de405d855236646f983f3054e37ac273805c809f013c08b42a99d0a37ac153cdf908aa37ca152cc3f0d650a5e26b9464852b0f7c1ff84ad12d21adc13e809914c901be9a39186805700ac037423d843a08f20b4c89f2992080c49481688527181ca7541c582c2388c15f8651038a2c82098c21d01b604c2144c0db07460f943bd82db10950a1e2d38ccf0c450a0600083e884fb3834a4983b9272d09ee61f822d1c0909968b38987091d096e61f827684af385c7e789da826304c45db42538ae61122128d0a51dfe114c85b424d8d9211a42ee4249a882110c3bf424786aa10d40dd424381f626ac5b484c1114509060168afe847f297c08f8a9a847b2e1c2f440b591ae02d211bca67285e296a117c5850cc907ce992811c832f18c4984417b810205ea02dc58f0aaa0dd4297880d00b60dd48a186fd0a1a47f49be40e39576038a0bec09902fa1dba0b7ca69013a2a8a094c4d9026504960cb94ba823b0f7c6b283e1023a04a42138415127a26ec09283a6825335941ef83e10b360a741488427081210540948d1f085a1bdc20b80a10d760d5c34182a102de38b44cc4129823a07cc09483ef1c82396c7318d9727e22f3a0b7ce571ff104a67309011205a3e6479a8de308364eb2092c3ef03d504761ef842707c2359420a827303ea047418883ef134a404208ecd6505420f846b283df0252166c21683d707b62d0427d82730832028403a829124fa0474092822e823b047423f81e90ab21674446412987be35941f082730b3610b420a94bb0542199403a822f008e127c0b783db003e02345a08128845f07842cb8a11155a2adc2bd8a9082df05bc96941f583d6001a0f9c3e11aca0f7c6ed9009084e07cc3dd875b27da0a7479841eba01a0a8c72c82a11fe60a447c9829d1e6207d43ac872303d625241ef8427085a401c1f08417083213ec27c844b020e182480141f585c240320f9c409082a4eb47ff41eb807a49c4803416f82de011c0ba817701421b6c20c855083cf17a441887bf28ad067637a819c83bf2d8c4f38538807700ec52f41dd952e291c17e8a9282731bc409c41d783ea1de415941d594ce047c55041d3912a1fda0e8c5d322fa48ea0e7c5d50dd217b20dbcf2f13de04340ea419f869e4a2a088c85f022106762de86631c2603dc8e6419784e60e9a0c2c489000d05ee10f883d1e42250a0b8c12b228212f2081c86f0002224a07ac46701e90326096812b2552137205ec0bd187e3b5205ec0a1013e0d4c4fc409f8cfe19f443c409d8002088c088888f011e027a03dc12b121212f2008c6f101920bf403d87a1176e04dc10e835901b60ecc18e801080f7036c37891110eee20cc16987f505664c741bd85af00f500460648171013a1f8c3958010813b032437887390fce0044888872f0f4220dc0bd8bb680230d6410e80db026e05c41d7809d23160acc3e9822f05fa0b4c94887f5017a01dc0c292d70ec61d8488b82832356142490d8011172e040c23041858c4a1574232417d8b623d0c776417b86b2087406d8137019205c41d7809d23160acc17e86f1263a12dc1bd8eed0eda1da43cb875f06924eac0db815a82e31bc4393879b105a4a445db931d096e02fc7a18e8e8193036c37885d5043a213c90892dd0192488c1dd879f0f3616bc040878523160acc2ab807b0b060ba440b82e30e610596a54898e82bf4ce48d48546808b000411191cb008905460f18861288227220a5c001113104e606d81392521051606d8211247e0d0c098c7a3035e1cbc95b40e9842202fc074412582ee136a091c5d30dde4b4208ec5c50b7e172a08bd11d00024f2a08ad43d000d0406106833913f903f619b89e51c0503d61d583ad0a3a54e2078c5631a6d039e2b08d3681cb2d7c1e040cda2223802065c0b700ea03c2059c30102c102be000822303b902ae9208710812746a464b843c8117212c93c82b0810700046e64073805e10b2025c02f164100ae12f8cf900e6074c000804b260e13f4364802a80e7020c000848d0096074c00080d10e0601cc042c41d084d01ce12f804b127e000452b81d7033a197431b829b01a249b42a7842713e2021418781f30cb6020c0e781190a020a1c0398e17057a0c62041c001010633e423f8680810700049f5407380e6197402580d100ca18dc0f9926d03ae074c147893f084e000452b8703083a1064250895d01f501ce000848c80e3061407280cd0c5100060008c3f00e601c400081790246049401782230142020c214815e810742240ef817b03420a242898523072204544f74073800201c40b28125044630fc96780d102f602bc2fd8289080e144c72440718002048c0928171014207aa034c0fd05ed008605080828003000415d807301420084034848300e2020e3378197239901c60918125005e02845b38b27162a2b5459b8b590de6088442193f3169e2d8436c81a50a650086038800100421b9415d802f0366206450e88e112622c0c5618b23099219cc5e5811702a101c600082bb0042) (ReplayFast.packedGroup 6 0x168c6988ddc8167459c24091b4814f006c61f8c8101ea39f4089402d987e006c73d802d01ea23aa016c42707be39ec2e48c3f0856006c27c80450b8e170416b80b3005a029c4a440b3987e4acc7174087904a029c4ae404584e6011202fc1db1a45011600d846f084e39ec21584fb008a17042e4805f00aa2094150829104c62dc44c588b91a4624845138e4280bf150c2b9801b187e169c02b82a104c60bc402f84850902058466d81130c221b8430f880080bf04ac00c8c68808b15cc00d8c3f11d61cfc5b88273137646c422a81ea803703b421680fd010e150c02f8c3f0092098c00d8d370abe03c407382f30d4603541038c9708f6034c08a80b3140e06b4481401b987e08bc00d80fb010e150c0768c3f1c2610b42de80f70522098c02f877f0092169c291831105421b7c19980451452286c5158a15143a28bc110833f10b1011661f80ed0546169c0228b6b15a22c445b18b2315fa036c73b80c102dd011604385730b4e17a441c87a5008a2b545608405158501162d380870ae617a441b872f187e036c1698121086a011452c41218b4e34bc2ea80870ae617a441680fd187e3fdc0d78af1164e2c0c16e83c681f703b461f8e13085a16f407b8291009203f402f8b33054203ec50f8b17035e2b1200dc0ed003610b2076c0870ae630fc150829101da384c2de819726121be40d3862b0c5a0afc0908b33162e2b1450f8b69079d048604380ed187e4c243158e7b04ce04845e9801f00ae27da090c087187e39ec13983a7010e150c0768c3f26120adc2cd862d04e618ac15f801b05221be415081970b7a384c0d3805f0ae6237c12b8435084e0114210896314b203541c2818c81db021c131805f187e34dc07880e705e604840768aa92482049426e91b481db048402f8c3f010e098c07382f304e603c414882a10b9203b427e86c7066639ec1d388df236a020c21a4121810e017c1508161052215cc2d38b33162e2b1450f813f045103b6043805f187e098c07382f3044e03b207ec26d010f0a8414e805f187e021c14882a301fa10b402485c904ee03ec1ae829481fb0a4414e805f187e021c73d866502c204fc07e8121012609dc9a78e0a827f2ccc5628a1f01f61ba4143812d15310486148805f187e021c07e808f005e02340de84dd086903f614e8c3f0cca001c030c161187e329ca668121113a3bf452d405f853a30fc03081e3027e0b3c165860101fa0524984826300be07a4148815907be0a840ff83ff08f245cc10081f704c246a47058243236a2aaa02fc14901fa018409f82cf0a3a30fc0a8822700bd0526030813f187e0b3c07e82630cca01241658149029646a40acc5150a3a05620a4c0fd00c24d3c0a440fd80c204fc16785150a3a0b2c61f80fd085a05ac33283050ae60a8414881ed089105ae07e8061027e0b3c28e8169987e012469b827681fb03f4030813f059e180461f930901d90546030813f059e18140b481e3025a01e40a8416983d20a84aa340fd80c204fc16786010a2a148c28e82cb03c630fc17781692612089c69b815f04ee013428a8291054203f20b4c061027e0b3c16585150a3a30fc02491a902b30a441508e02829746d4069413f802e1d94085806103c6479a030c06102b204fc113822505220a849208e0702a104fe0308f2b02d630fc030816905da092c0ac814b0cce07a409f8c3f05420a8c0b08087064226ac4ed894b041202fc06d8773154504fe09f82a1054622f20b5cc3f00c205ac049816902b2052c33382a1036e07a4123c67d2a8d06de1508291279e042c168927d036e382c8e18982836f30fc6d0800682d709840b4cc3f288205a20acc15900c105a6221823482b330fc1ff83f908462de447389ee829730fc0cb814a82a304ac8f3414b81e205248cd8e7b036d01862168c3f0b82171c16d806104c623eca20924303fe07e410385a1029616f4351414b987e169c06981211b12329c2d58bca80c310b42e485c70b820a840248c3f0cca018412c801b1e8e0b1c4c183ff1c162da449b816080c330fc13b8049885a17242e385c10542012461f806104e60984332814b0bce021c0b089ab000e3124224414b80c626fc076d1b5000d01860248c3f0546052c1398a091c520c6c0b04049854201240308d30809310b4024863b0bce03b461f829104e605a433d826129f60ccc0a8882481db0564123406182d203b4216806100ce1a8a0b4c491009310ac046826b054218ec0bb842d011e05ac024827329f605a41508291085a0f7c71488b915d637ea0b4c42d0b8205ac61f82610b8e26fc04682a102ee023c02482910c7609cca7d81690a3a0cac33d90c71c5210d4691432b98ea05a621685c102d630fc13085c7137e02341508177011e0124a7d807526724cec2418e2902d2266a191d56f2a0d0c864b98e5e86374094a4390e0814330fc0508517091d075600e80250435056648481d5280625f4172880510321d9c88887f502b20532124d441119a0924246431986be036c1d4427b944228ac2be83d48143028413d426581420992007c0a1001d0676050819c813f028404f41018142040207bc0a101ed0c460508890861702844d840838142020a026c0a1009906ae05081aa861302842fc430581423aa2109c0a104250c060508904841f028410742f181423162177c0a109d10ba60508320819f))) (q (q (ReplayFast.packedGroup 6 0x56a04fc0b519322c9c06780b502c2519c04f848121c9033e05a804b152e00fc204802d097e135c58f8711164d02d60258a97143a2c8c01f80dd16421bbc26592d8814f16cc01f409f807e2c8c58b80519d162c72025c05114b6029c0258b1d0a9a014452d8b23007e174c50e80dd02c221d458b404b80a2296c01f8a1d09c62c5a01fcb1b019a2c8c50e8b17004200fc028809f143a014454b8b1700422c9c5918423016a2c6201fca1d162e008452d803f0ae6033c02594031586036c02f80a1026a18bc1878af08097007c5938b17164608942118b19009616c41c284d3034a4c4c84840cf94b6029e50e8b17164202040538b22807f287458b8a5b01022c8c0108b270dc624b449880d30f8220cc0678b2102f6499c19185e9077a500c01f80d901ae16c40d9811b2769033e50e8081019d034e50e8b1701022c8c0108b270dc6201497c8b21019f108c58c8b23143a008459385b103cd033658d8b1702c22c8c50e8ac301b617545868efd106e296c3978051152e0844a6f80f3164202fc2118b1880a300bc028404b963228745918b2700962a5c05ad2db1585012e58c8b23163e2c9c3388a1d00961274561404b96322c8c5938a1d0096296c56180db096e20dc39782d3162d014658b80b500ea014421640b596462c8450e80a78646036c561405180a200041118183019e0a0204fcac3152e2c8450e8b27251e201441991110ffe1e348c584d10dde238449689310baa036c0f291a1161a0acc169807502c2092c52d8d1106262bc40d682990e5a2c0c21a819505c64c0a014c371128a25a454d81bf04f900860108c3f0052265c1388020805300841898021187e029c05e80910dea01c423f8711025600a403c93fb0bfa2092014c12b08fe0cec52f829f0052500c52580bf09aa38f2014ca5f020a0bec1b3879f0fce027c5278a5100520c3c524409f89aa074a010c0b50042121404f4021816a02f4048812b019a027c23f8021264a209425182a12919033605e812b013e01e44a4809f01a601e405a80bd014e03540668a5a81ab04ac892882504c60922066c0d30ae60332069c1fd0cf64a8c07b40cd81220cec11e85a7072502d600d86f51c261aaa058c06b06c5029e05380b0816709bc6d940b18dea006c8e6948d0cbe19f433f82b8814f02f4507807108fe029c0588aaf026e054ca01805f01b62a3a058c081017a024419d80b10f461cbc3fa8a8c8163489455140a780e211fc05e8a0f01220cec053811f010202c439591110e721e84937922528b102c604082d310c638040f8926f0e721e7c9128b4b08462cfa053c071010202f45078153014e07c406e94031636056c211873b019a2c62053c07108fe02f4050c153163a500c09b805e813f01141c9407181220cec6f2804501220cec1c982fb061e0c4c11b8e2300e228a459085ef15f501c6377807081230a9437a809f0d5d01ce03e876e80e30bec40c809114390186000817280bf085c0bf4057809e219a028c31300a200bc02b405180a2088c000826f00e10146017800106260144039840103c2015e19d82fb02c2388c0e294ad0ca20da4470405184be09a40c0802f008a0004227842d0856034466c8407061210544b5404986be0b7416f81d6808b18ec00f402787fa55e200fc045085a171c2e082a3053a007c37d8049005a006c61f83ff01a6014413b80270026015c36a82a9219a522c149826480af012461f82770496006c050934f00ae0902028c04504a5009e0138c3f0036007c0228049054610b406983ff11d644544a44027808a10b41ff83f90b8e170414882a3053a007c37d801b187e014428e919b02d2092c02b824f04ca028446b80b5004e075486681a1008a0a840248435057a059202bc5a70406044ca648e11113d0146022842d0b8e170415082a3003e1bec016801b187e169c15480a10406044c8da8dc9113e175404e81611252509a022c29d008a007c0168423155234dc02880611b410146022801f005a108c5548d3703d2006c73d84fb187e054c017848102220ec4028805702ee46fc04388f32566390c0d84057805a108c0f4801b09f6209421f81b505d21ae41aa843500bd014600b806b00ad0116016842303d2006c73d8c3f008a12040534045805a108c0f4802d084639ec61f82a3054204744a488eb00a22d048e1401f987e007c2168045009202cc95182a10546006c1ff80b121fa0784351835d0a4a045c00c88ea8163007c21683ff0092011405982a105220a7431f801b01aa039c8b98525016222e43f940e7935209f44d540d5803e38a2059c29d04b5011600f842d009215cc02280b30891011600f842d0b820ae42b982a10522169c0ef84490a5a0b941158819100a20cc2f4806d16d5007e0168423003e006c37c81e9008a0a7461f801b1cf6121423f82770e3a507402bd1bd1049007e73d8c3f0df2006c131856d2546198400f8057049a2092069c281092102ce61f80010446060c06782a10c51029e4a491bf11d500b615082a3005a029c21383f907fe2f1441240a7805a006c085842b084e13ec27c85c70b82029c09580b30d1e520488540b3987e0b9c12c856b0471029e8448594805b0a7401640458caa17da016c4271cf6006c21584f909f630fc02285c70b92170416b802d0166123401782e10226336c0888dc902c2006c053857d28ce) (ReplayFast.packedGroup 6 0xa637b8068801b0034021842300521bdc92e804b044e04b43558711053e101c478835b002a02b409380688087003400780290dee012c03440298dee49740258c9900f22d7c2738155227a02ac213800511b64fec00a804d08410036014806f001a2d7c1ca8042801b0e4c03d86f700d200340149441236901ee096812a80df04b409580790dee01bc0ce847f00d101be00691b500f200a437b944100d10036096800c80874c9413b400d867605c403d800d020a0d9c3d08833025612f4021802112fa2c340b0402980de1bdc09686ab0e2219f4042802908460a7c2038e95004a0b142228824805301241318028809304b4024402980de021403f856f072609740b0842708120cec096803f0dda021c130829f0051021e5998ac50262287a042c07926c20e32037c6f700de07e40a7814309fa0e4c246407f8dee01fc180406fa39a0bd403786f704b20c04131807f84ba153a037c6f727f601e489e801705a901ae1ad814680d31aac251882480cf019c3cf8b3f02c20c9459c4067a6de4b0c5e34065878619a2030c11d0a6d0126007812a806b175406d835f00920a22011c1c11e2e43ac22990d4803b0c4c2428023166e00749068035084628bc5ac8b6b1602194c5a7401d890a533a009c013003a023415a405d84320dbc3cf8739110e488a023c303026e3c2c97b915306f900061118001030d01065b385b116c500f61c18481227a0d1400b85dd09ed00d6023818880573d3c8a84005844e00aa001c00304e60142001c03500a20174798855b03ea402c00181b3000a3964803811d03863fcc1468f930b22135c9184005851e0a7c0028f931fe60f7c1fd9001200e010435084bd092a339c476823320063ef418b8493021a32a430382612882111a001c03500a2017401e8e59053e3fcc1478f9303ea402c798855b2012401c35080031f7a09847b8806101520fec7ff8065097a07642268bf1062e400c3a882c3195101867f9900b200e1a847989001229a20a43ad8700807b00d402e80b7200e0474030828d1fe600d402e81f520161a84798803d0ab6402412280c30eb21d5c3aa87230f2e45e406288ef012a178c911834a80c302dc08e8f31007a07d48058b5d1f2501761358050806b014401a8ec9000d01460288ddb00ba39ec6f3405d80a2376c02e80531b7501760288ddb00ba3a146cb405d80ba372c8fb875522f2378c2c8838f1bd10176146828f1b2e017429d8de900c2377c2c783eb00dd01866f480511bb611f46f184590979017e1f58e8880a3378c22a8de88057050c0c1800f808e003c02f802b09ce05e4028405f808e05e4017851f001e139c61f8e9e80a330fc3de400f80a2017c4b38b29008e05e400784e704e2389a02fc04702f21372028c313008f003c9068227005e109c023848502ce139c030805f023a0144033801f00d1019e273811d084e019c2e285bf00d6372408b898880cf13e45c88851239a4fec03f841900cd01a642884190161014602384e700c2017c08e8227005e014404280b080a3011c273806100be04742428427081200bc028806902c20334a6482ff017e2a4a034c051008e139c030805f023a12142138409001e25a406694c90226080c136813880a3011c273806100be047427c800f241a01441318371010e007c8df860305421aba028c05123a9017e02384f902ce1214007920d14422cfc5948b3902c21ba430e805f158e0d7c06d8b0d0baa56343b9882d0736259c125866b0d5e0d3c0344067840a083202fc4f9167e2ca459c816115ea04f403384e700be23aa033c61d085e190c23185cd215e1fa2028c06b022d011e007920d044e062c0498141008e01449928c9917a62ca40b08af5074e017e17f800a80a31374023800f09ce32644b38e271651011e113800f192e041c01780471b4e0d8c332806b03e5011e27382271e56011a026c2a712820f6a023c00f0126325c213802f24ba1b2c0268421008e147c6e4811c809b089c0078c970036062c906802f1bae1b4c428404780360e9c85581130b62336a007c00f06c205d40bb8427059a139c4f7400f82ee497408482010d96109c0238421093e003a023c04700ce06a4113816302ea109c02684150dee1b2436f8201031e234c08c802f09ce038c02888511536002c19e82ab268a0db2028caa903d2057c08084788097120492e402d939e125c06d81950322022a005c02d00162c9c58b8a1d00962a5c1088b23007e174c06e840900a2448c418883710821cbc3ec82d310c64ff452d8075072e21b47a68089241a185c0b082fb0c9901465918b170afa0584016803f143a012c06e840900a2296ca0180a100be082c7ed405196462c5c2be81610ae600b401f840900460c4c3178882805b012c54b800b164e135c59186e3162e2874108803f0ba6037459090d106460edc9fa400b962e012c54b803f1646287401081610afa002c6e78b20801728740058b170042058401f8b230dd215f405b80a7081200b406e8079080e0efc0e8400b962e287401f8b23016a002c0108161013e13742408050813f2c5c50e800b00420584591857d016a033c025803f081200b452d94030256020430d888b1e2e36d458e8af10e2209d4a1688c680172c5c05a8a1d00962a5c108803f01ba1024593809f14b6500c09580810c36002c0778b1d0e56082c39c8af1026a)) (q (ReplayFast.packedGroup 6 0x884012801e802f15cc19d80010016088400f85d50496005c0118025804a0582011c33b05f600040058221003e17540488a2f10ee0cfc5108a1b01a20aec4b1835100c618a200bc2fb010609dca6689630536005a010c4f50ffe462c403880b0baa482c9e286ef27fe07948d0884b006605f418e831f063200dc01a81570c820c1c88c93aa80130004265800902c200840008215003e13d40d9800b23b6495c19d80911296257c4ad872d1821008600481610002085400f84cb09ea202c3d28021012212a4005402180022b5492b800a8013008c000801f042a132c27a88070ffe462c4028833004210b41ef802b0016495c8f18009142a241c485802928fe15f45624029899600ac309802880131bbc2ea837b179615e432080370b1a16e4410913b223600b4141800901be3a6c159402d85620abc0708254805715d42e893c68053132c306864718364f1c2e7875c8047008c0054025a9be287a011ccff00010086000800b05fe33fa00fc00b003e29a4000802116d6495c55191ef067601b40d180ae8043008400f8a6900021bcc515821f008a206419d82e50ffe2014405918b22221e941b782fb0226050c56892910fea02dc03a809d2932008c8e2820103ee4ad492786cd065d008e5158ad101b64c0413c82ad04960732010c01f14d2000440c833b01222dac1a1806d05762a8a00fc0010de628ac56880db1b6e2cca001c1a503c212ac08184068003000c17d80010045005e1a8877f04ee013c3144001802e00040b08003113e28a456780db16c6000c17d8b310ee6092c73f400194522d8c00182fb002e227c56780db0baa050c0b0800b043a00045988b0d0afa21cc4168ead00ea462c19d89b3138e46a494340179452002c10e8b63002e008400f8a0880432cc45678483001628a410e8b630de2005c1b687a110661e6c8c587a30e5e1e7c3f385d522b2212c3fa83b7049634444aa401f8ae63ab45674017867602444e382bb1705001e4258059013200cc016400380062d8c514800b0de2005c91140039662000c5b18a290102299c189800702c1000e5b18a290006014456785d50016087442783bb0f3615cc8c5884b049609dc14c80531662007c79183b914ce05847f9808300e2271a003c00b109e00a43d040038042000c0034021800e00940108b52800701d40018b3116c6058401c8177097a116c3278845005320cc5868ace804b120c011c01f14cd008603a800308be06142438177097a1144010849905822bea010cb6314521fb43d2884f0015007e5148b3100162d8c378801f15f6005c060401f959e28a45988b6300163bcc0b080210102085c0a985d50fea179439391110496462c3d094412342489413c833b138e2db497484891c25006e33d92e8802f036c567400f80161bc400b842d005e003c00e8485003616c454d8313118209ac0a2401b803e08742ea8a45062623d419d819b13b5005e06d85d5002e004400d84b11b6e010459e401b8016085c00d8a4516622ca419d887701222cda008c017042e036c2ea800d003e002c378801100362cdc59492db196229149088d2f153202dc19d8b6905f60b64125822523da066c027877e80370b4c8788abc8023002c378800d002e18fc06d85d50962020416980c124461794393911105f6092c8c587a104ce46845db833b0022276c3c48af4802316c40088b58802f297452f80db0baa002c010821d003e29b401d8cb110ee4b6c52280b714ce291c19d8a59044a066c8f6828b00ad0056216800d003e17540b086e9002e17ac41b882d10721cbc8c587a50016468426794e3176e005494882790d4a00c419d814d14b202dc0cd822500ae47b200bc03b1dfa12c200ac199043a00bc502400d801a1acc00d86f7004600342df801700520f6c0128695002a23742138419248204b427d8127104900a62e28017001a109c01482a90046490461f80910dee04b401586cf007e108401e81fb040e1b1413984fd05ee010c24685190d2a043499991b500c1010e00b800f11b500fe2e28017001a109c01482a9057e008c92080910dee0e942fe803f091a003c412403f80461bdc2e28017084e00a415485fd046900f62e2800d00520afc37b821304b2092c0068017012204b402484270812490461f85a7007e0584376823b05460182015c00d2a8d00a6006824680470034375401792ae0036150800d04be005ca46867f0cfa008c15c89968047005c37b800d01921c4427d847f0cba008c03c8423291a09a414f854f080e01ac1074023a91a128c32e867f0d22109c14f840904de09a41468d950e0a1ec4034864902aa0d1489e80231ad2005412890a107b60fcc7a08096802f003437b8029002e108c01584fb0ae21aac341810e80570034014801700f21bdc27e81f9062a108c8e693fb05f20b540128e951bf9005e014800d01921bdc0968427062a067c015848d09fa07e4246829f007a3a7c89e91cd27f6005c16a8f4a807b123452f823f1652288404080b280571bdc0158b65114a13ec43082eb083a4bc2014c6f724ba003435587110052109c03c8dfd11e20d6c056816c80531bdc02586ab094604b49fd91cd24ba00345c880c905f60cec211829f0052010c0aa932508460d1438881810dee04b4102816d083200f44ee81b902c2002c25d83f30dda492c13d404395362ca400582ab00cd) (q (ReplayFast.packedGroup 6 0x2962003c00f0002001c0b080130a9a108c00880090006005419f801709c6270c58540178002270c5844015801e0004001800500121bc404084230031004e00480050de2000c00980170102005400ccb47176e1e8c39780ea802b005c0a98013002200240038161000600140008343153a031c27181dd0416005200bc001000e058464c8013001200140018001001a29840a68b468027006c0074011801e0004006801108462d3a008c003000a001c0b08009001e0004006801d14da004404086f1043a03745a384e315a603045ac839728f604ba008c00100060034211854d169e138c5ac400f8002001c0b08005001a003c00e801115a9003e0038161000a000400680030026003c0018ac703922a32009c005000e0584000802f0026004600180110001004e000800702c208940178009000a1bc4001821d14a62b1c09d80f916ae0cec19f82fb157e0b245608631281e005a004c00702c2000c0028001001a0064004801b16550026000800d000a1bc4001821d0ba6037400485ed106e20e439787a501e62edc05b833b039626aa004c00914ba24d449c8001001a2cdc0038161000a1bc40018013176e26ac5b489c30033003c562401381ba174c378821d06b21e8c3cd87a10e5e1f64419886308264bcc03b85550b5a16a494a85830cda205c1cd87810c420e82004c001000e32640b040078006001410e8001001a001c0048013126a2cac2e980dd0032054c0178a99135648fc0e492170fe209fc3d180bb01721cbc3cc87d910c648ec209938f0e2a450c02d84c500bd0066001800700262cac06e80050ba624d449c80090c7e1bc410e83591b42297442788570776057490884a50f3e1e8c3cd807d00ee15e42ba85a90fce1f6491d809b008e324c3da85210146203a009c0070c7e000c0028001001a3bcc0098a61018e2d1c74582fb236a0cec0a68a5914c63cfc0a782252882389425a88a2802700240038005000200bc00980030002003400c80c7168e0bfc097401995ee1e0c54e4013800200bc0028009000615f4003821d002600547458a9d06863ab4564401580062d144298a9e8013001c31f8003000a00040068b37169e3bcc0638e8b14da336c0098b58800f18fc0018005000200340038b371de615f4536802f154e002410480e908462d0a004c001001a001c0028003166e15f410e8ead15a9001e00286f1000600245db879f0f42210441980070afa52fc360863f28ce192a003c00500060004003802f153207242118b28800f29740e38a5d126a24e400286f1000600245db87a110661e6c3c6918b0f461cbc00a8b050ce62b142ea81cf263a12dc3fa924b0eea212c1e385790b5201dc0038326802b2974002800300120c5c56286f1176e1e84419879b23161e8c397931d096e1fd492580732341002631f8003000a0874000800d0686002454c8b69005e270c6d084b11c422b12004c3430c7e000c002821d00020034779857d001200bc10485d5039e54641dd883100ea0bec420920d153e184431340098686000c0028001001a291c52c89c3002a294a002cb33001205840028a691de6000a002c009166600040068b6b005e2a8c00c830d045a004c5aa800500362d2c1d5839928ce135c8584005828600040178aa3044e2ccc0018b3f000a0194072401b88460002009c30d044e12048a8920d16f225d400982cd011e06ac46c4019800200345b5802f154605843c18afc8013000464c8001001a2dac0048aa30686000c5998a6901021b9c10e850315a100260018b3314d20204000800d16d61b9c112800905f644943188ad1281e1fd488887a1176e0cec03682c9002f08c418589d700324812004cb33000229a40018081001a2dac373805c800700040058009043228ac0068a2f000628842d88017141a252c0944017945600040068a2f000628842d8800b0012086411284d302760cec19f8a151436175455e8a1f106e0e143e883f5016e4222001c01700060004005800d145e0cfc4e18a1a800728ac00080030846288c2e98a1f0a9a28941cc8009026e0f7c0058219001a28bc371836d0f3e1e8c3cd87e70fb21e34293846508c24c1420781ef13861af4218877d0652286a00bc3df0002002c004821902a628ac0068a2f0dc628344a5836d0f461d0c484812b09ae029414b81bb0266064c43e82991d690026000800319322812001c00302c2002c0cc8001001a252c5158a1f0afa3ab450a4003800200bca668a0500160584515890f0ca2287a000c003002e007c000800b044213d440587a50012006c0b08a15238e213c19d82fb194e020c065809c8037006c00b8a148037002405e80030002007c005822109ea202c3d28017008a471c427833b05f62b5419f8ac10576294c17e8abf0c6208c4a07830b00364ba46f8867a80370cec31882fb0462503c18581a30d160a2c14289d7003218a417b80ff04c2086c02a838b0859002600480171519000e00084c9002e00245468001003e002c0228e2d12ca28bc25980d110320cec00183bf07a2048c5a740178002005c26384c90012007c005801b01b608842ea82e50646269c5e580270ffe00cc297918b1e76468200dca0d145e54345104017803e17540048001001608849ed91db278a13d417d833b0ae61ffc8c58021141a005c157827900460244517833f0036286a011c0010016) (ReplayFast.packedGroup 0 0xb0006000400680050012003c009802f0846001c5308b471386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31845 : (runProg 6 (evenMask 217) (s31845,get4 s31845 0) p31845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h44 h84 h86 h88 h90 h100 h104 h106 h110 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7644,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4732,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1963 104),Z6022,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2953 113),Z6845,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z159,(R Z3980 u72 72),(R Z7755 u110 110),Z159⟩,⟨(R Z1046 u22 22),(R Z5011 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2275,(R Z6214 u44 44),Z2275,Z2275⟩,⟨(R u127 Z3153 127),Z6999,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4180 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,(R (R Z5520 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u49 Z2511 49),(R Z6518 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R Z7144 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z611,Z4480,Z611,Z611⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5660 u96 96) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u20 20),(R (R Z6698 u110 110) u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3559,Z7354,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3810,(R Z7674 u110 110),(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4817 u26 26) u72 72) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,Z6070,Z2029,Z2029⟩,⟨(R u63 Z3030 63),(R (R Z6874 u44 44) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4034 u72 72),(R Z7783 u110 110),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5111 u26 26) u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2319,(R Z6274 u44 44),Z2319,Z2319⟩,⟨Z3197,(R (R Z7030 u44 44) u122 122),Z3197,Z3197⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4370 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1464,(R (R (R Z5538 u26 26) u90 90) u96 96),Z1464,Z1464⟩,⟨(R u113 Z2533 113),Z6559,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z7177,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z646 79),(R Z4538 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1789,(R Z5749 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2739 113),(R Z6727 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,Z7444,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7695,(R u1 Z43 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4857 u72 72) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2131 u106 106),Z6110,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3080,Z6905,Z3080,Z3080⟩⟩,⟨⟨(R Z270 u22 22),(R Z4080 u96 96),(R Z7809 u44 44),(R Z270 u22 22)⟩,⟨(R Z1259 u26 26),(R (R (R Z5419 u26 26) u87 87) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2356,Z6402,Z2356,Z2356⟩,⟨(R u63 Z3241 63),Z7079,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4398 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R (R Z5557 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z6606,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,Z7251,Z3455,Z3455⟩⟩,⟨⟨Z690,Z4606,Z690,Z690⟩,⟨Z1873,Z5803,Z1873,Z1873⟩,⟨(R u86 Z2789 86),Z6755,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3656,(R Z7574 u110 110),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R Z7728 u110 110),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4971 u26 26) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2211 u44 44),Z6158,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3119 u122 122),(R Z6978 u110 110),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z317 15),Z4140,(R (R Z7843 u44 44) u110 110),(R u15 Z317 15)⟩,⟨Z1355,(R (R Z5460 u87 87) u96 96),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6454,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7119,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4420 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5580 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6666,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,(R Z7284 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R Z722 u110 110),Z4688,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1929,Z5962,Z1929,Z1929⟩,⟨Z2860,(R Z6824 u44 44),Z2860,Z2860⟩,⟨Z3710,Z7620,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7649,(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R (R Z4740 u72 72) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R Z2961 u122 122),Z6850,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z166 u20 20),(R Z3998 u72 72),(R Z7760 u44 44),(R Z166 u20 20)⟩,⟨(R Z1075 u87 87),(R Z5033 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6226,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u127 Z3164 127),(R Z7011 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4314 u26 26) u87 87) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1419 u20 20),(R (R Z5524 u26 26) u90 90),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2519 49),(R Z6530 u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3324,(R Z7158 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z615,Z4494,Z615,Z615⟩,⟨Z1735,(R (R Z5708 u96 96) u100 100),Z1735,Z1735⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6705 u122 122),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3582,(R Z7396 u122 122),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3817,(R Z7680 u44 44),(R u65 Z30 65)⟩,⟨Z811,(R (R (R Z4822 u26 26) u72 72) u90 90),Z811,Z811⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z6082 u44 44),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u63 Z3037 63),(R Z6878 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4046 u72 72),(R Z7788 u44 44),(R u65 Z227 65)⟩,⟨Z1141,(R Z5128 u100 100),Z1141,Z1141⟩,⟨(R Z2342 u110 110),(R Z6290 u122 122),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3203,Z7034,Z3203,Z3203⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4375 u26 26) u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1471,(R (R (R Z5542 u26 26) u90 90) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z6567 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,Z7221,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z657 79),(R Z4550 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1810,(R Z5753 u100 100),Z1810,Z1810⟩,⟨Z2755,Z6736,Z2755,Z2755⟩,⟨Z3632,Z7450,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,Z7702,(R u65 Z65 65)⟩,⟨(R u86 (R u84 Z903 84) 86),Z4908,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u42 Z2141 42),Z6130,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3089,Z6914,Z3089,Z3089⟩⟩,⟨⟨(R u86 Z281 86),Z4090,(R (R Z7814 u110 110) u122 122),(R u86 Z281 86)⟩,⟨Z1277,(R (R (R Z5423 u26 26) u87 87) u90 90),Z1277,Z1277⟩,⟨(R u42 Z2360 42),Z6414,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3249 127),(R Z7106 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4406 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5562 u26 26) u90 90),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2573 113),(R Z6614 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3463,(R Z7256 u122 122),Z3463,Z3463⟩⟩,⟨⟨Z695,Z4616,Z695,Z695⟩,⟨Z1893,Z5824,Z1893,Z1893⟩,⟨(R u86 Z2799 86),Z6768,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3665,Z7585,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3898,Z7735,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2218,(R Z6166 u122 122),Z2218,Z2218⟩,⟨(R Z3123 u122 122),Z6982,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4150 u100 100),(R Z7849 u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨Z1364,(R (R Z5468 u87 87) u100 100),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6473 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7126,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z599,(R Z4432 u100 100),Z599,Z599⟩,⟨(R Z1628 u24 24),(R (R (R Z5584 u26 26) u90 90) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),(R (R Z6674 u44 44) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R Z7291 u122 122),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z728 15),(R Z4700 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,Z5982,Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6828 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3721,(R Z7627 u110 110),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R Z7656 u110 110),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R Z4758 u72 72) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),Z6038,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u42 Z2977 42),(R Z6855 u122 122),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4006 u72 72) u96 96),(R Z7764 u110 110),(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5092 u87 87) u100 100),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6242,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3177,(R Z7015 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),(R Z4324 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1430,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1430,Z1430⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,(R Z7162 u122 122),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z619 15),(R Z4502 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1761 u100 100),(R (R Z5715 u96 96) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6711 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,Z7423,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R (R Z7684 u110 110) u122 122),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4838 u72 72) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2084 42),Z6090,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3051 127),(R Z6883 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4066 u26 26) u90 90),(R (R Z7793 u110 110) u122 122),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R Z5144 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2347,Z6310,Z2347,Z2347⟩,⟨(R Z3227 u110 110),Z7042,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R (R Z4379 u26 26) u90 90) u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1494,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R Z6582 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,Z7228,Z3399,Z3399⟩⟩,⟨⟨Z669,(R Z4572 u100 100),Z669,Z669⟩,⟨(R Z1815 u100 100),(R Z5759 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,Z6742,Z2767,Z2767⟩,⟨Z3641,(R Z7467 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7711 u122 122),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z4916,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u42 Z2145 42),Z6138,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3096 u44 44),Z6959,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u86 Z293 86),Z4104,(R Z7834 u44 44),(R u86 Z293 86)⟩,⟨(R Z1286 u90 90),(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2364,(R Z6434 u110 110),Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z7110,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z562,(R (R (R Z4412 u26 26) u90 90) u120 120),Z562,Z562⟩,⟨Z1536,(R (R Z5572 u26 26) u90 90),Z1536,Z1536⟩,⟨Z2594,Z6622,Z2594,Z2594⟩,⟨Z3488,Z7262,Z3488,Z3488⟩⟩,⟨⟨Z703,Z4634,Z703,Z703⟩,⟨Z1899,Z5887,Z1899,Z1899⟩,⟨(R u63 Z2811 63),Z6784,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3677,(R Z7593 u110 110),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3938,Z7739,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4981 u100 100),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2229,Z6186,Z2229,Z2229⟩,⟨(R u63 Z3127 63),Z6990,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4158,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1388,(R (R (R Z5510 u26 26) u90 90) u96 96),Z1388,Z1388⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6479 u110 110),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3273 63),(R Z7132 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z603,Z4452,Z603,Z603⟩,⟨Z1659,(R Z5603 u96 96),Z1659,Z1659⟩,⟨Z2645,(R Z6683 u44 44),Z2645,Z2645⟩,⟨Z3525,Z7333,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z735 15),(R Z4712 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,Z5994,Z1943,Z1943⟩,⟨Z2912,(R Z6834 u44 44),Z2912,Z2912⟩,⟨Z3735,(R Z7632 u122 122),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R Z7663 u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2007 104),Z6058,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3019 63),(R Z6870 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4018 u72 72),(R Z7768 u122 122),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2304,Z6254,Z2304,Z2304⟩,⟨Z3192,(R Z7026 u122 122),Z3192,Z3192⟩⟩,⟨⟨Z459,(R Z4352 u87 87),Z459,Z459⟩,⟨Z1452,(R (R (R Z5533 u26 26) u90 90) u96 96),Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R Z6551 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,(R Z7168 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z630 15),(R Z4518 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1770,(R Z5723 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2731 113),Z6720,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R Z7430 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,Z7689,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4850 u72 72) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2099,(R Z6099 u122 122),Z2099,Z2099⟩,⟨(R u127 Z3062 127),Z6891,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z249,Z4076,(R Z7804 u110 110),Z249⟩,⟨Z1248,(R Z5156 u100 100),Z1248,Z1248⟩,⟨Z2352,Z6338,Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R Z7067 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4383 u26 26) u90 90) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,(R (R Z5553 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6594,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z7243 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z682,(R Z4588 u100 100),Z682,Z682⟩,⟨Z1834,(R Z5767 u100 100),Z1834,Z1834⟩,⟨(R Z2778 u22 22),(R Z6747 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3649,(R Z7487 u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7724 u44 44),(R u1 Z91 1)⟩,⟨(R u84 Z952 84),(R (R Z4967 u26 26) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u42 Z2155 42),(R Z6150 u44 44),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3114,Z6972,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z305 15),Z4120,(R (R Z7839 u110 110) u122 122),(R u15 Z305 15)⟩,⟨Z1345,(R (R Z5443 u87 87) u96 96),Z1345,Z1345⟩,⟨Z2368,(R Z6446 u122 122),Z2368,Z2368⟩,⟨(R u127 Z3260 127),Z7115,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z579,(R (R Z4416 u26 26) u90 90),Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5576 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6654 u44 44),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R Z7279 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z718,Z4676,Z718,Z718⟩,⟨Z1920,Z5954,Z1920,Z1920⟩,⟨(R u63 Z2826 63),(R Z6817 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,(R Z7604 u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z148,Z3959,Z7745,Z148⟩,⟨Z1023,(R Z5004 u96 96),Z1023,Z1023⟩,⟨Z2238,Z6198,Z2238,Z2238⟩,⟨(R u63 Z3139 63),Z6995,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z406,Z4172,Z406,Z406⟩,⟨Z1393,(R (R Z5515 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u104 Z2497 104),Z6494,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3296 127),Z7139,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z607,Z4468,Z607,Z607⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5622 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,(R Z6691 u110 110),Z2658,Z2658⟩,⟨Z3542,Z7343,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1953 104),(R Z6010 u44 44),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2927 49),(R Z6838 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3742,(R Z7639 u110 110),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z7646,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4733 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1966 104),Z6023,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2955 113),Z6846,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z3992 u72 72) u87 87),Z7756,(R Z162 u20 20)⟩,⟨(R Z1048 u22 22),(R Z5012 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2278,(R Z6218 u110 110),Z2278,Z2278⟩,⟨(R u127 Z3154 127),(R Z7000 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4184,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1413,(R (R (R Z5521 u26 26) u90 90) u96 96),Z1413,Z1413⟩,⟨(R u49 Z2514 49),(R Z6519 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z7146,Z3320,Z3320⟩⟩,⟨⟨Z612,Z4482,Z612,Z612⟩,⟨Z1712,(R Z5661 u96 96),Z1712,Z1712⟩,⟨(R Z2671 u20 20),(R (R Z6699 u110 110) u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3561,(R Z7357 u44 44),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3811,(R Z7677 u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4818 u26 26) u72 72) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2058 104),Z6071,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3031 63),(R Z6875 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4038 u72 72) u120 120),Z7784,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2338,(R Z6278 u110 110),Z2338,Z2338⟩,⟨Z3198,(R Z7031 u110 110),Z3198,Z3198⟩⟩,⟨⟨Z486,(R (R Z4371 u26 26) u90 90),Z486,Z486⟩,⟨Z1465,(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z6562,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z7191,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4542 u96 96) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1791,(R (R Z5750 u96 96) u120 120),Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6728,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,Z7445,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7696 u122 122),(R u1 Z45 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4859 u72 72) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2133 u106 106),Z6118,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3082,Z6907,Z3082,Z3082⟩⟩,⟨⟨(R Z271 u22 22),(R Z4084 u100 100),(R Z7810 u44 44),(R Z271 u22 22)⟩,⟨(R Z1260 u26 26),(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2357,Z6406,Z2357,Z2357⟩,⟨(R u63 Z3244 63),(R Z7081 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4400 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1516,(R (R Z5558 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2568 113),Z6607,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,(R Z7252 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z691,Z4608,Z691,Z691⟩,⟨Z1885,Z5806,Z1885,Z1885⟩,⟨Z2796,(R Z6759 u44 44),Z2796,Z2796⟩,⟨Z3660,Z7576,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R (R Z7729 u110 110) u122 122),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4973 u26 26) u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2212 u44 44),Z6159,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3120 u122 122),Z6979,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R (R Z7844 u44 44) u110 110),(R u15 Z320 15)⟩,⟨Z1356,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6458,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7120,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z593,Z4424,Z593,Z593⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5581 u26 26) u90 90) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z6667,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,(R (R Z7286 u44 44) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R Z723 u110 110),Z4692,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1930,Z5966,Z1930,Z1930⟩,⟨Z2870,(R Z6825 u110 110),Z2870,Z2870⟩,⟨Z3716,(R Z7622 u122 122),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,Z7650,(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R Z4747 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1989,Z6031,Z1989,Z1989⟩,⟨Z2966,(R Z6851 u44 44),Z2966,Z2966⟩⟩,⟨⟨(R Z167 u20 20),(R Z4000 u72 72),(R Z7761 u44 44),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5051 u120 120),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2291 u106 106),(R Z6230 u122 122),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3165 127),(R Z7012 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4315 u26 26) u87 87) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5526 u26 26) u90 90),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2521 49),(R Z6531 u122 122),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3325,(R Z7159 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z616,Z4496,Z616,Z616⟩,⟨Z1757,(R (R Z5709 u96 96) u100 100),Z1757,Z1757⟩,⟨Z2700,(R Z6706 u122 122),Z2700,Z2700⟩,⟨Z3585,Z7411,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R (R Z7681 u44 44) u122 122),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R Z6083 u44 44),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨(R u127 Z3045 127),(R (R Z6880 u110 110) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4048 u72 72),(R Z7789 u44 44),(R u65 Z232 65)⟩,⟨Z1142,Z5136,Z1142,Z1142⟩,⟨(R Z2343 u110 110),(R Z6291 u122 122),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R (R Z3224 u110 110) u122 122),(R Z7035 u122 122),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4376 u26 26) u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1479,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z6570,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R Z7223 u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z658 79),(R Z4556 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1812 u100 100),(R Z5755 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2756,Z6737,Z2756,Z2756⟩,⟨Z3633,Z7458,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7704 u122 122),(R u65 Z66 65)⟩,⟨Z917,(R Z4910 u96 96),Z917,Z917⟩,⟨(R u42 Z2142 42),Z6131,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3092 u44 44),Z6921,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z282,Z4092,(R Z7816 u122 122),Z282⟩,⟨(R Z1282 u90 90),(R (R (R Z5425 u26 26) u87 87) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2361 42),Z6418,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3250 127),Z7107,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4408 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5563 u26 26) u90 90) u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2574 113),(R Z6615 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3464,Z7259,Z3464,Z3464⟩⟩,⟨⟨Z696,Z4620,Z696,Z696⟩,⟨Z1894,(R Z5869 u120 120),Z1894,Z1894⟩,⟨(R Z2800 u120 120),Z6781,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3666,Z7586,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R Z7736 u44 44),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4977 u26 26) u90 90),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2219,Z6170,Z2219,Z2219⟩,⟨Z3124,Z6984,Z3124,Z3124⟩⟩,⟨⟨Z354,(R Z4152 u100 100),(R (R Z7850 u110 110) u122 122),Z354⟩,⟨Z1370,(R (R Z5471 u87 87) u100 100),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6474 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7127 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z600,Z4434,Z600,Z600⟩,⟨Z1629,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2634 113),(R (R Z6675 u44 44) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R Z7292 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z730 15),Z4704,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,Z5986,Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),Z6829,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3722,(R (R Z7629 u110 110) u122 122),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,Z7657,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4764 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),Z6042,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u42 Z2979 42),(R Z6858 u44 44),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z194,(R (R Z4012 u72 72) u100 100),(R (R Z7765 u110 110) u122 122),Z194⟩,⟨(R u86 Z1108 86),(R (R Z5102 u26 26) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2295,Z6246,Z2295,Z2295⟩,⟨Z3182,(R Z7022 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4332 u87 87) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1440 84),(R (R Z5530 u26 26) u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3341,(R (R Z7163 u44 44) u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z620 15),(R Z4504 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5716 u96 96) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2718 49),Z6713,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3598,Z7424,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R Z7686 u122 122),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4839 u72 72) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u42 Z2087 42),Z6094,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3056 127),Z6884,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4067 u26 26) u90 90),Z7794,(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R Z5146 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2349 42),Z6311,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R Z3228 u110 110) u122 122),Z7047,(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨Z512,(R (R (R Z4380 u26 26) u90 90) u96 96),Z512,Z512⟩,⟨Z1495,(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z6586 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z7233 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z671,(R Z4576 u100 100),Z671,Z671⟩,⟨Z1821,(R Z5763 u100 100),Z1821,Z1821⟩,⟨Z2774,(R Z6743 u44 44),Z2774,Z2774⟩,⟨Z3642,(R (R Z7479 u44 44) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7719 u110 110),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4952 u26 26) u87 87) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2146 42),Z6139,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3097 u44 44),Z6960,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z295 u72 72),Z4108,(R (R Z7836 u44 44) u122 122),(R Z295 u72 72)⟩,⟨Z1287,(R (R (R Z5429 u26 26) u87 87) u90 90),Z1287,Z1287⟩,⟨(R u42 Z2365 42),Z6438,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3256 127),Z7112,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,(R (R Z4413 u26 26) u90 90),Z565,Z565⟩,⟨(R u86 Z1546 86),(R (R Z5573 u26 26) u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2596 49),Z6623,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,(R Z7264 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z708,(R Z4640 u120 120),Z708,Z708⟩,⟨Z1901,Z5891,Z1901,Z1901⟩,⟨(R u63 Z2814 63),Z6790,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,(R Z7596 u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,Z3939,(R Z7740 u122 122),Z139⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4991 u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2230,Z6190,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z6991 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4160,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1389,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1389,Z1389⟩,⟨(R Z2477 u44 44),Z6482,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3274 63),(R Z7133 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z604,Z4456,Z604,Z604⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5608 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R (R Z6686 u44 44) u122 122),Z2647,Z2647⟩,⟨Z3536,(R Z7338 u44 44),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z739 15),Z4714,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1944,Z5998,Z1944,Z1944⟩,⟨(R u49 Z2914 49),(R Z6835 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3737,Z7633,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,Z7665,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2009 104),Z6062,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3023 63),Z6871,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4020 u72 72),Z7770,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z5106 u26 26) u90 90),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2312,Z6255,Z2312,Z2312⟩,⟨Z3194,(R (R Z7027 u44 44) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u42 Z463 42),(R Z4356 u87 87),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1454,(R (R (R Z5534 u26 26) u90 90) u96 96),Z1454,Z1454⟩,⟨(R u113 Z2530 113),(R Z6554 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R (R Z7169 u110 110) u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z631 15),(R Z4520 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1786,(R (R Z5740 u96 96) u120 120),Z1786,Z1786⟩,⟨(R u113 Z2732 113),Z6721,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,(R Z7433 u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R Z7692 u44 44),(R u1 Z40 1)⟩,⟨Z864,(R (R Z4851 u72 72) u96 96),Z864,Z864⟩,⟨Z2109,Z6102,Z2109,Z2109⟩,⟨(R u127 Z3063 127),Z6895,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z258,(R Z4077 u96 96),Z7806,Z258⟩,⟨Z1254,Z5186,Z1254,Z1254⟩,⟨(R u42 Z2353 42),Z6342,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3235 63),Z7069,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1500,(R (R Z5554 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2548 49),Z6595,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3436,(R Z7244 u110 110),Z3436,Z3436⟩⟩,⟨⟨Z683,Z4592,Z683,Z683⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5785 u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2779 u22 22),Z6752,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3651,Z7567,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z7725 u44 44),(R u1 Z92 1)⟩,⟨(R Z969 u87 87),(R (R (R Z4968 u26 26) u90 90) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u42 Z2156 42),(R Z6151 u44 44),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3116,Z6973,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z308 15),(R Z4132 u87 87),Z7840,(R u15 Z308 15)⟩,⟨Z1349,(R (R (R Z5454 u87 87) u96 96) u100 100),Z1349,Z1349⟩,⟨Z2372,(R Z6447 u122 122),Z2372,Z2372⟩,⟨(R u127 Z3261 127),Z7116,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4417 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5577 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6658 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3496,Z7281,Z3496,Z3496⟩⟩,⟨⟨(R Z719 u110 110),Z4678,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1922,Z5955,Z1922,Z1922⟩,⟨(R u127 Z2846 127),Z6819,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,Z7606,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z150,Z3966,Z7746,Z150⟩,⟨Z1037,(R Z5006 u96 96),Z1037,Z1037⟩,⟨Z2240,Z6202,Z2240,Z2240⟩,⟨(R u63 Z3140 63),(R Z6996 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4174,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R (R Z5517 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u104 Z2498 104),Z6502,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7141 u110 110),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z608,(R Z4470 u96 96),Z608,Z608⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5653 u96 96) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2659,(R Z6694 u110 110),Z2659,Z2659⟩,⟨Z3543,Z7344,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z744 79),(R Z4724 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1954 104),(R Z6014 u110 110),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2930 49),Z6842,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3746,Z7641,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R Z7647 u44 44),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4737 u26 26) u72 72) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1969,(R Z6026 u122 122),Z1969,Z1969⟩,⟨(R u113 Z2956 113),(R Z6847 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7758 u122 122),(R Z164 u20 20)⟩,⟨(R u86 Z1057 86),(R Z5015 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2287,(R Z6219 u110 110),Z2287,Z2287⟩,⟨(R u127 Z3162 127),Z7006,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4188,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5522 u26 26) u90 90) u100 100),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),Z6522,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,(R Z7148 u110 110),Z3321,Z3321⟩⟩,⟨⟨Z613,Z4484,Z613,Z613⟩,⟨(R u42 Z1723 42),(R Z5671 u100 100),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u84 Z2682 84),Z6702,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3575,(R Z7358 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R (R Z7678 u44 44) u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z6078,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u63 Z3035 63),(R Z6876 u44 44),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4040 u72 72) u120 120),Z7785,(R u65 Z225 65)⟩,⟨(R u86 Z1119 86),(R (R Z5113 u26 26) u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2339,Z6282,Z2339,Z2339⟩,⟨Z3200,(R Z7032 u110 110),Z3200,Z3200⟩⟩,⟨⟨Z496,(R (R Z4372 u26 26) u90 90),Z496,Z496⟩,⟨Z1467,(R (R (R Z5540 u26 26) u90 90) u96 96),Z1467,Z1467⟩,⟨(R u113 Z2535 113),Z6563,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7215,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z648 79),(R Z4546 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,(R (R Z5751 u96 96) u120 120),Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z6730 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7448 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R Z7700 u44 44),(R u65 Z62 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4866 u72 72) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2134 u106 106),Z6122,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3084,Z6909,Z3084,Z3084⟩⟩,⟨⟨(R Z272 u22 22),Z4086,(R Z7812 u110 110),(R Z272 u22 22)⟩,⟨Z1273,(R (R (R (R Z5421 u26 26) u87 87) u90 90) u100 100),Z1273,Z1273⟩,⟨Z2358,Z6407,Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z7095,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4402 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5560 u26 26) u90 90),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2570 113),(R Z6610 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3458,(R Z7253 u110 110),Z3458,Z3458⟩⟩,⟨⟨Z692,(R Z4610 u120 120),Z692,Z692⟩,⟨Z1886,Z5810,Z1886,Z1886⟩,⟨(R u86 Z2797 86),Z6761,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3661,Z7578,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7731 u122 122),(R u65 Z117 65)⟩,⟨(R u84 Z1004 84),(R (R Z4974 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2214 u44 44),Z6162,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3121 u122 122),Z6980,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4144,(R (R (R Z7845 u44 44) u110 110) u122 122),(R u79 Z341 79)⟩,⟨Z1357,(R (R Z5464 u87 87) u100 100),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6462,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7124 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z594,(R Z4426 u96 96),Z594,Z594⟩,⟨Z1619,(R (R Z5582 u26 26) u90 90),Z1619,Z1619⟩,⟨(R u113 Z2624 113),(R Z6670 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,(R (R Z7289 u110 110) u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z726 15),Z4696,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1931,Z5970,Z1931,Z1931⟩,⟨(R Z2880 u40 40),Z6826,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3718,(R (R Z7623 u44 44) u110 110),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R Z7651 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1990,Z6034,Z1990,Z1990⟩,⟨(R u42 Z2968 42),(R Z6852 u110 110),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4002 u72 72),(R (R Z7762 u44 44) u122 122),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5088 u26 26) u87 87) u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6231 u122 122),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3166 127),Z7013,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4316 u26 26) u87 87) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1428 84),(R (R Z5527 u26 26) u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2522 49),Z6534,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,Z7160,Z3326,Z3326⟩⟩,⟨⟨Z617,Z4498,Z617,Z617⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5713 u96 96) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2705 49),(R Z6707 u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3589,Z7412,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R Z7682 u110 110),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R Z6086 u110 110),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨(R u127 Z3049 127),Z6881,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4052,(R (R Z7790 u44 44) u122 122),(R u65 Z233 65)⟩,⟨(R Z1150 u24 24),(R (R Z5138 u96 96) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2344 u110 110),Z6298,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3225 u122 122),(R Z7036 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z4377 u26 26) u90 90) u96 96),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1480,(R (R (R Z5545 u26 26) u90 90) u100 100),Z1480,Z1480⟩,⟨Z2541,Z6571,Z2541,Z2541⟩,⟨Z3395,(R Z7226 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),(R Z4560 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1813 u100 100),(R Z5757 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2764,Z6738,Z2764,Z2764⟩,⟨Z3635,Z7462,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7708 u110 110),(R u65 Z68 65)⟩,⟨Z934,(R Z4911 u100 100),Z934,Z934⟩,⟨(R u42 Z2143 42),Z6134,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3094 u44 44),Z6922,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u86 Z290 86),Z4098,(R Z7817 u122 122),(R u86 Z290 86)⟩,⟨(R Z1283 u90 90),(R (R (R Z5426 u26 26) u87 87) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2362,Z6426,Z2362,Z2362⟩,⟨(R u127 Z3252 127),Z7108,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1534 86),(R (R Z5564 u26 26) u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2577 113),Z6618,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3465,(R Z7260 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z697,Z4628,Z697,Z697⟩,⟨Z1896,(R Z5872 u120 120),Z1896,Z1896⟩,⟨Z2806,Z6782,Z2806,Z2806⟩,⟨Z3668,(R Z7587 u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3931 u96 96),(R Z7737 u110 110),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z4978 u26 26) u90 90),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2223,Z6174,Z2223,Z2223⟩,⟨(R u63 Z3125 63),(R Z6988 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z364,Z4154,(R (R Z7851 u110 110) u122 122),Z364⟩,⟨Z1381,(R (R Z5472 u87 87) u100 100),Z1381,Z1381⟩,⟨Z2454,(R Z6477 u110 110),Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z7128,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z601,Z4436,Z601,Z601⟩,⟨(R Z1630 u24 24),(R (R Z5586 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),(R Z6678 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3522,Z7296,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z731 15),Z4708,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1941,Z5990,Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),Z6830,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3724,Z7630,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R Z7659 u122 122),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R (R (R Z4799 u26 26) u72 72) u87 87) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2004 104),Z6050,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2987 u26 26),Z6860,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4014 u72 72),Z7766,(R u1 Z195 1)⟩,⟨(R u86 Z1111 86),(R (R Z5103 u26 26) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2300,Z6250,Z2300,Z2300⟩,⟨Z3185,(R Z7023 u110 110),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z450 65),(R Z4336 u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5531 u26 26) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z6546,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R Z7166 u44 44) u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z621 15),Z4508,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1763 u106 106),(R Z5719 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2719 49),Z6714,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3601,Z7426,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7687 u122 122),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4845 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2089 42),Z6095,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3057 127),Z6889,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z244,(R (R Z4068 u26 26) u90 90),(R Z7795 u122 122),Z244⟩,⟨Z1155,(R Z5152 u100 100),Z1155,Z1155⟩,⟨Z2350,(R Z6330 u44 44),Z2350,Z2350⟩,⟨(R (R Z3229 u110 110) u122 122),(R Z7049 u110 110),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4381 u26 26) u90 90) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2545 49),(R Z6587 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z7234 u110 110),Z3418,Z3418⟩⟩,⟨⟨Z676,(R (R Z4580 u100 100) u120 120),Z676,Z676⟩,⟨Z1822,(R Z5764 u100 100),Z1822,Z1822⟩,⟨(R Z2776 u22 22),(R Z6744 u110 110),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3644,(R Z7483 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,Z3878,(R Z7722 u122 122),Z87⟩,⟨(R Z941 u20 20),(R (R Z4955 u87 87) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2153 42),Z6146,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3105,(R Z6970 u122 122),Z3105,Z3105⟩⟩,⟨⟨Z300,(R Z4112 u120 120),(R Z7837 u110 110),Z300⟩,⟨Z1341,(R (R (R Z5430 u26 26) u87 87) u90 90),Z1341,Z1341⟩,⟨(R u42 Z2366 42),Z6442,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3257 127),(R Z7113 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,(R (R Z4414 u26 26) u90 90),Z567,Z567⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5574 u26 26) u90 90) u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6626 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,Z7266,Z3491,Z3491⟩⟩,⟨⟨Z709,Z4644,Z709,Z709⟩,⟨Z1906,Z5907,Z1906,Z1906⟩,⟨(R u63 Z2815 63),Z6807,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,Z7599,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z141,Z3950,(R Z7743 u44 44),Z141⟩,⟨(R u84 Z1016 84),(R (R Z5002 u96 96) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2236,Z6194,Z2236,Z2236⟩,⟨(R u63 Z3136 63),Z6992,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4168,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1390,(R (R Z5512 u26 26) u90 90),Z1390,Z1390⟩,⟨(R Z2478 u40 40),Z6486,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3291 127),Z7134,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z605,(R Z4460 u120 120),Z605,Z605⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5611 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,(R (R Z6687 u44 44) u122 122),Z2652,Z2652⟩,⟨Z3538,(R Z7339 u110 110),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z741 15),Z4716,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1950 u40 40),Z5999,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2920 49),Z6836,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,Z7637,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7666 u122 122),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2010 104),Z6063,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3024 63),Z6872,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4028 u72 72),Z7773,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5107 u26 26) u90 90),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2316,Z6263,Z2316,Z2316⟩,⟨Z3195,(R Z7028 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u42 Z466 42),(R Z4364 u87 87),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1455,(R (R (R Z5536 u26 26) u90 90) u96 96),Z1455,Z1455⟩,⟨(R u113 Z2531 113),(R Z6555 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R Z7171 u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z634 15),(R Z4522 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1787,(R Z5742 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2733 113),Z6722,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,Z7436,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7693 u110 110),(R u1 Z41 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4855 u72 72) u96 96),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2125,Z6103,Z2125,Z2125⟩,⟨Z3068,(R Z6897 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z260,(R Z4078 u96 96),(R Z7807 u122 122),Z260⟩,⟨(R Z1256 u26 26),Z5192,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u42 Z2354 42),(R Z6346 u122 122),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3237 63),Z7070,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4386 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R (R Z5555 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R Z6598 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z7248,Z3437,Z3437⟩⟩,⟨⟨Z688,Z4600,Z688,Z688⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5786 u100 100) u120 120),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2787,Z6753,Z2787,Z2787⟩,⟨Z3652,Z7568,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R (R Z7726 u44 44) u122 122),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z4969 u26 26) u90 90) u100 100),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u42 Z2162 42) u44 44),(R Z6154 u110 110),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨Z3117,Z6974,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4134 u26 26) u90 90),(R Z7841 u122 122),(R u15 Z309 15)⟩,⟨Z1350,(R (R Z5456 u87 87) u96 96),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6450,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7117 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4418 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6659 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7282 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R Z720 u110 110),Z4680,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1923,Z5958,Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6820,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R Z7608 u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z152,(R Z3976 u72 72),(R Z7747 u122 122),Z152⟩,⟨Z1038,(R Z5008 u96 96),Z1038,Z1038⟩,⟨Z2241,Z6203,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6997 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1400,Z1400⟩,⟨(R Z2503 u110 110),Z6510,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3317,Z7142,Z3317,Z3317⟩⟩,⟨⟨Z609,(R Z4476 u100 100),Z609,Z609⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5654 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R Z6695 u110 110),Z2664,Z2664⟩,⟨Z3553,Z7345,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),(R Z4726 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1957,(R Z6015 u110 110),Z1957,Z1957⟩,⟨(R u49 Z2932 49),(R Z6843 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3756,(R Z7642 u122 122),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R Z7648 u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z4738 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1975 u110 110),(R Z6027 u122 122),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2958 113),Z6848,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z165 u20 20),(R (R (R Z3996 u26 26) u72 72) u90 90),(R (R Z7759 u44 44) u110 110),(R Z165 u20 20)⟩,⟨(R u86 Z1058 86),(R Z5020 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6222,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3163 127),(R Z7008 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4313 u26 26) u87 87) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5523 u26 26) u90 90),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),Z6526,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,(R Z7151 u122 122),Z3322,Z3322⟩⟩,⟨⟨Z614,Z4492,Z614,Z614⟩,⟨(R u42 Z1729 42),Z5707,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u84 Z2688 84),Z6703,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3581,(R Z7387 u122 122),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3816,(R Z7679 u44 44),(R u65 Z29 65)⟩,⟨(R u79 Z791 79),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),Z6079,(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨(R u63 Z3036 63),(R (R Z6877 u44 44) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4044 u72 72),(R (R Z7787 u44 44) u110 110),(R u65 Z226 65)⟩,⟨(R u86 Z1127 86),(R (R Z5114 u26 26) u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2341,Z6286,Z2341,Z2341⟩,⟨Z3201,(R (R Z7033 u110 110) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4374 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1470,(R (R (R Z5541 u26 26) u90 90) u96 96),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z6566 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,Z7216,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),(R Z4548 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,(R Z5752 u96 96),Z1809,Z1809⟩,⟨Z2753,Z6731,Z2753,Z2753⟩,⟨Z3620,(R Z7449 u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z7701 u110 110),(R u65 Z63 65)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z4907 u26 26) u90 90),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z2135,Z6126,Z2135,Z2135⟩,⟨Z3086,Z6911,Z3086,Z3086⟩⟩,⟨⟨(R Z273 u22 22),Z4088,(R Z7813 u110 110),(R Z273 u22 22)⟩,⟨Z1274,(R (R (R Z5422 u26 26) u87 87) u90 90),Z1274,Z1274⟩,⟨(R u42 Z2359 42),Z6410,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3248 127),(R Z7103 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4404 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5561 u26 26) u90 90),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2571 113),(R Z6611 u44 44),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3460,Z7254,Z3460,Z3460⟩⟩,⟨⟨Z694,(R Z4612 u120 120),Z694,Z694⟩,⟨Z1892,(R Z5814 u120 120),Z1892,Z1892⟩,⟨(R u86 Z2798 86),(R Z6763 u122 122),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3663,Z7579,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3895 u72 72),Z7733,(R u65 Z118 65)⟩,⟨(R u84 Z1006 84),(R (R Z4975 u26 26) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2217,Z6163,Z2217,Z2217⟩,⟨Z3122,(R Z6981 u122 122),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z344 79),(R Z4146 u96 96),(R (R Z7847 u44 44) u122 122),(R u79 Z344 79)⟩,⟨Z1361,(R (R Z5467 u87 87) u100 100),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6470,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7125,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z595,(R Z4428 u96 96),Z595,Z595⟩,⟨(R Z1627 u24 24),(R (R Z5583 u26 26) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6671 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,Z7290,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z727 15),(R Z4698 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1932,Z5978,Z1932,Z1932⟩,⟨(R Z2881 u24 24),Z6827,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3719,(R (R Z7626 u44 44) u122 122),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3767,(R Z7655 u44 44),(R u1 Z16 1)⟩,⟨(R u15 Z759 15),(R (R Z4757 u72 72) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1998 u40 40),Z6035,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u42 Z2971 42),Z6854,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4004 u72 72),(R Z7763 u110 110),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5091 u87 87) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2293 u100 100),Z6234,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3175,Z7014,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),(R Z4320 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1429 84),(R (R Z5528 u26 26) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2524 49),Z6535,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z7161,Z3328,Z3328⟩⟩,⟨⟨Z618,Z4500,Z618,Z618⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5714 u96 96) u100 100) u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2706 49),(R Z6710 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R Z7422 u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R Z7683 u110 110),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R Z6087 u110 110),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z6882 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4064 u87 87),(R Z7791 u110 110),(R u65 Z237 65)⟩,⟨(R Z1151 u24 24),(R Z5142 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2345 u110 110),Z6302,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3226 u110 110) u122 122),Z7041,(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z4378 u26 26) u90 90) u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1490,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6578,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,Z7227,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z660 79),(R Z4568 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1814 u100 100),(R (R Z5758 u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2765,Z6739,Z2765,Z2765⟩,⟨Z3639,(R Z7463 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7710,(R u65 Z69 65)⟩,⟨Z935,Z4915,Z935,Z935⟩,⟨(R u42 Z2144 42),Z6135,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3095 u44 44),(R Z6945 u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z291,Z4100,(R (R Z7833 u44 44) u110 110),Z291⟩,⟨(R Z1285 u90 90),(R (R (R Z5427 u26 26) u87 87) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2363,(R Z6430 u44 44),Z2363,Z2363⟩,⟨(R u127 Z3253 127),Z7109,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4411 u26 26) u90 90) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1535 86),(R (R Z5565 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2593 u122 122),Z6619,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3467,(R Z7261 u110 110),Z3467,Z3467⟩⟩,⟨⟨Z702,Z4632,Z702,Z702⟩,⟨Z1897,Z5883,Z1897,Z1897⟩,⟨(R u63 Z2808 63),Z6783,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3670,(R Z7592 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3934 u100 100),Z7738,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4980 u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2224,Z6182,Z2224,Z2224⟩,⟨(R u63 Z3126 63),Z6989,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4156,(R Z7852 u122 122),(R Z375 u40 40)⟩,⟨Z1382,(R (R Z5509 u26 26) u90 90),Z1382,Z1382⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6478 u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3272 63),Z7131,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z602,Z4440,Z602,Z602⟩,⟨(R Z1631 u24 24),(R (R Z5598 u96 96) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6682 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,Z7321,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z732 15),(R Z4710 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1942,Z5991,Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),Z6831,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3733,(R Z7631 u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R Z7662 u44 44),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2006 104),Z6054,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,(R Z6869 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z199 1),(R Z4016 u72 72),(R Z7767 u122 122),(R u1 Z199 1)⟩,⟨(R u86 Z1112 86),(R (R (R Z5104 u26 26) u90 90) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2303,Z6251,Z2303,Z2303⟩,⟨Z3186,Z7025,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z452 65),(R Z4348 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R (R (R (R Z5532 u26 26) u90 90) u96 96) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6547,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z7167 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z622 15),Z4512,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R (R Z5722 u96 96) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6719,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3602,(R Z7429 u44 44),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,Z7688,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2090 42),(R Z6098 u122 122),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3061 127),Z6890,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z247,Z4072,(R Z7796 u122 122),Z247⟩,⟨Z1247,(R Z5155 u100 100),Z1247,Z1247⟩,⟨Z2351,(R Z6335 u110 110),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R Z7052 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4382 u26 26) u90 90) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R (R (R Z5550 u26 26) u90 90) u100 100),Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z6590,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z7237 u122 122),Z3432,Z3432⟩⟩,⟨⟨Z677,(R Z4584 u100 100),Z677,Z677⟩,⟨Z1828,(R Z5766 u100 100),Z1828,Z1828⟩,⟨(R Z2777 u22 22),Z6745,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3645,(R (R Z7485 u110 110) u122 122),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R (R Z7723 u44 44) u110 110),Z88⟩,⟨(R u84 Z951 84),(R (R Z4966 u26 26) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u42 Z2154 42),Z6147,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3107,Z6971,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z302 15),Z4116,(R Z7838 u110 110),(R u15 Z302 15)⟩,⟨Z1343,(R (R Z5433 u87 87) u100 100),Z1343,Z1343⟩,⟨(R u42 Z2367 42),(R Z6445 u122 122),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3259 127),(R Z7114 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z573,(R (R Z4415 u26 26) u90 90),Z573,Z573⟩,⟨Z1553,(R (R Z5575 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R Z6627 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7268 u110 110),Z3493,Z3493⟩⟩,⟨⟨Z714,Z4648,Z714,Z714⟩,⟨Z1912,Z5915,Z1912,Z1912⟩,⟨(R u63 Z2824 63),(R Z6814 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3684,(R Z7601 u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z146,Z3954,(R Z7744 u110 110),Z146⟩,⟨(R u84 Z1020 84),(R Z5003 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2237,Z6195,Z2237,Z2237⟩,⟨(R u63 Z3137 63),Z6993,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4170,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1392,(R (R Z5513 u26 26) u90 90),Z1392,Z1392⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6490 u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3293 127),(R Z7136 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z606,Z4464,Z606,Z606⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5616 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2653,(R Z6690 u110 110),Z2653,Z2653⟩,⟨Z3540,(R Z7342 u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z742 79),Z4718,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1951 104),Z6006,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2921 49),Z6837,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3741,(R Z7638 u44 44),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7673 u44 44),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2013 104),Z6066,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3025 63),(R Z6873 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4032 u72 72),(R Z7782 u44 44),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5109 u26 26) u90 90),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2318,Z6270,Z2318,Z2318⟩,⟨Z3196,(R Z7029 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u42 Z472 42),(R Z4368 u87 87),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1456,(R (R (R Z5537 u26 26) u90 90) u96 96),Z1456,Z1456⟩,⟨(R u113 Z2532 113),Z6558,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R Z7172 u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z645 79),(R Z4534 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1788,(R (R Z5747 u96 96) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R Z6726 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,Z7441,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,Z7694,(R u1 Z42 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z4856 u72 72) u96 96) u120 120),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2130 u106 106),Z6106,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,(R Z6900 u122 122),Z3071,Z3071⟩⟩,⟨⟨Z262,(R Z4079 u96 96),(R (R Z7808 u44 44) u110 110),Z262⟩,⟨(R Z1257 u26 26),(R (R (R Z5418 u26 26) u87 87) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u42 Z2355 42),(R Z6347 u122 122),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3238 63),(R Z7078 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4390 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1504,(R (R (R Z5556 u26 26) u90 90) u120 120),Z1504,Z1504⟩,⟨(R u49 Z2550 49),(R Z6599 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,Z7249,Z3452,Z3452⟩⟩,⟨⟨Z689,Z4604,Z689,Z689⟩,⟨Z1871,(R (R Z5787 u100 100) u120 120),Z1871,Z1871⟩,⟨(R u86 Z2788 86),Z6754,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3654,(R Z7573 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R Z7727 u110 110),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4970 u26 26) u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2189,(R Z6155 u110 110),Z2189,Z2189⟩,⟨(R Z3118 u122 122),(R Z6977 u44 44),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z314 15),Z4138,(R Z7842 u122 122),(R u15 Z314 15)⟩,⟨Z1351,(R (R Z5458 u87 87) u96 96),Z1351,Z1351⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6451,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z7118,Z3264,Z3264⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4419 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5579 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6662,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R (R Z7283 u44 44) u110 110),Z3500,Z3500⟩⟩,⟨⟨(R Z721 u110 110),(R Z4684 u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1924,Z5959,Z1924,Z1924⟩,⟨(R (R Z2855 u87 87) u120 120),Z6821,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3708,(R Z7611 u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z154,(R Z3978 u72 72),(R Z7754 u44 44),Z154⟩,⟨(R Z1044 u22 22),(R (R Z5009 u96 96) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2274,Z6210,Z2274,Z2274⟩,⟨(R u127 Z3152 127),Z6998,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4178 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1401,(R (R Z5519 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u49 Z2510 49),(R Z6514 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,Z7143,Z3318,Z3318⟩⟩,⟨⟨Z610,Z4478,Z610,Z610⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5659 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u20 20),(R (R Z6697 u110 110) u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3557,Z7351,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z747 79),(R Z4728 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1962 104),Z6018,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2952 113),(R Z6844 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3758,Z7643,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31845 ok31845)
