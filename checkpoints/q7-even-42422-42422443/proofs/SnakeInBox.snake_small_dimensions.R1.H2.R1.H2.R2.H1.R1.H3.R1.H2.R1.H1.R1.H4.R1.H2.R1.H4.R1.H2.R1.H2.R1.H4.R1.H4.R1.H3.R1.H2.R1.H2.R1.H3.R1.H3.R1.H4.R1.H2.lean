import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s20612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 704536) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 1004413778718703654) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 936849882932084792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3547567)) (node (node (lf 756683911430455428) (lf 105564391473216) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 122608834625604) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1892455) (lf 3539321)) (node (node (lf 82209907356971112272592904) (lf 981890279399964736) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9224227823600260169882) (lf 666609715228344332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2023543) (lf 12483584058)) (node (node (lf 12550627475) (lf 860288693293219852) (lf 12550627475) (lf 12550627475)) (node (lf 58829979607051) (lf 936838887815807012) (lf 58829979607051) (lf 58829979607051)) (lf 3318163) (lf 783718703803252752))) (node (node (node (lf 1335435) (lf 92369446502428) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 1044957720505810986) (lf 100616656707719) (lf 100616656707719)) (lf 9224371956382669815962) (lf 3457359)) (node (node (lf 13624500363) (lf 819750797209681966) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 936857586962661446) (lf 133602945163411) (lf 133602945163411)) (lf 15638249640) (lf 10939924496)) (node (node (lf 5570256915) (lf 8322416736) (lf 5570256915) (lf 5570256915)) (node (lf 1581247) (lf 6936804511016068513804) (lf 1581247) (lf 1581247)) (lf 8389615675) (lf 1597564)) (node (node (lf 85837127663781805736280076) (lf 122605479002132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1810573) (lf 936839987327434790) (lf 1810573) (lf 1810573)) (lf 3195157) (lf 102264245534736))) (node (node (node (lf 11074117765) (lf 864776896805077020) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 127556167467056) (lf 128104447385737) (lf 128104447385737)) (lf 778319) (lf 3277149)) (node (node (lf 1155205) (lf 12483035194) (lf 1155205) (lf 1155205)) (node (lf 101717107957911) (lf 1004423677276291154) (lf 101717107957911) (lf 101717107957911)) (lf 62129856913457) (lf 10940022812)) (node (node (lf 10537312403) (lf 1004384089891045384) (lf 10537312403) (lf 10537312403)) (node (lf 1153027620231119008) (lf 990873288056373268) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2105595) (lf 113260637192270)) (node (node (lf 1564833) (lf 105014366699556) (lf 1564833) (lf 1564833)) (node (lf 8781650092016033906830) (lf 891813885987192880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3195173) (lf 864770301345923088))) (node (node (node (lf 11208351879) (lf 95668786823214) (lf 11208351879) (lf 11208351879)) (node (lf 1400997) (lf 1004411580903374904) (lf 1400997) (lf 1400997)) (lf 843843) (lf 3285391)) (node (node (lf 13892968591) (lf 14630518874) (lf 13892968591) (lf 13892968591)) (node (lf 12416630952) (lf 7674584199774221926408) (lf 12416630952) (lf 12416630952)) (lf 16846332147) (lf 119859855032410)) (node (node (lf 31338296188949) (lf 909832137216704520) (lf 31338296188949) (lf 31338296188949)) (node (lf 12027736546106338197510) (lf 90164517273636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8658067553) (lf 819734300642705424)) (node (node (lf 2214797329) (lf 1004417077119418404) (lf 2214797329) (lf 2214797329)) (node (lf 12470512453668770955282) (lf 115454224400432) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3162419) (lf 1376280)))) (node (node (node (node (lf 90119) (lf 983064) (lf 90119) (lf 90119)) (node (lf 1315106069256880132) (lf 1044957720237375526) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51133398278219) (lf 8560226100085774745656) (lf 51133398278219) (lf 51133398278219)) (lf 3293509)) (node (node (lf 5033271307) (lf 113260972867662) (lf 5033271307) (lf 5033271307)) (node (lf 35737416622097) (lf 114362027737156) (lf 35737416622097) (lf 35737416622097)) (lf 7047274535) (lf 3391869)) (node (node (lf 7674566190327676371080) (lf 105561438683200) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 68723570860061) (lf 6936714439023520940044) (lf 68723570860061) (lf 68723570860061)) (lf 16577880247) (lf 13826023502)) (node (node (lf 14698373275) (lf 105012756250636) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691862294538) (lf 8117504231320823922724) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3211529) (lf 927833891879370768))) (node (node (node (lf 2483101701) (lf 102265050841116) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 122607894986800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 68725718605853) (lf 3162451)) (node (node (lf 9887580933094851559428) (lf 95665028513838) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089971177395601554) (lf 1044943978019749958) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 13355992209000575352874) (lf 927820693310300176)) (node (node (lf 12013707411) (lf 14965792816) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 7674692288364302270476) (lf 1581121) (lf 1581121)) (lf 16846315707) (lf 100066497888310)) (node (node (lf 6936696433977169445004) (lf 105013293121556) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 61028331806795) (lf 936842186350526506) (lf 61028331806795) (lf 61028331806795)) (lf 3375385) (lf 119856431841296))) (node (node (node (lf 1006706695) (lf 927827292662120476) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 122607492431922) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 53332555735073) (lf 3440993)) (node (node (lf 5301739535) (lf 12885606464) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 1099000919389798492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13577312605488242360368) (lf 95668787241006)) (node (node (lf 1677910035) (lf 860280996443275272) (lf 1677910035) (lf 1677910035)) (node (lf 614467) (lf 936830091722784788) (lf 614467) (lf 614467)) (lf 2105535) (lf 113260637421646)) (node (node (lf 1564827) (lf 860288694903832612) (lf 1564827) (lf 1564827)) (node (lf 62127843434513) (lf 990893079265738800) (lf 62127843434513) (lf 62127843434513)) (lf 3326245) (lf 981863891120898064))) (node (node (node (lf 7305658333200028598407) (lf 12886278208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684927117) (lf 1004418177973239864) (lf 12684927117) (lf 12684927117)) (lf 106994141370981130044981282) (lf 3482023)) (node (node (lf 26939175854093) (lf 983136) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439015923739) (lf 846751500763267080) (lf 32439015923739) (lf 32439015923739)) (lf 16577880243) (lf 13087604848)) (node (node (lf 10330428896601853558792) (lf 1004418174752014344) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1035941177349128326) (lf 990882084149395492) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8658034753) (lf 79172890460176)) (node (node (lf 6509830161) (lf 1044940127917113380) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970752647314) (lf 936857579513495600) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3424567) (lf 11275075608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105559559241752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1004406082405629994) (lf 30239724199943) (lf 30239724199943)) (node (lf 51133398212635) (lf 936857579513495620) (lf 51133398212635) (lf 51133398212635)) (lf 3260743)) (node (node (lf 5033385995) (lf 102266258800686) (lf 5033385995) (lf 5033385995)) (node (lf 1369129474381430800) (lf 120959097602116) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 16040911015) (lf 3383707)) (node (node (lf 936836693155217544) (lf 113257751511118) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12685107357) (lf 8117306059743079727116) (lf 12685107357) (lf 12685107357)) (lf 66528306077753) (lf 1335392)) (node (node (lf 51129237069837) (lf 1004418175020449804) (lf 51129237069837) (lf 51129237069837)) (node (lf 981897982089117834) (lf 9003001990056021557284) (lf 981897982089117834) (lf 981897982089117834)) (lf 3178765) (lf 95667175669776))) (node (node (node (lf 4630618117) (lf 119857237147676) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 12818350128) (lf 101716168335525) (lf 101716168335525)) (lf 1810651) (lf 3424599)) (node (node (lf 1206980094170578948) (lf 105565330604086) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 1004423676739420234) (lf 31339772796967) (lf 31339772796967)) (lf 7584211023) (lf 107212048302096)) (node (node (lf 7748434236364146507923) (lf 122608834625599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96718788228421268019740704) (lf 8560280119092047478796) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68727329235005) (lf 107215269314624)) (node (node (lf 8117414155484147122316) (lf 1004417076045676564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 61028197556239) (lf 7305757423382114566186) (lf 61028197556239) (lf 61028197556239)) (lf 3522841) (lf 9664692240))) (node (node (node (lf 2617368583) (lf 85769423945756) (lf 2617368583) (lf 2617368583)) (node (lf 10994520702000933650442) (lf 1004423675128807474) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 12987084341976450695200) (lf 3539297)) (node (node (lf 9731956875) (lf 12885917760) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 630578717843881992) (lf 1515577) (lf 1515577)) (lf 1990771) (lf 1597608)) (node (node (lf 3691175955) (lf 860288693024784392) (lf 3691175955) (lf 3691175955)) (node (lf 1728707) (lf 6936723459416915230756) (lf 1728707) (lf 1728707)) (lf 2023663) (lf 13087146080)) (node (node (lf 1564815) (lf 105014366863396) (lf 1564815) (lf 1564815)) (node (lf 1712335) (lf 891816085010481200) (lf 1712335) (lf 1712335)) (lf 3309863) (lf 79172891181072))) (node (node (node (lf 9739988966106397196292) (lf 1376368) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103365502861452) (lf 105015977476156) (lf 103365502861452) (lf 103365502861452)) (lf 1990819) (lf 3195253)) (node (node (lf 18143082815497) (lf 1015928) (lf 18143082815497) (lf 18143082815497)) (node (lf 94905178124558541550600218) (lf 7674674271766769500168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9224480056519836713138) (lf 11677319203)) (node (node (lf 1946378251) (lf 1099000913752653832) (lf 1946378251) (lf 1946378251)) (node (lf 1630345) (lf 6936804524210208047140) (lf 1630345) (lf 1630345)) (lf 2105536) (lf 6862891436130552741904)) (node (node (lf 12953329809) (lf 1004396186532397094) (lf 12953329809) (lf 12953329809)) (node (lf 16443482323) (lf 1044956066809086000) (lf 16443482323) (lf 16443482323)) (lf 3522875) (lf 819750793317302296)))) (node (node (node (node (lf 1138823) (lf 7516979224) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 1004411579963850794) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9224371956933029675210) (lf 1044949469739221060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195211)) (node (node (lf 11476787339) (lf 11677925422) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 134153237332036) (lf 32439284424723) (lf 32439284424723)) (lf 1908841) (lf 3539327)) (node (node (lf 3422724115) (lf 119854821277786) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 76970377740300) (lf 532543) (lf 532543)) (lf 13872528070710125199416) (lf 1335416)) (node (node (lf 51129237020685) (lf 1099000914021089292) (lf 51129237020685) (lf 51129237020685)) (node (lf 14832722061) (lf 936839987327270950) (lf 14832722061) (lf 14832722061)) (lf 3326221) (lf 783705506442493968))) (node (node (node (lf 9463472261) (lf 10469998620) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 122609103093808) (lf 128105521160359) (lf 128105521160359)) (lf 1826911) (lf 3359067)) (node (node (lf 1155211) (lf 12214796342) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407855654) (lf 1004423677142073424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16040911023) (lf 105564055535640)) (node (node (lf 1243008891927830546) (lf 127558314950719) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 869299194305118368) (lf 8117306064141126238228) (lf 869299194305118368) (lf 869299194305118368)) (lf 1056887) (lf 105564055994432)) (node (node (lf 86441664369572614215221262) (lf 1099000914557960212) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092566125297862) (lf 97861098684464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3440927) (lf 7084387473004291375120))) (node (node (node (lf 9597689991) (lf 11678318638) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 1004406083345154104) (lf 11745452171) (lf 11745452171)) (lf 876645) (lf 3211625)) (node (node (lf 11745222795) (lf 13825409102) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023577) (lf 8117197971152999383048) (lf 66524816023577) (lf 66524816023577)) (lf 8255332435) (lf 105564391891008)) (node (node (lf 12282159239) (lf 105012487815176) (lf 12282159239) (lf 12282159239)) (node (lf 1459221259480481796) (lf 7453250307880231714852) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9445859000902036996286) (lf 702640708586242064)) (node (node (lf 2214830105) (lf 909832139095752740) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 1098981670956531760) (lf 50033618214931) (lf 50033618214931)) (lf 3244331) (lf 981870486713761816))) (node (node (node (lf 11342520455) (lf 100066833334326) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 1004423675799896124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 7047258149) (lf 3375481)) (node (node (lf 44533509398541) (lf 864793390553235514) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010609527555859234970) (lf 990866690986770440) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13724936103172250681444) (lf 878307492130979886)) (node (node (lf 10537361555) (lf 1004393985764278284) (lf 10537361555) (lf 10537361555)) (node (lf 1908873) (lf 8117396144929766834212) (lf 1908873) (lf 1908873)) (lf 3219847) (lf 702640713149677584)) (node (node (lf 417827) (lf 1004403883113906214) (lf 417827) (lf 417827)) (node (lf 2007189) (lf 7305757431078695960632) (lf 2007189) (lf 2007189)) (lf 3440961) (lf 12214255640))))) (node (node (node (node (node (lf 90117) (lf 14630469656) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1004417077253636134) (lf 1351717) (lf 1351717)) (node (lf 12618104422856248672278) (lf 990893079265837112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178821)) (node (node (lf 1138699) (lf 105564391538752) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 111063492804676) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7449944167) (lf 3187075)) (node (node (lf 82209907429036952849072140) (lf 105560633245760) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548349) (lf 7674512144379207122956) (lf 1548349) (lf 1548349)) (lf 8121147479) (lf 13087752250)) (node (node (lf 14698111123) (lf 1004403881369075724) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694914) (lf 7674737337554715590692) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3326211) (lf 11275468816))) (node (node (node (lf 7158066364012550996100) (lf 95667980976156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 1099000916034355242) (lf 127005875314855) (lf 127005875314855)) (lf 1810525) (lf 3490127)) (node (node (lf 7453250302387237781643) (lf 864786791738638382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 1004417079401119814) (lf 133603213598867) (lf 133603213598867)) (lf 7449960523) (lf 13087408144)) (node (node (lf 5570453523) (lf 122605479125012) (lf 5570453523) (lf 5570453523)) (node (lf 1564859) (lf 828739301813977100) (lf 1564859) (lf 1564859)) (lf 8255266907) (lf 927841589735833654)) (node (node (lf 103914386186389) (lf 1004400583371014164) (lf 103914386186389) (lf 103914386186389)) (node (lf 120960239353996) (lf 828755793683021866) (lf 120960239353996) (lf 120960239353996)) (lf 3277077) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 864776897878818844) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 134155384815664) (lf 128105521160329) (lf 128105521160329)) (lf 1827035) (lf 3318163)) (node (node (lf 1286285) (lf 12483166266) (lf 1286285) (lf 1286285)) (node (lf 101717107859607) (lf 1044957723190165586) (lf 101717107859607) (lf 101717107859607)) (lf 70926084153393) (lf 13087506460)) (node (node (lf 10537312389) (lf 860277697908342792) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 7674674278363839266836) (lf 1597507) (lf 1597507)) (lf 2105591) (lf 113262784675918)) (node (node (lf 1826977) (lf 122606552743972) (lf 1826977) (lf 1826977)) (node (lf 1712209) (lf 909828284765110320) (lf 1712209) (lf 1712209)) (lf 3227941) (lf 864770301614358544))) (node (node (node (lf 13355835527) (lf 95668786888750) (lf 13355835527) (lf 13355835527)) (node (lf 12684976269) (lf 1004413779926663224) (lf 12684976269) (lf 12684976269)) (lf 843811) (lf 3375473)) (node (node (lf 7600842263877932630150) (lf 14630649946) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105565532897448) (lf 8117306057544056471560) (lf 105565532897448) (lf 105565532897448)) (lf 16443662547) (lf 11275624544)) (node (node (lf 31337759285257) (lf 1004413776705437704) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027736550504384708614) (lf 891802890870849572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8658067521) (lf 864770297587499024)) (node (node (lf 4362346521) (lf 945860936114782244) (lf 4362346521) (lf 4362346521)) (node (lf 16309248211) (lf 120952453627952) (lf 16309248211) (lf 16309248211)) (lf 3195187) (lf 100066832859160)))) (node (node (node (node (lf 155655) (lf 1015832) (lf 155655) (lf 155655)) (node (lf 11342749829) (lf 1099000915765919782) (lf 11342749829) (lf 11342749829)) (node (lf 67626206978131) (lf 936852081955340348) (lf 67626206978131) (lf 67626206978131)) (lf 3342661)) (node (node (lf 2885804043) (lf 11275206752) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446959) (lf 122609505796164) (lf 62126769446959) (lf 62126769446959)) (lf 6912794663) (lf 3416479)) (node (node (lf 936828446616682632) (lf 113256140816462) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 68723839311901) (lf 7453223273088327909388) (lf 68723839311901) (lf 68723839311901)) (lf 16577781943) (lf 1597526)) (node (node (lf 8043618171440365453450) (lf 122604942295052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698537163) (lf 8560226089090658467876) (lf 14698537163) (lf 14698537163)) (lf 3260681) (lf 92368641196048))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 105015977410608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 68725987057693) (lf 3277139)) (node (node (lf 9887580933094851559428) (lf 95665028595758) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376418857106) (lf 1044957722384859206) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1957999) (lf 927831143100301328)) (node (node (lf 14161191059) (lf 122607895044152) (lf 14161191059) (lf 14161191059)) (node (lf 35738222010417) (lf 936825693676273676) (lf 35738222010417) (lf 35738222010417)) (lf 16846119099) (lf 878307492936286266)) (node (node (lf 8117288054694580748428) (lf 122605479165972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535523106831) (lf 6936777505910978658346) (lf 44535523106831) (lf 44535523106831)) (lf 3424537) (lf 9664462864))) (node (node (node (lf 1543577607) (lf 981870486714236956) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962468488) (lf 1004411580500721714) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 70925010313249) (lf 3473761)) (node (node (lf 5301723147) (lf 12885688384) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 1099005867393450088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13577380161132323012656) (lf 1376291)) (node (node (lf 1677910023) (lf 105012487651336) (lf 1677910023) (lf 1677910023)) (node (lf 680003) (lf 990873288056537108) (lf 680003) (lf 680003)) (lf 2056439) (lf 10939531350)) (node (node (lf 1826971) (lf 1004403882979688484) (lf 1826971) (lf 1826971)) (node (lf 62128917192721) (lf 1044936275599491120) (lf 62128917192721) (lf 62128917192721)) (lf 3162407) (lf 981863891657768976))) (node (node (node (lf 1122313) (lf 13825802318) (lf 1122313) (lf 1122313)) (node (lf 1548453) (lf 1004423675531460664) (lf 1548453) (lf 1548453)) (lf 1990887) (lf 3506545)) (node (node (lf 26939175854089) (lf 1015904) (lf 26939175854089) (lf 26939175854089)) (node (lf 67623924949035) (lf 74771354484744) (lf 67623924949035) (lf 67623924949035)) (lf 16846315731) (lf 13087604856)) (node (node (lf 10330428900450345598984) (lf 1004423672310235144) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1712327) (lf 1044925280483147812) (lf 1712327) (lf 1712327)) (lf 8657969249) (lf 6420169578360718196752)) (node (node (lf 6510092321) (lf 1044957720103157796) (lf 6510092321) (lf 6510092321)) (node (lf 1810643) (lf 990906273405468720) (lf 1810643) (lf 1810643)) (lf 3506487) (lf 11275206680)))) (node (node (node (node (lf 1106053) (lf 105560632983576) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 105014769516586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 67626072694811) (lf 936859778536783940) (lf 67626072694811) (lf 67626072694811)) (lf 3293511)) (node (node (lf 5033517067) (lf 105564793733166) (lf 5033517067) (lf 5033517067)) (node (lf 1369155863667154990) (lf 122610311200836) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 16577781927) (lf 3441023)) (node (node (lf 1204243) (lf 113257751642190) (lf 1204243) (lf 1204243)) (node (lf 12953559197) (lf 747674507178983436) (lf 12953559197) (lf 12953559197)) (lf 13872528070710259515448) (lf 1597536)) (node (node (lf 51129505521685) (lf 1004423672578670604) (lf 51129505521685) (lf 51129505521685)) (node (lf 14832771275) (lf 828753594659766310) (lf 14832771275) (lf 14832771275)) (lf 3195149) (lf 6715398548333900709904))) (node (node (node (lf 2483200005) (lf 10469769244) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 14965833776) (lf 92919941079177) (lf 92919941079177)) (lf 14832853149) (lf 3473751)) (node (node (lf 1206980094371930116) (lf 12214517814) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 30239992635415) (lf 1044957722653294666) (lf 30239992635415) (lf 30239992635415)) (lf 7584210991) (lf 89619862355984)) (node (node (lf 1220629) (lf 122609103093823) (lf 1220629) (lf 1220629)) (node (lf 106115557171361) (lf 6936714443421567451156) (lf 106115557171361) (lf 106115557171361)) (lf 14020102025499227619420) (lf 981891934036115520)) (node (node (lf 8117414157133615890572) (lf 1004418175557320724) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 100949364644900102929465358) (lf 936842186350690346) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3391773) (lf 7084369458605781860368))) (node (node (node (lf 4764852231) (lf 85770229252124) (lf 4764852231) (lf 4764852231)) (node (lf 10994736874783047434250) (lf 1044940128856637490) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 106390194929471084095471648) (lf 3162467)) (node (node (lf 9731956871) (lf 13825130574) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 6789032397843495747592) (lf 35737953558553) (lf 35737953558553)) (lf 7852679251) (lf 100066833752118)) (node (node (lf 5838659603) (lf 1004403881100640264) (lf 5838659603) (lf 5838659603)) (node (lf 178127595151426) (lf 7674593222366639472676) (lf 178127595151426) (lf 178127595151426)) (lf 2023647) (lf 10939760736)) (node (node (lf 1826959) (lf 122606552907812) (lf 1826959) (lf 1826959)) (node (lf 14027448465) (lf 936852081955274800) (lf 14027448465) (lf 14027448465)) (lf 3326247) (lf 10469212184))) (node (node (node (lf 1188959098322862084) (lf 1376376) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433647) (lf 122608163520572) (lf 1433647) (lf 1433647)) (lf 133056343589026) (lf 3277173)) (node (node (lf 26939175837705) (lf 864791191529979958) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124557991190806554) (lf 7674692286165279014920) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2007157) (lf 11678277678)) (node (node (lf 3959660571) (lf 1004384090159480844) (lf 3959660571) (lf 3959660571)) (node (lf 15637995657) (lf 7305739405685070168100) (lf 15637995657) (lf 15637995657)) (lf 3162371) (lf 7084252365015470014480)) (node (node (lf 303139) (lf 122606686961702) (lf 303139) (lf 303139)) (node (lf 16443400341) (lf 1098999263142838320) (lf 16443400341) (lf 16443400341)) (lf 3350935) (lf 864786790262095896)))) (node (node (node (node (lf 1204359) (lf 8322285592) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1004413778987139114) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191345281055680184474) (lf 1098992666072973380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260747)) (node (node (lf 13624270987) (lf 11677958190) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 134155384815684) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1621357445551800420) (lf 1597475)) (node (node (lf 5570207763) (lf 119855089713242) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 936825693676109836) (lf 516155) (lf 516155)) (lf 2056315) (lf 983107)) (node (node (lf 51131384569877) (lf 860277698713649172) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663117) (lf 6936777503711955402790) (lf 1663117) (lf 1663117)) (lf 3457297) (lf 783705508053106704))) (node (node (node (lf 10000343173) (lf 7084369465202851627036) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 114362027737136) (lf 128104447402121) (lf 128104447402121)) (lf 794719) (lf 3440987)) (node (node (lf 10537279629) (lf 12214829110) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730989123407855638) (lf 1044949475577888848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040714415) (lf 10939662360)) (node (node (lf 1243006692703223812) (lf 860264503768612872) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1153027620231151800) (lf 828743699055116308) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1056879) (lf 107215269593152)) (node (node (lf 1319067) (lf 1004393987374891044) (lf 1319067) (lf 1319067)) (node (lf 8191291231262545068174) (lf 936846584397054000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3490079) (lf 7600923328666862616592))) (node (node (node (lf 10134560903) (lf 819750800967778350) (lf 10134560903) (lf 10134560903)) (node (lf 12550758539) (lf 105015709040696) (lf 12550758539) (lf 12550758539)) (lf 942181) (lf 3260777)) (node (node (lf 13892706443) (lf 786518) (lf 13892706443) (lf 13892706443)) (node (lf 106115288719529) (lf 6936642379230459625480) (lf 106115288719529) (lf 106115288719529)) (lf 8255332403) (lf 113262785265742)) (node (node (lf 13745439023113) (lf 122604673859592) (lf 13745439023113) (lf 13745439023113)) (node (lf 1459221259480481796) (lf 7674611236765148987428) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2105473) (lf 92368640606224)) (node (node (lf 2214830097) (lf 1004413778584485924) (lf 2214830097) (lf 2214830097)) (node (lf 12470512453668972421186) (lf 108856349327408) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3359023) (lf 85768349646872))) (node (node (node (lf 9731907717) (lf 100066833399862) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122137102) (lf 1044940129527726140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 7852564549) (lf 3424633)) (node (node (lf 44533509398537) (lf 102262903668794) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224227824150620029098) (lf 8117504215927661133832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1675405039932162148) (lf 107214061568046)) (node (node (lf 10537361547) (lf 860280996711710732) (lf 10537361547) (lf 10537361547)) (node (lf 127557309087880) (lf 9002839860469435924516) (lf 127557309087880) (lf 127557309087880)) (lf 3260675) (lf 702640714223419408)) (node (node (lf 1351843) (lf 1004406082137194534) (lf 1351843) (lf 1351843)) (node (lf 134155184259220) (lf 7674692312553558081592) (lf 134155184259220) (lf 134155184259220)) (lf 3473729) (lf 12482723864))))) (node (node (node (node (node (lf 155653) (lf 786456) (lf 155653) (lf 155653)) (node (lf 160531180961796) (lf 1004418176765280294) (lf 160531180961796) (lf 160531180961796)) (node (lf 12618104422856248573974) (lf 1044936275599589432) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3195205)) (node (node (lf 1812045835) (lf 113260972654670) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664227982) (lf 122609103093828) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7986815079) (lf 3219847)) (node (node (lf 82209907429036952849055752) (lf 105561438552128) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35738222026781) (lf 6272631652368769122316) (lf 35738222026781) (lf 35738222026781)) (lf 8121147447) (lf 12886237248)) (node (node (lf 12550627467) (lf 860290892316508172) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500754599946) (lf 7674755351953225105444) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3350935) (lf 819747500822282256))) (node (node (node (lf 872488965) (lf 7600842270470639566876) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 122607492284464) (lf 100617059360903) (lf 100617059360903)) (lf 68725987057755) (lf 3539279)) (node (node (lf 1155085) (lf 864786792409727022) (lf 1155085) (lf 1155085)) (node (lf 837769598262853778) (lf 1004418178912763974) (lf 837769598262853778) (lf 837769598262853778)) (lf 8255266891) (lf 819744752043212816)) (node (node (lf 10134659219) (lf 122606552866852) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 7674674273965792755724) (lf 1564855) (lf 1564855)) (lf 8255135803) (lf 100066497658934)) (node (node (lf 103914654638229) (lf 1004403881905946644) (lf 103914654638229) (lf 103914654638229)) (node (lf 1695823) (lf 846770192460939306) (lf 1695823) (lf 1695823)) (lf 3293461) (lf 113259361976336))) (node (node (node (lf 738671712145571973) (lf 927827290917290012) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 828755251310133384) (lf 1004403883919212594) (lf 828755251310133384) (lf 828755251310133384)) (lf 1827023) (lf 3375457)) (node (node (lf 1171471) (lf 12483231802) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 1099000918718709842) (lf 135802102669479) (lf 135802102669479)) (lf 62129454063665) (lf 819744752848519196)) (node (node (lf 85771907383428) (lf 1004392885984198664) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 846758098370002964) (lf 565315) (lf 565315)) (lf 2105583) (lf 113260637323342)) (node (node (lf 1269911) (lf 860285396368900132) (lf 1269911) (lf 1269911)) (node (lf 62128917192783) (lf 936849882931986480) (lf 62128917192783) (lf 62128917192783)) (lf 3260709) (lf 927820696129224720))) (node (node (node (lf 11208417415) (lf 12215189558) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 936853738202202168) (lf 1548459) (lf 1548459)) (lf 942187) (lf 3441009)) (node (node (lf 1187857) (lf 14630715482) (lf 1187857) (lf 1187857)) (node (lf 12886417576) (lf 765686706665242632) (lf 12886417576) (lf 12886417576)) (lf 16443662515) (lf 13087604832)) (node (node (lf 84626873552489231146975240) (lf 936853734980976648) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 15503843527) (lf 909817289648767012) (lf 15503843527) (lf 15503843527)) (lf 8658034801) (lf 79171279847440)) (node (node (lf 6509830169) (lf 1004418176631062564) (lf 6509830169) (lf 6509830169)) (node (lf 14698569875) (lf 127550328700976) (lf 14698569875) (lf 14698569875)) (lf 3227955) (lf 105564391079960)))) (node (node (node (node (lf 155659) (lf 981884780365135896) (lf 155659) (lf 155659)) (node (lf 92370051022980) (lf 122606955397162) (lf 92370051022980) (lf 92370051022980)) (node (lf 51133398278171) (lf 990895278289092668) (lf 51133398278171) (lf 51133398278171)) (lf 3162439)) (node (node (lf 5033287691) (lf 11275272304) (lf 5033287691) (lf 5033287691)) (node (lf 62125695688721) (lf 115461539381316) (lf 62125695688721) (lf 62125695688721)) (lf 15638257831) (lf 3539325)) (node (node (lf 936836693155233932) (lf 981897974907617358) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953559227) (lf 7674584201973245181964) (lf 12953559227) (lf 12953559227)) (lf 66528440393833) (lf 14631067738)) (node (node (lf 1286173) (lf 891817738975625228) (lf 1286173) (lf 1286173)) (node (lf 13893197963) (lf 9002947946860493013028) (lf 13893197963) (lf 13893197963)) (lf 3293449) (lf 92368641327120))) (node (node (node (lf 1409392645) (lf 113260167282716) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 103360468844592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1567305453124927516) (lf 3342675)) (node (node (lf 1206973497100812292) (lf 95665565597742) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061901273685835922) (lf 1099000917913403462) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7584211051) (lf 89619862126608)) (node (node (lf 12013756563) (lf 14965833791) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268288241696) (lf 990868890010025996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68727732084829) (lf 927843788759089210)) (node (node (lf 8117414157133615939732) (lf 1004411578487455764) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 61028197556295) (lf 6936804527508742930474) (lf 61028197556295) (lf 61028197556295)) (lf 3473689) (lf 9664593936))) (node (node (node (lf 2617319431) (lf 85770229170204) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962452104) (lf 1004417078058942514) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 12987084341976450695248) (lf 3490145)) (node (node (lf 5301723143) (lf 12885819456) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 5460866824533992112136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 111225898279995991730552880) (lf 1376419)) (node (node (lf 3691192343) (lf 122604673695752) (lf 3691192343) (lf 3691192343)) (node (lf 1630403) (lf 8117504222524730900500) (lf 1630403) (lf 1630403)) (lf 2056431) (lf 13087014998)) (node (node (lf 1237135) (lf 860290893927120932) (lf 1237135) (lf 1237135)) (node (lf 1513262256791076880) (lf 1098979471933243440) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3211559) (lf 79172354179088))) (node (node (node (lf 13745036271623) (lf 14631108698) (lf 13745036271623) (lf 13745036271623)) (node (lf 1351821) (lf 1044940129259290680) (lf 1351821) (lf 1351821)) (lf 1892547) (lf 3539313)) (node (node (lf 44531361898505) (lf 983152) (lf 44531361898505) (lf 44531361898505)) (node (lf 67623924949019) (lf 936823494652854280) (lf 67623924949019) (lf 67623924949019)) (lf 16846315699) (lf 11275624572)) (node (node (lf 10330428900450345582600) (lf 1044940126038065160) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14027382921) (lf 1098968476816900132) (lf 14027382921) (lf 14027382921)) (lf 8657969217) (lf 85771570872336)) (node (node (lf 10805813393) (lf 1098983323445657636) (lf 10805813393) (lf 10805813393)) (node (lf 2007251) (lf 1044949469739221040) (lf 2007251) (lf 2007251)) (lf 3522871) (lf 11275272216)))) (node (node (node (node (lf 1138821) (lf 119853210615832) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109418018) (lf 122606955561002) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 104576584825608357357961242) (lf 945870276460675140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3342663)) (node (node (lf 11476770955) (lf 11677728814) (lf 11476770955) (lf 11476770955)) (node (lf 1369155862660497424) (lf 127556167467076) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 15503777959) (lf 3473791)) (node (node (lf 1543675923) (lf 119853210615894) (lf 1543675923) (lf 1543675923)) (node (lf 105565801365660) (lf 828739301008605196) (lf 105565801365660) (lf 105565801365660)) (lf 13872496543863466164280) (lf 1335408)) (node (node (lf 51129505521677) (lf 1044940126306500620) (lf 51129505521677) (lf 51129505521677)) (node (lf 1712331) (lf 846767993437683750) (lf 1712331) (lf 1712331)) (lf 3244301) (lf 7084333429808762830864))) (node (node (node (lf 4630683653) (lf 10469900316) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 108864469516336) (lf 128104447402149) (lf 128104447402149)) (lf 14832853149) (lf 3490135)) (node (node (lf 10537246859) (lf 12214599734) (lf 10537246859) (lf 10537246859)) (node (lf 65424633258023) (lf 1099000918181838922) (lf 65424633258023) (lf 65424633258023)) (lf 7449960527) (lf 1335320)) (node (node (lf 15944596496403) (lf 122609505796159) (lf 15944596496403) (lf 15944596496403)) (node (lf 141300197728441) (lf 7453223277486374420500) (lf 141300197728441) (lf 141300197728441)) (lf 14020102025499227422780) (lf 107215269396544)) (node (node (lf 270359) (lf 1004423673115541524) (lf 270359) (lf 270359)) (node (lf 100949364644900102929432590) (lf 828760191729549360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3522845) (lf 819734304535265296))) (node (node (node (lf 4764917767) (lf 85770229383196) (lf 4764917767) (lf 4764917767)) (node (lf 10994736881380117200906) (lf 1044957721042681906) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 12987084341976450596896) (lf 3309923)) (node (node (lf 11745239183) (lf 13825212494) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 6936606350433440595976) (lf 66524816023607) (lf 66524816023607)) (lf 7852679219) (lf 102265857007674)) (node (node (lf 5838921751) (lf 860290892048072712) (lf 5838921751) (lf 5838921751)) (node (lf 178125514752004) (lf 765702099828031524) (lf 178125514752004) (lf 178125514752004)) (lf 1958111) (lf 10939760752)) (node (node (lf 8191210140627507527822) (lf 891817740586237988) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712273) (lf 990895278289027120) (lf 1712273) (lf 1712273)) (lf 3162411) (lf 864776894657298456))) (node (node (node (lf 1188963496369373188) (lf 1376380) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189349415) (lf 1004411581171810364) (lf 26941189349415) (lf 26941189349415)) (lf 7852597349) (lf 3309941)) (node (node (lf 44531361882121) (lf 100063075024950) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648923) (lf 8117414143935113560072) (lf 103916399648923) (lf 103916399648923)) (lf 68727597867123) (lf 11677491246)) (node (node (lf 6107144219) (lf 860277698176778252) (lf 6107144219) (lf 6107144219)) (node (lf 1908945) (lf 7453313358275015016484) (lf 1908945) (lf 1908945)) (lf 3187075) (lf 7600761199080276983824)) (node (node (lf 319523) (lf 1004400584578973734) (lf 319523) (lf 319523)) (node (lf 2007261) (lf 936846584397201458) (lf 2007261) (lf 2007261)) (lf 3375425) (lf 95663954444312)))) (node (node (node (node (lf 1335431) (lf 11275567132) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 1004423674591936554) (lf 96218610196615) (lf 96218610196615)) (node (lf 9224371956933029675162) (lf 1044956066809086020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293515)) (node (node (lf 11476885643) (lf 6863008546213539004462) (lf 11476885643) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 909835989198389318) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1621361843598311524) (lf 92369916657680)) (node (node (lf 5570224147) (lf 119855089844314) (lf 5570224147) (lf 5570224147)) (node (lf 516151) (lf 990868890009862156) (lf 516151) (lf 516151)) (lf 8389615731) (lf 1597560)) (node (node (lf 51131384569869) (lf 1004392886789505044) (lf 51131384569869) (lf 51131384569869)) (node (lf 1810641) (lf 6936804525309719674918) (lf 1810641) (lf 1810641)) (lf 3522833) (lf 783705508321542160))) (node (node (node (lf 11074084997) (lf 837755299040804892) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 122609640030256) (lf 101716168319113) (lf 101716168319113)) (lf 778331) (lf 3490139)) (node (node (lf 1187981) (lf 105565599039546) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 1044957723055947856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 131407076245678) (lf 10939760664)) (node (node (lf 1243008891726479364) (lf 1004379691844468744) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9445602264933595545760) (lf 846758097833033748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 974959) (lf 107215269625920)) (node (node (lf 1319063) (lf 860280998322323492) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297806) (lf 846777889042399280) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3522847) (lf 864770299064221712))) (node (node (node (lf 11208302727) (lf 864786797241565230) (lf 11208302727) (lf 11208302727)) (node (lf 837765199679471754) (lf 122607895085112) (lf 837765199679471754) (lf 837765199679471754)) (lf 876647) (lf 3309929)) (node (node (lf 11745222791) (lf 917590) (lf 11745222791) (lf 11745222791)) (node (lf 105565532897448) (lf 8117233999950018412552) (lf 105565532897448) (lf 105565532897448)) (lf 7718199347) (lf 13087604822)) (node (node (lf 31337759301653) (lf 891817738707189768) (lf 31337759301653) (lf 31337759301653)) (node (lf 1630279) (lf 828752495148138532) (lf 1630279) (lf 1630279)) (lf 8658067577) (lf 783705503086870544)) (node (node (lf 4362346525) (lf 936838887815766052) (lf 4362346525) (lf 4362346525)) (node (lf 12470404365078690807826) (lf 111055641018416) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3457327) (lf 85770228695064))) (node (node (node (lf 11342520453) (lf 927847087629516864) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971431) (lf 1044957721713770556) (lf 131403384971431) (lf 131403384971431)) (lf 7852564517) (lf 3449251)) (node (node (lf 44533509529617) (lf 102262903799866) (lf 44533509529617) (lf 44533509529617)) (node (lf 9224227824150620029082) (lf 6051198665889813790732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1675407238955417700) (lf 12215148598)) (node (node (lf 12550643867) (lf 105012756086796) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 7674692301558441803812) (lf 1663051) (lf 1663051)) (lf 3285391) (lf 702640714760290320)) (node (node (lf 1368227) (lf 122606687125542) (lf 1368227) (lf 1368227)) (node (lf 65426781003847) (lf 8560136028093227171896) (lf 65426781003847) (lf 65426781003847)) (lf 3506497) (lf 12885426200))))) (node (node (node (node (node (lf 548869) (lf 917528) (lf 548869) (lf 548869)) (node (lf 160535408844834) (lf 1004423674323501094) (lf 160535408844834) (lf 160535408844834)) (node (lf 1794139) (lf 1098979471933341752) (lf 1794139) (lf 1794139)) (lf 3260741)) (node (node (lf 2885787659) (lf 113260972736590) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 114354578554943) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7047274567) (lf 3375485)) (node (node (lf 720655664502898824) (lf 105561170247744) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723839311931) (lf 738667307924226060) (lf 68723839311931) (lf 68723839311931)) (lf 7986667575) (lf 13087801408)) (node (node (lf 14698111115) (lf 1004406080392364044) (lf 14698111115) (lf 14698111115)) (node (lf 12175328513094792527882) (lf 7748569349845961801764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3178761) (lf 864783497096069136))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 105015708942384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 53332555816989) (lf 3211601)) (node (node (lf 15944059559947) (lf 864786794020339758) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376620322978) (lf 1004423676470984774) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7181262891) (lf 878307490117713936)) (node (node (lf 10403094675) (lf 122606687084582) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 846753700323491852) (lf 1564847) (lf 1564847)) (lf 16846315739) (lf 100066497790006)) (node (node (lf 103914386137229) (lf 1004406080929234964) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535523139655) (lf 93463052156970) (lf 44535523139655) (lf 44535523139655)) (lf 3326229) (lf 9664380944))) (node (node (node (lf 1105927) (lf 927827291588378652) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468516) (lf 105015306387506) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 70925010313297) (lf 3408225)) (node (node (lf 3154255887) (lf 12483264570) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 1044957723861254236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13577380161132323209296) (lf 878307490923020316)) (node (node (lf 1237015) (lf 1004393985495842824) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 7674692292762348781588) (lf 581699) (lf 581699)) (lf 2105567) (lf 113262784806990)) (node (node (lf 1269903) (lf 1004400584444756004) (lf 1269903) (lf 1269903)) (node (lf 53331750412305) (lf 945857082320945200) (lf 53331750412305) (lf 53331750412305)) (lf 3309861) (lf 79172354097168))) (node (node (node (lf 13356032135) (lf 12483625018) (lf 13356032135) (lf 13356032135)) (node (lf 1400973) (lf 1004417078461595704) (lf 1400973) (lf 1400973)) (lf 876579) (lf 3457393)) (node (node (lf 9346855575561) (lf 917600) (lf 9346855575561) (lf 9346855575561)) (node (lf 33539064487979) (lf 828737101985349640) (lf 33539064487979) (lf 33539064487979)) (lf 16577880275) (lf 11275624560)) (node (node (lf 10330428900450345598996) (lf 1004417075240370184) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13893165191) (lf 936838887815643172) (lf 13893165191) (lf 13893165191)) (lf 8658034785) (lf 79172353589264)) (node (node (lf 4362346513) (lf 1004423674189283364) (lf 4362346513) (lf 4362346513)) (node (lf 16309182611) (lf 134148203774000) (lf 16309182611) (lf 16309182611)) (lf 3309875) (lf 113260972589080)))) (node (node (node (node (lf 286739) (lf 100063074762776) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 860290894329774122) (lf 1368103) (lf 1368103)) (node (lf 67626206978123) (lf 8117504244514963456060) (lf 67626206978123) (lf 67626206978123)) (lf 3211591)) (node (node (lf 2885902347) (lf 100067235512366) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446929) (lf 122609640030276) (lf 62126769446929) (lf 62126769446929)) (lf 16040911047) (lf 3359103)) (node (node (lf 936836693155233928) (lf 981897976518230094) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106115557187741) (lf 7748371178268217606156) (lf 106115557187741) (lf 106115557187741)) (lf 70926621122665) (lf 14631329882)) (node (node (lf 51129237069845) (lf 1004411577950584844) (lf 51129237069845) (lf 51129237069845)) (node (lf 14698504331) (lf 8560280132286187012132) (lf 14698504331) (lf 14698504331)) (lf 3326217) (lf 92368641392656))) (node (node (node (lf 2483134469) (lf 10469687324) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 122608163455024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1567320846287716380) (lf 3359063)) (node (node (lf 1206980094371930122) (lf 102266795671606) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1499191) (lf 1004418179181199434) (lf 1499191) (lf 1499191)) (lf 7584211047) (lf 89619862257680)) (node (node (lf 14161436819) (lf 12818571332) (lf 14161436819) (lf 14161436819)) (node (lf 96718788228421268288176160) (lf 8117504218126684389388) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 70926889558109) (lf 102265521045562)) (node (node (lf 8117414157133615939724) (lf 1004413777510744084) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 43435743043599) (lf 846770192997908522) (lf 43435743043599) (lf 43435743043599)) (lf 3490073) (lf 9664659472))) (node (node (node (lf 4764803079) (lf 981870488190664732) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 1004418177570586674) (lf 1400875) (lf 1400875)) (lf 12986944728738600452128) (lf 3514795)) (node (node (lf 5301985295) (lf 12885884992) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 6051162634893771505672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13577380161131920359472) (lf 1376323)) (node (node (lf 5838675991) (lf 1004400582565707784) (lf 5838675991) (lf 5838675991)) (node (lf 1663171) (lf 747687701318516772) (lf 1663171) (lf 1663171)) (lf 2056415) (lf 119857707188314)) (node (node (lf 1826967) (lf 1004406082002976804) (lf 1826967) (lf 1826967)) (node (lf 1513271053890756624) (lf 103358656905264) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 3227943) (lf 79172891050000))) (node (node (node (lf 13745036271621) (lf 1376352) (lf 13745036271621) (lf 13745036271621)) (node (lf 1548429) (lf 1099000916973879352) (lf 1548429) (lf 1548429)) (lf 1990851) (lf 3178869)) (node (node (lf 44533509398543) (lf 1015920) (lf 44533509398543) (lf 44533509398543)) (node (lf 94905178124558541550665754) (lf 6936804508817045258248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16309182643) (lf 13087604860)) (node (node (lf 1269787) (lf 1044957718224109576) (lf 1269787) (lf 1269787)) (node (lf 1908935) (lf 7674647265562168016932) (lf 1908935) (lf 1908935)) (lf 8657838145) (lf 6715317483540607893520)) (node (node (lf 12953329821) (lf 1099000915631702052) (lf 12953329821) (lf 12953329821)) (node (lf 1728661) (lf 1098992666072973360) (lf 1728661) (lf 1728661)) (lf 3359035) (lf 11677319192)))) (node (node (node (node (lf 1204357) (lf 119855089664024) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 891817740988891178) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 104576584825608357357895706) (lf 990906273405468740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162443)) (node (node (lf 13624254603) (lf 11677859886) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 127558314950724) (lf 1466419) (lf 1466419)) (lf 9076870068535266164902) (lf 3506559)) (node (node (lf 1812111379) (lf 119855089664086) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 846753699786522636) (lf 1564735) (lf 1564735)) (lf 13872528070710259417144) (lf 983075)) (node (node (lf 33537050976269) (lf 1044957718492545036) (lf 33537050976269) (lf 33537050976269)) (node (lf 1810635) (lf 91264028901414) (lf 1810635) (lf 1810635)) (lf 3293453) (lf 783705505771405328))) (node (node (node (lf 4630814725) (lf 10469965852) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 122608834625584) (lf 101716168335497) (lf 101716168335497)) (lf 1810589) (lf 3539287)) (node (node (lf 10537246859) (lf 12214730806) (lf 10537246859) (lf 10537246859)) (node (lf 65424633258007) (lf 1004418179583852624) (lf 65424633258007) (lf 65424633258007)) (lf 16040911055) (lf 1597464)) (node (node (lf 10182728842672787832836) (lf 122609640030271) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 141300197728417) (lf 7674584206371291693076) (lf 141300197728417) (lf 141300197728417)) (lf 14020102025498824769596) (lf 107215269527616)) (node (node (lf 778267) (lf 1044957719029415956) (lf 778267) (lf 778267)) (node (lf 131405532717255) (lf 846774590507466800) (lf 131405532717255) (lf 131405532717255)) (lf 3359007) (lf 819734305072136208))) (node (node (node (lf 4765048839) (lf 85770229448732) (lf 4765048839) (lf 4765048839)) (node (lf 12550791339) (lf 1099000916571226162) (lf 12550791339) (lf 12550791339)) (lf 843877) (lf 3178857)) (node (node (lf 13892722831) (lf 13825343566) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136281) (lf 630578719186059272) (lf 66524279136281) (lf 66524279136281)) (lf 7986896979) (lf 107214867333178)) (node (node (lf 12282159251) (lf 1004406080123928584) (lf 12282159251) (lf 12282159251)) (node (lf 1459221259480481796) (lf 6936741473815424745508) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1958079) (lf 10939760760)) (node (node (lf 1318945) (lf 1004411579561197604) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 1044938474622779440) (lf 1728595) (lf 1728595)) (lf 3195179) (lf 927827290380009496))) (node (node (node (lf 9731907719) (lf 864791195288076342) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810471) (lf 1004417078730031164) (lf 61026049810471) (lf 61026049810471)) (lf 7047258181) (lf 3252619)) (node (node (lf 26940249612301) (lf 864793389479493690) (lf 26940249612301) (lf 26940249612301)) (node (lf 102816351084699) (lf 936823494653018120) (lf 102816351084699) (lf 102816351084699)) (lf 68727597867109) (lf 13087653934)) (node (node (lf 6107389979) (lf 1004392886252634124) (lf 6107389979) (lf 6107389979)) (node (lf 1712265) (lf 7674674287159932289060) (lf 1712265) (lf 1712265)) (lf 3195139) (lf 8043483056850111528976)) (node (node (lf 352291) (lf 860288695038050342) (lf 352291) (lf 352291)) (node (lf 1810581) (lf 846777889579302968) (lf 1810581) (lf 1810581)) (lf 3408193) (lf 95665028186136)))) (node (node (node (node (lf 1204363) (lf 927833892684677148) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 1044940128319766570) (lf 127005338443943) (lf 127005338443943)) (node (lf 9224371956933029609626) (lf 1098999263142838340) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359055)) (node (node (lf 13624369291) (lf 7084369475098456277038) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 1004413780866187334) (lf 133603213631667) (lf 133603213631667)) (lf 15638257833) (lf 878297594512916496)) (node (node (lf 3422773267) (lf 8053981280) (lf 3422773267) (lf 3422773267)) (node (lf 516143) (lf 1044912086343614476) (lf 516143) (lf 516143)) (lf 8389615707) (lf 1335420)) (node (node (lf 85837127663781805736280084) (lf 1004393986301149204) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1712269) (lf 846767993974652966) (lf 1712269) (lf 1712269)) (lf 3178773) (lf 100065222246416))) (node (node (node (lf 10000375941) (lf 837755300114546716) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 122610311200816) (lf 128105521160357) (lf 128105521160357)) (lf 778327) (lf 3539291)) (node (node (lf 10537246853) (lf 12482953274) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 1099000918584492112) (lf 101717107957927) (lf 101717107957927)) (lf 62129856913489) (lf 92369916755996)) (node (node (lf 1243008891927830532) (lf 860268901815189512) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1153027620231151776) (lf 936830091722620948) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 115457138689183988937637950) (lf 981897979403911246)) (node (node (lf 1319055) (lf 1004396186398179364) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125265038) (lf 101159633616944) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3178789) (lf 864770299735310352))) (node (node (node (lf 13355786375) (lf 95668786692142) (lf 13355786375) (lf 13355786375)) (node (lf 11476967565) (lf 891817741928415288) (lf 11476967565) (lf 11476967565)) (lf 942183) (lf 3506539)) (node (node (lf 13892706439) (lf 1015894) (lf 13892706439) (lf 13892706439)) (node (lf 12886417590) (lf 738665108900970504) (lf 12886417590) (lf 12886417590)) (lf 16577896691) (lf 119858043052122)) (node (node (lf 18143619751945) (lf 1004411577682149384) (lf 18143619751945) (lf 18143619751945)) (node (lf 47834057990151) (lf 846766893926055972) (lf 47834057990151) (lf 47834057990151)) (lf 8658067569) (lf 9663873040)) (node (node (lf 6509830173) (lf 936853736860024868) (lf 6509830173) (lf 6509830173)) (node (lf 12470512451469747699730) (lf 114354578554928) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3244337) (lf 95668786282520))) (node (node (node (lf 11342585993) (lf 105564391342144) (lf 11342585993) (lf 11342585993)) (node (lf 855780147877691534) (lf 108864469516356) (lf 855780147877691534) (lf 855780147877691534)) (lf 6778560549) (lf 3506553)) (node (node (lf 82208726765350394861289480) (lf 105560633163840) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9224227824150619963546) (lf 666609713886167052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2007282) (lf 13087719478)) (node (node (lf 14698127515) (lf 1004400582834143244) (lf 14698127515) (lf 14698127515)) (node (lf 58829979639883) (lf 8117414159328276348964) (lf 58829979639883) (lf 58829979639883)) (lf 3293443) (lf 702640715028725776)) (node (node (lf 1400995) (lf 1004411579695415334) (lf 1400995) (lf 1400995)) (node (lf 47834326425623) (lf 909828284765208632) (lf 47834326425623) (lf 47834326425623)) (lf 3522881) (lf 13825064984))))))
set_option maxRecDepth 524288 in
private def p20612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8660fa8218842b07d410a421783ea085a109c1f504250e1e1a4838685730c7415c420783e6081a14ec1f9053918f618c8c208c0300d41aa43df86960f7a1b0c34706c10f6e1a583da87bb0d2c1ee4417887a105a1d9c441076516e630085b88bff18042ff45f18c0217c22f6c6010bd916c630085b08b3b18042ce41b98c9e06e2311c64f0c4517ce327863c8b5f193c2d740118be600422e4c5f30b9116662f985988b1f17cc2c7457f8c8615fa2cbc6430b2d199e33486668c4319a431045dd8cd21772318c67d0c6119ce34586888b7b1a442de45838d22160a31cc6910c7118be348862e8c3f1a4430f45ef8d2217ba330c6610ce5190633086408bbf19dc2ef45958cee1652313c6850c4d11a634184688ae71a0c2b946298d0618a229fc6950a7d197e34c853e8cab1a5c29f46538d2614fa2dec68f0a7d12a632f84a888d3194c23445bb8caa11a20dcc5bb037116e62de81b88b6f16e40dc45838b6e06e2008c583002115fe2bf80108af715ec00845778aee00422b9c57300210bce18d82f285df0c6c17742f186360bc220ac43d0829100621f8400880710fc2014405887e10121dac44107690e161a4838487130d241c4438386920e0a1f0c34b07c1114621d8450889b10ec226444f8876113a56cc1eb15b1220e119888298eb07f464b4c7383d231ca62ec56f18b90956253825498d707c463a4c6189de31aa625c345189531261008c4898b30d1c62c4c2d88863182140c32705010a1e1938286841b07ec10643c1888a0f0220cc44308310e461a783908a93080461643bb888a0eea1dcc44507710efe22283be85930c9416442cd864a0b32167c325059d0c06191830085f70c8c17d42f986460be2116c1fd045908a60fe8228845f07f411742a584020a92154c20105510fa61a883e8844f07f411342c7864a0b1a165c3250595036606c8548855b080415642a784020a9a155c201055509760ff825c86770c8419d433d86420cf219cc321067110862218420883b110c20e441b8886106a20fc443083d0da61a68368836708040d94cb382ce32c632485ab8cfa16aa657c3d5021532b601a835a995731f41ad4ca982360d62653c4a1194b11ac27f4ca38bd618d632786348bd319f42f44ca184ae0be264fc2270026083264ec4fb19370d6c33ac6090ce92d0608c835895bb07bc19f436980ce12541b44adb81ba03640114ad9887615bc228487796822f540cb8b1c8b6b18042da4455887611523f2c6490cf719f433d47e390ee1f9416a87e290ef0b6416b8876959b2b6c56c819b033a2b3256ccadd032e2b6257ac48d09412b6e56d8ad503322bd21acc345006a04ec63e835890f721ec3f640b582f602d40d442fd86460bf2441c03d00ba020243dc88305a621ea64cc01b0101325e02e822c8927124c2488558992b095c17d429b83f20a6a453c28d114d1636321858c8c5707f424682288bb718ac2ed427b818e09ea17fc32305fd324e0be81ae850b0c9c1424c91864207bc19c4c8f88ee1272128c1f7010e0942646c281191712e42394c8988ee0d62569cad315ce03d458a4ad381f203ec5694c87990e322445882d91171322616982d7119d321e40487f905aa1ff2642c0430289320e19184e109ca0c02640c32309c2139417d425583ee024c12a46098c8618222d2c6430b4931fe1a281991896316c63ec60b0b4f17cc2d34c7b879615ac63cc4b30c9631de3348667099509e6259831f051a031c13c4c7581aa0432196c563065931ce21d856b0796114a638c34d088a0da22f0c09304a5044634185e0821704440df810a98df07ec021820c98db035c0844c6b825e0fa215dc31d057531a62c4860498bb0c6462e435780560d5a031c34d00c603841b44c63869a11146318a0298cf008c61782a1059516ce323868b0b6508ae0fe822a86830c841a04c6582ea105a1dec44501c20ef2631c06706d1318629383e30839317e2fe864d8c9e193262ec1eb066106ce277812f055106c60d881bb0365316e08c813c98b3122c02b836298af08240398c558b821626342858898a718bc34885a898a315d4301458186a618242c08c4f8b8e08221a9c34506a50d6e1a2835a989b03cc05646178c2e1a0c3014c4b88f600d41ad4c4989da14ac1554c47823604f2622c1df037211442db86910c89310e09e8c418b8a168e33085a2987f053c281816b0a2e16bc327867e987b06fc0de82850aa20b3261dc145024e04940ea43bd89760ef2141c327050530ae22284bb0781198e1008c2a8ba711141de45858b0a174a309c6430c2518ae34886628c1b1a0c30b45758aea18322eac6830ba9186630786188afb15f43154007800e000461cc48706c1196624e85798af21962307c5790c1d17362e686850bc530de34285cc986b09ac58b427f864e09fa30ec5810c3917962e686850bad172e34185ca8bb3179433b85d89867122424e4105820a30c6325859b8cd2166a617c15902ae008a19fc321067d1a1e2f786910d0d0cbe18c832e985b04a415445498a92151412c8282985704a427282a8985306f40e281ae984f06fc0e381ae984b0afc16f420983e6082237dc1fd08d60a7c11746b18a9215040be82fc8d3f1a7c39b86a7051a1be234fc69f0df60a24358469f85160a3c34f4c2380c201940ea479b85160a3c3cd4355868a0d52610c1eb0659) (ReplayFast.packedGroup 6 0x1c6405d8c6d036206bc01d807702f1233e0b283c511d1231621b8716917300ec62b8022913300ec41bcc570101202664684508e2f23a438b88f08e3716ac2fc83308e2f20dc38b88cf03ba33d42fe864d08562b6238bc8e902ca0f0c38b88ed03e20f1446c80d7099d1c5e3d7868f91da16760b283cb11d105de0f58cbc82cb059405e816502ee042c03f887289d333741ad42f3896203242ce416582ca233c3d784e90d1e030c4748177196a2f4c467871d0e321c5c44c82f3118a0c1c478471799fe33ec47644e982ca233c3d784e90d1f0a3c47644e9906e05944678177196a2f4c18588f082cb1ebc2748cb503de23b464882d111d233fc347887305b622e4404831d029a030c478843b196a319463986490c8a16ac0b28177086e2cba0b2c0e901e6160c0b2816f026606a2347c1ef11d2030c4788c6502ee10dc5f544e989d223b2323c23f18dd13a63d788370d1e2c7405288e90e3632d432388990b6623144748c7f09d116ce5ea8257067e06ec0df8cea89d332d42d9871702de05d40b984e911c92c7665a8647113221cc63c88c518fe2c7263ccbd518f232c60df833e98ff0c244784c7997aa095c19d8271046209fa58eccb511d221cc323889902ee2ca40798af30e2e09c421a823d037e0ce238bc257118a332c478468f906e191c44c88e90d1e191c44c88e90e2e1c6e21588f08e2f029467f817718e62fac32583990b360ef463f468f996a05dc5e9856b106e2c6c0ce8c730c8a192c31c86670d1e236425884ca8d1f0ef425d80e106fa0e2c66888e5118a149433e4647996a23a42b58cff02ee0a3432380a519ed191e1468bd30ad62c6c63c819d18e517be317864508a913a667988c4886b09fc119827085e305cc178417982f205ec011417787aa05da178c30905e110860bf81ae882f1154658816c85e7105c0df84e882ef23a417987af19fe108465a88ed051e0a344678873113207bc648833f05b623c45ea88b91012231418e814d087632d406183d118ca236463980c90c8a160c0b78177035e10d447244e982fa1a3c12b8417035204a4138804315b512b6274855885e723c417988e911da15ac3d78cff19fa108406184ad119e07bc6328437163914ce24e84c98af21702179c0a511d223b42b587af19fe33f421082f3119e12b447844af8a8a0a12256ccb5073a309c20b88c5060e33bc65f441782fa33c2179c0a511da15ac3d78cff19fa108465a871b0e2e07bc19f88f10a8a2f5463288c518e6148432286470c9617bc31c86730cce10dc0d78c2702de05fc14188e5049e105420b82f309ba02242658533099212b425884af08ea0e1c30e85ba99ff07a44744cfd913223b44748cfb8ad631e422a4c65996a108c2128c65035d33e62b985bf041133de06384b30b3933d61858563065d32561848c9499e714ac17f4cd7885615842294421906e10844394bd584ae15042a282ff038e3342210c8e90f5e108446788f103b60c2c2158cd711d910864788421037e06ec0ed842b0ac2114c4768cb5073a2f5418488c518f633c444c4c7b851a31ea5eac42b196a2f54146889919962314678c25719d733442a682fe999710ac2908cd48c3f05cc178c52105e1108621d81db196a0cfc19c854105b623b44788809117210ac18e814d18e6191430f83d111b212c40648583076605bc0ba817306fa2394462842103660bf2660c6530c62101265ac8ed11d2330465a887307860f2c1e287af11b207b405d807f18d933066608cb5017621cc1ea8cca997732ec2654cc191da23a42b583030f5e07a467588cf051e3304677c5fd19db193422a4ceb862632d2674c45519cf32c40b540bf817e050c0d54cd58ad63352672c2cd190d338e035820f0491338623f8cdf806e160266ec5c90c15336e61782cc99b314ac2104cb5996a23b2666c50702aa101264ac5210856158464a4cb5906e23c4474842b03be21cc1818cb5119e0c5466b87af017a333418188cf19ae1ebc2b0887308a632f4328828b0bfe2264196825701aa09fc10d8c8699af0f2c1478cbc996b10ac2b081df10e6335c3d780bd199a32d42294cd7861a2314290842b0ac20c0c66acc9518e5334e294818105460c02668c2570505333e05e8ccc8d1b14d42dac5b50d1933361e18ccb80fe042a664cc9508a5331e0ba84290a3e105a2d9c1df0b6533161c680a299870e2c1de453b831214ac20f44cf817a0432264c4cf0a761322660c56d065d32fe2b7832e8b6731cc2d981a0997b15bc1978c5f08a531fe63f81028cdb17fc336403d807a083265dc66b08a932e6229866b8c9a19aa65bc4bb050532d6323867306060c344628ca18a4214d264bc57d0c0d325629a8c8d8ce6191a644c3d518d531fe06488d898cf18242dd4c6582fe239262dc5830c89315e02c805b03a904161e5810518e531160dc86548b3b040c265859d0cd930f600c8080987311ec64e4c2196c211ec5b6487b885611423f1c5f10ca11a6609784ef05551a5e1928c668d2b10ec6224693864e3232348c02918ad1a3e1918ca08d1700ac644427b863e09ea344c32719291a163f1887a865b0c641964357868a0d5a341c03518fd178625385e08cfb10f46324677838230f2334c3471871193e01a8c5a8c8711e4104420583e60812198c3190661094e0fb825288a710ec2294363868e0d8a15ec31d0579)) (q (ReplayFast.packedGroup 6 0x349419283270642198c24d8481045208c46438a5e8cc727dc69284c515420e541cf8a9d131a024c62642ad8c561fcc4fb81d103da0d5c30285790c16163c692804f090e344c039849b051a0a3c156866285ab0e7c16a47f393ee07440f683570c16163c6928aa91482013c03980f301f626541cf8aba8f770a3414787f28cc70b54171c39f06f50b564fb8d25064a0c8416a823105c518ae0e889f71a4a35244ea89c11286013c3dd41d193ee0c94193862b046a123411d8239045e011c0e88663128627244cd8d2b02c6278c03a858b8b16168c09d466383a227dc19283270c5608ec11a893f0cc611fc10289a913ee074419283270c56198c4a8847f046a08ec49f848d045e011c2e389590b1a34f2331c32513ee0c9c31582350476074449f8663041124fe0198d2b127d198e0e889f7064a0c9c315823b0b8e1824331893f00660d6c4ac46638b8e18241ab89f703a2198c4a8c325064e18ac11c895114b5198e1928327091a08bc0238c551351074619289f7064e18ac11d823503a2271423e89ed0cc625624f6c9c50052074423e89f7064a0c9c246822f008e08242e3858d0c1201cc1ab8a3101e603ec4c4839f151127160e889f7064a0c9c246822f008e18ac11d8235128627044e8847b1a961eee1ad860b0b1e01cc53280fb073e277a0e8c1d113ee0c94193848d045e006c009862b047608d44e88959146200a410285c70b2e25640a2818d0f76030c4c447bb81e629b405741d183a211fc19289f7064e18ac11a823b0cc7352c2c041d1864a27dc193862b046a08ec6a5848d045e011c4a189ed03a2299467e807283a30c944fb83270c5608d433189c5091a08bc00d801303a227340d3814483a30c944fb83270c5608ec11a89431a4a275411c89c913820c8c2ab81d103820c84195839f077e277c08780fb0f721eec17383a7137a34dc4ec4d4b806e00ac4a149e38232046c4e2812f13c529b60438089142634dc5414a65938203cc4ba4a5380560d6c6348072944f09741384951864a0c9c31582390476254411a89c9006e11fc513848d045e011c627858d00e603ec1ba8a64943f349453f84870462296c0f6849d0a22352a16aca5f144e260402782d4907320e432e41ed9a9a294c0f68261143d294e0fe8325064e08c464f41ed9a9a29b41538a5303da09ac53d4d4d83fa0c94193847708ea327c6a5c23114b609ac1308a71142607b468c4d078466341a6a4cd4908f211dc4e84d49952a11fc4f445db833604f213dc28d191a176c13d4d479a4a275424389c1093613141bb89de9a8b013c03a4c558066058c62a42d581e601ca0f6c323064a0c8417388bd115e0cac16a81ec9a8734544e44d418b3a345a69fc04f1a7b058c03a42a786460c9419382a7054a11ac00d822e9a330c8c1928a991a32291a04ac09504b934ee04380ac92bb349419283270902121c117805d12b934e62e482089a6f0c8c1938d3581420972699c6350ca934c601486429a5f129c1c34d2d846231ba695c029004e266a676cced0bd518462be861085bb0c9419082dc8c1f183c2bb4d298ec20b543b14c4182323102693c57f0b8d349619283271a471254033822e9a43024c25383889a3f022405844d189a20f8268ec08301610ab619283270642227c16b87f2825f0c8c192812f09de0ab268dc8cd0512225a68cc4e5054d231e18288c69a2f021c0584d15864a0c8416f48398c120d6a414c82b10520c1c41c4c41827631043214d13890e323a688c3250642321a401c805100610944054d0f81ea1d7a4fbc32506420b7c64389f69a1b19842e24d0b86460c9415280170419342633084fa9947328c2024d07864a0c9c113c05d044d32362598c8c9a0b0c6c29085bc98db06fc0e38c6c89db07fc0fe8280895b13b4256487380462b6c4394d03850a087c2394d018a06053c2024c7f83d2032463f845498ab01d462a820899ff0134015807519fb31a41aa4cf58a06053c2b381e502ce16a42d585af0c5e192433f840508aa145c1ae83c309320dea679c1890a561072069c0d101a6008a177c1730a420bba678c50b059d33ae2b0842508a533a62838155057933760a7850308051a36184868c8a7b1924325867b0cce145c29e84c692270b5c489441f82de107a668c2d7029a141415e4ccf8a06144c33f864d0c6a11540da8402999710943ee4cc983ca05aa289c5030a25244e0a689118ace243e0f28ce88f9f05f417f47cb921e0f1c3e547c58f8a247c3e883c712251f163e283cb079224423e2c7cf078a1f12662c4bb01c20efa65fc0db198902de05b838d07450bce0f58cbe820730c408142258ad607a417940dd81ba08941424c5b8876053c62d8454997b013410c48f1897623c265bc27f039a0b3a65ac51f0a69323614684ca98ff0ecc310c6210c950c460618311192531e600480b098db030c0d44c6582520a9262bc56119912c761a8834f083523c6070828491db030c0d848e986260cfa472c01b028918962dc862491b30b6c1a0871d8a86151438e41a18b6a0682467c26f07451a360b985210d1a0682462c47706b521ce12c82828f5f071c20f471984360a0413f85510e311c7610d82850e33073416645b3861a16ca38bc0e1196d1a3e056859d8b32182a0b2c8730d1e1ebc667816483db23b42ce87af119e236438b81ed118a05941e18cb50e3a) (q (ReplayFast.packedGroup 6 0x2b2c23d835b0c0e198430181110c16271449c843908862b0c1a88c6114aa28d420ac4d50b4e11ec1a2864f023213f427d81d902ea136c14e829b08521054184814d0c7618fc2f485f10b723344028861e94832b2c23d835b0c0e198430585a70c0604441a289c51272110c5208ac306a2318452a81f909aa0fac56383ef136e193c08c84fb03b2063c14d8a99085613f254cc4390886111448a890d02aa33740668a918c6216da520cacb08f60d6c301862909a60f8408d89b714822a361fb8ac694fb053c0f2856119661142520cacb08f60d6c26986070cc2182c2e484fd0a6229f41358a4094cb017c6384a5f8cf616da520c20913d528ee2d1813a946b0fbc4db4a1f8b2e313a50bc443088a27de05083908b47168c4f6c60706a927661ff83fd075e0eb462249c5938a27624f4c93b0c15033606580cd0ae5278e33d851693bf12c40648c4493b3200c56349d5818606ba40dc4431379205e19f82de9007110c40147d98fb2205640d88150856205a40dc4270852206a4e6c4e509fd271654b83f707d60fd44db8ac31596266e08d899588f60d62425c443084a10ac425466b98fa04da266c66b0999261e09583e88117265c23b899b130e022c4b9803506b6180c30586050b96169c2e48579132a25fc4e2899907ea176c4c949c58a8e070c2888209130625dc19f82e505be08c411e82af12f224fc49e497f8886044c08d8119132225fc27783e88117265c4cd898708ee0fdc1fc83ef132626644c8853109a6271404549c9825232124e2c1cf0a8e070c2a98037005625dc49e803d047a08cc1a08ce5130526f61a88c608cc7126c33180729337266c23b835b0c161724135820912ed263e4c7836912f1266e01b826b12ed265623b84451a26263c1b48c3312f1263623b8cde8a6f158429b49818a56062417f44db89b6148414e497d83fa07ec12347d98fb2332c3ed497b80ae085a4bac0f9015925b623283e092cb0f7c005836292c3065c623495d988608224a8c4c90411252e04480ac9293122402682169287121c02783608c230f843088668927f122465e4577986e15da49dc5a70275186604f80a105fd1736017802915ad116e12d818505f10a5610b82950bbe173a0e8c61919c2186404a8989148e00044d481d10562345452d41d1823200cc10a8a9903a229c410281190b7e171c08885a5053604f426e819b151a0fc454841d18066046400081d1025d085623e84d504120a6c08885be825f04bc2df820908b6115c14d85cd042904be2e58111025d074613181d08fe7048c3f9492f88fe00dc10447f389ba0f82331c28d042d18ae23f803706b518666888d428117326c27e405183ea022c02880108b0b1614305459386f2091a097c21508be0a6a04ac095025e25d41918325054a007c1378323064e09744de8001139a164c13a89c08b270c8c19383211122224c183889a825f04bc1a2800104c209b44bd85931302342c11e823f127626544be804d0d16122413a86030c2b172c10b459384d609844bd8001064e0c844c2897d04ea0cac449439982c60d62097c26d1311025614b809508fe11f468c409599be13a44c489a9025e0254509412f800228c4019812f151a08242e286610b8e16942df86290baa046c0fa82750bc22a0c2c984d3188e13f41f0842907322a422c9c2971a3113a6191832518c90c5e28884fa854f182c114c5c90c8507465098275146102561918327012900064fb82a70001001e044840907110006000800703a211e41148581148d08a60008007006e291a103c487009e126c03983c906c107b62438202800307b4000800703a211e40f989f71a4a0c5c103806b041216fc2e385c10aea16343048579045224bc53f89890c320d1c2438d4514da0d8c039849d03c2053c2b980e7023e048c2dc863719b9081e000800703a211e410481ed0002001c0e884790b8e18241ad85c70b2e26244ac8a6d015a28c407c8377151107b6000800703a211e44fb8d2503da29fc2438a31041217042bc839f1512080e262849a83db000400381d108f2082400381d108f213a2000c00703a211e400086150b92081a000c9f703a2001c014895d005e00dc0008d2514fe26241cd839f15062a241d3836083a307b400381d1006e2a520f6c1d1000e08142e3860903da074400382031a9108a6003802906b507b61ad8a94800f07b40e889f71a4a08a44f489d5090e164c4e8839b073e11dc4ec89df074e270400384c50aea195c24d459383da08a44ba803113a108a64fb8d0704520b8e171802b004a2622171c959006224ea114c9f71a0e074469282e283db07b4114826d13a10b562c9858900e508a60f6822913a209845094229845207b40e882d5152a27dc68381d112b228c450f898901e619742cb8d3a8c3325640278a7e85ab07b44e8422983da08a44e842ad8c320e1a114c9f703fa0c9c1928c9e83db07444fb81ed1a0e35244f4835b0c0a15e46838d4683db07444fb862b03da08a44b6894b12ba0d6c301860b0c0a17542cc8579093613144b28261072a0e7c4a489611276129c04980ad051a094a114c62b0fe627dc0e881ed06ae18142bc860b0b1e180c2ba8d25045228d40278669090e01cc24d83c9147634444fb81d103da0d5c305858f05a908a631587f313ee07440f683570c0a15e430585991a4a0ab41308a1713ee) (ReplayFast.packedGroup 6 0x12242438a0106d22a7a024c03100a211dc1a283ef0872111404480e7126e2b14025868b0092180c30586050aea172c306858f0b3215e41c4838701e2103c0558aa506d22814244804d127e085c67f849d09361414259814d0a1e1042055c487009e0eb4055836281cf00c4003861706b5012e028847707de25a41b8835b154a180c30680e7070d004625483a9001e01441f780a508ba00445578ac50112128c252804b09ae25a2073c3a706ee2ada025c3ef009603cc51e40ab893a01d4286850f1a663372025c049006211dc1ad860b0b3203c43028579126e10e40558191191e294c286850f00963112024c4770092039a008c46509520ea4007803100a211dc052843906b6180c30585750c52166416a8933156a0f6c4b1801107c20034005811d02420f6425a83dd01e2148c073c0e714a5148e31283b281e300c40ca80f101550f7605283c307450f664a1852c802324cc018847706b618142bc86030b9615d422e8439088a148c206801112862a7c1b48a01009a24fc10b8cff093a294c24d85050966053428780e701e23112008c523006211dc1ad86030c5215d43058467068a02942be83d90022033404383dc8afb15f4296c61f153d004622283d90a5a004454f804d06d228021eec0a5096a0e8c1e183dc8b6316c432f457d88ca11744b2452d87b20d7c2b942d589520ea4007803100a211dc1ad84a705aa288c13089ef0c161724018864285ab0ea4254800f0062014416a8477054e0d6a1edc0a509ad0b5623283a90952003c018805108ee0d6c301862908120f84089860d01120e1405282d507b60dc41bb89d7074e278216ac3a90952003c018805108ee0d6c30186290c0a15e422e849d00a2143c286846508120f8408980a507b6249416a894487b7070c0e58c8504d606ba007c3ef014a01445428a9b151e11d4269852d09ae18fc00784a707b6285413089d2801f10241a480070c3618742be85bb001e0f8231fc4450912121c316c9fd06d22a021edc92d00a21434287802f09a611d44ad82d51a7218b216ac4a30872129432a86350c9a10240448443088a0f6c1f0800b02a60484202835d06f60f0c16a845513b2243216ac19501e20b54055452d95360fbc54784d300a211d449684390c7e274c0f9852d08ba129c50a867d0cb219c233ec4f90a620994539452d8812134c23a8349000e186c30e86610afa16ec27c83db07c2120c24284870a5a14bc0a98cc08c7f11d420484d3069224b421c863f07b60f8400781530cfa001c30d861d0cc216ec27c8483090a121c296852f198119f6253866f84c2285231fc6290cde13e4298826b14e515ee1a4808f024615ea208c411081e31122f8c44514160da455645ad8886261a254c4a907de2b02254c0a509ae0ea40288ac909520294549847506b618142bc85f10a22143c2d6861f86d60e8a2d6c05107522b2423a844715622a4c1ad86050af2126c4b5860b0b1e180c2ba8aa706f6013c4a183c306c60eb41ff8a5300ea03c4079816718ee16b22f8c051088e11d424e44d786ee0e8a254c0311525111e2228489090e281c1b48aa687e711141b48a0706da01344b543dd8766188c25443a980a20fe44da89af011226ac23b803106b6182c2cc85c9016206744d3826b0c862672047c4090fe502360ce80b080a32a5c0288ce113d5014604683f507522a5c028899700620d5402883dd158e26dc54b89970062182c2cc808f01622884044863e87bb0fe404643a987522a5c0288997006202340c683dd136e0fcc6428ac3025229541aa8c970fe50f760288997011a06641ee43a9811a0f7454b8051132e00c41d483550c161664044808d08122b0c1f989b7033202c21d4cab3011a0ea41eec3f5158d0ea60288997142e288454b803106aa182c2cc808f136e01444cb8a171442021c54b8031088611141c880b10123005400f818d0289023e0288997152e00c40cc8d1680a301441cf8abc80a32a5c04683f9136e00d41fa8ac706aa180c314860d07da2b0c08d805107362acc20483a707c211941c140518be211145558369141207d430386410c0618a4306860b138a0f740a78a97011a0fe44db803507ea2b1c1f68ac302360d1449c843907c2119426c84d7080a18dc31a805115660e0c1c480cd0752024432a85b9088e07642164051888a0da450481f5138a0f740a78a97011a0fe44db803507da2b0c08d8345127210e450b8a2106e201444b7815f009a16e404780108be302341fa8ac707da187c56143dd8be22a5c04683f9136e00d41fa8ac707da2b0c08d840907ba15f44f6463f942e2aca31dc05709160d82046c08d152d15ee2be857a811b2b2c0468035136e0fbc56184d30062265c002847b07ee2b1c1a986030c520f8430fc4090be30e6c559408d959611ec1ad86070cc217c426984fb159617c430f813307ae290404683fa8be707942b3845107631f9428b408d88462714269847b06b6180c314811b07be140c0a786070cc2182c2d3860d068a24e421c8c4709fa07640ba851f0aba0ec428b816312de0ddc1b88abd155602341cb8ab2811b11141d3808d0d2a2352046c08d00a60e1c2338010876305d433f86790be606e42de867d011a0ec425183868c3f2b2c2f884d3148211ec1ad86070cc2182c2cc89b709fa2a342218445081210a4559839b072234744cb45f19482)))) (q (q (ReplayFast.packedGroup 6 0xb54153868a842b08541f685f0842b110c1a88c6100920e1406683a91a6217143308029055208542e085790b7e044426a84790802006c21c844509f613f462082b90a1e143466884db06d217a451b86530982126a1c2c49907de054216ac4450c590af626e829b07be33a42838ca28553046c08c82a902ba13bc02442b9819a0ea401484790412171c304835b13f905862228384819b058406642a98886044c08d83e902b90586222836906da280c0b084c513e50586222836913fa12640b0815108ee00d41ad86050af2006c24d416182c21264099819082c30aa423685f1045a0dc40b0422d8886134c26a815d18c201220b0c22d13ae07cc2f88475055211ac00d849905720584007815106be16b404b815d153e0d2c23484a704ce28620b0c22d13ae00cc1bb8160857316fc23a8209006e2a02154ca65019b03344eb822d815627fa0b0ca370036032c55140cd88f2337c54040cb88f225440a940ab846600f2024c4450199006e00d863e808f046c1ef813b07c213ec27e814f0a1e147c660401b82c200d4243848900920b44200848508ae117c2308463090210e422282b90be20d6c301860b0c52169c00d836918e20dc402383a9057a27d440d815d02360f841ef8359027a15cc0ba814f080a057c1ed80cb1521006e0b0803508ae01242438489057217c41ad860b0b92180c08882d1090a117c24089ff07ba0b541d482bd14961394154801b045a082411880aa857b00d41ad86030c52044408c83590536056c15e85eb07da18d40ae840507bd0f7615782bf1496046414d42b982c200d41ee80ab090e122402484850906115c22f8481193a143c15c89ff18e20dc41b58c63008e0ea452980fb13e50ae601a835b0c0e198427e8c9d05a2100421c844506d208c420786530bd2104452582b9057e2192208c03506b6180c0888119053633441ac440f8462110c28f886c880311144988369124d0f7622b858082c3115c24c816087b3343410443ad8b1216821c4c03302750e1653a836913f5058608f8cdf01550336525836913e90126244848706fe0e2440d8049075203340ae811b075905762228a0506d22a92066c499070a0542024c489090e0dfc22b845f070a01241ec80cd0be2144464e863e819b0e242438385009212241bf863f1036121c1b88aa507b2046c498848508ae117c230846308720d6c1ac86030c1605840ae86290b4e0f841ef813d080a05d431b85b9019a0f6e22288d507ea109c22343d9806a18fa1c4c489090e0dfc24081cf0aa60b2c1c2804907b227fc1c48033004e02ac1ee895e87131224243837f070a01241ec89ff039e154c1658481071202ac1ed83dd846631d21edc3850092121c244837f07b2292c08c83a9075b115c1d643d98912115c222836906e227d44a38119075b058c1ac863e875311144af8369128d0e161fc83848713115c10485c70c1218fc22b835a870b1264099811f01561224243837f08ae117c2f885110c7e00dc64e437f888a29841b489f886bf11144c742d5846e31d2114c5cb0b0d06560a88129032a00fc061814481571114055420383ee09d42f04195801e022a0c8c3f902a1054e23c8202812f110c22280970721054608f899d00a226344d5410583d20412090c12110a9022e045898a823f003c08f826d1315047e136808a801f01442218445001e285c08f8397072a0e44041819102a226fc50e8a1504d623140a98a108323029402881d30386072c221803113a62a4c5458a33021a09ac07c84c50f921f340d784270ef5054622184450722020c1ca839700a205444f08ab9151609ac4628a7702a7182c2cc808c82a3110c222839101060e541cb805102a2231430585991a7603e44e180f904d602c4517819d147d054605281c30396274c549826b14e606bc0ce815101f228ca0a8c0a500a2074c0e18a33021a13143bd4121923a109c490411f805e014423c81210c160d6c08f4121805e08a4028411f946600bc0288479001e110c22280e70b8e165c304839507220d6c0418975151504760c680b081e304a40a240e7805e190a008c3a70c75003e00783f7002102ae244848700ab26ec1b489d6809707ac2b7833118be2b62008c9ab0062014423b835b001e18142bc8049073a26c424d84c51341003e05280510386072c21c84450752003c4da89af124606ac4dc8349011211d44d5803106b6180c30586050b9618342c785990af20124008838908ce128c252804b135a0da41b8899f128201340788573191e01d410c81510a1a144428785b102cd012e4dc89b5135611d4018835b0c06183404480a50386072c0d58011071212942518467070a01242ba8349074e0ebc4d8805500960d8c02783771281012e23a803106b6180c1af804b0ae501561eb83fa8097054c024847500620d6c30285790c0e19044918439088626cc1a88c611346047c0258503191d012e20186370c6216e43298195089610b2008c04908ea00c41ad86070cc2182c2cc86030aea02241a489230872110c204840f13660d4463089a303f21354008850d0a1e11a4251837f0caa18d40258401080601541b0404b888a242c2138844809311142448487133e0da44d6401189aa13e421480b0801f12a41d4805107de003c1a28477006200440248aaf156a134c1ad8603009611a40f981f713b6098450d404b888a) (ReplayFast.packedGroup 6 0x2bc22a40b38a0a145a057c6490a0a278a001c0b3000602ba296c7e508a9035606a827e898f192c33384c68a1b09f425e4229805601344a4822900e513e60a7890e89b704f426bc00d0161134608c816089530fa4252c04d0c06182c30285cb0b1e15e433144a383f215ea1ccc4770731121627688728903322c681441783ca105a236c1e518b511961468cf688c711bc34b431788ea0c5a230c08701190af61e38c7e84f712cc13d422587920892096c12d0579040e0f4810288bf00cc104444b88ee32b2223c03106b502fe21b80be86bf05641af4413806e1732177c30905dd10460ef8cd6881f15bc31e44058266047a200c08f14110ff60dd81c702190fa623b835687bb121c1b143db88f60d6a1e7c38d01b60eea1dac42b19a90ece0f788e88577141415d43a988a618841da438582fe10721c1c1c5037a06aa1afc22105990b5624482168483090401e42bd8396072415cc4ad05550aa60f1816682070a3406383cb020631ca153c1f1099d08b60f483c719d508562b38512832b19442ff8c5c82c3135414d415d8ace07942f78cdc819b046c08c8a4e800f12640c88007019a274c23c83ed151e046c0b0898b02ba063e019895c82c3001c06689d30066006c1cf8a8b019628ca066c499023e001c1f6808f008e2a3c08d80ab12b6009c0668a5d02c6162c69f415d83320fd454940cd823e0574118804104d6262c09981c3039629cc0d481971039001e24c8191000e063c0b08477006a046c1ad860b0b4e172410481950279001e00382d1031e05840238477011e126408f80ab006a046c1ad860b0b4e163c69f893d07ea0334103c199027906561fa89770332279a003c98d02c2011c23b808f0932001c4bb8983023e02ac1188035127a0d6c301860b0c0a15d42c785790329001e0c78047011e08544e580070156254a003c01b08ee1264007802d06b618142bc849d09361594305858f0c0618a43068575023613cc035804f1286081c1b18a530962144c06483f50cfe0334311800707650856023801b08ee1264007802d06b618142bc849d09361594305858f0c0618a42ba818f02360584279808f08720854492822d128a013c4a18d4506c6294c258815b02be0ff428980c90cf21a042dc85bd082613641f0422d8266070c0e58445046e0ddc1fa89e113ce06ac0cc881f078a208210ac047003611dc24c800f005a0d6c3028579093a126c2b2860b0b32163c30186290c1a15d40c7811b0266058404781c3039611140558231032a0fd44b581ab0332001c40f8821016612c41e28c7e832b006c24e849b0aca13cc0278d45040e0d8c0af85130cfe193422a886e831f0584023847707da13cc047801b09322644007802d06b6180c30586050aea163c2e48579031e127424d856501ce27940558969009e35141b18cdd0a26064e3178678831f1264007802d008e11dc1ad860b0b92163c047802d1a7e25a410480ab13c905860238161031e00d423b835b0c0a15e41f6808f0036064c0ca896901560ddc4f28153156d065623b835b0c0a15e4305858f0c0615d4103839f156d064e1f68a3c831f12640c8416189320644136803508ee0d6c30585c90c0618a41cd811b0412276c1d089e70812134427f415d8462083209bc9e70336273a047c49902ba05440078979023e26ec1f78a0508f227f409b835b0c060fdc3148a07012e28040ca808f13e9057602389fd093204dc23b835b0c0605745038161140a0e5c500860b0b4e18341d0839d12f2280c4b08089074e27ec1c384a704ca27c20aec04713fa126409b847706b6182c2cc86030c5218340b08a0502ba063c0c98a0108120f842328383074e0e7c501419382c2281424c89fd026e11dc1ad86030c1a18a430585990736063e0ae89790332001c0c78a00800f10244b68006831f285c68b89f082c327f40238347093211dc09b835b0c0e198430585a70c060444221835118c227d40fc83d702ba249c21c83eb07da281c50584d5031d0576221811b023228144de89f4826f00d401b811f13750336535896b0093009c69f4047808e11dc16a4047808e05741f6804702ba1114024836905aa0d1406683a90d16181c330860b0c06126410a8055023e009c0c983eb140d011e02380cd0752085402a8499023e0b541a2868b0c16169c222804906d20aa4013813d07ea05845034047888a01241b4834d05aa0d1406683a90d16181431386070cc2182c2d386030c52126410a8055023e0aa40138401087217c40c9822d07be0f8409b815f02b63274623850f0a1a05d4023840506d618dc3178a030b72191425f80ed08a20f3a09bc2d50932085402a811f05520d62024c2d5068a03341d4868b0c0e198430586030932085402a811f0552009c09b8193154e0fac0ae82a700920d644ff80cd0752126410a8055023e058c1bf8231057e0b82153c3450d16180c314811107320d640ad82bc832717c42d3811105aa0d141548133080210e4221842307f60d441eb8c61045a01240fc818f8c9e32741ac84fd0536063c0c9841508562a6209bc9ff05aa0d1406683a90d16182c2d386030932085402a811f004e0fb40ae83f5154e04dc0b1837f0462083400a82a705c20afc02442a78c52110c222808f07222a7a09bc2a9026e05860cd819902c209a41af4055888a015210ac21502ba0d2c06683a90052)) (q (ReplayFast.packedGroup 6 0x186a248c4910a19174633685d08deb024c697422984ea08a2115c49104551bc6610847d08fe2f9a34ac4d309f91a1e01a8c3883c7078c3ea88108c3715b419845d18ada132a2dbc56b197516be1c583ba83c71f540f181dd0fb516562ca8307061620f22cac8fb060a214a0cfc52102e6067c29a4557825613c2178c4110fc60bc214ac48b052914b62b3852d042901be03787c288a7155c2aa825d013a02640ea441f964a03cc57843b183fe07ec13842ef80ae0862059c499016501b62a2806d07661e64036886d0a8a0ecc3cd406d90da15142a8806d0f6a0b6c19d8341061a075c0de82cb052e0ec41778823051a20d2177c16505de23bc47388c3192a01ca177c28d11361eec177889087631db40b287a10f621eac177c2ef0fc601ce2ae887a80df107c3b983090f7101b6436806f0f6a0c3403981650f6e01b445b828d111d01b6036814d063a20d444b88c311de031c0b9855d11ce03be215869480db0b5c3dd83cb00d901ce3af879f0f5a12ac0b285f10f561894039876c815f1a1c178406f8a8a01bc168833b190d01be07787bb01de1edc07781e902ca02bc436854d076201bc2a2833f0376153413082ff00db07a429b8645087601b445b8835112e230c18e814d018e16da1d8c79901df21b43d5816510da17c42d7879a815f16543dd8595015e1e7416883b10a8a0cfc0eb816510da153422987b700df0f2c07780fb0ace01ba229c7b70f3a0b44229806d116d165643687ab015e1e7416883b102ca21b42d743b1815e0b7c3ce40af90da05942a284990b2a0cfc0eb833b05a215342e887bb0ace0ec407d80ef079601bc05743b187621edc03688dc8ba3151424c859506760b443d585af8f7a1d7a2cac7610ec61d743ea85670afe0b5c0a680b30cfe19342d78537199203ec3ca876a8aff1d943c9451d8a3a0bfa20fc30706161dc2075c1eb08a901be21d8897116e17fc41a831f029a05ac3e485a911c6160c218838b083d01b60f485370c9219ec2f486450ace10ec14686f50de2208c447831d029a189430d861f01661654075806d00de252408c85830afe17423dec545076612ac3b6879f0f5a1894039c0730f611e76126824700ba124a3b2c765051e1e72316c7990f35114e2b3862d0c35040608084528f6f1fbc14688068f6b1e643da43b18ace140c1d847b590da1e6a3d9c37904891e8e0b287a305b21d7a3b2c76511e51e4e3d987930f691da63b48d2905b20b5c3d947698f821da416987b68ecb0a3444f40af8eca02bc1e588068f77225414688e68f3b0a24450479385161e4a3cdc7950f211e6668d828f051a224a3cac7950f591e5e14788b68f2b0a2c3d147678f2a1d9c3cb47638ec61e623cac79b051a0a2447f476b8f2a1dac207879c8ec71d8c14787be8f37228c14788a88f331e643e647678f7a0a2c3e3476392060a2445547618ec21d8c483828911591d8e3cd88a68ec323143e840af8ace02bc0f484550c9219ec059880f051a1fc2057c5670eb21d840ef80ae8ebb1d9c3dd876305161d723dfc28d11491d9e409876705121fda3b2c7f510320a343b247998f320a2c3df48c58f361f02439c36700d121b603f810a852b015c14a46438856190a12dc25b0145219611e8233059921161658237059d027604e825c9083210447b83091209042e1ea810a9043035c1dd45698ace15a4481481f8a06141447a47d583d6077c0f287d4803b007400c8013044230bc03444639212210c18488f886bf0d7c231481190220764420410b817a042a340cb9d04ea2eb2237c54d0aa211bc34044938aae15342aa8545092608ba404c22f048d1f960e383008d0f1a1c650468b83121a2a3e4c42702ea1a5234bc2d7111d18f618e863c8c6b18d42fe468b886230b2340c4f107ce008a29cc4330a7119f621183fa8cef0b841a0461383fe07f41008cb68bcf11ac25e45b782e6160a0acc2cb05920564115458d8c2616da0b3c54d0aa20a7c0b382ce8a3b06ec19f42bb86ea042a0b3c1c5060104d61f1838b083101ce0f2843b0a0a053418e85650856114432486450b5617a468285bd02ce0aec668851d026a009c14e804d00e616342f34671807e0512331c437036119660fe82010591194e2628c3e8b6b12dc239453987c60e12277c20106a213bc239451985b6236410d867681ab07fc0fe80d48a2b146429c8514889f07940a6844e833f16d40cf46439012328231fc561121d18f60b985c88a6f159c22a444f9966113a201c8090a6d05560aa84028c5b338c4894625829a15944898cc9098a16bc33f80b28c47314c0b5440f88560c2c20744c7878a07942634621829a243a30fc14d057518762b3861b83ca33b466844c78ad6131c22a46158c2a16fa080cc310201185e245897a865b0774185832c836b00bc50f8d3a834300bc50f800282db05d40d08cb482d305b40da81688aff05c42bf46138bd20aea031c36900c609fa2ffc8d70f5a0f1c47345f182ca1d7c16b879e8bdf059445b82d7100d17ae3c687890bcb0f143c545e18d320b3a2e7c067045517361b4837a8b9314140a68c448b8b017402d82ce8b77159c0f284548b63179410b45ad8ba2184c62c458183d616022cec0fb14a5165665984548b17000c2ce83528b0f03cc529440f95b2317c20745818ade33bc207457d83e20d021d8c3b108a915ee2ca85ce815f) (q (ReplayFast.packedGroup 6 0x8b437c831f069e0d4421d81df08561144322864d0caa34142c84533845a1be4259873687a70f4c410422d845a14cc38345df817a09c2299c0bd191108b62ef822d086e1b0a1e0c30f0a6508b638385df045a1bfc28c86d0845b1adc2d986a307821c8438181db02e61c2422080c9042219442188713045a1c3a30bc5510501177e35187070bbe07bc1e086b10a320c4c19f855b0186185c0d7816f0b1a1c4c0f4862308a91ac62bb83c1076616cc2ad86db0dd21bbc37086d70dca1bac22084b1045a147c18d864d0caa140c36e467583d216da2efc7070d8616cc38987030782185c2ef87208c47194437f87090d6e032410846178c2e1d441e487428c2f0f1c1e587468bf7150419f40af861202ba266c5210999177e64a84108baf10dc36345c38a061cc22dccc1719c22e221e0c4bb07811646395851f0e361cca1e0c34d069e03841e0457782fe2c7229bc0e1185514ce3588adc89d30c2c41444d9918e20a212dc18504b5133621581df18ad0a2e434887105162162265c78b051a217a144c6d90d3a0a2436444c98fbe0a343ad44bf96ee30044c68c0888c721c4434828f0f0502be2b0842b015d0c162318305107e0c2c47e4305860a1e4a22ec889078e222a22cc1bf0a8a0a0a1b6c31319210c9e431828d0f1d054e0a984c901cd0b8e11e803c84a7069c33840ad8062021c05685910b321754305825308b20d6a16ec14f0c463402152c1e90a6d0a6e26a829a800b32ac00242998a66039a0b6c42902d90236044808c852317ec33384ca84a3086c172421783060f9420d421380761362108c31d029a16e2104c50905ca0b320d4c28d096615ac3c083cb099904fe09184be825f154411582cc823b0e441d140b588fe11e460240a983fe04fa04ac179035102462bb8216801704741818a3103820724193800b04c209b450986751312024452384e9135206a40cb8822812326240008323064a0c9c1738251113a175c1588c3714b60b74000823d047e25644a48a94801704745188323064e002c33a826704ba26244e8802f003e08142df85c70b2e0a445238095012227440178327064619d469a8d1f1505025619383230cea34d4541808906920c0c00081f503820c9419089a9016a065c08c80a90ae60a24108883a8017274408e8323064e02545098d3504ce2a0c12e8989069202244c4802f003e00041488a470412081409785bf0016172c109429186460c941524209931228c419183271122000401782050b7e172c30b8a7f05321e644ac820901f20db454442098b86177c2e3859705220c14054409586060c8c193824f04e2029404a8a4705ce224208eca31000229c41328a130cea04744ac804d04de09ac4c482e308ba274208eca3114e20474132800104de09ac4c489d114da00bc104411d94e22a54137826b1312274401780e70b8e165c4c48a6d06460c8408e83148413082402b837314fd08265098001041219d60008275142518563ca8aff03362c5a244c3530cea0c5a14dc4890562127432b85cb02220864005829a83ef1eec4f387af080a047c02881f70786074c0e181cb147e1314136810d04d6264c0d58a7901f2065c3bd43f380620d520fbcab915261ebc02884770f76279c08f803506b6180c1ca8ab107e6264c30a8a1d012607da30ac7bb04be279a1f9ca930f5e014423b87bb13ce047c01a835b0c060e54558808903ee098450e41f795261eec4f387af023e00d430a8051003611dc1a281f7094e15cc23483f30e9a2a9c5648057000d1ee60fb80870ae51ebe54987bb13ce09044b5802b06aa182c3dd89e704da264c120896b0b321ebc3dc47bb99c22a4a3dcc0ad1a76022450e8a1715611ed634783568f5f03cc51f43d988fa0f6434a46158236046430a474d89aa134c30aca5110362b02201c561080516c626983e088bb021c1044457830604c2104c20908b2115c2d882528413082430a85bf08ba175412946158c2a082221fc43f0b19061e0c387b48e9707c419c443f8f7210ec21f874b0e9a10f448a87af026a11ca3d7c43d087610fc48a838b087a10ec21f891507860d943d747b9887e10ec21e843112291ede0c4852b05f91ed60c180228f5f0ee41dd854d0f5d02ee05d83a28e37062466c45278a4e11ca308c0d7077d17e621e843f087624522c6c441087e10ec48544d98256008a25fc4dd05350946173827504a1045e1e583c911a9045608b811502321632117cc23045d102e27584e70ab10a4e07385c30bbe0a4a154c4e109be156209ac527026907ae2b781eb066217e433d85030a2e17f43268455029e1c6c16c85030ade07ac21d8319078a131425f804b066217e42fa85ab0c6216f41548d0119ba1364205811b009e184238dc2d90ade07ac4888cc9098a1c6a265c4b10792132a3cec21b0e320984123479b8a06145a3c6c1cd077d1e062b581e9079611520e8c1ab014a0742197c32f10c21e341448880865f0cbc147828b0f010cbe42e828d0f0d0a1e276802315b60174142413f83fa0a1a09cc1e7065d001e0038050800b04fc00281388f3307cc0268d2704091e560cc819d16791e4e18388548b2b165442045698aca15a23b9c2d70c3d14e629385388b9f12542e7477188822762291c4410a451dae2b384508ecb2fb42888bee8cdb2d9c6708bde8457017411545d18ad632e4265450d8ba2) (ReplayFast.packedGroup 6 0xf4433641c98e2a072435087110e2a07a4054828d19f507460a7814d05d907262418468838307240e081d085130a240d540df81be008a196c3c90bc90bce08d83e0832b147c21285bd0c8a0652176c5ad05dd084e1f384e5026102ee05d821285d702ec29341878176061a04ac0bb01290a1e05d828682f302ec0bc42e98176336a00ec0bb00390b9e05d85b4856f02ec24240d38176034a15ac0bb09010ace05d8c8a851302ec45c427981761a4a13bc0bb185d008e05d8022845b02ec2394225886e0c4210ac41d023905be0ef816e84030b5c31241e786520d320a3c471028d077623d8446826b10c409a41b7817609cc0548ada833f10f420a4189863a17220bec309033d04060f4810082df1584321416d88e211ba0a3c50906bd04e625884c68207159c66740cf81be21ca031c71700c502ce6938d3080430084059846502061c7a059c0b30042051c4be81fb03fa0914067816d027205bc5ca8bcf056224bc2df85cb05de0dcc5e8416f819e02cc010814702da04e44be81fb03fa09140b78ce1173d05be05481ff056209d45d7892f0b7e172c1778373176104e605481fb03fa07fc09c8b5e82db02a40fe81ff0d022ef20a3c71f0762030c2b182d102061b040ee832d02da17dc339870d03121c04290822d0e2104e65ab827516a1040e18586c0819f02a410081fd03fe2eac5db8275173500860108704816702cc01086d8816702cc01080a9063e09cc10081fd03fe1bb436a80cf0ac610cc144869d172a28b45d28bb7018e079c09c827705d217f42fa81b91a0a051c15b8501059e1b4a067c6ed060e1b52059c6ed004208040ff82f902fa02cc36c830b0d7d02ce010820103fe0be40be81890db21b7c35f856303ba05b2010c433040207fc05980cf015209cc0fd8021056902ce0598103044a0acc393855f0d4a02a436281db0762029410a8724820702cc054831f0e2a12cc2af86a102ca1ad4063850503c2040c0b787010a420b9c0db853f0cbe17742f6827905d21dca173c0a90966031c0f0828d063e28b42e4416f81520c7c10081ff03120bec17c816f0e19040e35080b301520b9c36083090e0206241d88351014a040c38842e7815209cc10081fb004207fc06782b58186289a059c22505661acc39480b30ea90ace10081fd05b60b241638543037a0cf2059c6bd03c21d5c2b280a90966031c1598753079602ca159c565015212cc18f820103fe062417d82f90e9e05be28d816f087a1722148c1ef0841089637180a90d3a1b9c376828d03d212cc1e582250daa0a4435f81ef0ba2108c21286df02fe2752148c52106120ed2112c3cb015208040ff80cf18f6104435f41778a8a32c2070c545037e0d02054c6cd015207ec0fe837706ea0922059c5bb0c9217a4328864508760c74282877304221c0417685bc81531bcc38880a901aa12340bb83c70d5d02a637980a901aa1a82054c6cd0de613b42a886130dfa1bcc38880a909da154430980b305be07f40fd824500d61ae44898738816713b40ff81fd04fe06fc2a281fb06820b4438a86b502ca15ac48985bb00d61924124867b016502a6388843b0de603840fe81ff0ade02a4148828f056a0bcc11284ed04fe154425580c50c260acc39142b58de61c440548291051e08040ff8bbb05ce2ea2148c291060e1d52148c4ed0aa2184c393858105a61aea054c6f30e2202a410081fd03fe13b413f854d0fca1cba0bbc0e10e8902a62b780e1051e02a40bb82f3044a1cb40c4873f084a1d22112c28f052102a6070830301521cb41d880a504490ace18e820103fa07fc147856d03ce2eec5d48b9905d20bac15982b51889123637980e1091a11a623486ac891b1bcc070848387960f243a04469878a1aaa054c20103fe0be417d81c70a9a02a209cc3070271038607084bb015105b60fd81ff04e202940b6446581860ec2219c1fb03fe177a14ec2f9037617ec17d418983120a72039c1df00e508ee246823b18e9064e3cd81931a01109e23f847716d5103e01a866b06b50d463608711084e1c321a7c61510ed0d0e18488d0861f2ca46078199168d0a7610081ff0a560c02116c42b0a6908561e5846481d715bc07541958ac21142075c19501d503be23b844b090e319a05dc0bb0e41033e18784d8817705942ae829d0d6e0d0c11680bb0dee1c4c10a82d10e16053c06780ef0e1e1f241b686c2842b1adc20781650aba1a6c14e871303ca1c2c0a780cf01de1c3c21287c908a2192432685ab0c6219ec10a40ef853a0d3c1a8871b08661c0c361817301dd103e1a783510a42147c381871b0e1d0d0e0b2869b053a0b64389840f09061b0c324864d086616ac318867b0e1e147c212870b042b10ec2ae83430a06053c10a8a7d19ba1e6c32a8cc909ee13d4234448395b21094207870f0d8610ce219857688d3009c241811b188e167c2ba862908d20f7c25a89431a0113a66708ae289bb33845ae431996ba33845df412389ba048a14ec319063e08b437b42558b960bba091c12305ce0a742ec825489b305f417c440983e600bc0448cf8869b13a426c40cf818e033c351834d0e110f4e2048d2085df122c177434d869a0d3c1e940bb8e7a1cdc05d85330bad02ee39a85330d8e15dc39984250b2214cc36383d5069e02ea2c8c22d0df212cc353869f03d20f2c2e845338e6a14cc39d855d0b86))))) (q (q (q (ReplayFast.packedGroup 6 0x26c41a0810f134203ec3b4413b85ae351208cc81b07ae00642218445000a24ac5378a4508f6312c26a8683023210f45a086030c16181c4c18375022219841cd8a6709fa067c53183a708562432002c81b088604ec08c894f14ae058c23d8815000904ee0d581610b3e180c09d8c4b035b058c4b841ab929e295c0c8c16313290586088819109aa0584268419192e2058c51d416188f6312c4ca860705ae3422081c1cf0032154c211807107f6206c165818f068e110c2228a5d13562a6c52481f90232040c0b0895b009e058c09d859f0ae6020c1c88a850112024c4c582671429058608c801914ba063c11d89fd0916015c15881610bc630dc10c410393560334019824113a501c60388379019b033401a802b128103364d5802712b501c61f6818f0032108c0e181cb088a033452e89ab151e046c08189d304d606b4539819b027a16842c4837506f22a2c4ad804f02c601c43ed83c70fad040e06689ab07da2a3c08d801914ba063c1bc895b02c6040a066c0cd19c20fb44f2899d023600644e5837906aa251430581631275033613583550c16169c2a381c300320cf41f68191190e27344d280cd14b1064600c81cf0aa60b3411a8af4831f0dbc00c8a61150206441fc83ed135a2a9401a811b031e27a41b786011359063e1b78163031d06461b7819113ae2a0400c8a6108462ab423d81ab07f626b440d8c4b1496180c303811909aa0444330899509a20b5c27d41ab88f60dbc1f78aa503560d6c303866104d61a542988a7483570dbc015818e83230dbc1ea418f86f2257a09bc2b1027d040e1c483ad0091032e12a8602812f0ac4177408b8076051200cc019041e022c04b80068117022c222801906d2040c1bd81370196054e2a381c305ca09ac19f41378206111400c836901160dec11880cb873e01441a880ca8207025c00c40cb88220ed204bc23915e9022e00c837700ba08dc0208039017a0202020c42303a6070c2218445023a005408680808033025c101804105a20064045819100a211e400d84f30846070c0e58133006606b46708a731466066c0b280cb106620bc0c7811b0205022e028801b13a6273c4e1847706a6182c30285990af2126c26289e1073e0e540c8808b13b600d40464019812e0104101801907f2108c0e785470386072c2a984ff073e09942728c8303560b3c18a8377049219da00cc019012e01040288a8b08ee337c4f0401988460f0c46783c30406025c028801b00820644099801907da10341cd808b02a633845194019840604dc00c8ca518e104de22184450721025e101804107f20fb41b7837906ea103409b83d5082a025c4cf89ab1342250402b847f0b3904de09b83750846233a04bc1d306ea0de40e18203021e01041fc83ed06de103421181cb012e06ac67083b112b510362218445137626744e989e513ae27840fa8035068a046c02b83550c0615d42b9801101060e444ed413784060fb41fc8041026e0dd41b7820307da0fe424c84f305a2338421181c3039606b421c8443088a24b44d589fd151e29cc5408a8b0336059441688330fa620c40e88515075611242068a5e819b03342ed4137884626744e989e5026e046c21ec0350b4604f2210ccff12990f566708a808407074c0e1820308420f541bc810e886703d43da442184060de41018375084110c6670895a88430104210854703860b44218813303a61554142843b067e0fbc020843d086510ee21d8760887b04cc211854708861114137811d082a00543e280f1076610ee3ae876319ea1d9a219c0a90406153c0e78553059e13c4170849f045910c6101842306f2070c0e98375088a10ec1cd8109039606ac2188553039e0fec40d82cf07ae12641688433087a045c3d584250f6110f622285fe8867110c219443b8406108c1ba80410aaa074c1d1828503a60dd41bc81c3021e151c210862d04de0cfa210c6f1084110ce21d8433122a212c48b443b888611143e589188867110c28184330c5e19e428a85170ace14bc48d443382aa3374406443180822afc54589e108fa337a1ecc02907b110a626984d5085227921dac423086227ba101c04100a20d4421183b504061044218c9d312ee003c099868307f610a640d89c68823337c208898a840701040288351040610864e18cdf1465080e200805100820e7c1a8801b04ce0e6c20a84c50936195c32e85d50c120d4c50a8203150910565458ce113c11046028800f005e066407385c7031e165c26b43b580a20d44106c9ef19be2a6a020c1d30386010411f823d00a2100410683b5009a104408384151536290c4cc84770b0d1056028811f080a108c1fd881b0396070c0d5808b0332105451980f30ed9105623a8a530d0603cc5124411808208fc10684050846154c0e783fb10360b3c13485470386205a1dac40508460fec40d811f12e2256c4a7868304da24f2106c26b04190ec62218a3313160664079877f0eee10943bc420d8a8e070c19f82df039e154c4e682ce80830ec42118443088a083400a804106ea04721d8c423039e154c221840505c20b3c4de89cd07f5011e026804686e70134027804686bf0724475435188ea11e44f741558a0e0552176c039106d094e094825283f7046c1ef41c9906610a447040a9839202a4350828d0e29072635081c903f61c5438883cb05d90d366708be685db) (ReplayFast.packedGroup 6 0x180c30586070f72057c31485a70cc226fc0fd83e1188e1a5450b837502ea147c2ae89db13c20424044877101ea1aa42b94055803226741a28025124a00140fb837308ee01d40af83f507d60d6c4f789e50c06182c30384290236183431485a70cc21a1c0fd83e109fa04f43dc850f02ea147c4df8a1713b602242b9846703ea0e1c3b88054805333840148019135500a6218802903e6013400281f7072e262c542834901120fd41f58a9b151e11f408d808f00a20dcc059408f800a07dc1cb8a8506920dbc540804f081101d600281f713a611dc65489e507e2206c4f78103138d01c600281f719522adc1f8881b157e040c526404d800a0e840fb4047808e00141f581f6808f01d40238a69000e01d40238a6f09a6254c00281f708720fdc52e89a5019a11ec61c83db0236180c305860706b2172c31485a70cc2057c17981fb027a13f40ba855d00e20d741bf81931a0201344a4893f0c6e294c063821080e300140fb800700ea011c53784d314ba11ec4a983f7019a0f6c303866109fa269408d860b0b4e04f4301862905e6147c61c855d02ea07ec281835902b6057c30286270aea24ac530807100a20dec4a183930ee2298a038c92b000a10e424c83750a2e299c33f864d0372114407683ab0799011e0388097011e001c0838051023e011c3f6858f0a22182c1f48a9a820f0dd41368007000a07dc1f583f700e2041c04b81d3038604246878973131626644bf8190820f26c455f8ab713362a2a038c00503ee0fdc04b800700ea058c08c811f13560dbc23d89ad009e294c1ba80711361025e0038971020e01442028511000e25c400281f707d603344b484d3012d041e0038971011e01d400281f703a6151c0e1844507d60fdc066895b12d2250423d811b09a60d041ba8359012e043c4b382d90f0e21fc1e3887c811f01d42a381c3068200140fb83eb000e01d40e7855302ca321c166823500a2047c288897115362b1408d839880eb00140fb83f502a608fc08f82310802041c03a805108ee00d400d84a912e2041c0a9823f00a211dc1188401023e01d401a801b09520b4400281f707d625a4269811b08ee00d400d84a906b6023c1ac86870c06182c31485a703f6311c0ec82dc80eb014423b8035068a07d400d82d1000a07dc21c894d12520dcc0038a4307b6294c301860b0c0e18142e586290b4e163c330857905aa24fc03a849d093612cc063850502be056c28781150ae604f41f58171147a311434a851f0b61041e13681531466256c0e9855504620a1411f84010386041c4c580f30f2209d4337413f80a2006c647410388f62d02077c197087901ce64a8072812f256c61c8970811f015c0fa811b00360d1c2218445089603bc30184a50c5215cc179808307020e444b1407181f62682009c01311c9010601d80f0803300141fb81f6800f00141fa81f6800b00141fc800500e21014028835107de006400389d313ca27bc2698488800f006400283ef00e2101402883510036337c54d8a8f0a22134c003849c80330014038840500a20d4400c89cb19be2972003c071000a101402883510cba196c304866106a60c5c54d40058082200c0388007027e19f440d81510206058c0288477089600d4002808f06e2025a020c80300e2001c33e813f10360544081816300a22a6c4ad8a4908ea144414d8040827f001c038810300a20d440b285110419001e4018103000e0b5c0b24007820601c40288007100605440b1813f02c2274c4ad847908be0dc42df82551501058609f810300e20144003880302a2058c23b844b19be180c4a285cb06e20bbc4eb413f8a8e070c00c826b067a154c0e78071000e083c1668c87020704fc038815100322974081801907da29a408d807100a22974225860b0b4e00d40b08269040e260a0b0c01900e2014452e844b0c16169c01a85db14b104fe038815100a2006452e844b0c0e198430585a708ee110c33e8a6f1036291432784d5031a04ec27e40978c0a15e430185cb003612742888a57012e2ab2047c07100a200644a98971129e144414d400580e2047c20280190846001c1fd8041000a254a020c07100a2023c441805d04660ddc05e8040808f009c03a8049008d046653781ad137101c61bc811912b601c41fc8a9b07de2a3c00c8a5d039e151c0e18553027e0f644e98161059a0d04643413f831e04644ad804f00e20fe454d84430a6204ec539826b034e274c4c5847d06ea1a4407a8a8a827707242158425106104661bc8ce1023201c41fc818f0032108c0e781c30aa604ec4f7897102c200ac1668a0b06aa180c2e582ef0562295c4e4831118c904ee670811900e20fbc0c7847b033e05844f28429128a013c015835714a630e4301860b0c0e04442c7866102761a5409f8531138e273c1ba89e104a603d44bb419f88f6338403883ef0032073c2a982cd033e251c50289bb06ae181c330826b0d2a14c44fd419f88f6338408c818f033e10a44a2802b06ae33fc61c860305ae09520cfc1190032151c0e1819f060614c419e88d111760cac1698420833f063c02b847b04d6255c517859d06ea29da0b0c23518dd046603883f9003229bc23d83ef14d20de44a983570c0e198434a853114b209ac081cce1139501c61bc8103039e00642a9842300e20fec40d82cb031e074c2a381c3019a04644d2894106ea)) (q (ReplayFast.packedGroup 6 0x89e69d8ba283cb0ac418c41e1977e2d745e08b93050e18aa0e8c371198a0cba00dc03b0036017c040417f861a34d209cc5e700a101c60d18070825f0b9406bc2b50192034e06b810c81931e0c43883cb10dd006e00b83210076022c04081ef00b2006c1df854515b9031619083f7011604740f7817f00e102d615082ce80f704bc05a837906e20324410807b0e960c0c1d1803d084612fc43a886f10e221ac3f0816503ca04e4288840280f704bc05a80c9021a03141b8806b074600f403d809708460b44410886f10ea21c443587e10ad6079431f84b103a20ea204bcb5319c22e8203dc3a3016a0324635807b07fa07f411380d3057e025a097c29b0193032405a812f05a20a8c43785b306da219c0a5c87502de2072064c12f06e2032466282a28293243c0a7814b19c20f74608410199c22e32064c2d300d60e8c211878310de21c443587e10d961b3c0f0856b027203242588101082e243c1d482bd005a05240a7814b090e0d8c044860e85a704bc15183bd022d03861dd80e1077104be09782b9807a19b2097c12f05370dc441082b4825f00f41b880b5008e0eec1dc8cc5037e1514115833f04ca024a08bc5ff022e1e941e287aa816b0de4158803d05ca12fc172803d025e0dc414d8821016a21aa14dc29b065d0ad6437886b078a21c2154c047178904be15882e5007a04bc07282a885631f8443482d902c90aa65df8b5d162a2f0c0c58089055104be172803d06e20ab41dd83b9198a0734097868506310ab6023866c85531a3c31542a78256022a151c8710f060a3442c420187760ee466281bf039a114a0eac20103a90a6e1de8046852b33845b34037806e0a520c8c32503210a266078b2f032e2d32129c55104a5080602382010511062e01b818a806b33840188034852b00bc0198b0084f309e469a428990f2222c48987ea81a7034c086428798a218ea13cc7b713ed09d61f1811484ab0fbc278822c84a7005400b8287065d080626484cb04021e14146885a847721243bd83c710a10756193888c808f17ac22e85eb065a011a0c5c031160d041e5fc8bfd17f62e745d684c503a902d60c58ce1016a2ffc0838b2283f70284011409383f633845ed8bdd172e2f7c0498ba6845f058c0f94017802e3262114c5cf04071254031401b8406068c00d40958042025206ac0d50569086606a8278839315940e440d581aa02a20fac07d00f201fc0548022812307d4048421180561ed2106c5650a79081e23b858a823f0e5c08f82148407022c093801a802b005461e4181804605460c0815083f72d8c5b28b4f16ce024c5aa41f991d6232c185883283ef2ddc6708c0083e7196417441518042054417e41f1842613fa0f6c343117907ae691824883ab09d414a416f861205ba0e9cb6f170e2e145ad812316f9025e1f583f7012d040e081822c839f2d7c6708bce82ab18c40aa40a3838a028c13b4035806a2bf20c3c09f030e0e42049c4a701260e9c15680108397058c167405380a2014a0e4c5670aba24820e1c18506010486090842b084a213a0dccc010a22306a0d6c05109fd06ae1c685d2834f1a641fd419f82ba1eaa0c8c163001d063e5868ce11655062e5bb8b73074e2dd20c2c5290459060e45d82d7101505d61f584f082e319242f481651016334445d405380a60fea0b5c06306f5058e2858509045904c609881b681330264071416192aa283c1148a7a82bf0ce419d81bf095d055e0ab8b2882b7150417e415781f203cc5794153877a17320a8c2a3045904fe0d983fa827b348c1bd410d83e2043209bc2bf1a45047e17583908233059434b87ee822b0bac20c41118306115c61681cd0569043e01685a50b2e136a084c18b000d041e07c802f143e00bc4a54103985a0e42076c6990a7626f2066c185004502ce5c481991619025e0ab813080cb01940308006811f00ac2194075800e05e400c4005800a0bb2038c0050511015600282b880a700142054051800a0aa2026c005045d00a600284ac8037001444c4019800a30ea007c0050ab1001e0ea8005800a001c014800e800f0134002801912e601544bb8241080900160028601000d0016014807500e218142bc860302220154029800700a2006c23b849b098a270c0298051098a006400281f7011e08f41198a43145210041f889cd147a04dc512408f888a014c26283c303a6070c0478887099e0cb2047c44500a60f0c0e983cb078a22143c482a70fce21f416c81ea80eb18142bc8007005204fa038c02900aa18142bc807500e2001c23d805300a207b44e186030c1a014c00281f7072e28e41d386f504c2283203ac371003101c6003847b0c0a15e4029802900a2006c24d84c5146d014e003801906f2014423b837106ee2a8c49a806b000a07dc21c83f7136200d403883f507d60d6c55f8ab70c06182c30384d3023615d431485a70cc20f7c2d8813d062e1a541ff817503b205ac2d486390b06331c02983af0cd101566708006808f0f2c443400780320de400c8007008e0ddc545404780320dc4540800503ee0e9c1cb8a84800f01440038a9b003201ac002844511aa234c0b285110ffe07940a78ce70ed500a61bc8019808e00a44e9804700522514026897700aa01441b789d7009e00644ce8345004a249400281f703a6070c22283f507d627bc4f2847b08520f6c08d8ca90d0e) (q (ReplayFast.packedGroup 6 0x2f5c5748ba5179e021c23b821082c327340e540d3836a00040058a2b01a605820e5c1cb05bd04c613f81c7039a04c20f2c2e505be082c11880b58c2e02d20e1c24905c9033618a82df184a0884111822d0386334c06641e1838a0bd416741d58502086413f85510a9a06dc094855683a72da46708be2816b086413f81cd016a06da0e8cc8109fd06d6190832300dd052e067814a834f2b846708af680df079c0f6882880970c142ca83cb009601ba0d0cb4919c22cda0bfc19d02fd04861e58120811f11ec047417f82fe1f720c4c0eb108600342db417f90ae213467a885281bf036c06f40ff81d6239c07f889482af0f143ba40898246074c6708088829732fc0114149868a0d2c60a412f84ee0b3a096c1730a42031c2598188811f021c047412396fa3384605410d819e008a084cc49070900e601c88ca820b2b8c07a8b1081ff12cc286407391ce20d44778073118503de1d183b702390396064887110de1e0c42c84b30ce902361f980311a8102265d98bf51826048c60a403586aa180c305860d0b3200d45858b0f16220f4c58240359a2e02c40448b58800b0014670803506aa182c2cc80e5166a2bf40468b3881d308ec3bc83c9108d039e5bf8b3303322c22072c19703362c4206bc83511de0c2446140d392aa28ac079898481a32ef457780f31641032e0ab80f901f62b52062cb1717a603d457440bb8a0a17ca051c1cd014502ce0b288cb05b22012052c54b092d021621185f28103300c6708b7880f70304022405f82820ada02ecb7119c22fda02dcad3083e2f1202cc163059100de0028c0d006e066459340558c360cc42b4891e8073230418388ea801333cc0044017983a33845c7401192121094480400d896612c44124005800a2cb40cd8b00800b06740cb8b4a80070de400180bd000a0b84001803900d6020402e80590022003400b83d100aa057c0ea405584c609fc0ea4017801a000c01c808100220014170805900ba017c03580170676057c2a283bf03a900361bb80030072001417080110102016402e805f014a01ac00683390676057c0eb8545077e0aa42f885ef0232031c07f859b0c961e04437400d80060b84134800d0be217bc43783cb0cd9004623183770562001417080030072020402e8bbf179611dc5c9805f17822f140618013167632b4301857500220e6c5e1400d80f62efa002c003017a000c0028371015200e4040800d00aa030c009805d04ce0e840b185c5139a069c14f822d092e15142a6851c80ab001400180390102017402c801784c609fc15140158556179c02a400d85ca016a002c003017a0c9400180390152005400b808104ee01740428005058e07cc2a1855106760c3402a400586ee000c01c8081000a030c00980a500d60324438886f0f06207459f8bd303360412002c085000600e404080590152005413b8017064a098c1998313061a09a419a8005001a0ddc02e805904fe017c059805900be17142a883bf055902ce155812d08d616bc25e4085800600e4040805d00be02a400a8277002e0abc17282b104120b1c0f98bcb177e2e4c5e082ab0a9611dc03d808500262cec0658cac810b000c3e7825f09b901ee13484dc80b7000c01c808100ba016c12982cc80ef07f4161807480e303b41fd404790ce052c437403d90161f4c17887fa80770c4c0d84037966633845a2401b90d203ac437400386ee000a006c32106660c340844009870a0c52001c0bb06e201dc01d807b007a000c168800901ca0ff4635810d01a615f406883910a820e5c2038215006e0de4006801a806f0db4153400986f202ec1b88003007a00ec00b8015015201dc168807b072e011c1518cc50722101c0068b2b182e2d240cc836d1039000e004837900ee01ec1cb8c6b01ca00f401d8003003730645c08b2b182e11e40d081b5033a2ecc0bf8c0a80070e5c63580e5007a33845c58b0d171211dc018835b0c1616640018d3b033a2d6c0bf8b7c80130de405d8371007a01dc01d807b00d6002400d8c1918222e04595847901ce121c03885bf0b8207242ba8579093613240a484ca803701ec01d8077017600f41cb8371006e0e9400d8ce117162c345c18b3708ee00c424380b306b6180c30585750b3231e41b04037802e0054054803d072203141cb840701ad00261b88017002a02a401e832906fa09cc6628391018a0e5c20380d7183230445c08a871656305c5a484790526039c24380370332068426184c10b7e171c07b80e90aea165c0588009010a0d8c3348523057a053c3f440d786e200366708b8b13ba2c345c18b37171211dc018848701660d6c301860b0c0e15d42cc8641000602c4216842f01d2002400680850ac20d8c236840e817700ec15c4077807a0ac403b407180e22e045c58b0d170611dc6898031107101c66708c1918222cac23c807080ef00ec17281f680e3121c14c403b86f2035c01d40478642022c0f78071192100ee01d8371056a3314145403b807a0ac4023803b025e0dc41d28cc50c2208ac0f0403b807a0ac402380e5025e01ec5df842703160d6c301860b0c5216640f289f7080e02840ff80e503a200ec03b8023017604a45e387f3176907961138b1483a32cec5df8bcb162a0e5c5e48199040d011e0978371008e0e940e882b1177e2c545e58bc1006211dc1ad86030aea18ec5c9888303c9) (ReplayFast.packedGroup 6 0x96a032c03503b6072403980650796065c460868d11d501d60e487a70f5a1e7c3af87ab0f621e443d48503063a07642598194806b20cc3b683cb106900160098007006a0014476804781a616cc0234005806a004c00382db11da0b440b281c9000a0984118820b006e03fc039807507f613cc4e685130cfe19340988095054a01da04ac76d026e1eaa03ac3d700be01d403b812f054901de44a8833051a0d3a03ac19f0ebd017e10c83e7009d00de14e81d1027d001616d88ed04e20924127820f00be0dec1ca8063006e001467080e680c7209c3e9861d1065017e1b580f70cda16cc01280ae809f06dc13f403d83de025201ac39d06f600f40278261006a034a027c66d004a1e0a01ec39d086e0dec1ae83970846001c16882db00320984118803d00be0a7414b81650392013c3248665089a22543d58c8d11cd013e31885e9009e22cc30f880080bf0dec1ae816501fe01cc0e4804f0c6618bc3338645089a225464687aa809f340466687f8807b013c0b5401986f609240a980f68027004c00380190b66034a00cc01305c231bc13883f7000e011c1d981ef0a8a002406e805e80270fdc0108007064200f46968043002607bc1488c27185206bc03a817b019e01dc034401387f200f402181450256049c003826101e20a7416d83f702660b44031801303ae00641e183a3022e0e2c0b28065839201cc03288c1106623ac1af817c80cb0f2c04e401980ca17e40b28073018a03fa009c1450256007c078801300420c8419f80190a86150407184f107a208b41b2837a818b07240628895100a230441987ab116a04b447540c58a06072422a8cf50c8a192c3ec86670189019610b841d072a0e2c28d85410b1a0cfc0eb8165039201cc07f8065112a201446088330f5622d425980c70c79019604e8cf50a5a03340728531101500f600382db064209c4124803d0a9231942d986fb05ee004c0f78064807b0924107800705b60fdc09982d1007a16cc1e087b71a460dec1e18165039203cc44a87ab04f6239a079c09d01e61f6409d8cf511bd02763d38cf50ebd00f60b2800707ee09c412482d10272093c099809d06f603dc1b48cc3007a02bc079815582420d7a04ec24904e2093c099802107860e541f7809d007904e601083b303de05040a1800901b2045610e8022807b02bc079803d06bd027608a841b043e027201ec03d19ea03fa079c0f303a504de0ef8454825f057432481550ff1042645787fb0c3a230207fc8df117e236c0b7882e81ef0b6c0f540f381fe03cc07b40ff89d22be207bcb111662263459640af8f621eac3b680af0f4103965f58b2f01e62bea066c0cb005503160b280c5019a159c18f84b3191a16f43d485250f41034e15180e481331e7c3af861d0f5500e65758ce115bd00260d78c930139001e08582e501320dec00380390012123c25e83b70a9a1544133826103fe092409b83a3045a0fd40ba409985ca001c004826104920f44248404b8cda009601281a68073001c004826104fa070a003c00904c2001c1bd85710072012c69a81c303fe125469181850321012e01c80070ae20dec004826704c209940ff83a3084610dc0e182d1092a348c0c8862d039e0614025866c8073001c1bd800904c200e406988f080730da40e14011822e19b2007c8cb051e239a003c2e507860024130826503fe0b44124820f00020b7c0698571058a0b0c1118221001e0e741e8822d05d6061404c8053013a04cc003843b03ae074c0e780ff0072224c67d801080bf050c02f40878ebe0a3c3fe40098012030c004826d0386002405e80c101720e7c137802104da021c1bd8067092a008c1168cd300de18b40e7403f807e19c4078812705f1034e12882de819b201c22788b6818b1fbc227888e801332bc00440b78ec61d743b0861d0afd021e101837a81070d345b64035845200d2031c0431a5a0752015c02b04e1013e2358218806b08642358062805703140da402581e6063a00ecb0719c22c62004c01d07ea0fe42b8800904d607440d8806f01a606b416f82af05ca0794118806d069e30d45d280870049002600e84ff09c215c41f683f907ea09c40228009005607040d683f5011a04e41e880b701ee0dea015c4ff09be273405483151906071416f82cf019a0b9200ec02b006a09ac0278437036230a4613813307de31bc0218d2d028210dc0c680a905a20b7c21d82af02c60b3c01281090106008c067801d00ef0dac08e404f805600d402782d105be0b9410582310c5a02a40b182af03c609ac03b81f900de260404d829f137a08b41fd839d06f60d9408b8b1b167e065c0c4409b88b604ba03bc26b03b9013e0548d2d05be058c0e5403584e200ac05482df0ae20b941928163049230941118221045a079c21b8035008a014c0bc84bd197e05b201ac18d05ca0884612832501520b4409983ef0282050c0d280770876008c06f81d30106026c1b4803515d62d845dc8bdb17ba2f84209804f094500d60c58ce10069079e1168c2505ca0c540668185008a02c61f784f080570794015408d85be0b9410d80b480570b7c172821b049100960128ae515a20234575402580562f945cb8ba7163224fc012857b1a2d00ae01583550c06182c2e5859901622c4c49f8b1e83bb2f6461a8bd715d22f3c5ca81dd0b0a24fa0e5c9c9190a049416741b5986a)))) (q (q (ReplayFast.packedGroup 6 0x99401080a4806b00a4004801d00da00142a283b30a9a154403480a9054e0104278837700e20b9c08b4029800a000c00484bb000a01a408b8005046e023400484b900d202a411683e7003a01f416d8079003e05b401a83fb07420b44035809d047a0ddc08985b304e615141d98097034205240b2803b0072063c0e4848b00ae00b404a80a7012100760028003000a00740048029007a01a4054809d00fa0ddc16f816109fe09dc1e785e6803b00140018005013a00240148037047a0ddc03e80790aa201a4054806d0cda007403ac3fb022e0f3c25b82e709de05b200ec07d00d200740fa803f879e045a01ec237045500de002809d073a000c03e8079046e08f41d0839700520024034806d0cda024c1328021022d00a6004800500d202a415984bb006e00a427184e5000608dc046801f00fa01a4054837707f2044402f8267023900ee5c18ce1182100de1fa8029800a000c11b808d003e01f403c800900d202a4159816d05420b7a00ec125028201fa004c00500d201ac1688377000608f411b802905b600f4004826704de030c05c839b003a07d401b821700e900260028377005200f400182db0642002411b823d00d2027403582d1074600ec01f8265066a0c3414081ad07f601d41c783e503e901d600c80bd0cd900fe03480a906ee01e403e83a300ea01ac13880a103ea00fc65281f10f1a040a01fc03b07f602940d983bf198a06fc01f403d80520024002800300fa01e41d080b5062600f205ac09d000a0ddc1cb83b9000600a416d8009046e08f4034806b05a202fc132830d0502024c00cc165016a00e407f8073003207240a7828d121e225205fc3a1014b05940e48117024606840c7808b832e025203ac1c7077e061a004c005000608dc11e8029001200140018029026608dc11e837700d2027403582d107de010404583f7003e049c052839b0772106c08b8074814b02a405283a3077e33141c581bf007e0c3403a80b5017b074c05dc155007102d60b280ff007200640e4807301fa194a03ac5b90fb205a42d5864900ea059201fc33f02b6289a014c005000608dc1bb80690152027416f832502c6125c1168571005221140e683bf050a045c01f40a587460854052811e815f037c1df403f86ee01a403582d1007e01c204ec3710009026e3b187610eba244c2bf40958fa620cc3108826811b01f40fa8259009d008e01180df035500260618008806b319407881ef0449008625d8021006901fe16f80f1108900d62a684b704e200d41dd820102a2037a038c00317be08f414a406980fe000a01fc7610eba1d8c3b3856709f10066403875f051a1fba005c21919a6013a002c00b017a002c061800b04de008400283a1017203041cd8019194e2bd425082e104ee33c407880708033002c002801907360e7c1d0826f0042099c136849905a20b6c11c849f045a0dbc00e802104ea01a201bc03f006d01a60b28093039201b41dc81170b7201a43ec80758b760d7a00ec27f02ee0a0200cc00b000a09bc01082670ae20b7c17283250472127c05c80c1045a058c05a808304ee0b3c150810d0029002e085800b000a006411f8647008e10dc01d4019800a00640058af5008e0026189800904e10066002800b06ea006418683130072007402540698c9219ec106881f0a2d00e63d587b10eda05bc3d040198152001424f800b05b608b411c849905a209c41278009007210fc00e80af0b661a2c00c40398016001411c82db04e2002412780a9093e08b41ba849905a2012c05785b30d1617e400cc05300310076034801d01ea00e2034c0fb01f22b3c6708ad680130ecc0f784370a8a309c142800880a704ec3d84019803201d40b2401980321d62005c0050576002a022cce11721002e172800506ea014c054857105a208e411f849f05be0114132822d02c602340348315086e002c0b083f90705002e18a843700160e0c2f083fa80170c5400580a9028605040d180950582052c00a409581520b3c3368277197e045a034c18503c20a7c180404586de0dd413881cf045a058c02283f900d101160228083010b198c0374083853e026a034c1cf003a0fdc041808502860504034408582660fdc0e9853102fd014e1728005015215c424c82d10472127c04a8265045a0b7c192808d0ec61d843ae843b00da1d9c09980530a060212046c28104fe02340b381c7037e02fc18a405f80be04c204ac005093e08fc11c8375015208b43168271049e23c412c8257012a10dc29c811c812b01bc06580ae80d330a41d18c2700d207ea031c19b033a2c0a01ac0211a6a02840c0400b801633844e040198efa1de405d876e800b042c0024007903a21bc43a84cd10cd0016003800500320c4c0234019800e0014132826b049200641e18034803300141358249000e0b6c189830d04ca006401ac37b040603da00cc20f07a2004e0b2807300c60724084831b02e602640ed8013100a22d447588d50a0a0534290844113bd004e09b816f02e100160858005000e09b41cf839b0032030c0234005800a0324009803500cb10dc4764035800a0f0c009837b06ba00841688165022e07241b2822d026a00d40328acd069e03ec3d387ad0ebe13140c94065800a00d401083c306f6045c1b2822d06ce001c16d843f05a2108c1cb8019077a09841058075019a0194669802301be) (ReplayFast.packedGroup 6 0x8c0a3833900da321c18c400d8016273427f8049001202a4130826d041600340a380590076027c65f8233046a0da41ca837a801b0fd43318c8100260904055837106ee0e8c1be800d00de321c0078bbc801b0cec19c855b0a8a06fc1df800d001e0d3c01b8bd2801f019c043400d822e035c01c800f001a01dc15e882c8027198c01983f50cc602a419d83390a8a06ec0de82130046004c125849906ea00ac03385ef0be204641a781a91065004e107823506d20dec1e180128093002c1fc80d30096002400584ff139a1384344804905620174032806e803f007c0a8825c8097002c004826104da31bc025803d05620744331806f08c62ef2025c00b18de09b413080090152329411684e500fe3204024832f0d0a02145de404986da011a019cc87006501160228ce10209011657c80f51659010e0e8806e805314dc014404180d2042a011c3d100460d9c057403d8676116419c40178102005c2888045183d00ee0b18048806f08ec07483cb0476055c074403586e200d2018c593048900b608b81f6804f0e2c00ec35f0242014a00cc82f106605743e9400f803a0a22005c0090016009c064801a8017002c004803d0062006401d800f06760ce42d985430a8206fc63280b101a9003e004803102ca015c016826100861c5c0ea8117041e0264007861d0f2e22c2016c02d00e2017429883f7010100660b28133001218b4036833b067232442a1854103ae06ec0de81bf07ee00dc1f782611392107417f82cb0bf200e4039801901fe01ac07d80c480630c645df8bcd177a09b4130847b162a2e8c018835b0c16166423083f7179100f60058009015200f4031851902be0cec2d98c65043e150c2a08254807b059400580090152005419d83391922150c2a08545037606f40df83f707de107401b89c9059613c40338183045a04ec24f8060806f0fdc1f7841d001200bc01b82670ce20e6c09485d3022e022201bc02f04e20e8c69a89f705fa0efc020803586de093200ac62d002900ce01c806f01a100560b280b30f4600dc01981e909660f2c2db400b8016002400a80279922011a00ac00b00060024158801504da098401384630079009e004800b0562005413683c3073a23b42318034802b118c18c400b80120154025826d04c2002c19d83391922150c2a08545037606f40df82ff050600541bc836f046a0efc166802700ce00ae02d8038804f00f408b8026802b012c004800b067615141308339037e0a0c2ad8c9104da015400a802b00d60dc41df804f00ce045c5928bfb01162d0a033c1190bde0a342f8404f82ca045c3b28bc4805704f4125401580120cec1308339037a06ec2a1820b04da02a4166886504460dec1168147197e0da2005c04b041609841368055001202a42b88015093e0de41b78235045a00ac643805b007a18b413f800b18da00e201ecbbf162a2e8c5738bcd011e2f12015c03d010500562b8804b041609841368055001202a40158371110600546438067086a013c0058c6d022601bc03e808797f62c8407c810680cf321c035800900ce045c00483cf03ea044c316807d977e2c545de80ef1675019e04d8bc4802b00f400a402b8096082c130826d00aa0024054824b06f61254015816b1a4500ae004824b06f612541168067007a051c1b4801f071a32fc06d802304b605ec036806f0055012e02a8009015205940e4803f06760ce464885430a8a06f40df8087093e0de41b7822d048a0efc107811703ee01f403d82450a32088416581470df602e40258038810f002402a803f067206fc19d854502ca09341b883bf022e01d40fb407d802602645ea808c80eb002403a81b90a22040201fc00900fa0de41b7824500f600fa03ec009049a091c03e8371007f00fc643831903ee18b46628116807f0024054803d044618b4116866d007e051a00ac325045e058c04182cd0592007c1e7822d0146005424b854d0c31020e192822f02c6020c00f83cf002a0b2202ac00907860f441ce837706ea0e541cf88ed005e0984105824b041e015419d83390a8615040dd82ff01520fec34c8086811b17bc13d811880ab00241ba8377073a23b4017824b041e09841cf820b072a0f441e180a907f603b401a8055045a13ac27382fb010f01240094055841e088c10f80b6806b078c1a78165006a0152024c0a30595009e5768be9167e2fbc5ef8027009231a41ed405582ca0fec1eb80871196201446d80550c6a3372043c0eb0ffa0574464407f88d614240ac4075983233845c5407196f633846034037806e059200dc4630035018e158803d190d01865f9851117e1006e158801a807b00f438e854b0aa2064202fc2590229015e0438806807b1c6410d825904c20914166807d04ed00ee38c879d043609843d9403791260b643f7403590560b643e94033919a0b64403402f86ee0dd4126402d8f6223bc14788d080530ee41dd806109250086010802d00662c32010cb37005e2c0a00ec063061d002600480050486000a004c00500060024010800505c6151400e83b30a9a01a404e823709fe32941fc802900da179c1e883cf026a0fd433681f503a602ec18681508053273403e805f011a099419f81bb037a07c2010c005000600140048029007a151400e83b300d202a404e806b05a208f403c807d05b601b401a83770cda01d41cb83a10126)) (q (ReplayFast.packedGroup 4 0x2d242e38199021d00460548010800f002c135800904ca001c0098717002b005431683188027001c0048005001d0046031862c801f002c13580a9022e07dc0318014800f0044005826b0006002401883f7041e00d4002826f04ca0c4c18680070e2e03840b28039039201cc1c5800f0b7209ec09d889a80230044005826b0006001401f4011801609ac0018009006a00141378313061a001c070838b072e0fec1eb816500720034007c01d008a0de400b400d8032063c0d081990b71001e005826b00120c34189800504de05940088039022e00b4012837900e90016001800b04d60ddc002802e8007000c00580070626002413782b10f06016c005800706260032003c0070012002c13780470562016c3c14007800e00361e1801a800f002c1e1830d0606001a005c00b01520024024800d07f2004c27f84e1139a1a2400f806300ba003c03782670cc5007e19d8339007a057c06c81bb037a084c02f81f500f5004e130826d041600f403183f9007a13fc27189cd04e6198c098804304662fdc5908bad01a202b2007c2710186010a006c00d07f2002a006c00d001613fc27089cd194a012400480a9006a00bc1fa800f018202e41cd8147002601e41bc880880270914014801100ce00b2007c2710746007c05082791a6a07d417e807b0376) (q (ReplayFast.packedGroup 2 0x9c08b4001800e002c27f89cd001a0024002800304ca09ac01a8031041e00040088571035a01b438b800e8023329408b8717041e000426f806d00a20cdc1df81c7039a0b2c026400d800e0024002800b04de09ac0fb801106260fd41fc81a1004216e40b2818f001a0664009811b087a2e02009cce1040a) (ReplayFast.packedGroup 1 0x208001000e0024002800b04de0994135866d07ea0e8c0e9811700061c5c18980148007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20612 : (runProg 6 (evenMask 217) (s20612,get4 s20612 0) p20612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  intro h20 h26 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4973 u26 26) u76 76) u90 90) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z6264,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2210 u44 44),(R Z7645 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3620⟩,⟨⟨(R Z188 u76 76),(R (R Z5265 u20 20) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1177 u88 88),(R Z6536 u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2594,Z3864⟩,⟨⟨Z375,(R Z5744 u120 120),Z375,Z375⟩,⟨Z1499,(R Z6891 u98 98),Z1499,Z1499⟩,Z3018,(R (R Z4374 u26 26) u90 90)⟩,⟨⟨(R u79 Z656 79),Z6054,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1891,(R Z7250 u98 98),Z1891,Z1891⟩,Z3326,(R Z4769 u20 20)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5069 u20 20) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z951,Z6340,Z951,Z951⟩,Z2347,Z3684⟩,⟨⟨(R u65 Z239 65),(R Z5440 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,Z6574,Z1277,Z1277⟩,(R (R (R Z2695 u114 114) u120 120) u124 124),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5870 u112 112) u120 120) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6971,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3128 63),(R (R (R Z4420 u26 26) u90 90) u126 126)⟩,⟨⟨Z695,(R Z6116 u88 88),Z695,Z695⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z7355 u98 98),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,Z3413,(R (R Z4814 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5144 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1012,(R Z6390 u88 88),Z1012,Z1012⟩,(R u63 (R u15 Z2421 15) 63),Z3746⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1370,Z6660,Z1370,Z1370⟩,Z2866,(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R u106 Z492 106),Z5960,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1657 u88 88),(R Z7091 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z3248 127),(R Z4634 u112 112)⟩,⟨⟨(R u79 Z745 79),(R Z6178 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2029,(R Z7503 u88 88),Z2029,Z2029⟩,Z3489,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5219 u20 20) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 (R u86 Z1109 86) 118),Z6460,(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,(R u49 Z2516 49),Z3823⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6757,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u113 Z2943 113),(R Z4236 u20 20)⟩,⟨⟨Z577,Z5998,Z577,Z577⟩,⟨(R Z1788 u36 36),(R (R Z7205 u88 88) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3267 63),(R Z4738 u76 76)⟩,⟨⟨(R u15 Z763 15),Z6208,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2108 u42 42),(R (R Z7525 u88 88) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3553,(R (R (R (R Z4923 u20 20) u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z6284,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2300,Z7670,Z2300,Z2300⟩,Z3639⟩,⟨⟨(R u1 Z201 1),(R (R Z5289 u20 20) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1190,(R Z6542 u98 98),Z1190,Z1190⟩,(R u49 Z2598 49),Z3874⟩,⟨⟨Z401,(R (R Z5751 u120 120) u126 126),Z401,Z401⟩,⟨Z1510,Z6906,Z1510,Z1510⟩,(R u127 Z3057 127),(R (R Z4392 u26 26) u90 90)⟩,⟨⟨(R u79 Z660 79),(R Z6062 u98 98),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u38 38),Z7274,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3352,(R Z4776 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5103 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z965,(R Z6356 u88 88),Z965,Z965⟩,Z2358,Z3697⟩,⟨⟨(R Z268 u22 22),(R (R Z5496 u107 107) u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1285 u90 90),Z6590,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R Z2724 u54 54),Z4017⟩,⟨⟨(R u65 Z440 65),(R Z5898 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,Z6985,Z1606,Z1606⟩,(R u127 Z3163 127),(R Z4466 u126 126)⟩,⟨⟨Z718,(R Z6130 u98 98),Z718,Z718⟩,⟨Z1980,(R Z7404 u88 88),Z1980,Z1980⟩,Z3432,(R (R Z4821 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5169 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1019 u88 88),(R Z6412 u98 98),(R Z1019 u88 88),(R Z1019 u88 88)⟩,Z2469,Z3760⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5536 u26 26) u90 90) u107 107),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,Z6700,Z1389,Z1389⟩,(R Z2882 u54 54),(R Z4194 u20 20)⟩,⟨⟨(R u15 Z513 15),Z5970,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7130 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3252 127),(R Z4646 u126 126)⟩,⟨⟨(R u79 Z749 79),Z6186,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2040,(R Z7508 u88 88),Z2040,Z2040⟩,Z3496,(R Z4895 u120 120)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5224 u20 20) u26 26) u90 90),Z139,Z139⟩,⟨(R u86 Z1119 86),Z6472,(R u86 Z1119 86),(R u86 Z1119 86)⟩,(R u49 Z2524 49),Z3830⟩,⟨⟨Z356,(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),Z356,Z356⟩,⟨Z1464,(R Z6795 u88 88),Z1464,Z1464⟩,(R u113 Z2953 113),(R (R Z4244 u20 20) u120 120)⟩,⟨⟨(R Z589 u44 44),Z6008,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1817 u107 107),(R Z7211 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u63 Z3271 63),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u15 Z767 15),Z6222,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2135 u107 107),(R Z7532 u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3575,(R (R (R Z4933 u20 20) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5008 u76 76) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z6308,Z934,Z934⟩,⟨Z2304,(R Z7734 u98 98),Z2304,Z2304⟩,Z3647⟩,⟨⟨(R u1 Z212 1),(R (R Z5419 u26 26) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z6554 u98 98),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R u113 Z2633 113),Z3881⟩,⟨⟨(R Z405 u88 88),(R (R Z5833 u112 112) u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u86 Z1534 86),Z6913,(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z3086,(R (R (R Z4406 u26 26) u90 90) u112 112)⟩,⟨⟨Z680,Z6080,Z680,Z680⟩,⟨(R Z1923 u117 117),Z7289,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3372,(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5110 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,(R (R Z6362 u88 88) u98 98),Z998,Z998⟩,(R u106 (R u102 Z2379 102) 106),Z3719⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5510 u26 26) u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1343,Z6616,Z1343,Z1343⟩,(R u63 Z2814 63),(R Z4040 u120 120)⟩,⟨⟨Z455,Z5918,Z455,Z455⟩,⟨Z1631,Z7031,Z1631,Z1631⟩,Z3196,(R Z4532 u107 107)⟩,⟨⟨Z722,Z6144,Z722,Z722⟩,⟨Z1993,Z7435,Z1993,Z1993⟩,Z3439,(R (R (R Z4825 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5187 u112 112) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1044 u22 22),Z6436,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R Z2477 u44 44),Z3764⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5541 u26 26) u90 90) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,(R Z6717 u88 88),Z1394,Z1394⟩,Z2912,(R (R (R Z4200 u20 20) u26 26) u90 90)⟩,⟨⟨(R u15 Z524 15),Z5982,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7177,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3257 127),(R (R Z4712 u112 112) u120 120)⟩,⟨⟨(R u79 Z754 79),(R Z6194 u98 98),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z7513 u88 88),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,Z3505,(R (R Z4901 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z5232 u20 20) u26 26) u90 90) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z6494 u98 98),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,(R u113 Z2538 113),Z3843⟩,⟨⟨Z364,(R (R (R (R Z5586 u26 26) u90 90) u124 124) u126 126),Z364,Z364⟩,⟨Z1471,Z6822,Z1471,Z1471⟩,Z2961,(R (R Z4313 u26 26) u90 90)⟩,⟨⟨(R u15 Z620 15),Z6028,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7227,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),Z4756⟩,⟨⟨(R u79 Z792 79),Z6236,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2168 106),(R Z7561 u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3596,(R Z4953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),Z6316,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2342,(R Z7751 u98 98),Z2342,Z2342⟩,Z3663⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5429 u26 26) u90 90) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1247,(R Z6566 u98 98),Z1247,Z1247⟩,Z2647,Z3886⟩,⟨⟨(R u1 Z414 1),(R (R Z5864 u112 112) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6949 u88 88) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z3097 u44 44),(R (R (R Z4414 u26 26) u90 90) u124 124)⟩,⟨⟨Z689,Z6100,Z689,Z689⟩,⟨(R u102 Z1959 102),(R Z7313 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3380,(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5114 u26 26) u90 90) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,(R Z6372 u88 88),Z1005,Z1005⟩,Z2401,Z3733⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R (R Z5519 u26 26) u90 90) u124 124),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1363,Z6640,Z1363,Z1363⟩,(R u127 Z2850 127),(R Z4078 u76 76)⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5942,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1653 u88 88),Z7049,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u63 Z3233 63),(R Z4546 u124 124)⟩,⟨⟨(R u15 Z741 15),Z6168,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2024,(R (R Z7491 u88 88) u98 98),Z2024,Z2024⟩,Z3463,Z4838⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5208 u20 20) u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),Z6452,(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u49 Z2510 49),Z3794⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1413,Z6727,Z1413,Z1413⟩,(R u49 Z2929 49),(R Z4210 u20 20)⟩,⟨⟨(R u79 Z555 79),(R Z5990 u98 98),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z7194,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u127 Z3263 127),(R Z4733 u76 76)⟩,⟨⟨(R u15 Z759 15),Z6202,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,(R Z7521 u88 88),Z2096,Z2096⟩,Z3521,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5244 u20 20) u120 120),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1153,Z6520,Z1153,Z1153⟩,(R u49 Z2545 49),Z3858⟩,⟨⟨Z369,(R Z5660 u120 120),Z369,Z369⟩,⟨Z1494,(R Z6844 u98 98),Z1494,Z1494⟩,(R Z2986 u42 42),Z4328⟩,⟨⟨(R u79 Z645 79),Z6040,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7234,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z3320,(R Z4764 u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6248,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7634,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3616,(R (R (R Z4966 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z6268,Z864,Z864⟩,⟨(R Z2212 u44 44),(R Z7648 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3632⟩,⟨⟨Z194,(R (R Z5266 u20 20) u124 124),Z194,Z194⟩,⟨(R Z1179 u88 88),(R Z6538 u98 98),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2595 49),Z3866⟩,⟨⟨Z377,(R (R Z5747 u112 112) u120 120),Z377,Z377⟩,⟨Z1500,Z6894,Z1500,Z1500⟩,(R u63 Z3024 63),(R (R Z4376 u26 26) u90 90)⟩,⟨⟨(R u79 Z657 79),Z6056,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1892 u38 38),Z7258,(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3327,(R (R (R Z4770 u20 20) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5088 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z952,Z6348,Z952,Z952⟩,Z2348,Z3686⟩,⟨⟨Z244,(R Z5458 u107 107),Z244,Z244⟩,⟨Z1280,Z6576,Z1280,Z1280⟩,(R u49 Z2712 49),(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R u1 Z426 1),Z5882,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6972 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3138 63),Z4438⟩,⟨⟨Z703,Z6120,Z703,Z703⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z7399 u88 88),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,Z3417,(R (R Z4815 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5145 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,(R Z6400 u88 88),Z1016,Z1016⟩,(R u127 (R u79 Z2443 79) 127),Z3756⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1375,Z6664,Z1375,Z1375⟩,Z2877,(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u106 Z503 106),Z5962,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1659,Z7111,Z1659,Z1659⟩,(R u127 Z3249 127),(R Z4636 u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z6180 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2030,(R Z7504 u88 88),Z2030,Z2030⟩,Z3491,(R Z4858 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5220 u20 20) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1110 86),Z6464,(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u49 Z2517 49),Z3826⟩,⟨⟨Z349,(R (R (R Z5578 u26 26) u90 90) u120 120),Z349,Z349⟩,⟨(R (R Z1445 u76 76) u124 124),Z6760,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,(R u113 Z2946 113),(R (R Z4238 u20 20) u112 112)⟩,⟨⟨Z579,Z6000,Z579,Z579⟩,⟨(R Z1789 u36 36),(R Z7206 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3268 63),(R Z4740 u76 76)⟩,⟨⟨(R u15 Z764 15),Z6210,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2115 106),(R (R Z7527 u88 88) u98 98),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3555,(R (R Z4924 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4978 u26 26) u76 76) u90 90) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z902 86),Z6292,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2301,(R Z7690 u98 98),Z2301,Z2301⟩,Z3641⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1191,(R Z6544 u98 98),Z1191,Z1191⟩,(R u49 Z2610 49),Z3875⟩,⟨⟨(R Z402 u88 88),(R (R Z5824 u107 107) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1516,Z6909,Z1516,Z1516⟩,(R u127 Z3062 127),(R (R (R Z4400 u26 26) u90 90) u107 107)⟩,⟨⟨Z669,(R Z6064 u98 98),Z669,Z669⟩,⟨(R u102 Z1899 102),Z7275,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3355,(R (R Z4780 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5104 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,(R Z6358 u88 88),Z966,Z966⟩,Z2364,Z3703⟩,⟨⟨(R Z269 u38 38),(R (R Z5503 u112 112) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1286 u90 90),Z6592,(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2806,Z4018⟩,⟨⟨(R u65 Z441 65),Z5906,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1617,(R Z6994 u98 98),Z1617,Z1617⟩,(R u127 Z3166 127),Z4472⟩,⟨⟨Z719,(R Z6132 u98 98),Z719,Z719⟩,⟨Z1984,Z7412,Z1984,Z1984⟩,Z3434,(R (R (R Z4822 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5178 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1021 u88 88),Z6416,(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2470,Z3761⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1390,Z6708,Z1390,Z1390⟩,(R Z2883 u54 54),(R (R (R Z4197 u20 20) u26 26) u90 90)⟩,⟨⟨(R u15 Z517 15),(R Z5974 u88 88),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7133 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3253 127),(R (R Z4678 u107 107) u112 112)⟩,⟨⟨(R u79 Z750 79),Z6188,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2050,(R Z7509 u88 88),Z2050,Z2050⟩,Z3498,(R Z4896 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5227 u20 20) u26 26) u90 90),Z141,Z141⟩,⟨(R u118 (R u86 Z1120 86) 118),Z6480,(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,(R u113 Z2531 113),Z3831⟩,⟨⟨Z359,(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126),Z359,Z359⟩,⟨Z1465,(R (R Z6796 u88 88) u98 98),Z1465,Z1465⟩,(R u113 Z2955 113),(R (R Z4248 u20 20) u124 124)⟩,⟨⟨(R Z590 u44 44),Z6016,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z7212 u88 88),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u63 Z3272 63),Z4753⟩,⟨⟨(R u15 Z768 15),Z6224,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z7548 u88 88),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,Z3578,(R (R (R Z4934 u20 20) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5009 u76 76) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R Z6310 u98 98),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2314,(R Z7741 u98 98),Z2314,Z2314⟩,Z3649⟩,⟨⟨(R u1 Z213 1),(R (R Z5420 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z6556 u98 98),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,(R u113 Z2635 113),Z3883⟩,⟨⟨Z406,(R (R Z5835 u120 120) u124 124),Z406,Z406⟩,⟨(R u86 Z1540 86),(R Z6918 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R Z3094 u44 44),(R (R (R Z4408 u26 26) u90 90) u112 112)⟩,⟨⟨Z684,Z6088,Z684,Z684⟩,⟨(R u102 Z1952 102),(R Z7308 u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z3373,Z4800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R (R Z6364 u88 88) u98 98),Z999,Z999⟩,(R u106 Z2381 106),Z3721⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z5515 u26 26) u90 90) u107 107),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1355,Z6620,Z1355,Z1355⟩,(R u63 Z2815 63),(R Z4046 u126 126)⟩,⟨⟨Z459,Z5922,Z459,Z459⟩,⟨Z1644,Z7042,Z1644,Z1644⟩,(R Z3198 u54 54),Z4536⟩,⟨⟨Z723,Z6148,Z723,Z723⟩,⟨Z2001,(R Z7446 u98 98),Z2001,Z2001⟩,Z3452,Z4827⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5189 u112 112) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1046 u22 22),Z6438,(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2478,Z3765⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5560 u26 26) u90 90) u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1400,Z6719,Z1400,Z1400⟩,(R u49 Z2920 49),(R Z4202 u20 20)⟩,⟨⟨(R u15 Z525 15),Z5984,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z7181,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u127 Z3258 127),(R (R Z4718 u112 112) u126 126)⟩,⟨⟨(R u79 Z755 79),(R Z6196 u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z2060 102),(R Z7515 u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3506,(R (R (R Z4907 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R (R Z5233 u20 20) u26 26) u90 90) u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1129,(R Z6496 u98 98),Z1129,Z1129⟩,(R (R (R u113 Z2540 113) u114 114) u117 117),Z3847⟩,⟨⟨Z365,(R Z5605 u120 120),Z365,Z365⟩,⟨Z1473,Z6832,Z1473,Z1473⟩,Z2965,(R (R Z4314 u26 26) u90 90)⟩,⟨⟨(R u15 Z621 15),Z6032,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1854 100),Z7229,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z3317,Z4757⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6240 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2172 106),(R Z7563 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3613,(R Z4955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5053 u76 76) u112 112) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z6320,Z948,Z948⟩,⟨Z2343,(R Z7753 u98 98),Z2343,Z2343⟩,Z3666⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5430 u26 26) u90 90) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),(R Z6568 u98 98),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R (R Z2670 u20 20) u36 36),(R (R Z3918 u26 26) u90 90)⟩,⟨⟨(R u1 Z415 1),(R (R Z5865 u112 112) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6952 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3124,(R (R (R Z4415 u26 26) u90 90) u124 124)⟩,⟨⟨Z690,Z6102,Z690,Z690⟩,⟨(R u118 (R u102 Z1960 102) 118),Z7321,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,Z3395,(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R Z6374 u88 88),Z1006,Z1006⟩,(R u63 (R u15 Z2411 15) 63),Z3737⟩,⟨⟨(R u102 Z288 102),(R (R (R Z5520 u26 26) u90 90) u126 126),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1364,Z6642,Z1364,Z1364⟩,(R u127 Z2852 127),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5954,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1654 u88 88),(R Z7083 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u63 Z3234 63),(R Z4548 u124 124)⟩,⟨⟨(R u79 Z742 79),Z6172,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2025,(R Z7494 u88 88),Z2025,Z2025⟩,Z3465,Z4851⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5209 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1057 86),(R Z6454 u98 98),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u49 Z2511 49),Z3797⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z5573 u26 26) u90 90) u107 107) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1425,Z6737,Z1425,Z1425⟩,(R u49 Z2930 49),(R Z4224 u20 20)⟩,⟨⟨Z567,(R Z5992 u98 98),Z567,Z567⟩,⟨(R (R Z1737 u38 38) u42 42),Z7195,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z3264,(R (R Z4734 u20 20) u76 76)⟩,⟨⟨(R u15 Z760 15),Z6204,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2104 u42 42),(R (R Z7522 u88 88) u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3536,(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5245 u20 20) u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1154,Z6522,Z1154,Z1154⟩,(R u49 Z2549 49),Z3860⟩,⟨⟨Z372,(R (R Z5704 u112 112) u126 126),Z372,Z372⟩,⟨Z1495,Z6865,Z1495,Z1495⟩,(R (R Z2989 u26 26) u42 42),(R Z4360 u120 120)⟩,⟨⟨(R u79 Z646 79),Z6042,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z7237,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,Z3323,(R Z4765 u120 120)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6252,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z7636,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3617,(R (R (R Z4967 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6272,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2214 u44 44),(R Z7649 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3633⟩,⟨⟨(R u1 Z199 1),(R (R Z5286 u20 20) u107 107),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1180 u88 88),(R Z6540 u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2596 49),Z3868⟩,⟨⟨Z379,(R (R Z5749 u112 112) u126 126),Z379,Z379⟩,⟨Z1503,Z6902,Z1503,Z1503⟩,(R u63 Z3025 63),(R (R Z4378 u26 26) u90 90)⟩,⟨⟨(R u79 Z658 79),Z6058,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u38 38),Z7265,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3328,(R Z4771 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5094,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z6352 u88 88),Z960,Z960⟩,Z2351,Z3688⟩,⟨⟨Z247,(R Z5460 u112 112),Z247,Z247⟩,⟨(R Z1282 u90 90),Z6580,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2717 49),Z3998⟩,⟨⟨(R u65 Z434 65),Z5886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6975,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3140 63),(R Z4454 u112 112)⟩,⟨⟨Z709,Z6124,Z709,Z709⟩,⟨Z1977,(R Z7400 u88 88),Z1977,Z1977⟩,Z3418,(R (R Z4818 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z5166 u107 107),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1017 u88 88),Z6404,(R Z1017 u88 88),(R Z1017 u88 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3758⟩,⟨⟨Z300,(R (R (R Z5530 u26 26) u90 90) u124 124),Z300,Z300⟩,⟨Z1376,Z6672,Z1376,Z1376⟩,Z2878,Z4138⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5964,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7118 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3250 127),(R Z4638 u120 120)⟩,⟨⟨(R u79 Z747 79),Z6182,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2038,(R Z7505 u88 88),Z2038,Z2038⟩,Z3493,(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5222 u20 20) u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z6466,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,(R u49 Z2518 49),Z3828⟩,⟨⟨Z353,(R (R (R Z5579 u26 26) u90 90) u124 124),Z353,Z353⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6779 u88 88),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,(R u113 Z2947 113),(R (R Z4240 u20 20) u112 112)⟩,⟨⟨Z586,Z6002,Z586,Z586⟩,⟨(R u100 Z1797 100),(R Z7207 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u63 Z3269 63),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u15 Z765 15),Z6212,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2116 106),(R (R Z7528 u88 88) u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3557,(R (R Z4926 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4986 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z6296 u88 88),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z2302,(R Z7693 u98 98),Z2302,Z2302⟩,Z3642⟩,⟨⟨(R u1 Z207 1),(R (R (R Z5310 u20 20) u120 120) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1192,(R Z6546 u98 98),Z1192,Z1192⟩,(R u113 Z2624 113),Z3879⟩,⟨⟨(R Z403 u88 88),(R Z5828 u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u86 Z1528 86),Z6910,(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z3073,(R (R Z4402 u26 26) u90 90)⟩,⟨⟨Z671,Z6066,Z671,Z671⟩,⟨(R u102 Z1901 102),Z7277,(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3357,(R (R Z4781 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5107 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,(R Z6359 u88 88),Z967,Z967⟩,(R (R Z2370 u38 38) u42 42),Z3706⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5506 u120 120) u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1287,Z6600,Z1287,Z1287⟩,(R u63 Z2808 63),(R Z4034 u112 112)⟩,⟨⟨(R u65 Z449 65),(R Z5914 u98 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1629,(R Z6997 u98 98),Z1629,Z1629⟩,Z3183,Z4482⟩,⟨⟨Z720,Z6136,Z720,Z720⟩,⟨Z1989,Z7423,Z1989,Z1989⟩,Z3436,(R (R (R Z4823 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5182 u107 107) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1022 u88 88),Z6424,(R Z1022 u88 88),(R Z1022 u88 88)⟩,(R Z2475 u44 44),Z3762⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1392,Z6713,Z1392,Z1392⟩,Z2884,(R (R (R Z4198 u20 20) u26 26) u90 90)⟩,⟨⟨(R u15 Z518 15),(R Z5976 u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7154,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3254 127),(R (R Z4680 u107 107) u112 112)⟩,⟨⟨(R u79 Z751 79),Z6190,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7511 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3500,(R (R Z4898 u112 112) u120 120)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5230 u20 20) u26 26) u90 90),Z146,Z146⟩,⟨(R u118 (R u86 Z1121 86) 118),Z6482,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,(R u113 Z2532 113),Z3832⟩,⟨⟨Z360,(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),Z360,Z360⟩,⟨Z1466,(R Z6799 u88 88),Z1466,Z1466⟩,(R u113 Z2956 113),(R (R Z4250 u20 20) u126 126)⟩,⟨⟨(R Z591 u44 44),Z6018,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1851 100),(R Z7214 u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u63 Z3273 63),(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u79 Z786 79),Z6230,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7549 u88 88),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3579,(R (R (R Z4935 u20 20) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5047 u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z939 u20 20),(R Z6312 u98 98),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2318,(R Z7748 u98 98),Z2318,Z2318⟩,Z3651⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z6558 u98 98),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,(R u113 Z2636 113),Z3884⟩,⟨⟨(R u1 Z408 1),(R (R Z5853 u107 107) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z6947 u88 88),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,(R Z3095 u44 44),(R (R (R Z4410 u26 26) u90 90) u120 120)⟩,⟨⟨Z686,Z6090,Z686,Z686⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z7309 u88 88),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,Z3375,Z4802⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,(R Z6366 u88 88),Z1000,Z1000⟩,(R u102 Z2383 102),Z3722⟩,⟨⟨(R u86 Z281 86),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1356,Z6628,Z1356,Z1356⟩,(R u63 Z2820 63),(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨Z460,Z5926,Z460,Z460⟩,⟨Z1645,Z7045,Z1645,Z1645⟩,(R Z3201 u54 54),(R Z4540 u112 112)⟩,⟨⟨(R u15 Z727 15),Z6156,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2002,(R Z7489 u88 88),Z2002,Z2002⟩,Z3458,(R Z4835 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5191 u120 120) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1048 u22 22),Z6440,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R Z2479 u44 44),Z3773⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,Z6720,Z1401,Z1401⟩,(R u49 Z2921 49),(R Z4206 u20 20)⟩,⟨⟨(R u15 Z531 15),Z5986,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z7188 u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u127 Z3260 127),(R (R Z4726 u120 120) u126 126)⟩,⟨⟨(R u79 Z757 79),Z6198,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z7518 u88 88),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,Z3517,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R (R Z5234 u20 20) u26 26) u90 90) u126 126),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1130,Z6500,Z1130,Z1130⟩,(R u49 Z2543 49),Z3848⟩,⟨⟨Z366,(R (R Z5640 u107 107) u120 120),Z366,Z366⟩,⟨Z1479,Z6835,Z1479,Z1479⟩,Z2966,(R (R Z4315 u26 26) u90 90)⟩,⟨⟨(R u15 Z622 15),Z6034,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7230,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z3318,Z4760⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6244,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z7590 u98 98),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3614,(R (R Z4962 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5059 u20 20) u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z6336,Z949,Z949⟩,⟨Z2344,(R Z7763 u98 98),Z2344,Z2344⟩,Z3668⟩,⟨⟨(R u65 Z237 65),Z5431,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1260 u26 26),Z6570,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R (R Z2671 u20 20) u36 36),(R Z3982 u20 20)⟩,⟨⟨(R u1 Z421 1),(R (R Z5867 u120 120) u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6955 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3125 63),(R (R (R Z4416 u26 26) u90 90) u124 124)⟩,⟨⟨Z691,Z6104,Z691,Z691⟩,⟨(R u118 (R u102 Z1964 102) 118),Z7332,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,Z3399,(R Z4812 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5134 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1010,(R Z6380 u88 88),Z1010,Z1010⟩,(R u63 (R u15 Z2417 15) 63),Z3739⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z5521 u26 26) u90 90),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1366,Z6644,Z1366,Z1366⟩,(R (R Z2855 u117 117) u120 120),(R (R Z4118 u76 76) u126 126)⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5956,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1655,(R Z7084 u88 88),Z1655,Z1655⟩,(R u63 Z3241 63),(R Z4552 u126 126)⟩,⟨⟨(R u79 Z743 79),Z6174,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2027,(R Z7501 u88 88),Z2027,Z2027⟩,Z3467,(R Z4853 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5211 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1075 u117 117),(R Z6456 u98 98),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u49 Z2514 49),Z3799⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5574 u26 26) u90 90) u107 107) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6744,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u49 Z2932 49),(R (R Z4232 u20 20) u107 107)⟩,⟨⟨Z568,Z5994,Z568,Z568⟩,⟨Z1765,(R Z7203 u88 88),Z1765,Z1765⟩,(R u63 Z3265 63),(R Z4736 u76 76)⟩,⟨⟨(R u15 Z761 15),Z6205,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2105 u42 42),(R (R Z7523 u88 88) u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3540,(R (R Z4920 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5260 u20 20),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1168,Z6524,Z1168,Z1168⟩,(R u49 Z2550 49),Z3861⟩,⟨⟨Z373,(R (R Z5706 u120 120) u126 126),Z373,Z373⟩,⟨Z1496,Z6884,Z1496,Z1496⟩,(R (R Z2990 u26 26) u42 42),(R (R Z4370 u26 26) u90 90)⟩,⟨⟨(R u79 Z647 79),(R Z6046 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,Z7241,Z1871,Z1871⟩,Z3324,(R Z4766 u124 124)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6256 u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2203,Z7640,Z2203,Z2203⟩,Z3618,(R (R (R Z4968 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z6280,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2295,(R Z7651 u98 98),Z2295,Z2295⟩,Z3637⟩,⟨⟨(R u1 Z200 1),(R (R Z5288 u20 20) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,(R Z6541 u98 98),Z1181,Z1181⟩,(R u49 Z2597 49),Z3873⟩,⟨⟨(R Z400 u88 88),(R (R Z5750 u120 120) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1504,(R Z6903 u88 88),Z1504,Z1504⟩,(R u63 Z3037 63),(R (R Z4380 u26 26) u90 90)⟩,⟨⟨(R u79 Z659 79),Z6060,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1894 u38 38),Z7272,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3351,(R Z4773 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5102 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z964,(R Z6354 u88 88),Z964,Z964⟩,Z2352,Z3690⟩,⟨⟨Z249,(R Z5462 u124 124),Z249,Z249⟩,⟨(R Z1283 u90 90),Z6588,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2719 49),Z4008⟩,⟨⟨(R u65 Z437 65),Z5890,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6982 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3162 127),(R Z4458 u120 120)⟩,⟨⟨Z714,Z6128,Z714,Z714⟩,⟨Z1978,(R (R Z7401 u88 88) u98 98),Z1978,Z1978⟩,Z3420,(R (R (R Z4820 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5168 u112 112),Z88,Z88⟩,⟨(R Z1018 u88 88),(R Z6410 u98 98),(R Z1018 u88 88),(R Z1018 u88 88)⟩,Z2468,Z3759⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5531 u26 26) u90 90) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,Z6692,Z1388,Z1388⟩,(R Z2880 u54 54),Z4148⟩,⟨⟨Z512,Z5968,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7121,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3251 127),(R Z4640 u120 120)⟩,⟨⟨(R u79 Z748 79),Z6184,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2039,(R Z7506 u88 88),Z2039,Z2039⟩,Z3495,(R (R Z4891 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5223 u20 20) u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z6468,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,(R u49 Z2520 49),Z3829⟩,⟨⟨Z354,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z354,Z354⟩,⟨Z1452,(R Z6794 u88 88),Z1452,Z1452⟩,(R u113 Z2952 113),(R (R Z4242 u20 20) u120 120)⟩,⟨⟨(R Z588 u44 44),Z6004,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u100 Z1798 100),(R Z7208 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z3270 63),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u15 Z766 15),Z6220,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2119 106),(R (R Z7530 u88 88) u98 98),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3560,(R (R Z4929 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4988 u76 76) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z6306,Z917,Z917⟩,⟨Z2303,Z7714,Z2303,Z2303⟩,Z3644⟩,⟨⟨(R u1 Z211 1),(R (R Z5418 u26 26) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1202,(R Z6548 u98 98),Z1202,Z1202⟩,(R u113 Z2632 113),Z3880⟩,⟨⟨(R Z404 u88 88),(R Z5830 u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1529,Z6911,Z1529,Z1529⟩,Z3082,(R (R Z4404 u26 26) u90 90)⟩,⟨⟨Z678,Z6068,Z678,Z678⟩,⟨(R u102 Z1906 102),Z7287,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3359,(R (R Z4782 u20 20) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5109 u26 26) u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z6360 u88 88),Z969,Z969⟩,(R (R Z2373 u38 38) u42 42),Z3716⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5509 u26 26) u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1341,Z6608,Z1341,Z1341⟩,(R u63 Z2811 63),(R Z4038 u120 120)⟩,⟨⟨(R u65 Z452 65),(R Z5915 u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1630,Z7018,Z1630,Z1630⟩,Z3189,(R Z4502 u120 120)⟩,⟨⟨Z721,Z6140,Z721,Z721⟩,⟨Z1990,(R Z7434 u98 98),Z1990,Z1990⟩,Z3437,(R (R (R Z4824 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5184 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z6428,Z1023,Z1023⟩,(R Z2476 u44 44),Z3763⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5540 u26 26) u90 90) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,Z6714,Z1393,Z1393⟩,(R Z2885 u54 54),(R (R (R Z4199 u20 20) u26 26) u90 90)⟩,⟨⟨(R u15 Z519 15),Z5980,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7174 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3255 127),(R Z4706 u126 126)⟩,⟨⟨(R u79 Z753 79),Z6192,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z7512 u88 88) u98 98),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3501,(R (R Z4899 u112 112) u124 124)⟩⟩,⟨⟨⟨Z152,(R (R (R (R Z5231 u20 20) u26 26) u90 90) u112 112),Z152,Z152⟩,⟨(R u118 (R u86 Z1122 86) 118),Z6492,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,(R u113 Z2537 113),Z3842⟩,⟨⟨Z363,(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126),Z363,Z363⟩,⟨Z1470,Z6818,Z1470,Z1470⟩,(R u113 Z2958 113),(R (R Z4252 u20 20) u126 126)⟩,⟨⟨Z618,Z6020,Z618,Z618⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7220,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u63 Z3274 63),Z4755⟩,⟨⟨(R u79 Z787 79),Z6232,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7551 u88 88),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3589,(R (R (R Z4952 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5050 u76 76) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z6314,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2319,(R Z7750 u98 98),Z2319,Z2319⟩,Z3661⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R Z6560 u98 98),Z1235,Z1235⟩,Z2645,Z3885⟩,⟨⟨(R u1 Z411 1),(R (R Z5856 u107 107) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1553,(R Z6948 u88 88),Z1553,Z1553⟩,(R Z3096 u44 44),(R (R (R Z4413 u26 26) u90 90) u124 124)⟩,⟨⟨Z688,Z6092,Z688,Z688⟩,⟨(R u118 (R u102 Z1958 102) 118),(R (R Z7310 u88 88) u98 98),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,Z3378,(R Z4807 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5113 u26 26) u90 90) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,(R Z6368 u88 88),Z1004,Z1004⟩,(R u106 (R u102 Z2392 102) 106),Z3724⟩,⟨⟨(R u102 Z282 102),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1357,Z6632,Z1357,Z1357⟩,(R u127 Z2849 127),(R (R (R Z4068 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z481 u42 42),Z5930,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1648,Z7046,Z1648,Z1648⟩,(R Z3203 u54 54),(R Z4544 u120 120)⟩,⟨⟨(R u15 Z734 15),Z6160,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2015,(R Z7490 u88 88),Z2015,Z2015⟩,Z3460,(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5192 u124 124) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),Z6448,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u49 Z2509 49),Z3793⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1404,(R Z6721 u98 98),Z1404,Z1404⟩,(R u49 Z2926 49),(R Z4208 u20 20)⟩,⟨⟨(R u79 Z550 79),Z5988,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7191,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z3261 127),(R (R Z4730 u124 124) u126 126)⟩,⟨⟨Z758,Z6200,Z758,Z758⟩,⟨Z2083,(R Z7519 u88 88),Z2083,Z2083⟩,Z3519,(R Z4913 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5236 u20 20),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1142,Z6508,Z1142,Z1142⟩,(R u49 Z2544 49),Z3854⟩,⟨⟨Z367,(R Z5659 u112 112),Z367,Z367⟩,⟨Z1490,(R Z6841 u98 98),Z1490,Z1490⟩,Z2976,(R (R Z4316 u26 26) u90 90)⟩,⟨⟨(R u15 Z634 15),Z6036,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7231,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z3319,Z4763⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6246,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z7633 u98 98),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3615,(R (R Z4963 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5065 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,Z6338,Z950,Z950⟩,⟨Z2345,(R Z7765 u98 98),Z2345,Z2345⟩,Z3680⟩,⟨⟨(R u65 Z238 65),Z5432,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,Z6572,Z1274,Z1274⟩,(R u100 Z2683 100),Z3992⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6956 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3127 63),(R (R (R Z4418 u26 26) u90 90) u126 126)⟩,⟨⟨Z694,Z6108,Z694,Z694⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z7343 u98 98),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,Z3412,(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5135 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1011,(R Z6388 u88 88),Z1011,Z1011⟩,(R u63 (R u15 Z2420 15) 63),Z3741⟩,⟨⟨(R u102 Z291 102),(R (R (R Z5526 u26 26) u90 90) u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1369,Z6652,Z1369,Z1369⟩,Z2865,(R Z4122 u20 20)⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5958,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1656 u88 88),(R Z7088 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u63 Z3247 63),Z4630⟩,⟨⟨(R u79 Z744 79),Z6176,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2028,(R (R Z7502 u88 88) u98 98),Z2028,Z2028⟩,Z3488,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5218 u20 20) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1108 86),Z6458,(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u49 Z2515 49),Z3808⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5576 u26 26) u90 90) u107 107) u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6750 u88 88),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u113 Z2940 113),(R Z4234 u20 20)⟩,⟨⟨Z576,Z5996,Z576,Z576⟩,⟨Z1783,(R Z7204 u88 88),Z1783,Z1783⟩,(R u63 Z3266 63),(R (R (R Z4737 u26 26) u76 76) u90 90)⟩,⟨⟨(R u15 Z762 15),Z6206,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2107 u42 42),(R (R Z7524 u88 88) u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3547,(R (R Z4922 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z5264 u20 20) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1176 u88 88),(R Z6534 u98 98),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2551 49),Z3863⟩,⟨⟨Z374,(R (R Z5740 u107 107) u120 120),Z374,Z374⟩,⟨Z1497,(R Z6887 u88 88),Z1497,Z1497⟩,(R (R (R (R Z3013 u90 90) u114 114) u124 124) u126 126),(R (R Z4372 u26 26) u90 90)⟩,⟨⟨(R u79 Z648 79),Z6052,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1885,Z7244,Z1885,Z1885⟩,Z3325,(R Z4767 u126 126)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6260,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2204,(R Z7644 u98 98),Z2204,Z2204⟩,Z3619,(R (R (R Z4971 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20612 ok20612)
