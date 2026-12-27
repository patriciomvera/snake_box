import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s31627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 909830485801779260) (lf 57349)) (node (lf 1269911) (lf 9150503878454858579992) (lf 1269911) (lf 1269911)) (node (lf 118760746303684) (lf 105012755791880) (lf 118760746303684) (lf 118760746303684)) (node (lf 17248952557) (lf 103358120001544) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476885643) (lf 878297594512916496) (lf 11476885643) (lf 11476885643)) (node (lf 16040452267) (lf 119857237147676) (lf 16040452267) (lf 16040452267)) (node (lf 16174915729) (lf 122605478920212) (lf 16174915729) (lf 16174915729)) (node (lf 16980598971) (lf 909804095509299212) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 1080973874818842696) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 131953073193006) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 122607492628530) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 882786896999645204) (lf 3195139) (lf 3195139))) (node (node (lf 118757994471574) (lf 6715317487938654404632) (lf 118757994471574) (lf 118757994471574)) (node (lf 1581247) (lf 113262180548666) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044872) (lf 1062960575552520266) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391789) (lf 846774590507515954) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3318163) (lf 8707755023276515573828) (lf 1204363)) (node (lf 4362346513) (lf 819740897712635932) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 14965735432) (lf 120410416439435) (lf 120410416439435)) (node (lf 2072819) (lf 1062952873400696840) (lf 2072819) (lf 2072819))) (node (node (lf 81000834017453136398098436) (lf 107212853051420) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 92484965266054652776169490) (lf 1080962874132037676) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16309248211) (lf 945837291984273428) (lf 16309248211) (lf 16309248211)) (node (lf 16980598973) (lf 882782499758440460) (lf 16980598973) (lf 16980598973))) (node (node (lf 10182836931263069331460) (lf 684626311150501904) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001394393259) (lf 105565196386356) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 122610042732600) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260681) (lf 972870983906312230) (lf 3260681) (lf 3260681))) (node (node (lf 12550627467) (lf 10200907800) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 9150512907644345892928) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 1062968272133914712) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 945853784457363506) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3375473) (lf 1062958370959196230) (lf 1105927)) (node (lf 10847144912192639614982) (lf 7527082315773431414812) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468941) (lf 6980100104) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130775) (lf 129749620588552) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 360483) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 12885426220) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 12818251814) (lf 47834326425623) (lf 47834326425623)) (node (lf 909407) (lf 81367618863124) (lf 909407) (lf 909407))) (node (node (lf 3691175955) (lf 900799095143497744) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860077) (lf 7379535399074901999670) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 1062954528037240892) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 107758314094630) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280084) (lf 8855247886883911794712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 119860189937736) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091597) (lf 891789696731021320) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473729) (lf 107759119401016) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053944579064422538) (lf 105563585773596) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12322920488879339945998) (lf 1004411577950584844) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13872496543862660726840) (lf 76971988271116) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18143082815497) (lf 878304194132918326) (lf 18143082815497) (lf 18143082815497)) (node (lf 30239992635415) (lf 1117024657037197356) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882073) (lf 1004410480452206634) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105473) (lf 882786895388934164) (lf 2105473) (lf 2105473))) (node (node (lf 31337759301641) (lf 7527172381168909221904) (lf 31337759301641) (lf 31337759301641)) (node (lf 139100906021045) (lf 119858981978166) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693637) (lf 1062972120760156228) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 1062942977796014122) (lf 3408159) (lf 3408159))) (node (node (lf 270363) (lf 9150422813661565763608) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 136353267253326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 6174326792) (lf 16040911055) (lf 16040911055)) (node (lf 3162443) (lf 6980075576) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3424599) (lf 945859282820808764) (lf 548869)) (node (lf 1237135) (lf 9298086838244058185752) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 81370235961352) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332435) (lf 115454224302088) (lf 8255332435) (lf 8255332435))) (node (node (lf 1155085) (lf 927848735286345744) (lf 1155085) (lf 1155085)) (node (lf 1433745) (lf 138548935098396) (lf 1433745) (lf 1433745)) (node (lf 131955221430416) (lf 81368088772628) (lf 131955221430416) (lf 131955221430416)) (node (lf 16846250171) (lf 76972793724940) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 13826023502) (lf 14161436819) (lf 14161436819)) (node (lf 11511308765289750364184) (lf 7379517383576880857140) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 50033349713947) (lf 105015977410616) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 8707754996888236507156) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 7600761203478323494936) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 136351925076026) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 1004421478253002834) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 1062947375842525234) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3228003) (lf 8707773037675025088580) (lf 1089541)) (node (lf 10805780625) (lf 918820090991181852) (lf 10805780625) (lf 10805780625)) (node (lf 8634058123378647646346) (lf 107758515421192) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980582581) (lf 107759119400968) (lf 16980582581) (lf 16980582581))) (node (node (lf 86321394720901) (lf 900827138327379996) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617462112403) (lf 918834384642424876) (lf 100617462112403) (lf 100617462112403)) (node (lf 14564352149) (lf 1004421474092253204) (lf 14564352149) (lf 14564352149)) (node (lf 141304224653501) (lf 8707754992490189996044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537312403) (lf 6862873421732043227152) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 109963242962996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788972978204) (lf 129755190755384) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3195149) (lf 103358120001574) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 6641611576436974796824) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 129749620613212) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 891816085010481208) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 111057654480970) (lf 13355835527)) (node (lf 58827831877675) (lf 7084369465202851627036) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980237) (lf 666609717040283660) (lf 13758980237) (lf 13758980237)) (node (lf 16577781975) (lf 666609714423037964) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 5301985295) (lf 5301985295)) (node (lf 12685058227) (lf 13422362668) (lf 12685058227) (lf 12685058227)) (node (lf 135804250415303) (lf 122608700391462) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105583) (lf 972858889278373908) (lf 2105583) (lf 2105583))) (node (node (lf 10268893319) (lf 7084360451406527102992) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311925) (lf 105565330604086) (lf 68723839311925) (lf 68723839311925)) (node (lf 942147) (lf 909834883244310596) (lf 942147) (lf 942147)) (node (lf 3375385) (lf 129749620686886) (lf 3375385) (lf 3375385))) (node (node (lf 86322065875085) (lf 7084369463003828371480) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 9150666034429723279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 138554371817676) (lf 1062926485121237000) (lf 138554371817676) (lf 138554371817676)) (node (lf 3178821) (lf 108858631045176) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1812045835) (lf 3473789) (lf 1812045835) (lf 1812045835)) (node (lf 59927477723149) (lf 7527172387765978988572) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197967) (lf 1004418175020449804) (lf 13893197967) (lf 13893197967)) (node (lf 17249018073) (lf 765688906225369100) (lf 17249018073) (lf 17249018073))) (node (node (lf 1224996691971768328) (lf 1080971125167358006) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418967) (lf 9297969756748374245422) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691900403601495359512) (lf 122606955855914) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8658034801) (lf 972858889278521364) (lf 8658034801) (lf 8658034801))) (node (node (lf 48932092846101) (lf 113259361976336) (lf 48932092846101) (lf 48932092846101)) (node (lf 139101174472861) (lf 9150666024534118629430) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449927719) (lf 108858027245638) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 846770195413827626) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 7600923333064909127704) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 136353804124246) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 882798990016725000) (lf 1974385) (lf 1974385)) (node (lf 3293515) (lf 7453367414664683094076) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 8707836083671761879100) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 9150566928849641881624) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 14965587976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990867) (lf 129749620293640) (lf 1990867) (lf 1990867))) (node (node (lf 24740957921293) (lf 13087408144) (lf 24740957921293) (lf 24740957921293)) (node (lf 1974465) (lf 900815587817930796) (lf 1974465) (lf 1974465)) (node (lf 63227757748243) (lf 1004406080929234964) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727732019293) (lf 7969840193544191967244) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944596496389) (lf 14362894422) (lf 15944596496389) (lf 15944596496389)) (node (lf 67623924949035) (lf 9297978767246163886132) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407790235) (lf 107758515421240) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 8707836061681529323540) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 9150287705672744402968) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 109964048269376) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 122609640210514) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 846774592655032370) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 107759119597636) (lf 1409392645)) (node (lf 319523) (lf 1134992876326191132) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 111057050353672) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023543) (lf 972886377069330440) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 107214061027372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 864793387331960876) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564237461) (lf 81370840555540) (lf 14564237461) (lf 14564237461)) (node (lf 1056887) (lf 8707773006888699510796) (lf 1056887) (lf 1056887))) (node (node (lf 12147957909) (lf 8855121781696298680336) (lf 12147957909) (lf 12147957909)) (node (lf 35738222026805) (lf 9298077846437966217268) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 909830485197799484) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 129749620293670) (lf 3326221) (lf 3326221))) (node (node (lf 51129505521685) (lf 95667712540696) (lf 51129505521685) (lf 51129505521685)) (node (lf 11953832472922519257092) (lf 9298239982621621616704) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68726792429613) (lf 129757338239080) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359035) (lf 103360267518008) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133315338247) (lf 3375481) (lf 118754235875416) (lf 40133315338247)) (node (lf 90068884532267569981440010) (lf 9297978754052024352796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480325) (lf 765688908842614796) (lf 15906480325) (lf 15906480325)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 13087653934) (lf 11745222795) (lf 11745222795)) (node (lf 1482931) (lf 1117004865827602476) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061571270) (lf 122609640030246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056431) (lf 6936741465019331723284) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 100065222246416) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 109963377180726) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990887) (lf 972885278027612228) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 801734198334734378) (lf 3522841) (lf 3522841))) (node (node (lf 103914654638229) (lf 8043600154838469885976) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023060679) (lf 131955086458956) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 882786895388639240) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 111057654333496) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 11068532865973856059404) (lf 9298059818845317169180) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13893214409) (lf 76972190040076) (lf 13893214409) (lf 13893214409)) (node (lf 8389615707) (lf 8707628891700623392780) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 963877535123947578) (lf 1204243) (lf 1204243)) (node (lf 135252682399894) (lf 105564793733166) (lf 135252682399894) (lf 135252682399894)) (node (lf 14564384921) (lf 860290894866645042) (lf 14564384921) (lf 14564384921)) (node (lf 17249050865) (lf 7231970434992514236436) (lf 17249050865) (lf 17249050865))) (node (node (lf 84628054252196339615170568) (lf 136349106503696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9298023808194401697948) (lf 105565599039546) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16577781959) (lf 945866978798223434) (lf 16577781959) (lf 16577781959)) (node (lf 3260711) (lf 882798992432857130) (lf 3260711) (lf 3260711))) (node (node (lf 516111) (lf 9298023787849274884120) (lf 516111) (lf 516111)) (node (lf 57730333745221) (lf 138553095848026) (lf 57730333745221) (lf 57730333745221)) (node (lf 13577380161132323242088) (lf 93465468026888) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359055) (lf 8707746011679214305340) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 7453376426261984362564) (lf 1597573)) (node (lf 2214830097) (lf 9150666008041444212760) (lf 2214830097) (lf 2214830097)) (node (lf 129207314784459) (lf 122607492284424) (lf 129207314784459) (lf 129207314784459)) (node (lf 16309182643) (lf 945859281344233480) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000833945388945089052676) (lf 900827138058944536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 864790088797028396) (lf 1466419) (lf 1466419)) (node (lf 12470512453668770955282) (lf 891794096455729172) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 14020102025499227422780) (lf 7305793435686459179020) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10182728842672787832836) (lf 16644595832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648939) (lf 9297996781644673400884) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021967331803290) (lf 122609103093816) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3383707) (lf 93462246801446) (lf 3383707) (lf 3383707))) (node (node (lf 12550643867) (lf 837753097467297816) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151776) (lf 8855355995265201438784) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726059) (lf 118753631895640) (lf 15906726059) (lf 15906726059)) (node (lf 3277107) (lf 882803390479368242) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1155205) (lf 3244397) (lf 972886378143219782) (lf 1155205)) (node (lf 1474692) (lf 9297942725255005323292) (lf 1474692) (lf 1474692)) (node (lf 59928551710733) (lf 118753631862792) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896983) (lf 111057654333448) (lf 7986896983) (lf 7986896983))) (node (node (lf 918820095555379332) (lf 107214866432044) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1089973376486105234) (lf 1116994970222805036) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1761367) (lf 105014769303590) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 8707836057283482812428) (lf 1007727) (lf 1007727))) (node (node (lf 6641530511650192507012) (lf 7379400270195359711248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33539064504365) (lf 131953475846196) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 122608163717180) (lf 1827031) (lf 1827031)) (node (lf 3457297) (lf 972880879511109670) (lf 3457297) (lf 3457297))) (node (node (lf 51131384569877) (lf 7379508360984463310872) (lf 51131384569877) (lf 51131384569877)) (node (lf 13758963909) (lf 9150503904843137646664) (lf 13758963909) (lf 13758963909)) (node (lf 110016824881924623630434348) (lf 801717702841434120) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3350935) (lf 909834881834975288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (node (lf 102266259726474) (lf 9150422815860589019164) (lf 102266259726474) (lf 102266259726474)) (node (lf 1062962225558880396) (lf 1004406080392364044) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66527500640313) (lf 765688905285812236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892968591) (lf 12080021539) (lf 13892968591) (lf 13892968591)) (node (lf 12685058197) (lf 14630469676) (lf 12685058197) (lf 12685058197)) (node (lf 9076798001593970114710) (lf 129757338239014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 765693306687799316) (lf 2023647) (lf 2023647))) (node (node (lf 7896026202252887867526) (lf 105562780467216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115557187765) (lf 9150503894947532996662) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990851) (lf 107764958167108) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 945849385739550762) (lf 3473693) (lf 3473693))) (node (node (lf 846764701413228692) (lf 9297978751853001097240) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8486466157489772093634) (lf 9298276018015710412876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 1062930883167813640) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 1062964968028782648) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 9298077833243826683932) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893181585) (lf 122604942589964) (lf 13893181585) (lf 13893181585)) (node (lf 8255135803) (lf 8707664920497642422284) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 927851487487967304) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 112161863598126) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 1004410480989077554) (lf 14564270233) (lf 14564270233)) (node (lf 17248952513) (lf 846758100785922068) (lf 17248952513) (lf 17248952513))) (node (node (lf 87971199107220) (lf 9298275985030361579536) (lf 87971199107220) (lf 87971199107220)) (node (lf 532543) (lf 9150485882748046737466) (lf 532543) (lf 532543)) (node (lf 66528037642313) (lf 111057050501194) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 945849386410852394) (lf 3195179) (lf 3195179))) (node (node (lf 1319063) (lf 9150485864056349065240) (lf 1319063) (lf 1319063)) (node (lf 13490512069) (lf 9298276037806919712880) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200706664) (lf 882803388063301640) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162451) (lf 891816087292264508) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90117) (lf 3342675) (lf 8707773033276978577468) (lf 90117)) (node (lf 1269903) (lf 9298077831044803428376) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 76972189384712) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 107756703383560) (lf 1974509) (lf 1974509))) (node (node (lf 13624369291) (lf 878301992559493136) (lf 13624369291) (lf 13624369291)) (node (lf 16040452239) (lf 9150566931048665137180) (lf 16040452239) (lf 16040452239)) (node (lf 16174882961) (lf 1004396185324437524) (lf 16174882961) (lf 16174882961)) (node (lf 16846315739) (lf 945832893065134092) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 13691805772) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 136351119769646) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278219) (lf 105015306682418) (lf 51133398278219) (lf 51133398278219)) (node (lf 3219847) (lf 882786897804951572) (lf 3219847) (lf 3219847))) (node (node (lf 118757994471572) (lf 7084252369413516525592) (lf 118757994471572) (lf 118757994471572)) (node (lf 1564859) (lf 117660227125306) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860028488) (lf 1062972121162809418) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457325) (lf 882803388063350834) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3514795) (lf 7969903274725300846660) (lf 1597579)) (node (lf 10805813401) (lf 837755296490553372) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478226456770) (lf 105015977410568) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980533429) (lf 891820483057057800) (lf 16980533429) (lf 16980533429))) (node (node (lf 86321394720907) (lf 878297595318222876) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 1135006070465789996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1004418175557320724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105067180221) (lf 8707745985290935238668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99516071190675) (lf 6420151563962208682000) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001260109995) (lf 8855301945472603127860) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 12818546744) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293449) (lf 93464662720550) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 1080947480969183256) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 9298086860234290741312) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 1062972122102333528) (lf 15772246187) (lf 15772246187)) (node (lf 3506485) (lf 972875382221635634) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 945866979402203210) (lf 2617319431)) (node (lf 1400875) (lf 98966515908636) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 14966128648) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712130743) (lf 129749620686856) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 548908) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 1116998268757737516) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 14965735462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138689183988937637950) (lf 846758097832951828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838659603) (lf 9664036880) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 7379562420672666271798) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 1062952873400983612) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 1062968266563715110) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 9150395792063801491480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 131954818023496) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135039063399416012) (lf 972854491231649800) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3506497) (lf 1062957271447273528) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205143287027277830) (lf 3391869) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538124898317) (lf 8855301932278463594524) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920488879339913230) (lf 909804096918732812) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 113643749955258445145505848) (lf 76972793577484) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224988445433233416) (lf 900827140072210486) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 1135043453861691436) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426767385) (lf 972882534281707562) (lf 66526426767385) (lf 66526426767385)) (node (lf 8658067577) (lf 891794094777892884) (lf 8658067577) (lf 8658067577))) (node (node (lf 18143619751945) (lf 109960827043856) (lf 18143619751945) (lf 18143619751945)) (node (lf 139100906021021) (lf 131953610063926) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 1004413780866187334) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 7231970447087142141994) (lf 3440927) (lf 3440927))) (node (node (lf 270359) (lf 9297996766251510611992) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 138552290541646) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 801734195516096520) (lf 16040911023) (lf 16040911023)) (node (lf 3195211) (lf 129749620588600) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 90119) (lf 3490135) (lf 8707809062073997606972) (lf 90119)) (node (lf 1564823) (lf 8043744270026546003992) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 122605478772744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 118753161838600) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 963877532305375248) (lf 15944059559947) (lf 15944059559947)) (node (lf 1974447) (lf 9150666010240467468316) (lf 1974447) (lf 1974447)) (node (lf 131955221397648) (lf 105013293023252) (lf 131955221397648) (lf 131955221397648)) (node (lf 16846119099) (lf 1062926485121597452) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 1080977173353726030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 100067638165556) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 122608163455032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 7969903248337021779988) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 8043483061248158040088) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 138550948364346) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449960491) (lf 115455097012306) (lf 7449960491) (lf 7449960491)) (node (lf 3440943) (lf 7231970451485188653106) (lf 3440943) (lf 3440943)))) (node (node (node (lf 872488965) (lf 3309923) (lf 972885277826285636) (lf 872488965)) (node (lf 12953329817) (lf 10469343260) (lf 12953329817) (lf 12953329817)) (node (lf 8634058124478159274122) (lf 122608700391432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2039989) (lf 1062957271447273480) (lf 2039989) (lf 2039989))) (node (node (lf 112710479126669) (lf 927848736091652124) (lf 112710479126669) (lf 112710479126669)) (node (lf 133602945179827) (lf 963870381587218476) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728709) (lf 81370236551188) (lf 1728709) (lf 1728709)) (node (lf 16980484285) (lf 7969903243938975268876) (lf 16980484285) (lf 16980484285))) (node (node (lf 99516339658901) (lf 7084234350616960499728) (lf 99516339658901) (lf 99516339658901)) (node (lf 9224227824150619963546) (lf 9298059832039456702516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492372788972978204) (lf 129749620613176) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3244301) (lf 107756703383590) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 6715398552731947221016) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 136352327729216) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 129757338239068) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506487) (lf 909830483788398648) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 1062960569982353482) (lf 13355901063)) (node (lf 90067113590792198824411146) (lf 7527091322972686172188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1004384090159480844) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781943) (lf 6936642381429482881036) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 878304193596047406) (lf 9731956875) (lf 9731956875)) (node (lf 103915996995733) (lf 1117002666804314156) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 108858027065382) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105567) (lf 81370840088596) (lf 2105567) (lf 2105567))) (node (node (lf 12282175639) (lf 98965710602256) (lf 12282175639) (lf 12282175639)) (node (lf 35738221912093) (lf 8855301946572114755638) (lf 35738221912093) (lf 35738221912093)) (node (lf 942115) (lf 1004413780731969604) (lf 942115) (lf 942115)) (node (lf 3424537) (lf 801734195918815274) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186389) (lf 7379517368183718068248) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821732469624815622) (lf 113263388508236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138554573168844) (lf 765693303332175880) (lf 138554573168844) (lf 138554573168844)) (node (lf 3195205) (lf 1062958370958917688) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 1351112876580225036) (lf 8043681221830785957916) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16040714439) (lf 972882532268441612) (lf 16040714439) (lf 16040714439)) (node (lf 140754200477912) (lf 7231889365801174908940) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1187983) (lf 1135014320695902262) (lf 1187983) (lf 1187983)) (node (lf 104465887019158) (lf 100067235512366) (lf 104465887019158) (lf 104465887019158)) (node (lf 1549304248486395928) (lf 1062954526829281322) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8658034753) (lf 81370034929684) (lf 8658034753) (lf 8658034753))) (node (node (lf 48932092846089) (lf 117657408552976) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100905971869) (lf 9298276005921082507318) (lf 139100905971869) (lf 139100905971869)) (node (lf 7986798631) (lf 122608834805830) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 7305793452179133595690) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 105563317338136) (lf 221199) (lf 221199)) (node (lf 57730333745223) (lf 138552827412566) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856946281) (lf 891806189405683720) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342667) (lf 7969876248729490063420) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3293529) (lf 103361073086524) (lf 1106053)) (node (lf 8191210140627507527822) (lf 131951596797976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 105014769303560) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990835) (lf 882808885621522440) (lf 1990835) (lf 1990835))) (node (node (lf 42333143965709) (lf 1080971122617221136) (lf 42333143965709) (lf 42333143965709)) (node (lf 1974417) (lf 11677319212) (lf 1974417) (lf 1974417)) (node (lf 12470512453668972421186) (lf 882810540257738772) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926889492573) (lf 846753701934104588) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 29139004497941) (lf 1080981571400237142) (lf 29139004497941) (lf 29139004497941)) (node (lf 94902964506261946789871642) (lf 7084387492795500675124) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1126021967331868874) (lf 122608700391480) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3416479) (lf 81370840530964) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957988797898440714) (lf 9297861658262689251352) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705568800) (lf 9150485886046581620800) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 1062964968028889170) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 846774593460338738) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 1062957271447470148) (lf 4630618117)) (node (lf 352291) (lf 6715398554930970476572) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 122609103093768) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147507) (lf 108857825738760) (lf 8121147507) (lf 8121147507))) (node (node (lf 918813498284261508) (lf 107214463729708) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837769598330101906) (lf 900822184887795756) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1777813) (lf 122605479460884) (lf 1777813) (lf 1777813)) (node (lf 1056879) (lf 945832894541742092) (lf 1056879) (lf 1056879))) (node (node (lf 99516339626117) (lf 9150269686876188377104) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026797) (lf 113261777895476) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 972882535489667132) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 882808885621522470) (lf 3375377) (lf 3375377))) (node (node (lf 51129505521677) (lf 9150368770466037219352) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 9298276011418640646208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 666609712007053320) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391803) (lf 103361072824376) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271621) (lf 3408249) (lf 1062968266563747928) (lf 13745036271621)) (node (lf 102816082649227) (lf 7084387479601361141788) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758931085) (lf 1004400582834143244) (lf 13758931085) (lf 13758931085)) (node (lf 66528440295513) (lf 7969660049559096819724) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 13892706443) (lf 13892706443)) (node (lf 12148170901) (lf 1135019264605519916) (lf 12148170901) (lf 12148170901)) (node (lf 8191327264458147414166) (lf 122610042732582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056415) (lf 7231889370199221420052) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 9150404794865009737744) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810925) (lf 9150485880549023481910) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892547) (lf 1004421477313478724) (lf 1892547) (lf 1892547)) (node (lf 3244315) (lf 846770192461004842) (lf 3244315) (lf 3244315))) (node (node (lf 103914654638221) (lf 100065759117336) (lf 103914654638221) (lf 103914654638221)) (node (lf 118210990497927) (lf 136353133035596) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 891794094777597960) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 1062960569982206008) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (node (lf 1351139265865949196) (lf 112160655638556) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 16174932173) (lf 122604942491660) (lf 16174932173) (lf 16174932173)) (node (lf 8389615675) (lf 801717703244398604) (lf 8389615675) (lf 8389615675))) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 109962840309806) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043081) (lf 1004406082942500914) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249050817) (lf 7305757411287486660628) (lf 17249050817) (lf 17249050817))) (node (node (lf 84628054252200188107210760) (lf 138548129792016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1135012671898730652) (lf 9150449853951027707962) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 135255904018630) (lf 972888583004946506) (lf 135255904018630) (lf 135255904018630)) (node (lf 3309863) (lf 8707746001783609655338) (lf 3309863) (lf 3309863))) (node (node (lf 778255) (lf 7527172385566955733016) (lf 778255) (lf 778255)) (node (lf 48933166948361) (lf 136355548954736) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657386792662171752) (lf 1062942977795899400) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440975) (lf 7453376421863937851452) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3178845) (lf 7969885260326791331908) (lf 1138823)) (node (lf 4362346525) (lf 9298239960631389061144) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 4228317192) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980582643) (lf 972880879511109640) (lf 16980582643) (lf 16980582643))) (node (node (lf 81000834017446539126980612) (lf 10200834072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 900818886352863276) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698602707) (lf 1004411578487455764) (lf 14698602707) (lf 14698602707)) (node (lf 114852675792889672121417788) (lf 7453367388276404027404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182836931263069331474) (lf 16913031292) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103916399648923) (lf 7379562419573154644020) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 122609640030264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 846770192460890150) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 864774695634173976) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 9150503900445091135552) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 122610042765400) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 891810588928819250) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 8707836089169320017990) (lf 13221601413)) (node (lf 30239724199943) (lf 6862999529118679597084) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468997) (lf 122610042732552) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986667575) (lf 118754235842568) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 109964249595948) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322962) (lf 1135009369000722476) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106587207) (lf 122606955348006) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007711) (lf 76972794019852) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 85771570872336) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 136351522422836) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 105015977771068) (lf 1827023) (lf 1827023)) (node (lf 3490065) (lf 103360267517990) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569869) (lf 7527082313574408159256) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490495621) (lf 113263120072776) (lf 13490495621) (lf 13490495621)) (node (lf 110016824868412175078228012) (lf 76969572139016) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375425) (lf 945863679390810168) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128655344124075) (lf 9297996768450533867548) (lf 128655344124075) (lf 128655344124075)) (node (lf 1695823) (lf 882810539720867852) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259417176) (lf 76969572352012) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 7600842263877932630150) (lf 12080144436) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482901) (lf 16107044908) (lf 1482901) (lf 1482901)) (node (lf 1777753) (lf 93462716678186) (lf 1777753) (lf 1777753)) (node (lf 2023615) (lf 801722101290909716) (lf 2023615) (lf 2023615))) (node (node (lf 1253401) (lf 8855301925681393827856) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 9150512902146787754038) (lf 106115557187741) (lf 106115557187741)) (node (lf 133056612319426) (lf 107759119622212) (lf 133056612319426) (lf 133056612319426)) (node (lf 3490077) (lf 972870983906426922) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413228684) (lf 7084387477402337886232) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7896134315035445444742) (lf 117661569302606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 93461307244552) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 118753430536248) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 8043708243428550230044) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174932113) (lf 1062926485121916940) (lf 16174932113) (lf 16174932113)) (node (lf 16980599027) (lf 846753699786588172) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570256915) (lf 963880284506996808) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023607) (lf 113261375242286) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711884953) (lf 1004418177570586674) (lf 16711884953) (lf 16711884953)) (node (lf 1157563659344281792) (lf 8707709960891962720276) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 972865490711134356) (lf 702645107706527768) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516155) (lf 9298059835337991585850) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820872) (lf 122609103241290) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244331) (lf 972870984980430890) (lf 3244331) (lf 3244331))) (node (node (lf 1319055) (lf 9298059816646293913624) (lf 1319055) (lf 1319055)) (node (lf 119310502125765) (lf 14965792806) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194349) (lf 891810587452260360) (lf 16175194349) (lf 16175194349)) (node (lf 3195219) (lf 8707755018878469062716) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 7969939299124273365052) (lf 155653)) (node (lf 1564827) (lf 113259898847256) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 122604941836296) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105585) (lf 108856349229064) (lf 2105585) (lf 2105585))) (node (node (lf 13624500363) (lf 878304191582781456) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 131951865233436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131955221430472) (lf 801722103908155412) (lf 131955221430472) (lf 131955221430472)) (node (lf 16846315707) (lf 972854491232010252) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 963883583041880142) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 138550143057966) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978123) (lf 122607492726834) (lf 67626206978123) (lf 67626206978123)) (node (lf 3227907) (lf 8707745989688981749780) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 7379400274593406222360) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 8855419042361449857082) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 972892981051457618) (lf 1925227) (lf 1925227)) (node (lf 3506477) (lf 972875381952938034) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3162467) (lf 909834883042984004) (lf 1597587)) (node (lf 10805813393) (lf 864776894657429532) (lf 10805813393) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 103360468844552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990837) (lf 972885277557686280) (lf 1990837) (lf 1990837))) (node (node (lf 112709673787531) (lf 878301993364799516) (lf 112709673787531) (lf 112709673787531)) (node (lf 92487031319405306755432466) (lf 837769590141796396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14564352197) (lf 972882532805312532) (lf 14564352197) (lf 14564352197)) (node (lf 17249050861) (lf 7969885229540465754124) (lf 17249050861) (lf 17249050861))) (node (node (lf 10268876947) (lf 6641512492847125954576) (lf 10268876947) (lf 10268876947)) (node (lf 7010609527555859234970) (lf 9150449850652492824628) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1567320846287716428) (lf 12818645048) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3326217) (lf 97860293378086) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 1116976278525018136) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 6980100188) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 1062947375842918450) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 972888577166475338) (lf 4764803079)) (node (lf 32438747504683) (lf 9297969746852769595420) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980293) (lf 129755190755336) (lf 13758980293) (lf 13758980293)) (node (lf 16577880279) (lf 666609713215078412) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 1597484) (lf 5301723147) (lf 5301723147)) (node (lf 1387141674337476658) (lf 1135012667535654956) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 103367511432038939215052822) (lf 105015977410598) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105595) (lf 882786895388786708) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 95667175669776) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977645) (lf 7527136373262611120182) (lf 35738221977645) (lf 35738221977645)) (node (lf 942183) (lf 891820484734795844) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 6980075558) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663780156267462668) (lf 9297969744653746339864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821735768226848834) (lf 136352864600136) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 138554573168874) (lf 76971988058120) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522881) (lf 972886377069330488) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143287027277828) (lf 3416479) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59927477723179) (lf 9150449837458353291292) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893198023) (lf 1004413776973873164) (lf 13893198023) (lf 13893198023)) (node (lf 13872528070709319761976) (lf 1062926485121449996) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1224996691971784716) (lf 963877534855512118) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407855638) (lf 6715425586424339398702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486510664) (lf 122606955757610) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8658067569) (lf 909808493555810324) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759285257) (lf 9150485859658302554128) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557138589) (lf 136351656640566) (lf 106115557138589) (lf 106115557138589)) (node (lf 7047274567) (lf 945864779774967878) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 7969840210036866383914) (lf 3473695) (lf 3473695))) (node (node (lf 270351) (lf 7379562404179991855128) (lf 270351) (lf 270351)) (node (lf 48933166964805) (lf 119861129461846) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040714415) (lf 93462246801416) (lf 16040714415) (lf 16040714415)) (node (lf 3244363) (lf 129749620686904) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3178841) (lf 972880879779774524) (lf 155655)) (node (lf 1826967) (lf 117657945423896) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 12818104328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023667) (lf 6174474248) (lf 2023667) (lf 2023667))) (node (node (lf 24740152582155) (lf 981891930814890000) (lf 24740152582155) (lf 24740152582155)) (node (lf 16174669969) (lf 9298239962830412316700) (lf 16174669969) (lf 16174669969)) (node (lf 131955087179920) (lf 81370236256276) (lf 131955087179920) (lf 131955087179920)) (node (lf 9298289549712696230074) (lf 7231970430594467725324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 1135020368882270286) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 8855256909476329340980) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 107756703440952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 909808495569223700) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 85772107743256) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601592) (lf 9298276008120105762874) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255266891) (lf 122609640112210) (lf 8255266891) (lf 8255266891)) (node (lf 3457327) (lf 7748479285549995622450) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 972885278631592004) (lf 1409359877)) (node (lf 12953329809) (lf 1080949679992438812) (lf 12953329809) (lf 12953329809)) (node (lf 1679437) (lf 108858027065352) (lf 1679437) (lf 1679437)) (node (lf 2072757) (lf 909835981346619400) (lf 2072757) (lf 2072757))) (node (node (lf 112710479093893) (lf 981870486713819164) (lf 112710479093893) (lf 112710479093893)) (node (lf 133603213615283) (lf 12214255660) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728661) (lf 122605479362580) (lf 1728661) (lf 1728661)) (node (lf 1153060609606910140) (lf 909804096717406220) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537345173) (lf 7379382255796850196496) (lf 10537345173) (lf 10537345173)) (node (lf 9224227823600260169882) (lf 112162266251316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846287601692) (lf 882810542942093372) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3260685) (lf 118753161838630) (lf 3260685) (lf 3260685))) (node (node (lf 33537051025429) (lf 7084333434206809341976) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 138551351017536) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 129755190755432) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178809) (lf 945859281344233528) (lf 3178809) (lf 3178809)))) (node (node (node (lf 108861718642823) (lf 3539313) (lf 115455700992082) (lf 108861718642823)) (node (lf 90068884478223274941366282) (lf 100066027552796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 105012756004876) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 900827139535339566) (lf 9731956871) (lf 9731956871)) (node (lf 12685058227) (lf 1135017065582231596) (lf 12685058227) (lf 12685058227)) (node (lf 135804116164807) (lf 122608834625574) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105535) (lf 1062930883167961108) (lf 2105535) (lf 2105535))) (node (node (lf 14429659287) (lf 7084369458605781860368) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311917) (lf 9150449851752004452406) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 7231925411090868355114) (lf 3473689) (lf 3473689))) (node (node (lf 103914386186381) (lf 7527091320773662916632) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 117661435084876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211051) (lf 81367618715656) (lf 7584211051) (lf 7584211051)) (node (lf 3227973) (lf 972888576092618808) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 1351139265865949226) (lf 109961632350236) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 13893165199) (lf 972854491702034444) (lf 13893165199) (lf 13893165199)) (node (lf 2056315) (lf 7969759128750899150860) (lf 2056315) (lf 2056315))) (node (node (lf 1187981) (lf 900827140340645946) (lf 1187981) (lf 1187981)) (node (lf 135252682399922) (lf 9150404811357684154414) (lf 135252682399922) (lf 135252682399922)) (node (lf 14564384969) (lf 105015306289202) (lf 14564384969) (lf 14564384969)) (node (lf 8657969217) (lf 81370840236052) (lf 8657969217) (lf 8657969217))) (node (node (lf 84628054144109948558278664) (lf 119856431841296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 864795044787683484) (lf 7379562422871689527354) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 6912794663) (lf 122608834904134) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 7453367404769078444074) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 8855301930079440338968) (lf 778267) (lf 778267)) (node (lf 48933166964745) (lf 131956025983066) (lf 48933166964745) (lf 48933166964745)) (node (lf 70926084186217) (lf 972870983906312200) (lf 70926084186217) (lf 70926084186217)) (node (lf 3391821) (lf 882808887232200764) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1062952873400959036) (lf 1138821)) (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 105015306240008) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 891816085010481160) (lf 16577880243) (lf 16577880243))) (node (node (lf 42334217707533) (lf 702645107102547992) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174817425) (lf 819754091852234796) (lf 16174817425) (lf 16174817425)) (node (lf 12470404365078690807826) (lf 882786897200971796) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68726792364093) (lf 846753702739410956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29138736029701) (lf 14631329882) (lf 29138736029701) (lf 29138736029701)) (node (lf 94905178124558541550665754) (lf 7379535397975390371892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999919527894007962) (lf 122608834625592) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3482023) (lf 1062930883168403476) (lf 3482023) (lf 3482023))) (node (node (lf 10537361555) (lf 810731499300421656) (lf 10537361555) (lf 10537361555)) (node (lf 12953559201) (lf 9298059838636526469184) (lf 12953559201) (lf 12953559201)) (node (lf 16846266603) (lf 1062972121699680338) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 7305793456577180106802) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 1062957271447568452) (lf 4630683653)) (node (lf 417827) (lf 7527055294175667142684) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 115455096930312) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121147479) (lf 108858631045128) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095555379338) (lf 100060054863916) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1089973376620331187) (lf 918836583665713196) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1613973) (lf 1062930883168428052) (lf 1613973) (lf 1613973)) (node (lf 1056863) (lf 972854491500707852) (lf 1056863) (lf 1056863))) (node (node (lf 10537312389) (lf 9297843639466133225488) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 117659824472116) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 105015977672764) (lf 778319) (lf 778319)) (node (lf 3408145) (lf 891816085010481190) (lf 3408145) (lf 3408145))) (node (node (lf 33537050976269) (lf 6715425574329711493144) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 8043699260418551283784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 110016824881924623630630988) (lf 76968364179464) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473723) (lf 1062952873400696888) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133315338245) (lf 3424633) (lf 1062968266563846232) (lf 40133315338245)) (node (lf 129205167055019) (lf 7379535384781250838556) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906480269) (lf 105012756152332) (lf 15906480269) (lf 15906480269)) (node (lf 70926621024313) (lf 666609717644263436) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11745222791) (lf 878304193998700596) (lf 11745222791) (lf 11745222791)) (node (lf 12685058197) (lf 13825065004) (lf 12685058197) (lf 12685058197)) (node (lf 9076798002144061571222) (lf 14966030374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056383) (lf 7305676346494193844244) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 102264245534736) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 112162400469046) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990891) (lf 107758515617860) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 882798990016839722) (lf 3375389) (lf 3375389))) (node (node (lf 6936696433977169445004) (lf 8855256894083166552088) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 138552156323916) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 81370034634760) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 972892974139195448) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 8855355975473992138780) (lf 1433647) (lf 1433647)) (node (lf 13893214353) (lf 105012756545548) (lf 13893214353) (lf 13893214353)) (node (lf 8255332443) (lf 6936777489418304241676) (lf 8255332443) (lf 8255332443))) (node (node (lf 1812111379) (lf 1080971125435793466) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813337) (lf 9150485876150976970798) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441666201) (lf 882810542271004722) (lf 119311441666201) (lf 119311441666201)) (node (lf 17249018097) (lf 7453331363877431509012) (lf 17249018097) (lf 17249018097))) (node (node (lf 84628054252200188107194376) (lf 9150666003643397701648) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1135011022429913244) (lf 9298023806540972556346) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 66528037642343) (lf 972888576562495562) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 891806190882308138) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614215221262) (lf 7600959361861928157208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 138554572243056) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200723052) (lf 97860293378056) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490127) (lf 7969885255928744820796) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 891820484533469252) (lf 1204359)) (node (lf 2214797329) (lf 9298275989428408090648) (lf 2214797329) (lf 2214797329)) (node (lf 129206375243915) (lf 12818251784) (lf 129206375243915) (lf 129206375243915)) (node (lf 2040051) (lf 103360267517960) (lf 2040051) (lf 2040051))) (node (node (lf 81000834017453136398098442) (lf 10201096216) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 63225878470707) (lf 918833285130780716) (lf 63225878470707) (lf 63225878470707)) (node (lf 16309215443) (lf 909808494965243924) (lf 16309215443) (lf 16309215443)) (node (lf 14020088513050138345532) (lf 7969876222341210996748) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10182836929063844724740) (lf 1135039060579942512) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001394393267) (lf 7527136372163099492404) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605901) (lf 118753161895992) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211529) (lf 882798990016725030) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 900803493190008856) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 9298077853035035983936) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 118754235899992) (lf 16040943787) (lf 16040943787)) (node (lf 3375413) (lf 891810589734125618) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3342701) (lf 108858631225414) (lf 1220741)) (node (lf 10846928735012479320070) (lf 7084360458003596869660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458639373) (lf 6376095752) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130803) (lf 1062968266563715080) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 117660831105068) (lf 1140973579) (lf 1140973579)) (node (lf 1482805) (lf 900825483422728236) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 105015306240038) (lf 65426915254355) (lf 65426915254355)) (node (lf 974959) (lf 1062926485121892364) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 9297861653864642740240) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 138550545711156) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 103361073111100) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 103361072824358) (lf 3522833) (lf 3522833))) (node (node (lf 85835946946058649289785356) (lf 8043591147639215128600) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 918844288368394372) (lf 8043744296414825070664) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 110016824881924623227781164) (lf 846753699786227720) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3408193) (lf 972885277557686328) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128654538793098) (lf 7379562406379015110684) (lf 128654538793098) (lf 128654538793098)) (node (lf 61028197556295) (lf 882782499154460684) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710259417144) (lf 846753699786440716) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 16643981356) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 105014769418282) (lf 66526426882121) (lf 66526426882121)) (node (lf 1958111) (lf 801722103706828820) (lf 1958111) (lf 1958111))) (node (node (lf 13745439023113) (lf 9150449830861283524624) (lf 13745439023113) (lf 13745439023113)) (node (lf 139101174472891) (lf 9298086854736732602422) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 122608700686404) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 93464662835242) (lf 3522845) (lf 3522845))) (node (node (lf 846763051944411276) (lf 7379535382582227583000) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8486430125394151096454) (lf 119860592590926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 3758407688) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 118754235842616) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11476787339) (lf 1597475) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 113260167282716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174915785) (lf 1062972117002059788) (lf 16174915785) (lf 16174915785)) (node (lf 16980599019) (lf 882782497342423052) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 981894683016511560) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 117659421818926) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903761928345) (lf 972882534818578482) (lf 136903761928345) (lf 136903761928345)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 972865490711134356) (lf 6420169582758764707864) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516151) (lf 112162668904506) (lf 516151) (lf 516151)) (node (lf 13282160193960349040712) (lf 111057654505546) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309867) (lf 8707836073776157229098) (lf 3309867) (lf 3309867))) (node (node (lf 1564833) (lf 112160387203096) (lf 1564833) (lf 1564833)) (node (lf 14564270279) (lf 14965792824) (lf 14564270279) (lf 14564270279)) (node (lf 16175194349) (lf 97862709297160) (lf 16175194349) (lf 16175194349)) (node (lf 3227987) (lf 7969903270327254335548) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 945859282015502396) (lf 286725)) (node (lf 1826971) (lf 9150512885654113337368) (lf 1826971) (lf 1826971)) (node (lf 43435877294091) (lf 105013292728328) (lf 43435877294091) (lf 43435877294091)) (node (lf 1990771) (lf 111055640920072) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 900827137522073616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581231) (lf 136349911810076) (lf 1581231) (lf 1581231)) (node (lf 113263389507728) (lf 1004400583371014164) (lf 113263389507728) (lf 113263389507728)) (node (lf 16846250203) (lf 76971988418572) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 981897981551394894) (lf 12013756563) (lf 12013756563)) (node (lf 11511056563710617616408) (lf 7084369478396991160372) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 51133398212635) (lf 1062954527366152242) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260675) (lf 891794097059708948) (lf 3260675) (lf 3260675))) (node (node (lf 1946378259) (lf 7526974227183351070744) (lf 1946378259) (lf 1946378259)) (node (lf 1564847) (lf 131953878499386) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 972892974609006674) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 97863514652722) (lf 3359023) (lf 3359023)))) (node (node (node (lf 873778601320824964) (lf 3195235) (lf 909834883848290372) (lf 873778601320824964)) (node (lf 12953329821) (lf 900805692213264412) (lf 12953329821) (lf 12953329821)) (node (lf 8634004080183119200394) (lf 107764957872136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2072825) (lf 107758314094600) (lf 2072825) (lf 2072825))) (node (node (lf 112710479093899) (lf 878304192388087836) (lf 112710479093899) (lf 112710479093899)) (node (lf 102816619602099) (lf 864791188308672556) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777875) (lf 972858889748545556) (lf 1777875) (lf 1777875)) (node (lf 17249050813) (lf 891789699013197836) (lf 17249050813) (lf 17249050813))) (node (node (lf 99516339626131) (lf 6715299469142098378768) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150620029098) (lf 9298023803242437673012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567303803656044572) (lf 14966128696) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3178765) (lf 846774590507466790) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 1134990677302935576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 119859653066816) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 14966128732) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 882808885621522488) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 8707836091368343273546) (lf 4765048839)) (node (lf 25841543503883) (lf 6863008536317934354460) (lf 25841543503883) (lf 25841543503883)) (node (lf 15906480331) (lf 129749620613128) (lf 15906480331) (lf 15906480331)) (node (lf 16577880247) (lf 6567707499954620760076) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723143) (lf 878300895061114926) (lf 5301723143) (lf 5301723143)) (node (lf 11363464596172608782356) (lf 918844280247222316) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311441748167) (lf 107758515421222) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105591) (lf 891794094777745428) (lf 2105591) (lf 2105591))) (node (node (lf 10268893331) (lf 6715425569931664982032) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 7600923349557583544374) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 909834889686761540) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 129749620588582) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 6863008534118911098904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98530627489893313900199942) (lf 138551887888456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957302051020) (lf 76972793364488) (lf 131957302051020) (lf 131957302051020)) (node (lf 3547567) (lf 108857825738808) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 9298023790048298139676) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 945832893937762316) (lf 16040714443) (lf 16040714443)) (node (lf 16712130777) (lf 6567806579146423091212) (lf 16712130777) (lf 16712130777))) (node (node (lf 1224996691971784712) (lf 13087719478) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 98967723868206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549287205854838808) (lf 105014769811498) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8658067521) (lf 945837291111645204) (lf 8658067521) (lf 8658067521))) (node (node (lf 48929945329673) (lf 112159850332176) (lf 48929945329673) (lf 48929945329673)) (node (lf 139101174472885) (lf 138550679928886) (lf 139101174472885) (lf 139101174472885)) (node (lf 7047274535) (lf 972886377539240006) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 846770194608521258) (lf 3490079) (lf 3490079))) (node (node (lf 778273) (lf 7527136356769936703512) (lf 778273) (lf 778273)) (node (lf 57729259987013) (lf 131955757547606) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855513644349823500462) (lf 846770192460890120) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260747) (lf 7305793462074738245692) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 972880880585080892) (lf 155659)) (node (lf 1564815) (lf 119856968712216) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 6375653384) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2056435) (lf 6979780616) (lf 2056435) (lf 2056435))) (node (node (lf 24740957888523) (lf 9663963152) (lf 24740957888523) (lf 24740957888523)) (node (lf 1581201) (lf 9298275991627431346204) (lf 1581201) (lf 1581201)) (node (lf 1728595) (lf 122605479067668) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 7453331359479384997900) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496403) (lf 981902379597906006) (lf 15944596496403) (lf 15944596496403)) (node (lf 32439015923739) (lf 9150404814656219037748) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825607806998102042) (lf 107764957872184) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326211) (lf 972858889547218964) (lf 3326211) (lf 3326211))) (node (node (lf 3959644171) (lf 8855139800492854706200) (lf 3959644171) (lf 3959644171)) (node (lf 96718788228421268288241696) (lf 7527172407557188288576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266859) (lf 115455701016658) (lf 8255266859) (lf 8255266859)) (node (lf 3506479) (lf 7969840214434912895026) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 8707836088069808390212) (lf 4630585349)) (node (lf 864779649611399312) (lf 1116978477548273692) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 51132458688581) (lf 122608834625544) (lf 51132458688581) (lf 51132458688581)) (node (lf 138555110080692) (lf 945864778902454280) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 702640716170477700) (lf 13087506460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619585683) (lf 1116992771199516716) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777861) (lf 105013293416468) (lf 1777861) (lf 1777861)) (node (lf 1056891) (lf 909804097522712588) (lf 1056891) (lf 1056891))) (node (node (lf 10268876933) (lf 83572547584016) (lf 10268876933) (lf 10268876933)) (node (lf 1548349) (lf 8855355988668131672116) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 882808887433527356) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 6174474278) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 7379481339386699038744) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512800755778) (lf 9150666030031676768320) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 62129722466349) (lf 129749620686943) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277113) (lf 972880879511109688) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 1062964968028962898) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 9150404801462079504412) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886871693) (lf 122604942049292) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150697582724241866934) (lf 7305577262904345001996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 927848737299611694) (lf 13892722831) (lf 13892722831)) (node (lf 12148170901) (lf 13690830892) (lf 12148170901) (lf 12148170901)) (node (lf 135804116066455) (lf 122609103093798) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 765693304271880212) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 7379517363785671557136) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 9298023804341949300790) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 7305712387385840779306) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 7600878297068635340824) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393167559) (lf 119860458373196) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 846758097832804360) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 111056849027128) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 1351139264859291660) (lf 9150485866255372320796) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8781650092016033906830) (lf 1004421473555382284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615731) (lf 765688909446594572) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319057) (lf 927848738104918074) (lf 1319057) (lf 1319057)) (node (lf 1107989974220161174) (lf 102266258800686) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885015) (lf 122607492333618) (lf 16711885015) (lf 16711885015)) (node (lf 17249050873) (lf 1062930883168108564) (lf 17249050873) (lf 17249050873))) (node (node (lf 84628054252200188107210772) (lf 131951059927056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1135012671898730676) (lf 7527136375461634375738) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16040911047) (lf 1062972120894373958) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 7969876238833885413418) (lf 3227943) (lf 3227943))) (node (node (lf 188431) (lf 9150449835259330035736) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 136354072559706) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161132323242088) (lf 93464662720520) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490125) (lf 882808888037507132) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1062952873401057340) (lf 1204357)) (node (lf 2214830105) (lf 138548666662936) (lf 2214830105) (lf 2214830105)) (node (lf 113813212455051) (lf 97862910623752) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315699) (lf 909830483788398600) (lf 16846315699) (lf 16846315699))) (node (node (lf 42334217805837) (lf 702645109250031640) (lf 42334217805837) (lf 42334217805837)) (node (lf 131954281660560) (lf 837768490630152236) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512451469747699730) (lf 1004410478975811604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 14020102025499227553852) (lf 8707709956493916209164) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 83417800140907063963435012) (lf 16107724912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550600218) (lf 102266661453876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868826) (lf 111057050353720) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3514795) (lf 1062930883168501780) (lf 3514795) (lf 3514795))) (node (node (lf 10537361547) (lf 819738698689380376) (lf 10537361547) (lf 10537361547)) (node (lf 17248559293) (lf 112163071557696) (lf 17248559293) (lf 17248559293)) (node (lf 15906726091) (lf 118760074346584) (lf 15906726091) (lf 15906726091)) (node (lf 3227955) (lf 882803389674061874) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 909835983359918150) (lf 10000375941)) (node (lf 1482885) (lf 95667980976156) (lf 1482885) (lf 1482885)) (node (lf 51132458688525) (lf 118760074313736) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147447) (lf 1062958370958917640) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095354028164) (lf 107214597963820) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1089971177462849682) (lf 12482723884) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 118761350267028) (lf 1062972117538930708) (lf 118761350267028) (lf 118761350267028)) (node (lf 1007735) (lf 972854492306014220) (lf 1007735) (lf 1007735))) (node (node (lf 12147990677) (lf 7084252365015470014480) (lf 12147990677) (lf 12147990677)) (node (lf 68723839311931) (lf 119858847760436) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 103360469106748) (lf 1827035) (lf 1827035)) (node (lf 3440913) (lf 945859281344233510) (lf 3440913) (lf 3440913))) (node (node (lf 51129237020685) (lf 7084360455804573614104) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940561512599404548) (lf 112163608428616) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016382146554406048989228) (lf 765688905285599240) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506491) (lf 891820483057057848) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 129749620686940) (lf 40133852209157)) (node (lf 129204361715851) (lf 102265050841116) (lf 129204361715851) (lf 129204361715851)) (node (lf 130305886822541) (lf 122604942196748) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926620893241) (lf 8707529812508821061644) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 13892706439) (lf 900827139937992756) (lf 13892706439) (lf 13892706439)) (node (lf 1548469) (lf 14362001452) (lf 1548469) (lf 1548469)) (node (lf 9076798002144061472918) (lf 129755190755366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023663) (lf 7969759133148945661972) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 7379562399781945344016) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 8855355989767643299894) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925315) (lf 122608700588100) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 909820588183715882) (lf 3391773) (lf 3391773))) (node (node (lf 720662262378037388) (lf 9150404799263056248856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118211393151111) (lf 9298239989218691383372) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 81370839941128) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 115454895603768) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 9150503880653881835548) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174932169) (lf 76972794044428) (lf 16174932169) (lf 16174932169)) (node (lf 8255332411) (lf 801717706465624076) (lf 8255332411) (lf 8255332411))) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 7600977388355065577518) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885001) (lf 882803389875388466) (lf 16711885001) (lf 16711885001)) (node (lf 17249018049) (lf 7969840197942238478356) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307817394325) (lf 9298239956233342550032) (lf 119307817394325) (lf 119307817394325)) (node (lf 1135012671898681500) (lf 109963645616186) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 66528037642341) (lf 1004421477716131914) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 891806191687614506) (lf 3162411) (lf 3162411))) (node (node (lf 1319067) (lf 109961363914776) (lf 1319067) (lf 1319067)) (node (lf 57730333745161) (lf 138555109113976) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657395039200723048) (lf 846774590507466760) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539279) (lf 891816086486958140) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 891820485338775620) (lf 1597575)) (node (lf 4362346521) (lf 810733698323677212) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 6375800840) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712097973) (lf 103361072824328) (lf 16712097973) (lf 16712097973))) (node (node (lf 81000834017453136196747268) (lf 13087473688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225878437907) (lf 12080021548) (lf 63225878437907) (lf 63225878437907)) (node (lf 14430134419) (lf 1004413777510744084) (lf 14430134419) (lf 14430134419)) (node (lf 16980599021) (lf 882782498953134092) (lf 16980599021) (lf 16980599021))) (node (node (lf 10182836931262867980292) (lf 5756068777307456864272) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399583387) (lf 7600923348458071916596) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 118760074313784) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227913) (lf 891806189405683750) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 927825091356885016) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 113262583201856) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 122610042863704) (lf 16846250187) (lf 16846250187)) (node (lf 3391797) (lf 909824987438334002) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1613957) (lf 3285391) (lf 1062958370959097926) (lf 1613957)) (node (lf 10847144907794593103878) (lf 7379508363183486566428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 14966030344) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130791) (lf 6980075528) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 119859854393388) (lf 1140973575) (lf 1140973575)) (node (lf 31339638579221) (lf 918839882200645676) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003847) (lf 122607492284454) (lf 65426781003847) (lf 65426781003847)) (node (lf 974943) (lf 1062926485121990668) (lf 974943) (lf 974943))) (node (node (lf 5838675991) (lf 864770297587662864) (lf 5838675991) (lf 5838675991)) (node (lf 33539064438813) (lf 9298239976024551850036) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 122608163815484) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 1062952873400696870) (lf 3178773) (lf 3178773))) (node (node (lf 85837127537679366701088780) (lf 98966247473176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 117661166649416) (lf 1630279) (lf 1630279)) (node (lf 139104127639757) (lf 882782497342062600) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440961) (lf 107758314094648) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128655344099466) (lf 7527136358968959959068) (lf 128655344099466) (lf 128655344099466)) (node (lf 43435743043599) (lf 1004410478438940684) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872528070710259286072) (lf 972854491231862796) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9346855575561) (lf 837769590745808950) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 16912449580) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106505241) (lf 882810541734133802) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445859000902036996286) (lf 846758097833099284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48929945346069) (lf 9298023783451228373008) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399665309) (lf 117659958689846) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047258181) (lf 1062957271447494724) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 93465468141610) (lf 3359007) (lf 3359007))) (node (node (lf 846764701413179532) (lf 102264782405656) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8486466154191170060422) (lf 131955220676686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 103358119854088) (lf 16040943791) (lf 16040943791)) (node (lf 3342663) (lf 1062968266563715128) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624270987) (lf 107212047745040) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 117658213859356) (lf 11745452175) (lf 11745452175)) (node (lf 13758963857) (lf 105013292875796) (lf 13758963857) (lf 13758963857)) (node (lf 16980599003) (lf 891789696731381772) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 119858445107246) (lf 35737953542169) (lf 35737953542169)) (node (lf 1117012018962432152) (lf 1004421476105519154) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075))) (node (node (lf 118757524684948) (lf 6641530511643681980440) (lf 118757524684948) (lf 118757524684948)) (node (lf 516143) (lf 9298077849736501100602) (lf 516143) (lf 516143)) (node (lf 13282196222757368004680) (lf 122609103339594) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375405) (lf 1062942977796407338) (lf 3375405) (lf 3375405))) (node (node (lf 1826977) (lf 8855355973274968883224) (lf 1826977) (lf 1826977)) (node (lf 14564270277) (lf 14966030399) (lf 14564270277) (lf 14564270277)) (node (lf 1974511) (lf 97863514603528) (lf 1974511) (lf 1974511)) (node (lf 3277139) (lf 909830484996472892) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p31627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c3ba83f91da91c661ff8f0a8e073b3c77285870ee90026017802d0012000c3aa8719085a112477f8587081a1f8c381876d0fd23b1238cc02f005a00a4059807900f63b4c77f87190eea3b123bcc14b02f11dd62ae80090006159c3f4876b0eda1bfc381882f0ef21f8c2be87d70b5e1032128c02d00521dd41d28251096a1dd6017802d0eaa3c0a128c2511d960fe40038f068e231c443ba40078012001c000856d047e0f243f6c7730fbb20843ee41f18182030c3f681f10a1d0b2e1658776906321c442041f1885a00ac01680290012000c0f8823905b611147288e450fd2161c20688158eda217c3f147ff90ba1f823f6c0530a1e0e9401483bd005600b40f88239057a12d41ff82d11ca639147248e470cb241ea3eac6ff0fa91fa600380010ace08fa3d6c85d105d1e5e42e87768e1b1f742bf870d1065195e11e87e2837b06f406e86570f5a1e5a3ebc0070006162412647ad835200a422980b88f3305341094797805e00b476287558052092a38cc5890b0e3db2384c7090ffd195e0de86568e2b002400087138aca0f2232bc029047200ac01682db1c89163e38188308b171c243cc456b87f23a9a11ec7030fad06f60608055018603740de81a9047a159c0008007047e1db438187e3005e15ac01480b9015e01e403d8453085a00240018f6d08aa10342c38f728ad7159c0048001000e08fc3b9870d0fba0f243b687030fc600a42878239074a00ac01680290012000c16d8e4f07f20ef4216844508a2394472b85870819143e017802b005a00a4726824b85b608e2124c7e5109e1ff211ec02f005207c405c80af00f2114c7b841f1805600b40148239037f0b6c72a41bd818201540f981f103d60794017802b005a001c0018001049208f42b3823f0ed61db437f8703103620bc3bc87fb049a092c29f85470b12162c2c785910afa15fc37485f51082210c38c8713102a21bc3ab87ed0d8606f40df84430c6a0d0c28743918fc20b2e42e8836847b08f412481a90182030c06e802f005600b40148797017202bc03d82cb0b2241fa165c007000609343be870d0fd2195a152c85f0ed908f612481a9018203740f581e5005600b40038003000208f411f876b0eda1bfc38187ad0ef2092c18681bd0eae1c4c3de830d0182014c06e802f005600a483c8239057a0e4211ec007000600042a1824d0ef21c0c3b6823d05be0a92128c45307790926060805503e607c40f581e5005e00ac0168007000209241658567047e1dac3b686ff0e06206c41787790ff6209c128853f0a8e16242c5858f0b2215f42bf86e90bea210442187190e26205443787570fda1b0c0de81bf088618d41ab850fa0ee143c2924251818207c40f581e5005600b400480070006094419f81bd0eaa1d6438c87150f621e0c18a82730cee15742a642cb8492030400380010ad608fc3b687030ef206a406080dd005e00ac0168029000e000c165833f04a216443cb80b9210202ba3cbc797047115ae12481a90182030c06e80070006150c2b5833f04a21df438687e9005e00ac01680290472195c3cbce77059e395232bc0290012000c84180b88ad70924165c1a900520b2c11c45698e1a1fa2165c0dd005e00ac0168029059602e42298fef05aa3c0a165ce771d2a0b2c72a42a5805e00ac01490788493030402a81f303e207ac0f2802b005a0024003800120ea3abc2b48567047e1dac3b686ff0e0620bc41382a5061a0c4412481bd0eaa1d6438c871510de1e0c139855d0a9a15f42bf86330bd617b436145698352030402980dd03d60794017802b005a00a400380010ad208fc3b5876d0dfe1c0c3d682a5061a42122b4c1a90182014c06e81f303e207ac0f2802f005600b401485690ad61e5c1868311037a1d5438c886f0d8641e432b907a9d5f41d4060805500a607ac0f2802b005a002400380011d5e08fc3b5876d0dfe1c0c3d6882f104e0a941868249037a421c3ab87590e261c543de88530f060e44139855d0a9a15f42bf863321131ba432f42a58f2a1de4003800500060a942a38250a10f3abc00080c1000e08fc3b586ff0f5a41d40d4805301ba07ac0f2802f005600b40149085837a1d5c38987bd20f20e460f881e505be41ec18386eb07213abe06085670352030c06e802f005600a400380011d5e1f8c381876d047a0b7c83cce890172114c7e04eaf8ada159c2a1802f005600a4004800320f23abc841c42d015e1034840c07b20ff114c813507b800e000416f830920f608f283ec85d0ed53abe017802b005200240019079085a103475084451d5d41ee3b5885d0f5941e605c8ea1074a0ef475383fd1d6d1e5e2a28543000e001400182a504a21e5c3bdc84f0ef541de0048005092d41d615e802904711ce6424873882a305440aa8026a0e7054c0a78026a0e305240a38026a0df19fc0cd8516a0db07c40f58673062e1a6c3d8887110c12d361bc83909393275c5a6830305ee27225a6c9d7169a0bd44f749d786020bcc17f89d6a0d70f7c23883e0a0d3040c833c613056d41960fc820103b5418e8318fbf08663f3a831c437087a3ee2830d0611fa610fc7dc5061887210cc7e1505f887e3fa282ec1fb0406076a82dd05b1d2e10f480a505b887e10ec7494e3187ce0fd41f88e30a0b31b34362819906510ec61ce83b0a0a7416475c843d20a5416621f843b1d69) (ReplayFast.packedGroup 6 0x1d8c0fa470f8ebe07d20c9c7530325004638780108e171c2c00847078e0e0042382c70500211c0638080108dfb1bf400850fb88ca10aa189c37b06250c561bd8314862f0dec18b450b8a62142a261c5330985131629984c488c714d4231440b8742102a207c3a1081d10261d0840889330e8c24c50ed8a6e43b2871c38321c516f629b85bca19b0e0486650cf8706433a861c0ab218541d61d49074a0ef0ea483b50818c324202763c3a91d8d39461bd8e509dab0ea476a497d873e25f238bc3a50e2d3b1629b8ec481ff00ec07f405587060152142c387050911be29d846e877b0e941de45138a6e144a215c3a9085510961d4842488470ea421142ed870a0bb2178c38505e10cb61c1832c864f0e0c193432587060c92251c3ab09450f7e1d383de89b314e426c44d78a72135a26ac53909a90bae1c282ea85df0e1417743e1874e0f821eec3a707b90f661d383d887b70e9c1ed44278752109a214c3a90851134629c84d089a714e4269439987020e6228dc5370a35145e29b85168a2b14dc28a45198a6e14623aac5390ea91dd61c287748e97215c3a550f9825a05ea87bce5b1e62099c78c47618ec207d287ac035076943ce84d83b4a1e31544317480b9046202a3d4c8570f5143be27c817ea1db068c2de50eb81aa034401343b5873a0ed2874c3850c86052c17750e7831207023aec7c70eb943961148178a1c71a0419350e18bb2175c2ad50df870a052c175485590ae215286ed0dd1bab37540dc81bb1b6537566ea81b51b8943766e78dbd036e387255cc39d006a047484d83b493df2ae45328a59066628ba4f0c9ef13c20ccc4d250db880211941f050d18752168c2ad4ab9a1a22b0c19a8ab886530e0c19450d983ee08040bc50d783fe08340bc50d5a1a6088c10081d8854708d415150d3844605e2868c33f06962dca867c6810651391e3788e46a19b1bcc1cc50cb8aca01142bf90c980c2431e419872390421c8a418c38104560d9c1cc478790621e1a862c0c104f9430e1128363217d0cae1c1832aa1830e0c340832aa17f06640ed50bd8b46021412f50bb8dc61a6285cc2d10471270e4e18ac6a16f157c2bf50398bc6177c2ad4ac7846601ac1274a69880211ac1f0496192c229a40488ac6a03740e481683ef20351bfe13386fea16b41ac200503987ea0fa481c50b392e2024454350b189c62efa758c4e109be2f12756c991126602444d24b25964a05ac0b38e48964b3a140b28e52960f2c1c5928e9f08623af2592cb07164a10bc7514e9b87ea157c1da4b25886a2c1a587c46708552c1e7588ead08763a6a4e1c7970e4d26de6f28ecf02ce3d6a4dac9c9136a26dc5838305161d26de17c82fd164926d64e489c3136a0bec4db50af807a04e2856c6cf0d8a19aa855c6e50d3142a61c1860f0c260cb2853c437086640ca852c033076d428e1c1860f0c260c9a1dbc561076d1bfe21f85610b120e74119806b00661bfa3e8c8210fa142860fb820103011d164108744a13f00e411c509d8d5618ba84dc7d30e8f1ee43a35099887610f46e450978a9e154434650958de61ab2849c5d306fe030413d50918dca19c42d5851d0d3617d4847c86310ca210a846c5d30b5a17d2845c6e7071d421e05c86ef0dbd42161d3853b0a720f82841c16b02ce3b823c9c85d0f25060e0c185ad0b5e2f520c1cacf0b562b7a0bfc17f03f2060a840c10909450b961be82e4a0ff1c743e5507b805e0eca83cc3a7009203641f0507780f6109283ac19b032e1092834c53902a2009c0ca82129ee721c43c3475790ca1d5a7b6c22b1e1705340c04f058bee3bfe41887f0817319f433d855a816b02d400a80b89dab01ec2134ed383d60392765c67f0d593b260c5850c9d8f01ec2144ec58d06128428b4eaf829608ac0c04e518cf2064418a4e4f87061a24723c5d70dbd391629b83830d161b7a0efc61902120ada0eec1dd03ee077a3f1c54d0fc616ea4bec56d008e0f2a38ec85f0e3920e607680b28fdf1a0436f47e98faa1f221d7c39d075d1f8e41b885d10491f861ce83b68faf02bc0e481cf04251eb61d985bb0f0b1f343bbc84f10711bfe12787770dfe1f241db47758c9a055c177476d8fc221743e4476b836e027a3aac64d02ae13523a1c69901ce218c43287348e3320fc3a1471780760ef238ac6630e1b1d3c41188588b7b19fc28b45b980f202ba0dec3a90379143e2de853f0b7107c62c384350b7506f62d18085084d040616b8ede81ff0e9422983ff0779015634483268013040407f8212800f02ec06e80c300a6015406081bd001207c4016850f08a600a405c8029047200a41d28137077a0fe400386030c5a172a003cecd000e3c22287c02f005a143c3aa84551e09143e014802f016601e405c802d0eaa324c78286030472172c2e3836b0b260a1414b86f3044e0e62221c57f04df1eb43b541f18a1e07c42288029047200ac01682db1cad07c628783a500520ef41fc802b005a07c472780071c8907c60148239005e00ac09b813112f625f44c38989070e179429d846f0806110c3f787170f0a09bc12182848013030402a80c301ba00240f847038a761794237425185a641a2004c02d04a2002425a845300520e941de80b300f201ec2ae87031d820fe41ff8ec71d92159438a86590e191c0e2ae85670fd2001c3b586ff105e15fc38186590e32)) (q (ReplayFast.packedGroup 6 0x4fc31a84c2a40b11542e55203a0e6009c15482eea40317442fa51ff9c22059c7774eb19d62060c56d50b185fa04f431b82e69d63060c5fa85b317a12fa65f48a1513ee13745064be99d6242c45f451fd95ba2b2427189a09ca706e40dd8e52a3f7055c26c504b8c6a197a555c13d027e2aaa812cb0710c6409421f904aa08f411c75c8433205d414e2d785ab15c5268e4d385ab1345286e2d78a1aa057414c8154b858ce619c45c251f9843e0d2437382ff071d47de1c18199042547d60cc832aa3e7066c20c8518a32301648c851f1844e43328e0c145238147be1679174a3db0c5c8f5d1e7169947a618b91e78f661ef28f2c07923c5468e8d183b2a3c7166412e518b86c6462a8f0c199219d477e1798952a3bb088484986ed1ee61eec1c94761a37e06943b0832aa32b19e48e3518d84321b9404991949da7209c8c6412f84321cec3ad8ed2824b04940978026a3b7463c07251d9808609028ebc05902e547562d0825e8d3719c434d51d3950e148c5e951d1829e0baa8e7c0c11d3621928e6c1030565472e0ab84d6a0db091483651c987560ea428a51c7848a424c8d88316a38b091484951c383320762587c2010292051c88b9143161d470631d82e4a37f106c0d18518a37b06040bf812f20e146ee00e8138a3731b9410c85ad236f02447645151a2a21fca8dac75f0fed429e85380e6a3671d740e151b18f661e228d7c74b0ea541ee021856720f546b62c78824a357063418a51a98136469e39887d2a34b1f9438251a38afe46862c787caa33f1d2c3df8392a33b15c41ef51198cfe44628cdc14b02f91d8612e82590b461d828ccc2430655465e5a681c30eb61f0a8cac5ab22e1458e0c49162a32706540cb8026a2c70d0c8b15191827a05ca8c7c7390ec5463642085f4a27b44f4073518b833243028c4c6c705e1461e0ca812903b145de2e980c10fee1fc439e87911082424c8bb80e4a30b1b1c36786aca30712b40ec51578dce0d348ab51818dce0cdc895517f8c8a1b7a8bec5d508c1185630a86dea2f7175413d5179844e42fa8bbc2670be945d601e8238a2e70d5c74b51718182174c7645121869e44828b7d0a701c945b639c916b818203928b4c6d70509459e1219092a12b1a0484a51658312458e3398316a2c3166412d47998a721e628afc6e722bb2d3434d915b907e1ef28acc67f223d455e1108095225545561228316a2a71fd44155151901213128a7c78104e5453602c80e6a29742f48a4c0d90509451e096817ea28b19fc0cd9118a28702b409a81d6a283174c894513f812244ea894c6ed225144f63a58736a277030412280e521263dcc3995139841205e289bc38f219605ca89ac0c908c544ce2d68ec8a2631a2c28d512f8186118c1f785f6a25b0304895cb4d221a0392894d113224f43f42fa4761834a14623abc7570ec11d763ae886ca24b064433c83168eb3070c3ac80e4a247052c17851218dce2d3288fc19b0a31447624d8512a2371744230450d83161484338850ca233104c28c5117844604b40eb50c58ce621942e9824510823dcc3d890c504f541b6339869b20da21847b9827aa22b104c2fcc1a50d1614622f9c5f90d6617ca889c21b22231bb45a6510f8d361ae42fa510d8e761f0a885cb4d04e644263c187c0a20f1bf439f811ca20b211c2fb510380f602da880c67f0a3143fe2e883c108c543f63e2884ca1f31bf43e450db812e16bc13950cb8e9e1f0a862c1eb062d3a6e74d80e6a14f1fc439950a58baa09f23acc7390eb142361048180a1171f443b2507b8e161d92769ced3038541ae0fa882a9d9303942fa8e9b8e7a2132723c22309f243e2587c0a7004d21ee1e784d6904319c441048798186039a43bc1090c320ae23ebc0370fad21d61d490da90e70ea458747ad873a1eb2438c3ef21952196372908c90c710e4853485f887e429242ec02f1d35215e33e8e46909f0dfc862484986f2422a1dbc39d076d208e1ce907a904314c47644713873e1c4a150c23505410e4e1bc839284f70dfc13d424f8466093a126c233049910461d08410878b0e7c1e243cb873e0f2a173c37d05cd09061188240847f08c411f427d86fe09f2206c3a108190e3e1bc838e871b0de41c6438b86f20e2a40cc3a720d50ece1ce83b28f8f00d41d844978746125a1e3c39f078d0f261cf83c8879b0e7c1e644938746124a24ac3a309291436298850c88c314d4230475f8f8e1d7a3e2c7c70f891e463e387908ea31f1c3a8473d8f8e1cf20fac82303e91d6e411875a8feb208c3fa47b99046206239dc8230e751d3e411874e80231ee400847318f721cc2392c7b90e491c2e410870a90272084409472f90421cba400c8211001211e42488468f1b21243c6478390921e0a3d0c8570f41202642b8808907f2194431481790ca205a3d9c8650f651e7e432879e8f0321943c0482790e2209a387c8710e1d201643888048fe321c43f847b190e21ec23d2c8710f49207e41f881e902320fc40847af907e1eba0c9c84f03252076427881c8fcb213c3f2472b909e1caa407c85f101d1da642e87688dfb217437e47f990ba1fe2361c8770d8521be43d86c2905b21cc361482b90f21b0a414c8750d85209e43786c28a9b20a42a64825904e15323b4c8250a991d9e416854c8ecb20ac2a641f58ece07d23b1c76503e91d7e3b481f48ea7) (ReplayFast.packedGroup 6 0x36448408d0501ee14ec66090771b6210b42268d5d0ac200d43f093218fa64c7e3a392490239130629b853b098231e498ec44920ed1306260824b19654c6e29b853b263302142d1842aa62f184c15c44c1898236c4989c44725d113062609313262a12bc6ae5315806203e41d192f910bd4c4e08692ff041a07fc0bd44c1836e369a25fc4c1097e117c22e906aa623006c057530f87e6310a063c03f07f20ef2062c0c5018e1bf24c3c5370a76261c4c5840513114c3618c836ea61714e429b92eea6130c641b65301887a1f8297fcda70a6e4bfc4df9301260f18b4982c98d141e148450b5301a5fe26fc69381ff040e4c04981c13703b14c0610686d9059a0d9417789eb13a60bec3158a14a5ff369c98082bd25fe0af48ba5301857a263484f8c79036e45d465950d78a72435c50652ff83fe081c97ed09f03ad4bee064917aa1af435c259820d03fe0602125c03d04954be684d8118a5ef139c407c80f0f951c7e395871ea5e31bb42e8822125cb44141c952e38e561c12970c6ed0719441688287c098b331e462c8c6f25c2196462b52e198f24b8c2af92e510661f4497083aea5db138459a4c5998f24b8c2af92ed18b24bc46258035076a1f4c3a392f518e606e408f82c318ad4bd629c853701e203e407b8c6918a6186425152f3820642ba978d17525e200d416d8c4aa5e30af463c92ed18b24b8c2af83b50fa61d1c16d82d11896314c07b811f037231ca977c3ab21014bb697092ed25c6157c1d987c90fa61f2c3c987470b1e4b942598c4b18ae194416b909d0c0e18443098c6918a603e415f82a305fa0472976c03518964bae16a9174a5c310b497492e118e54ba629b853b25cf165c21152e58abe313c2b3857f25c70fd460252e1885e10f463252df8d160694195515d8dce19c48ae52918ac24a4296ec6f50cd51fbe37887eea5b746842be52d987e2157c93f5243a48625c296bc047047d4b5630185caa50f01b421b92869003151c24c479b90021e6a969d24509254b4633f8512a59f16642e352cd8b2e109a04dc06d0872026a07dc3a301f601a437e52cb8ace010c11f52c986320ae295ec06d0b0e4af2963c56507de01141e452c58b12099c563503b87de40ea961c56723b14b062b283ef0afd4afe1528700a57b10e420652bb887e0eca8fdc64d23f54ae62718a86a56f1bac1c792a70cbd4ad6890870f0f75465e10d9196a56703b405a52b185be34a2957c0fd0c161262956c4310b0e16ea955c16700c14aa619b8a98a54f1f1442d52a58dd6197c42d87c507254a8e3758392a54310ec1db518184424602388c7110fa54a7e2a282a2a53b18b41b9529b8dfa1cfa94cc01704714a5e0b29296a39b0e0c1c282cf23994a5e1fa8ab8a52b0e0c1c2861305a20ad2949c017004202ca948c7e10f0a16da947c533092d4a36021816500b54a2e2d58ec88163005c01080ed016133062278cc0a51303b494152878a06103a942c3ef24c54a0e1c38381052d4a0602f90c70af949fe32c857ea4fb129c335527ba4f600bc0158c5aa4f7309c0198c00a46715942be46578cae10323bed2330efa1cbc91a527996860bf45c9527780d601b466f925b1a8d49d601783b520fe017a645c0f7191549ce3ee8764a4e31f543e483b4a4df00bc3e987cb0e4a163c03082fd216d49b617e8305154d49ae3d48752a4d3153c2e35267827e412c932c70d02dd3b562cb8ed4a4c7011403052618aaa18ba92fc04502ca018292ec06b0135496e1c1838724b3168c0428260a35b46b42bf52578b121da2928d251179949562c8840ca4a72804925d24b16b149465e984e113f9493e2a78426a49b202c262524b85f20bf45cd5249857a427a923c3cb0a8a125a922c7090fb5490e270896aa46f14d406481f499af249c17d892a8e271f543894cc58daa081425585169983165c7634cbd870e0e0430180ed052d32e60b5806098ff11940de4c0d8aca0f12510c0730b22103a4f0c06d013d115e22b83bc93b72ebc17e8b4a935b48dc4d682db18fd26b65108c4d1972330491b820b070607f41c28381021a26b416882d7197a33141868c0d02f205944e3899905f60d344f0862913c526b60868a21189a32e4660820b070607f41c38381181a05e40b289db135a09144cd4c4d87060e1c9154a21a46e0b5c6268cc1246e0e0c0fe8205070a0e046628cd705b631fc0ea81b51442288c51282fb066e27bc3148a3099af09a41318cd6a4832b0c17c8aae99af335c65c923f87060e1c8b05237a2ea48da91dd175247548de63f8383070a48ec6629237058232f491ec613056948de84f8c4d18fe48ec66281b503fa08140ea8381246e28f291dd09f24730e0c0fe8205070248ba91bd09f070607f41028cc5246e075451d8333143d48de1c1833506962a5a91ac06b013d48ce1868589158d48c61f983b4a45f075c1b6522d947a28ec19b8a44a45701e412c522987de159402283caa44f0f9c2b290b6a44b182c07e8496a44705a408e5221961226e417c8b1aa40f1384903521f86f619cc413512b8dda2c56110912a8c2f28fc59583431629185630b8614a43b188481c521b8c6a137432d5219819245f290bc14d02f5485611281daa4270fc485b5211808600bc030907f0761483e0d2868b0a2d48368868392a41706243398314a41318ec0a282e6a2cb0d5c1229164a40f))) (q (q (ReplayFast.packedGroup 6 0x3dc0b28ab90e3d4c760868c0aa62741f438d530f808615fc137823ea5ff01e412e4c59a4ae3162976d2ed137d316662c8c5ea4af115429d86031935115e01d8456a4271a3c2e54cad851a02ca651c5370a76113483b4c9b81da122264bc2330aba495a605c24b1815324615b832c990f140c68c4c8381da16e2605cc0b196e15d46258039195a1b4c36581ff040e427c85c82d7190e0ca40ec8c910d5a1a545c5830d190601e412c82890b71302e2ba81ff040e302c625909f08aa0b5c0ec92b298170b6c84f8c59096a317a541c13701691a4614985ca8aeb2a0c989824b0aea32a4541931b19064bfc2608cad088202240ff820703ae16241338c810aba129c2578ca3192e00cc60586910dfe1eb4305830b0d1e1a546438d7f192115d612592ff15064c6c64184c1190215742018cad0882326c65184ab192e00cc605857522a5326e97f824b195a110426d8a83091e12dc01f8539088a0ef41fc8c9b09762f328bed1a1216d454e1f8921323420eca348c39d0b1208cc845885e8aeb1624133806b087e00cc2ae852f0a6e14ec3d6857507661a4c34886330f921f4c3e687970e621ddc962824d246a49742db837b0a4203042f58bdd22a645f22bac589046615741ce83b30f921f343b487770aea16da97fc24b196d4ab68d083b4a4df0fd441151b587ea49ba8c7c59904bd435e8c780e698170fd4605508181222b52640c567190136468da8460836710f401981b301c2026264fc55f193d1c7e2b38cc88a0f1c7c04c45058a0e14148354d2782060ae264fc3f50afd323e66a8043187d31e62cc85c49507022426081ff040e092c6568c9f03ae10dc0368c79196e349c5418c8f0956325c2af803326021f243e98731013e06ec6c88c90991f32b465185030a6e2b62541ca830ff218ac16b82d11922321c64781bb1b62328c2538ca90cb228ba541c62b00da10dc29b872705ae324464781bb013e00cc64b84ab095e328c65485030cb22a0a693c24b195a327c04481ff040e075c63c8cb70742130484087c921ae0b5c656808903fe081c0eb8c79196e13041d090d70d5610dc36586d90a760dd41bb8d2719464ab46438613213a19ac148828f09ee122a956c503255e1ff43f292870a7e08e4014803f2602325a86bcc9104c6320c86b8239007e302c42e8c96a10332b464f843720fa420464882631906435c11c8029007e323c6058c81192e0fd402185670482157c93787e0a1af1664369820705a218b419485c50516096a840c08903fe081c0eb8c9f195a0b5c6c84db18a064aba6c8c6ab0ff21ffc21b83751a4e328c2819287255e164464383191905349e35586d30a72081c29b83ab210212ac2538611065a325c654909d0b32157c01987e107e219442ad85c50f96158c2f4858f0af531e621b84c10a7214dc2ae8d27194612ac3088c97094600cc3f080170f9a1ddc63c8d9f1921349e2c383a10982140c94387e70ffe1c243e48837255e217c6438c97095e349c6418d9104d232446d3c03f1b3f0b5c11c4d918aba07c4347869519220c646bfc2cd06e9349e30984c10aba1b2c36c826703e21a3c34a8c91059a19ac31742d38c26040c16982b89967194485b4c798d2a09a49564c43a46a469c1db44c198f2367c2598cb30982349c0b28c429adb14dc29d931c9abb1f3c40f85270a4a085c34984be9a7f196c42a88289a0b1f543fc8497092a151420283c498f3092c2608cb302ce310a38fc71f00bd29ee023856d079129ae229853b07fe22b607684868f8f099c91a44c194d636446d384c11afe140c9988d5d0f8e2ed49578d05115a32cc53d8250976b10c42c387fd0e121f943e7840f00060eda53dc20d0db20bc2456d3311aba369c5358d91098235fc3e384310b0e00d407c83b70f921f4c3ff8747250e22b408e4a6b9b4e1f1c2608d7f2662357421885390a6e0eac8408d0514d632cc01a80f7076e1f4c3a38119023a06dc456c2bd213e31e23e3d2ff041a07fc3e3932f1ab91f1e4568c79098235fc3e3930f1b3e129c2598d911966369c07c8035085e140c53d87e10a82126498f880294f71f1c9878d9f094e36442608d7f1b4e140c2598cb3006a03e497f84fb1b621f243e987f90e8e126408e81190c0e0af40dc909d1a7d1f1e4568c791b6213046bf92ff0a6e1f1c6cf84f9094e36446d3842f0a0611545da47c7875a22b463c84c11afe14e429b8a6b196600d453d83ab210234146d380f7085e4c843e34a7b89b612da535c8ad18f24bfc098909e915b4cc46ae8033098235fc6d384370a7214dc4568d910756420425684a71a0a32cc6cf80f7036e046438c87cf261e0ec2456d3311aba00cc2608d7f1b4e10dc10686d90a0622b42598d9f261e0ec43e487f9255e34141788250915b369c2608d7f0a06123c97f8089040e445c6ae803300da0e8486b85390a6e14ec65984b7036e03e427c88ad14f60464535873f07821bf46b6804107b54cc697f820d03fe4cbe25784b502f54cb621987e0a65704c48ba53298aa20ada993c2bd19d300fc11c44c1898236449928ce9095a32ca992c5390a6e14ec2128423004215542514ce98a7214dc2608d910a7633a46d8859708560084991c611094533a6216932318f200c498d8ce900d614e429b83a9098236448408d0501ee099c6d381b7013e1cb438c8118a64714e429b83a90982) (ReplayFast.packedGroup 6 0x5be089816ea7370d741b382b8a7331f7496b5151a2a2118a9cbcbc309c62fca5b4c30505f22da2067c225019d4d963749364a72b08041775393827a0b929c8c05f20371c7438044c58c6a1312173c7a905cd064e80d8192838b044c0e251afa35e05ba9c7c2ff05f22a52830d0611d1639f42188e80a71b15b41e6538b88620eda386c1730e1a197a9c4c15705e14e1e75f8dc907de3aa2820ce43206a0fa4820538586c61ab296bc56d25ad4dce9b98adca6f3041c9bc537da6264b2a424c21b069e21228d9c8170f793c2678483ef1e2d46860c591b30d35071e9be8518838b07140f081c682eb126c907417182ea078c0b84bb98f520b925c7d0b723420eba4f9c9f3171e0c145dc5383929a0bdc4a451378dd644da9c0d3812706249417b8926a7070bf41818946a703254c59d82f512654dfe9bf8b3b161a0bf44e0537fa6fe0c0c17b89d4a6ff2da417a8a18a59327b41818baea54f0b3496451919fca38441fa8fc2a26f087c89b41cd80ee073271dc1a506591c5631b8715232138c602193669c4b159c965826f84de15f23a7c38f254e198a0c9ce3b1c62389208ac6e3018614d410e865f10b221443a787f503ea487c413816f02e6118407a80710ce2044c08a804f03261c129bec1a503360dd29bdc04b09960f7a9bcc31b05714dde1378240a6eb18dc09e906aa623004c9885369a6d22abc1798ac2a6e7138456b41cd839a02ba9b8c43110451f763b987dd12f94dbe21c8460a4131ea4904536d95960c1455e536b85f6265a9b4c2f706022a9a54ecaa30b562a72810c3c109890026004813881430fbc1fa9020813b0284001809ca6cf00bc02f907fa0fe208a9b2c5ef0cc64d8e42a8844a6c3211c2f7535f8fa249ba55dd35f06920cc455d535f95620cf45624e8f9d1e10c4746535d88663a5a9adc07901654d665698ab5066e2afa9abd29b023d4d5619591f5034202da9a9c02f07ea010c9659351a626017a96dd2db07654d3e38892caa69b047c007809ea697214432f51538abe454a94bc55f252d1df6134877ca4cf138493348738b3621ca3d6c5610f594cb601a932ca32308748c847618d161d82587c1f9161d43161a090c4a25b0884896534980664cb2627c55f189d1fbe1c187eea5b3159c96c530180664c0291bc37f246d4d1e110916a849b099c126534582a60bc29a1c34b2225482e1a1920aa6830d948f851218436448242fc39d10bd21761ce885c90631bcc418506f8a6e41ba99fc36f267b0ddc0cc832ca4df157c937424d80d6162412651cb8c9a472a172c63705c94cee0cd8516a673012c1ed5337840207e40eb53358092084a999c567047d033e29d80cf04254cc610f816ea25f086c110821f123d36c632892508a5710bc2818db10a5620743fe50f5a1ea10ec2188ffea1eb3fb421a8fe8858f0a6c163509d8ba2030c3e187c10e761fd4423912f01cd17762ee855a9abb16b437285f499b3030c2e8846299a301e412f4ccf8d020a9c1b0832904020baa664c227073132ee17d82f91429313e1f390f49823059c5064bfb8a7229fa505c1670f8f0ee44c2476b8a7214dc9914693865e075230cc6130c5d18262cc9222897f427435584998aaa17120d8cc0b19aa2ae45058cc907ce330c2af83b50fa61cc46088cd10a6e14ec0d88499199e4c6c21292e920ee32ec0338cd9189e099c220876a893314dc281842f179d06c655c8a0b19920f9c661855f076a1f343bb87d30e621d1c3e487f90ffe3044668861917f614bc21687c72662333c28184950932151c304840f081201c422a8cd91aba04640d884bf0bda1a4c2da5331982233445058cc919862ae41f3855f076a1f243ff87f90fa61d1c3988d6d0f8d4c86166862e8f8f186429b853b189e06dc08f82bd0f8e200466785970856334e00a82389003140c40092868f8f313c2168cd908b24c6c3e38cba9417282c2578cd29823282c2538cd294172ae410681ff09b60fac5058c0b021a30440bd816713ed282e55c84db077e282c200525f8042005c0574ccd8a4229fa661c0351815328e00083b4941733546518ccf096a304426d8ab9041a14e40ff8537181605ec0b384ab19a212ec2818a0a994735b462785751572136c1df8401021a335426d820d03fe081c6518c4f03ae06dc608817b02ce263265fc3b9016532ce016925e95732ae42af8cc918160434608820d03fe12bc0bd8cd5095e334c0b3803f021a08e40ff82070a6e330a55ccc1118162ae42578cd302ce00fc0168cb30e82163c65f4cc385ae18b40ec9304997f30441fb83fb0afe19646614cb38c32047415e823895733044605802d19920e741fa885d0fa61d1c6598cd1094e334c66a8167157132ce664839d182221742478539199a1f2c2c787d30e8e0fd4605802d021a12dc66a8cb31572056c1fe84fe9573186455c8119057a06dc84f8c4e996730441fa83fb1965186607c80f72642334430c8cbea64314e429b80f101f2128c66852238d5617122b1c0f924450fee1fd82bd0aca159c2b18ccd210a4c7e009823899031c743a0471f8f9a1ddc2da43fb981608340ff83fb021a05f42b38cd3198605a436c86cb0cd6196450a43fb8ace330c1fd930b1822302c66880f90e3d0fee2b3856519864c7464083fb19991c7e29e9297095e1c7a1fdc5670a7a158c29c853b07b232fc60883e307f6)) (q (ReplayFast.packedGroup 6 0x483407344c5827e1384262548186ca33228ebc21d23ad432e86594468843108423740658d7a17da031c22503ad0006032800100c551fe16b909e988710fc621547d87b24ffca3dc5710dbd51e60ed8197085551de110945a8cc315e4330942aa8eb19f43565323a64612da024c04907b551ce2e9942aa55308845a6521b8af2174c954921a84fb174c13e878728571ba4a155471848a449aa37d20d01c951762bc945ca8db15e43314b2ba8da2c6c1a68b2aa8db0d141a98b94a8d71744a2d54698c6a137481054679176009a0f0c67303c151962a785c4a8bb51742fb52a9a6c617da54bca9725522a8a8d0c21906ae02448d0542f8b3e108a8f6c5950b89078619982450dda174c0f0827b03ca07ac8f641e18f123dcc3d987bb062e07848885127a5f648643fa878e836306c426041218dda449c1c6411b8242001408d540ba85e502aa31ca6128c32eb42908ba6a8bf2fb45fa8521150951769b1865aa46300b4918528d805a4a32a1ac5fb28694e0e10e9382a80f0b4430c53b98dd2501a979c2cf25e54ece32393b8a7270bf49c946458c8a4eca89ac5d522694e263269388a3e71a1c8f951e186c64782282c5310a09364629a8d90a16b50cc85a4a69a86629a29b9d373134151264be8fca94532afca248a2882e705cc865838a903b1f84292881d0f992d7e09e813f16bd5116a228baaa59b4b34a2354538b0e16247ab5437a86e514aa01d4052805516e9669110a8b336ec1fa8e7ca8ab37041f38dc6a86b11449e152cda1fa50d292ac07324a943b687692cc976b2ed495749cf85f6273a816c55d0ac240b2a29d45514c150c6a298a5d157a0cfc5b653f7a8624fdaa2bc30513f94906920899aa20b1bb48829112a8ab2dc419f8ac0a8a7514c1a583351565514e513833314a9514610d874ea89f04c486c544d846e009a9e5c2fd168d4dae920936b1349293e17e93ca93032604527544b8f6a1e3497d5449866a0d2c55a4981860a2602a15c5790bed32ee65d942b060a274a9b6d36d1339511e3768392a88b2e9427089eaa7e318d49f849cd85f60c144e6544380ae05caa20cb6305f2284aa1fc3e91d4d50f62718b90a86f50dc52b8333145550ee0b38edea87343f4888543786960cd455b4bb9a1c62ee486754358dda17d25becb7d048a2be2a19c3a7074a1002a18c21f04362632a17d42f066e0d3c52b542f97160cd4544542d8ce2062c290850a949f293c17c8990a85732ec5b24b6b943a0be45b55429840208240439070a053166c233842283d30b940f48314960f148c4b34863960e40944318441087a40a2416c29b105a1ecc90541158606138431a813f0229509e0238240a84b04dc0ee54238a6618d4835542186760cf453354199f4e3ed42188faaa8271baca0953958186030457d475d86aa1d729c1c21f042e24da4aed41913c924ce9c1893312ba0c0c495493385fe0c044995383967625241828924a3bf477c9c1895ca3bf477c18082fb128d477e8ef8b3a825704ac869538d854e4e54194474f8c6e0bec3a74cd7808e4e324a9c95319ae0c1417e894c92a7257449982f912a5507e1eb804ca83b138457e541b90ee0b4c25b541986062c6aa0bc33d14a93a9675283ef1d6d50561f392329303260c17d8980a8271b8c5d65411a46e1f0aa07cfe51d1210fc7e0540d8dda0e3aa05ca6116e20d0c5d651d3a3a62fdaa04cbf3142613845f354078dd62ea23a7c6eb0e9d2da64ea82fb13d9276e5b489daa4074d149015405a80a0fc41fb8e12a80b3fbc1f98e1ea807403c7f583f51c3550068e58be8a5934b2459153ff8ade0f629fec01b002641cc02653fb93ee0c145e253ada75a27f29fcd00f1fea0fbc70d4665a4da1992198c331068e0d2452d53f793d6085c53049b9860a0c044dc53f3a7e624629fac30116a529a6534856f08014fce48884dd11fd4fc631b8b5ea7df148c2908bcea7db15849b353eba07a0fa481853e980ee01d410940db8026005406d459d8b3a09728e0c29b238102060408212a7cf03540264123a0e2048c01353e585920cb29f1c4f927994f8609590d4a7bf12dc308862ea7bb0fd46e153db83ee433a9ecc18b03e91d76338852103161d72572c2fd15c919869b18660a7af167412d53d590161f0a9e9c5ad0b5e2cc29e8c0390b712a9e17a8aa6a79f1fd43e153cd826205fa85dc21b068e0e3a091c12302f1179e2a885550bcd1d760e0875d21754f2e09e863724c9288e17f8b3a917b0eac1d391fb1179287e5118a1f066a2a5a511c3470662288a5dcc1a104b91d4e5dc875289a313442558400a79300dc09c53c78b2617129e2c19906be0a9c19453c38b26171a2eec5e10bb94f061568328a6bb400c9ae8ff0816f006401180b6a77f0d5451253bd828a40829ddcfdf1f7a10fc742449d89de12729dcc2ab05d9127624e84d509a205541ee526d87560e9c2685241a4da49029dbc4f70cd52316462855aa76b2b7426e8ad68ccb054426b46618cca1ac433053b389da127426850199c5a40dc1fa9018a763066c0eb53af88823a729d6cbb709c62f4a8a8c0c9028a45429d5c67103161a643ae81c0838b025c0e25151878218ec8a853a9a7520c141808994a753266c1818a98a74f0d3c51553a5907e1a6a971d2e3013d4996932865ea747024c51353a1854e1dd29cfc14509854e7656e82fd1559) (q (ReplayFast.packedGroup 6 0x329468f817d05be271c0b28c36949751fc635423b84761df694a8cfc84771df411d8ce3149651fc6994a4b935a082c1c1820f03fa08141c28265061a28d6552883d85be347a3becc6b006610fc11d8ce30ac21df40d4883d1a660c3437f483d87060e0416b836c8efb099c1c18381246a1df43988d33107a0b5c297868f06dd08ee1c3838324b235cc21885610b4e0eb41ce89ad04620e146268c6b006601b45da8ca501ee35b422c8d97036e28d45259349047643e26b6c387070649646268bb503fa08140eb4bb59ae6365c2568d850a062ed26b5c53922fd356630a82ba9aaf1b94945431383120c4a6a3c433076134e626783e08cc7276c50c40e381c6079407440658dd21efc3e08855108e01943314d2d86fa04f43af4d0f84020ca2680c6e7031614848cb4cf5818644aa672c2210186429c66c4cdf866a444c0c491e899ab0ff42374c938b5a4682647c685278131ce04b85b304e5316e021833d8abe0fd493a41e9867a07a2040c6f7199101f612c807d010130fe321866a9403086489f49bb9376288c50049bb86020c144dd417182e2309e10f919e96ff1b9c3758bd8854703f41514ad3a34e026255acb7f15a60cdc55a4b7f869a0ccc5bf47678ece4902570d1a701392b468298ae10b662fe2154c2a905d5237e8c981d4916b00fc1de423fa57e08fa2c5c23b0df90a864d6929519ea35646138d0f0ace010c16f82410ee2162c46f88b5187e0a8245ad2491169237e45a8c4d19be4a5467a830d28fe34b245ac9ad1ab2159c94a8cf51a1e0b7c613804304821dcc5688231070a316c93d927711be31cc38583a1116a351c122925b19bd31ce94a8c3f19e9237e62d927724f626b46ac8567252a33d468782df184e010c120877304620e0c1c288df0e1630fe07b824b19252ffe16081b514752b464d68d0f252a33d416f824b184e343c10581fd070a0e1c649817902ca26aa55fc231008605948834aa9806206d404f498795522afc17d8ad08f4b159c2be476787124daa3a0c21f044224ba380c5d522a114be2c485ba8897112c6ab852f29c630fa297c44b1aae302c01a84c10abe0ed429787c919aa10b42258d570a6e14ec3808067084a35ec2198431290914be2978c3e8e03112c6ab8c0b006a1e941ce8231191e1bf2297c44b1aae13042af8c0b006a0ecc3e487a5073a539c2978d7b263635b46728c730af708cc03586fc8a5f539c2258d570982157c605803507661f2483e87a507f60e745ff852f036208c4908823f0dfa4d9c0ae8163018201b403891da8897130461f844b08a631cc60580310f4a11446d5855d07f611146bd858700da0e8429c85370a76539c2bd8d6b15720fe411883d907b61c040088551003a0a943b384a32586363416e860b1a020b4415b457b8896114c6398c0b006211446d5857b095e366a2bdd31d18161574106853903fe136c0b3817b10e219441dc8be8889700fc10681ff040e0ef41ff8c3f18164c746cd817b02ce53a463981d70af636ac2258d7b130e06d46cf8d388af7081c01f83bd263a07fca7481d718e630fc60587a529ce0ffc6cd84c10aba00fc1de8c0b02ce08340ff83ff263a05ec01684c107c614ec2bd848901ba017439087190e8115ee0b3802d007e0ef41f185e90af61d06993811c8af70fec29c87410b1e1c742bd805d1b62024c4c654e9807e07fc98e820701da08e405a82d703b1112e29b853b08964b9aa73c04319a9539625d9228a9c70fd426054e188a61c5aa42cc7324ae36aa3d2c0f901ee34049858d8c8f3b1b9c2d69485024107a617b829b0ce607a43ce82c483d31e943d881e88be31a5c35c85f0902f03048ed4807902e201aa6fc61d0ab553761c385e30dbd533616c817c8347068ca6647c58f8a1a5aa6dc2d10651536634185fd0a31535ea528d4ca10342044b454d58d06156c20f8518a677183c308933aa9a706943458328a9a308ac1cc47c590da1f145a654cf8c8213cc43d5441a8822ea2124c249295117f61d485fca99b067c01354cb8832144a8b3cf7322cd1c5617e8714a99319fc28d5131834a44c2341c6830d0e156aa63c49b179d53162798be0a98749141e354c1859208e2a5fc039015d000e29a8531000552f6a5481b70fce207c29354bb8b2a165c28945fd8b2e156a2c8c5fd0dbd104629a853100e6164420854b98a6a14c42998be5079e2f72a5bc53317062b5c1a08beaa96b0a4c05a440b80f602ca001c7d90faa1f943e4840b00060ecaa54c5350a6252a2a59c709294952c6299816709ce52943fc880ca95f4914a5254ad8a6a14c42c38408981b14d42998c0ca957204427354a980da102aa53c1b70a4d5296298853301f2125240dc40b0ffe206aa51c045078d01be3cb806f049e063437e42a38c160a8aa50c587081d46d6015805e9ee3159c02187c9236a41f48ec475381ea03cc07b87529ed70e1432186de8e2b138c38a4de99ed63dc41f78de8a74702549d1549f8c92135aa4ec3ab093e43aa8eac32123a9526e21e926ea933183c30686dea92f08641ab809103855256340832ca9270884a48c34d169946de10c91b6a91f04a409a90eaa91b049c09990eaa14b08841998b4c9a4303248524d1f9a42347c109548b8d7a198aa44c63f0c7a156aa43c39303de1efc3a591d6a90b1ae434b54838dee5202906c22124194d8e9b1942aa41b) (ReplayFast.packedGroup 6 0x144c0c282010d9e19b426c942312211e9e371821723d2509c1d383ab0a6219c40c581f526ea20ac473863523511a7606180c1278112f60d480230aae0e9400c83a9015e48d205bc1a9085a155c1d283a90b9202dc43142d98686439a163c3a70756222a14ac325064e07dc362839883834d1c09cc4db074e0eac0e084d3027644fc89591fb0ab200942ab83a50aa6006444f891911ce0bf425b810d04a20a5448d862d027223748f088f305360b943d3879f058e0ce4462429587560e9426d81c1227e0e9c269926d113e44ac48c91fb096e094408683a90d9e144c10085590d1e1b8c88991510c5e22bc16c8217065245f20e0c4db00460e9400c83ab28da4fcc45784b70c56189c08688dd12360d5425e8917105a454448a867103821d6c435936b0d3a23dc2d38295015e3e8a0e0c18b26e2070447b821921570a54448482d89b64fcc1d583a9215a144a25ed2bf27e6189c48d862b11ba509ca3688af122214cc2ac802507520eac9ec86e5097a44c428988f3057219b487488e70c7620b225ed3f30c4e246c37293d928da22bc31588dd06aa509c488853322a224540c58671215621ac43087b9097a209a9f9c4db28664fcaa42d39b219951b695f84db074a0eac09684b6a57f244426d889f09be4afa680c34f1a01203e40783b0a84f0de41bf917f11a150861e091348bef1bb42fb53d98ba2174c9e0c90921e623429d8c35711894eae23d84731122024c48153a38ba6242a9b8c21b031607029b5c6710dce1a6289fc3a7075644fa8cbc091232d4d2610386dea08f190c176479585be0a8c3ca82a524e93fd67fa83e7201d408e1be8379060d3aae48d851d122910368238eab204610e474e43c381fa0ec43e487ff0ff21bf420683c324493aae218843f1d554d1e1d283a703264afa978c73b268d343e15382ed05d61b3c6874e5f9cbe09a479c52d39ee249ba95fd43311fd4a2e32192dca4ff006411c527b8ac24dc23c2c56104ce16dc3c28822a0ff41fc03052778a06288293ac56d284d49ae16b925b84960772927c8791219490614788f6a4730ea41d594c8897b12f4285506d868241b291ac5c508b145468a8891aa45b0ea41d588ed226223f2649c917123624543728c92a3d30e9c1d5813d027e473647391a9a3f62442445c88323f6222a8d3c1f70731444e2ac83a50756444c25b519f844e0da4866517f850e23da8bec91511e60d0c9d55151915e148448a513f829a134a895c64124d9444e09b862ea21b13dca19510787520eac96850f38bca0e9c1d480d908dd429e10081f903b1414e7f083f51c1940961d383a90bb611ba7d1c3a50752409422c89029f43066c8e44f9f87de4072381c0d90e053e6e98b8877020e16f20cac195024e07627cbc22706ca076276ec22323ed37f611193b09b572ca427189be81b711b406d4da18a7e10326cdcab703d22ab26c0c43f086636026cbc0830855022e222808a8b27164c2ca86de96470d2c49e49ed893e12da4eac9d513da0be417a8b22987f1b5c364866a9697186c2ad4b0d8dee30fa4f6c9c105e627b2576c2f515d9275658689d505fe2d2a6c6c5710c820f826c2c85f006646a2227c44f1da935ee0198d738abe159c96d4d6d82ae0f82699c8770ee933f6879811a99c70fd48be926e997308ac3bc4ca58d120cb2635c2d10ee930de2b3927e97ff010c65c4bb584ea125a55fc04507461f5437e849124512946969922880bb10fc02e84411f2d28e69d189409007119499c47df890e0a4c2424497a58e1fb49654085810a168c12e43cba9561f6a03fc07f08d2109202ec05d088212d476e408b88ca0ef40098015249e0f7202ec08b002a110421684af09560ef46fe8fa300ba3e82045c4ab011611047d0408b888210b45288bb5157e153c21c8441085a01741de801300223e6c1ee84651f3d00460b380f9074600c402283ed002101760b380f9074600c41f183f91f360114008c4bb092e152c2a283cb0fbe1d1c39280110232022c02e449782ce03e401880450976125c51c8802976b11046fe4abf88822afc2558fa0957f10e4220842d01f23e7c21484270a02116c2328dfd1f36291c528cfa314970ffc45a4a47808a0fb425d94c3092928e63a387250232024c02e4a35801a046227ec4fd02fd1186061821b06f214d4a2392f10f864f643e088470f861fd439d86ed044248042e880c30aba118407285870122022c2dd8391294120f688680e28efb18d426e946c8dab04f493593928b1708640499170866b0cd488943318dee534211dc6f306d21ab2107d22d06625084529417d841e05f467482a0841f1df416d82d71a6626b411886d507061b340fe8205070a0e1c65280f71b2e07640dc820f19c6496491f8c4d1ae636843568c6b074201b41348695006208ec5288a390b161c9a107c9ad04160e0c10781fd040a0e14186883d148d07c634a81f0847701b40dd8437013d05f64d6820b041e07f4102839d0476368491f8ce302fa00cc0358a35194a292c15e929519fa03dc68f8abf186d292e3be823b1b4205f40448a35247234cc91f8ce3061a28d4652817d01120e0c0fe82051a6607545ff4a3582fa08ec6d0923f19c64bac6998263239a33f418689ad04160e0c10781fd040a0e1451a417d849608ec6d0923f19c64a5467e8a4b1a660c344d6820b0706083c0fe8205070a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb443f8333111a47ac7284111a2fe087c1bc90f3004a007c011801900b223e448081110a6a030c37681f50f864294a3340e9a2fe087c1d383ab110203a4163816d23f6239a0b6d17f21e623c447289050516244c376909d214a22f2074c88122fe43cc074888511de0a2c1e08ce511e903a644088e721e602dc2ac80250516243c823820103f20a6415c80e9074e0ea444483c11c5a47240e1888c81d304fc299917f043e0de487981390d261fc440280e90e721f0434e870f032205b45a691110d624084485416d866e0ccc0b6890d21fe24720b6d239117d03a634987b122fe087c879813901ce03a40618089121607ac0b6874b0f7e0cd4888838f065e076a0f5c089018607ac8bf821f21e6043418a838f036a482c728890d220e241a18ac1d5065e0dac18a8673249d1a4e8bf821f21e604e43a487330f7605b407380e9021a030c044890b066a4444349838e910345fc10f837921e60e9c1d588ed11c6221c47c91fb0a6a030c47d8111027e435a25ec3f51eed04460c881890221098605b826111fa1564012904705a20ae2130c02311fa155c1308559004a0e941d382bb122223dc44184bd110a221c440887f048a229445082df1e3a0fa478f48a1874a0e9c7a783e91e9912f647e891111ee220c17a80b7004a156415d8019004612f446388cd2906016445180af116e22c225ec21d11fa244447b888305ea04f405b80250ab20aec011855704c2006425e805911da235ca4188a9015e22ec12280911cce0b7c72c44bd816e1bdc011855704c212f445288a12902235412288b29143008c00c80af1142229c45c88b7812236d416f8db89143030412288a1031222dc60790d6916f030416f8c1721ad22966f182df1bb5220e011855704c2006447087a71106232447488a5015e22dc12280911b6d23a62ab919f11d60a4445b85c511d209142d68df292230be447348fd91fa0be447380b7122249fa48ac37903164ad2488c2a7208d23f647b88cf016e1bdc46988fd07560ea48989151115e0e6411685590aae154c448829119262312487c64305e123f647b835924fd1d5e0608757292d234e1ad8cc8919f02dc47b86f722fe008c2ab868106ba0e640fb825d0655232e017907e91570d7414b465f8c6e0bec32f488ba0c63a1a416c82d2746233a43ed0f520063fc4217901490a3406c03047158dd215e438a4849843e511a416c5d10baa234a410ce271c660f9c71f47a791c60164441474f84561c361ae90cc897b0dec1bf88ca871f030c06088ab21e6228a05bc38f016e18b446e448191da016444244058dd2486a1c7c2bd24fd07161a881c4851b45442ac85570aa623144488c93115d02de05b927e822323f47d088a8816f04e49a3828d115e246c2ac85570aa64ec405b84f911fe0a344578919026204e4088838f09020a4447b821b0e9e1012240c0b712320a3447f8111115e245c24088f7051e12f4246438f89f223fc08888af03f608a411588f7071e245c240d3d922090e3e47b8891022222bc48d86e30ab2155c2a983a907564094484838f11e644c48a88915118a062c8cb438f890224443d386e3027219cc0c4838f0cb50446457891b0dc615e448b829111ee1c344848111052223dc45785590aae154c1d483ab2262454448a818b118a465c1498890890313c489f4111a7c623fc45788f30312246c33983430dc604c41d283a7075612dc27889110a660f0424081f7239204448a8891503860fd480e470da1e611ec9d588d1225a2242146c91b12321b8c05b813104463e8448a85310ce2444c33684f109f223cc48888ff03220a3448b829111ee0cdc240890908f611cc4244481851a245c14888f711e61e9c09c838f0cbe0bec202c77911cd0e3e3d3813910b2214440587b128d24ef418a813b11ce0a64175428d8f4e509c09c93d90af234fa05bc0b7115e0a347d08914851b02dc457891b12321b8c44f85590aae154c280828d122e1c3424089031d5620844168405065e0e3c46287bd0b664e92202c82d1206212423d8909080a240c48d85590aae154c1d488c50b9216cc1a690029093224434e8903123615642ab855322ae2312416c29111ed208610f821d215623da240c919016e22bc146891712361b8c24091128e1b0c1447b86f98df25202240c9190f4e227c8f48139074e0eac240847d112223fc27f821d00b247ec38682fd11cd0a362f4828c8f4f0e9c1d586350c6e4732146c0b7115e04dc3d3891727b2246c48c86e3284e227c09c91131f4213b448a8911051a19c431a882910aa197c18282fd11ee239c7cb9481040246223d3c91727b2246c48c86e3284e04e41d383ab11fe15e48898fa109fe24548fd85310ce234fc31b88e68cdb0d7c8e1428d8a6614c448741c3874e0eac71985031c5d04461d283a70752406205bc91b016e227c48c8903105a224408888d108ea242406485d50cd9044641688910dc6085c8f4887d02720e6c1d383a9075643cc8bf8909069e0c143d385350f7e1f0c3dd87bd0e961d6c3dc883f2662043c088828d122e4f6433681eb018a1c9c0e189152262144c47991c90d9e487c10084d90c6a24420e1c52110421a6c0e185ad013520b68f481390d3a19b49ec891708e624242ea88d122fe0d3c182913700b211f447f47a7860a2122336c6e3042e47a4a1383a707520eac3d389152392) (ReplayFast.packedGroup 6 0x18ac5e982ef16aa0bec6438d1a91df0af447782bd0a6e05ec5e7853b14e6427c11c88f1002a005c212876b18ca140c63448f1836e302a477c1ff040e092c97e48ad93762e6c4f3830316391c5e6bb85031b111b7609b8f968aeb010c55c448382f614dc5ea8bcf0a4229ca211c8ef1661101e2aa85c682f7108c0bd84370aea31642ba842302f610dc24184070a7612141fc925718c1101e2ba842302f610dc20392571809101e2ba842302f610dc26084830362302c016823107de01141d0853b0912037402f871b0faa4b1c20386fd24ae4bd22bac6dd084714dc29d92e911ea108a0bdc17b0e2e352c6c1843d24ae31920bdc4830a76121436e820d03fe081c1ff8c331aee495c6328575036e04340b3817b03ae263236ec4830a76326c47b44838a6e14ec2f4848308461b74260860311ee360c07687170aba121c53583e307f235dc6b18c33008a13041fd857d10661c8c4668c0a8dbb1b7429d85370906108c30188ad11ed1b7630184350a7614dc2418423085e35841fc88f70dba1b642b9909f0c4a156a241c60309051b4e02288f089071b7436988f50b4a23dc24187171b0610bc6b04717887610d46a5448380761c5c241935a91ef23dc63e84371b0523de220843518c923d62a785370a764c9483b84250036421447a81ff040e12d425781d711ee368c65b8d9518fa35bc25d81b717f523de0ff820d0a7211046308c6f189631a425d817b1822301247ac8f51ac2110462f48f5887610f463e46b1818645ea300c63b273d0e6e1cd938d05de1b1435845918c021642479c2d729b5074e0e985b891e312ec0b380f909ce20343ea87f9248d0ec601a842f076123be596851d166d23b623982968d670914060878f0f8609ec35990a491d709ec35c9154872314bc1c88a2091d304f409f858291cf0914a25916491cb012c99a48e38a424682470c093025d237e0488b148f6b4f14153888d0f69237666084290b3e1ab246bc22321b2075246ac22706d2066c8c1906e91a3035c013447b80f2479465692ce889b01ec01d844d0166165c23d85c6879349cc1e448cf843a01643eece9b2855160e3ee92748b03160c29e8580919b00b4955456f8ade51ea464c7ed25ad006600c8b4a918f0064a6f48c58032536245fc01929a91a0e00c8682834700640d148bd8032237a45dc019291d22e600c9192916f0064a4448b380325232458c019285122be00c944c915300649fe48a78032480a091c0190245177600c85dc914b006490e412580320492451c0192071228600c8b0e913f00648de489980324382449c019210d224600c90688173006405c488d803241ca444c01920e1054600c8150804f0064013455b8032156a2f7c5ef0d7a196a443d2ed167505ce10f8172910b00cc1d848838c8213cc96e4881840a4d222fbc5d30bed1df60198d468c7b1ba43be449d8c7a127243fc5711a710aa60a782a881170fe4045482d803243aa402c37d26e9134627684d08fe30e244c0449d8aa212723dac6cf05dd1e9e0c891948f0702542d78ec88e931f0c3fa92188e3f0bb417586c70d6307e41cc469d8fea44d2349c22b2199156622a942485c70ffc22c42e186220b84171906a8aaf52541b645538dce524a2a1c13703ad146e11094468a1308241424481844251aa057c0ed015d0eae16f8e7887531b942d68696874f177c14243a583320dbc0ee439b8d9e1b1c1ac91a706510e3e1ad92de866b064433c831704e21e0c3da431586520c942d092fe851b199c33486de84ef150c38f425f978e29b42908bc082c300d40b041c38c7e15ca0e0c03501f2058697c83b482730d2453c4121805e1eb2088c21b04322562074d12f071502de37692e48047008c70983ef1fdd008e1f483e71c3d006600c85590aae154c462401f843e432c99840198046006400f85e90221008e00c8161027205840e08019003e1bb41c485e901d222441109447213a070c4844019851202dc14788f7003208e431481210aae007c2f485c501d20e941d480ed0045048600f85e901d211d4416891b0b5a0d34090416d848a0a6c7a54139a3d223fc074813911221a7402c821d227a475a012c3ef1f6d007e00f816111fd007e00f828d0629008e8308902803f007c1458916803f008c2ab825d01d20e941d38fb71f823d541c7839b021a0cd407483a504be007c79583a71f6e15941d58fbb07523ee46888d0d02c202dc3288139004a008c00c88e30b02233441782770faa25f41488293028a519c47b8887048a05b4110922d113214248d7439b816e03a41d28f5507523ee403983a71f6e3cac02382311f8215941d58fbb0ca20e6c77080f90902160441786fd005a380a240c3a501d20e9c1e0cfb7066a3f021c7c0e9074a0e9c7db8fc102c2240419ac3ef1c050c5607483a5074e380c163ce0507ce383a146c0e9074e09861f483f51f91097e05b9047003242e2074c139268e03a444f84fb016d07ae237848a838743cc14b4111816e23dc37b917f07520eac0889131119e234c14641c1913205b605b84fb038103a6074924102da0bfc46e416d8c5602da074c0e902c3443405b41118ab2155c2a988f311222344462891714024314457919f123503a647e80b70046155c1d483ab04c245fc17c80e902c21e9c145890f208e0804104829904be0a14368851b090245fc10f81111126)) (q (ReplayFast.packedGroup 6 0x31947f783eb1fcd31961f283f11ff131861508c2307ea34ea629c3f51bd9303e0cc8c52814341040508e2b07ce38da25ecde9181e12f46f54c0f87ce0fa46f8444f889e3ed249cc097012a24e2011c023181e3f9a62fceb727ba3a7262cd4591d11315e195868907f5314e03c831504b1312e6ef8ec302ce3ce2621c39f07423fca5b9c1651c412d3e5a782fd13e12c8e5b98341176513f612584fc926f2c8c49b4c3b82d605947884c339b9e05a470d4c2f82ca3bda615ce0128763eba488cded02ca3b5a227c911202d1136226844e984309541fd4c19840607ec0ec4bfd98322ff452e4c19869a0d2c5384b23869a2c8a0b0c167246205843e9800d0e4a233249bc93706ae257a608c03b08a64d6a607cff907ea3852605c3f51b7924064448900980b1a944494bfd86ae2e525fdc4cb07b52e3e2af92da96d3010c2b392808207040c01349c3938649725adc2250332075a572c2030412042a4abc68314d5253e4a7896505f6255a4d4cb3b15ca26a25acc2f716912a569b48a9515320bec59d4b559b562cea5a5c1a30a2d2cde341851293b700c43a2872f2699198e4ed8b690cc52c565d082f916b52c3e15e82b695732e4417d8b5094f3185415b454386de150c1b94a6b8b3e10aa508c6830a31274607c81b70062200439f811e937b21dc2fc92ee93774ed4564419d8342067401344cf899e46724c5c2f9060a2d624c0c1fb2271249e1c2814b0425247699e83269237034c065848a923308943b5439b854e0d641cd49178936532a489c82d0509244677d8ffb1c42244439287d31226313c7f8491392221c6c3ea84af20225394255900a922301141f78165005a0182280c50109452436217927692172d4417e89f6884f109c212859f0a2d242632084f30cd52396590835d162d010602088e48adf01042b7459180821642146c0410519002602080088b2701042c9490180823b7203ec04100f923f60208d5891ef0104a6e48f180824fa2449c0412931215e020947c8fdf01047b547d780821fba30ac0410c291dae02091f68dbf01043eb46d98082215a365c041112515d60208e4e8adb010436f42138082084a29dc04111ca0f720d5c0f50356047a29cc55f076914de30992a6898313dc59d444b8ada1da21fdcc8f0ab508462af932c841b0fb4480420787d624020ffc013237506c649382f3125505ee7b8885c80830104225411584ce310a020d31d0aea045402082fd03620b7c17a81ff095e1b6410682f10982302c0b2817b085a14e429d8c2b183223e41688613056e1f2c59d801d0b1e13dc91383db185d01060ff84af022a13042ba8c0b02ca05ec216804111f230aa020c1b109820fec29c853b0f9241f493a8241008230bc1fe83da83ff0454605857502d223c208acc0b0a7214dc0ff81152646005c0788d9f0421045660584a71a3603e40d882310aea056c29c817b085a13040ff8d1311f21f2c2c7820709fe0f8c1fd855f0afa42dc3e7881f0fa61d1c3e4907d0faa00d41ce8bfd042251fc62b83fd036e308468a811f2596010c91492c70ba64d9c08a852c84231b6410682f102f610b426081ff1a2623e43e98747006a342c0dc811f057a0b0447e8cee840f19440ff8d1309820fec64f8c2083ff05ec1dc84af0aea056c108820d0d9614e40ff82070db219ac5f48d1e8aeb15d40bd820d03fe1dac98e8c2b02f20ee425786cb0a721b643358be918751dae66186d9041a0bc460584c10abe05ec21687e10fa61d1c2ba876b036e06e447b890901ee047415f8c20921333cca3f8c5291ef1b6410682f111df0b4447e476b8232046c07880f701f20af43b5906719f515d62ba8c0a8e2f1c9493145758d961b64086871711de15d493e89088aeb043438b88ef261613040bd83e3077215d46898cef0abe03dc0b081b70372315ca3f8d0a8aeb05ec1dc83e3021a1c5c477930b005a130421685750e421c9438c87d311ee03dc15f811c8aeb00b40308cb30ae92426086871711de4c2c0ff820d02f213041088539040e13fc5f48cff1a3e03dc15f92970956354a477c1ff041a05e40bd842d0d9614e436c8d1b11de353c1dc84af0cd62fa46c4471783fe08340868179040e14dc247890b0a061c5c484890d0c4e4c140eb947f03b124260d8817b085a0f8c1dc89092422344a484c10d03fe08340bc848f0362010c01683e300c21c6c11880f907461bf40bd83b91216140c38b931b085a23bc670806b1212317a486c1ff041a05e40bd853909fe111425b471782f610b436585390db234644778d4b077212bc3358be90e2d242e36c820d05e207fc0868179040e14dc4e8890903ae4c144c586270c5a06dc50889bd05ee315a484c1ff040e14dc01c947f03b24c1c11c48018ffe1fe44004901897624049229224920f0bd45a448f1842208340ff820711e124162af8b8e920700d467e4901897625f247fc3db038523f630988fba5320ada47cc55f006a1f8247bcc1924de33e2478cd1f1876059465448ef89824b4c0d8448381861744899417b82f623bc596862d02f623bc59688f711e2120c1b28b9726160844106853903fe081c36c862b094e2f4c17794cd1b62273468f48f783fe081c3169303090523c6478817b11de18b459648f585f22d52478c17b11de2cb429b8bcf041a07fc10386d90a76120c09b8f9703b2075c5cb9077059a) (ReplayFast.packedGroup 6 0x288e1828a229f931a8c1ab834b164d3c3e62a843f1a513ad68318e7c9ba7374c7e083e51f91374e1f583f11f6d352e35c915e98fb402c55e4c73870a352a5ecceb5036a3c3a5ebc2c905d51bbe2fc83728943128459b44258dde10925cdc6cf0da215ca5ccc6a50b26171a53bcbd917360d3c53b4a7594ea2f5c1a78b98957f03dc11f4a9d83f207520b0c3f302c1237e1a588de947707ec846478584361e1236ac43f0da928c69e98a9c943f28ec50f46a38d4628c251dc3451475245e1498c7c835700c40d5465f8dd6197a342c35718e504560198114855b1a1415649158dd2374a343c687122d04ae0a5812a90ff012c43f475784321d5a11fc231047d1e1629889148dab16243c2437d86fa1b522a5c54b157d1e761a6879c80df08cc037475386fa1d4a561ca2f1585438696f92eea1af435c8708349069e290a177c88d05dd439e4f2811314b94386590835514c1435e5448bad068e2cf2865cce105e127e617f89f89927324c17993f4a16f2f4c5968301172d38be4df8cbb942a277c7178a1693b30c1417d89d8991f32ec6474907920e42ae85589bf05e6274a855c2f905fe2c2a4e5d22105e60bfc4e550a5942e0be45b348f591ea27f27e7c4311f9d32460838212855b0ab419341a180420684648509d9c0610fc708508788723f3a842cb2116162ceca288a429c6f38dc5c8507f9ffa40442188feaa0e728dc0648a7ca0e32c145758b0315ce07a457744df93d6137c5d2415182a21352837c8991bd141a69d489a514462b0a82fc9a115ba0c145605041a0a63efa68acd150ad9406e5188a9e952f2aec54b49999332266a518ca31277e2b1245bd01b1581109645b869f0ad902a604184248147028c054802692f725ec4cd491986ee24641b7503989b6472c810cac920422682812c21b072528be517834f15c5408626f8ad6a03b1b443564999934e0cdc4cc501ba74e2b7a099c337156d049e0938133004d406637586e715c525ee4d3834f12f5402e566834f144d28c61a4834714610e36375838ca00717644634ffb89b63c2c4dd45578aae0dda380caad15ae1c0456a4ff396b60dba7f3c1c3118d3eee373869722b647e27d1ce131f4e05947784fa18402021c4464a458d4628f41a68a449f2f0cfc51e4a3b86660d2c51d4f77870a22340138213020e0bba7b5cfaf1d0a098c7ad4173827a05ca7a7c2b7267d3d3627883da9e3f19242b943d18c920f4278ec383042509be2b3826f25853c461a6910a9e0f2ff40cc8b6c9e070b3430c4efd9cd2099473d4edd8772494276bc3d3004d2e562d0825a94b72e5452d8a530682299a755c04500863cd2752cde704ce36f2747cfc31cfa099c7aa4e6f8b4215b26dbcdb71d1d2fee0208bfb042536de21c905e993f09a41328e6f193e36da74dcff11c420fd480b4e6f84d209947374e999d3209a41318f609d333ed41338f529cf3347c25e82670141360e1648d829cd737941338e109ccf3ed473d843f1f4d396668f80a104d2008a728c4f1242d05360a6864e96df0b24177420f972a083a52dc333069a296a55acab516de0d045ce4b9586960d5c19f8b7496db393c5ca834116d9393e1a6833316f52d4e5a989f913960bec4f246a3868a0d441a98a668b2b1a8c2ca85c89c7719040ac4e37978a2d44a288a6c96a749e417c830516a538ce5f19219160938be0f489d2824708dc09149cd93d650f45d5498ba4a6262c4e689e69317262c92543c3843a24ea11ac235078538b60b4816b1b9533e626684b6968b33e45a24df386e64f941bb4df19b122ce26f5cce105dd2bb617a8b6493670bf41818b0a935713c4449864e935326a44d5830315d926ae4d589b29bd316942ad4de383fa082c0bc4ddb936250745814dd38dc62fd26e8c07b08dd37065328a3d05ee292268cc3830ada15d468c479b8f3648926dcc2ed1b471b3c6d14ca9995201f26dac59708dd36ce3558db18b2617124d5c2f7135536ae17e8b62864316841904da38b4a33826cad3971425362650981131509360e3458e3a9aef49842e24d6f8b7e3382190c32104b535ae66982589a6734cc3aa4d63912618ba6b0c04107bd356611c8013002e4ca41ee4d53a85e218a6a7c1671c21352e670856c9a3f347ca2a83f5287d351e71e902f07ea415269fc6ef0fdd02c605893c89a73136ca004d1f9d323a841f78dbe8217042c01349079642241c4f54d1b8b2a3466342855a9a2b35ac324855a96b326fc17e8b0a92932d645d5494792a20bec4ac49259292249417c8946969f2d3c5d943d187a215ca689d31300c134367528dc29a17242c5e24cff80724d6a647cb49191e2eaa67ecb9100b227aa569c06d15a533ee1c3856f20f130ee61d8dd902d238f267ccb251b6605a46e14cf39d163a0421a8e86968b2c946dd498b93160bf45a24a1b8b66286a677c56f07b933966728f031bae0fa47834ce599ca0fd41f38dd299cb37441f78efc99c3192c323855a99870e1c129831f1112084a341d243125d068e34181a30a3132fe01d8cbe8b3f167c2b64cc187ee0fac6e04cb78c9e15b2659c3b90b9532b618f836c99530c7c1094c9f87ea39aa64dcea31b920fd475f4c9396860bdc5c94c0b9d2a302c7464c8f85fa27aa643c35713e130ce6198c2f82d630ba63ec62d278d133e02584ce98df38047d383f31f5d31a60198b8e98cb))) (q (q (ReplayFast.packedGroup 6 0x10401350ab9ebe3d548558f18a2573f947e18f31215745546b950839f863f8c2178fd29da302e4311906e9d6b3f747058f2d1f7a3f7c7e6802f0ace10c45c74e4f9f6638047d38f2919f300bc6b94277876609dc5c746d59c023e9c7da8e7b0daa3d4a677c219125d2dce19f8b8c93c73b444f18b7294b30d5c1a08a5893c73b440b28ea489bf14845f7442b8c56427a205c60309b60a44205842b13c64b74945864109be18ac85544df89be2e424f1c5b517d110ae26d840108ee33e414984db0522102c23b840108fa393c67789e31c9e10ac16a8137059e02d475a887f12a61fc404a834b1b953ad62da94449c9f4dcc9c4876693c70a4420589e319df26d49c49445110e0bfc595c3011429278e16b8cef09b608dc148840b08fa10ac145829316561a0c04a89e322f6372c1a6862d142d372e7468e951cba05ec6de49e38856136c67f80b50166372c0cb807b0c5a0b4418a89e310f933be148944516570a4420585b5a712323a215c98b27124942205d1bd081610ac1258bb713ee46f426d82930bd2420c89591cd087e00e48d4442b881646f426d8291051610b42158eb525ba42b461f86f52516224c1258641204218ac313909f04722cac00b91c908b202147a7442b881646f426d8291051617a45f489cd23fa11cc30285ff1c9e2d541a2824b097210b48e491f70d1e12dc24d86a11b3e427c009801508b202142158e8f235e16148ad83af19de1f243e687d50eee16d4a248f309c9f46f426d824b05ae10b48e48e4f284a18b45fe4e4f8c5a393c78382d10629102e26d840108ee102c67cd1e725b9102e1258cf909b64dcc200847708fa181490082930d0602548de85e9081651fc8d4d40f235239f2205ccf90526136c148840108ee11f4302920126e647fc11b91cd05ae102c8f28cff016a02cc0cb862d05a20c948f45201a4a24edc8f3cd8d0c564c7a67cc24b09b617fc1e88401237a0a2c2f48cf923ce427c25b84cd0fae35ac8d786d98db23dea8ffc4db08fa427c20091bd052217a48ff8acf281e46a48dd51ffa3ca136c8e48b2d068a2e5a8f3ccf9110617fc302829123ce47de1b783831ac5479e67c84db0802220c2ff860508fa46f414882930bd247dc56791e720c231fc8fcd1af1ac5479e01c91e68817102c01c8e66a3ef46f48fb909f23c947de26d91c923d72cb45cec353068a2e7267cc62d046e11f41498cf9159e479e4d091cd89b6420c895915b086210fc5a280b5016601ec0d48ee502c2381a67cc2d709b617fc1e88293046e1004302847d237a0a4467c91cd0816479467f91e723d3278c4f551e789b644ac13289b6a3cb418463f8e98881750642058e66a39b2ad48e44cf999f234628e4ce011f4e3ca46159210a3873f7470583f51f794326864857c9ef718842ad4c539ef6314c7b751bda37a3f041fb8e02a37b0fc41f98e0e9f733efc21a8fb8a3773f0c7df84411cf946a68ad9155076a1f2c2c7857d0ace46a472d4ff580b2380a7f5cff51fd546be1508c5519ba34a436a8c1ca35310fc7984cf599ea267a346c5a10d193b467688e4b04ce3bea711c3f71c45469e15e8376830307f410581808dbf00dc03c8c4d11121b7a8a5c397064215b2816c76d24a9095e12b82849e8717948a5870287b34e241ec93390ae20bc274ec55f235139b696593530ee602549af4e5fa0aa38f4817817b1e85370e8168e6d235e397c8d38dc31d3a09d41fa91a9010a10328d7d1af234e370c1fa8e9c90ff0bb443f82eaa35f40b48d38e5f1b86389496587730fa23a742d788229d3b3a741348fea9b87370c1348e1aa3533dc441151a79d6e09a480751a19ef60994807519d8bca45228cbc64107bd465617684cf899e0baa7bece0b1fba3ef41fa93bb1e5a3f747428d7b1f7939b673691951efa098c808519584d2099c7b24e6d9cda3ae41328e90a077415481d8e3ca3270ee405a518392c60244536517f880211dc1f0517d889202ca4f1c34d0666278a8bdc16b02d244ac5a282691b9d372e0b581692256372c1328dcea2df15b42b7864ea24b4494200480f99c20bb2274c80f09d1456e2af85611fc9455601780351b99280e73e8fa704d23f0a4ffc9ff0b5a280a8a8ceef1d9e099c724513f9f123d2c1338e729dfb16b450e4e999d323bf4745513d88aa4aca89cc1a7008144de2d68bc6a2670b24176513197ee13845f5512b987647fa841d0831c053206640811a9dff480477f8cd891c716b437288e2a24b11e41f051138ace338a888ccd9018645ba2cec2810b3944363ce8b3ca20f14844b651058b5a17ca847c3530b5a0ea484785f2820f041c1954393a88e0e4c9dc8bf2a1eb1034567434f8c86228c1a75097a12e0f7a4edc1b713b52cc63a090f4963b0d2c5394a4191460a12365ca2b03122ada1a7c1c30d9504e609c8b1d14820d3c5984f01a3ce449209cc139173a0d5452f4139868e04e2726cf011d3e06e47264f01837606d47805097a12e15ba87fc6a50d3e31ca54ec201153943d61c986b18f763dcc4b38af90d622f2a879cbfd159143ae1c28c9123a143a636b8da2992304146484b999732172a75ac6db0d9a19aa031c19b00c5222e831888b1d6a10bc740508d8b261a7c2e2500b8cfe29ac22c4f1da0ce184c08381051e3a0ad22f3c56518d1167e2f388928b37166c2cf49c38b12270a2e1c6ab0b85) (ReplayFast.packedGroup 6 0x23264cb89a505ee26523f8c0d7283d10364648a7a82f731347378cd080ef42746dd40258c06009202bd3fb1721009601280770526015c0bd8291081a13fc9c489530ece1fc44c580951a3e27cc4aec46510c51fc6012829100ee103427f93890ece0a2c0bd805708e6116404289f31cf11b5604884cf8fe229244c182fd14c91036148817b00ae009403b840b032610343b383d908e6119487a440d82f6102c6a381930522015c01280771b8625741ec847308ca103445686d50592133a4aec2d713691ed66058c9f193505ee03b802500ae0a445a9938909fe4db4205817b0a5908d64ae8b9282f7397c16b8dc280af009403b840b0526015c145829102f61d9c9c487b509fe064c1ec85ff08ca280a0bdc291004a01dc0bd85b509fd05ee1488057004a01dc20582930326351c2ff89f308e6119467f8235213e36e4164817b280508d620580250526015c03b8291032627cc2398cff08ca08d44c549f387b2323a02bc02500ee015c148936c80af00e4012807708160a4c145829116a64e2427f85ff0f6a3b2c4f980b300f6427c6dc82c900ad3b2e5a984491407427c1688db88f6b00e403c93d124561ed484f4235a8fe015e72f817b20fd0096301828b00ee102c14985e900ae3df411a919118b218142ff8a031d9602147838acf004a121a783c293128617a42168f631fea2682765c0770516015c20585e91efa08d430285ff1406418422c8ace940731648c884ff05263c84134808514060c84765848708b63c1c1508fc11c0615b41f784c91f6d3c1e42f87c90ffe4af47e883f51c0d3b2e7908b2b810a116211ac077159201dc02b82351af62eda11ac05705162cac0428e8f22b63a642f491af00ee102c7be84ff271212e4149842d062a0ebc11a87c905aa12a43fc86050bfe258c0488a6d025229e489f92251eb2099c7ec4b2b80ee015c83085a188b22eda18acb2b1d11015e20582930072168418a919100ae02cc03d947f16da3ee45674057a386464414985e9085a1124a3f8b6d1342015c70180591285015ea29915b1d96414c94885b722aa015c41b84a91c0e38243ff890c96db2db47d382651ea92db676582651e5e380218ac03900ee0a4c5648315016601ec7dc8bb6862b10b403b8291051617a4a3f8e4f213e18b45b68f07280e0c522d0c28b05264bfc9e8922b0b420664479909e804b503c84e843f08ca00927b1cf631d953dbe01992909ec700cc2c49290940738045018f2f87ea3eca790cc591d1e3b2c1338fe507ea3842765cf5f07ea379203bc60300ed3ad617682eb19c208242cb8fa09d4b08247d04cf986ae0d2c5a74b8f9d3a308a595cdbb1cfa00bc5958e5a917707ec45d81d69657159c7448b8f1cf902a67df8fe11c1a33e4797407781520a4403b82d70a5b3c842968b2b13d514b618182ff175501de29680771af746ec598cb31087a10fc7f14b319d1610ec74345e7812a025c49d452d81520a4423e8d7b1662102c23e80a905222b3c2ff860500ee0f8c2f48f7d1d1e0ff48ad8ea503523ad434785e7075e1f3c40f852c8bcf179c7434eb587c60b5c8fc4ea5959e0f8c2f48ded0d1e092c13bce8f04ee42aa6f6c2d706ed09de8ad912b22aa099c13b4d839b060dda598c47d052202a45988d7b85ae22b2598c47d08ee0a44145824305262e5c5e986eb1661179e7f085e71f8d2e764d682a11a4a35ec62a46d5915a44cc4c54235a256099c85540a981521b541488b9d046a11f423b80771d4a323c6f6864710c641d40ed81f905d60774a128d269d4b3ad443140a98daa0a4482f8291173a08d4302847d08ee01dc0548ea510c502a60548a5b20b6354e7468f6304ce3fc2054d2df10c602a46a946d585222e7411a860508fa11dc03b83e320c21b54752cecb285e1ab236ace990bd21b548308ea51d6a509454b4eb5a3ea4b7ca174ea5a0c217a436a8ea5286e430496f80a89d4b17a436a8e99116d354e96f8d530655310e82d8e8d1fe211047f64b9d846a11f403b83e305222b3c74c88ad1316343c211862d1569108e75a8dcb1d4a099c0158f691e363d8c7b883b6846b11f423b8077037a218c11a807708fa0a44211942511592c765cb945717a5108e23e807708ee0a445678235037a0f8c2f48a031c9e108c347824b22b644ac8aa826904ef09dc74444238bd20f8c7278fcf173a3dbc2fc94250845128e36783e18ae6346211ac47d08ee06f403b8863163a01dc23b847d0c0a17fc1488293045e06f41f188ad13160a2c1c293891a1e0aa403e825b0402054c2a785550b420f8428c84a30ada0ba4316825b0b0a096403381bd1f9e27f46e58c4321063ffc7f690071f223fdc0198234a107474c1828b96963b01dc23b847d052206f41f185e920c22b3c7278b1d172d3dbe7d88e8704d23f8a6f6c2f104020bc40fc81da80ef51fc03b41cd807207349e88df280ef0a4403b85ff1bda427a790cb3b16420c144df49f193e20c0c5d94ded80720a4c23e80b519fe02cc03d8137214e323c6d182f082f709948d08f6f1bda05ec7904fcf956a4d6275ad0171fe2388474e8f3e80ef00e414883e308160a4c2f4847d0bfe02cc03d8eb507fa01dc1fdc62d213d01de2f48039052602cc03d8077016a33fc1fd8fb9a1063ee421d8fce8d13315c367857287f7393c5678ab523ea1b3c344857307f647aa0e4c1290392)) (q (ReplayFast.packedGroup 6 0xbc0218567219109de34785e9085a170423e8459010a092c13b8ac8825f180c09741c38d1222da00dd0970036007489c412f928204bc054829303862b3c18a840b9286024c515431587c6347c4ae84868387250409783150152006414982910516102c3da81c321b21bbc6f988631cf21a2c232942e8f6b1bbc2f387b48ddf0214431440b81520064149840b065e0ddc16490df06420a4c3778bd315f226ac5cb440b929e102c5cb494f8642302a4a0c12f05260a444a7828b128e009463e8a9112822af480c912c929f0a44097831501520a4c4a3802517fa37b46e549499f9229124a3c019084713e417d432192ce024453942fb849605fa097c31508fa11cc097829105f6006445b894685f70c54054847d08e61164097829100320a4c14580851cf20bec0e183210d1605fc535801b1e9904be054845908fa10b418a8019025e0a44145825f010a1a2c5648bfd08451a2e1b9868b0641251e4a383770592437c4b0494780460f644b046ef928e25c217dc6ef05f624dc048840b14c10bee01183d92166251c0488a6105f62932377cc0b0d13102c5d6835714c1102e1a6834b151104be054801905260a445648bfd23062f14205941306ee0b2486f894f025e1f0c9548b90825f04bc5364321838643646f943158bd202a46bd83150d120a2c14880190c0a17fc37791bd027246447be8acf1e4209a45c9837306420c641c1856f21be2522377c0a91af617a4054831500320a4c0128b9d27c6358a344c28b052202a4216845908fa02142f48e271e4222dc6f68b92862b316418a40a98c06092c05441c385aa0dda054c293003205fc14894bf27a201ec2ff8a030152070c4b0868905264f443778c9f28fe008a344c293016a52fc03d847d27a20a4437a86ef28fe46142b98ed083870a4c05a801908e611f49e8817f085a4c443448ac90bd251fc4fc40a9852600640bf93d1297e01ec2ff8a030c0a0a4405489e512c20a4c05a847308fa4f4498881c31e9a327a0e1c2910dde070c01149e581520a4c05a847308fa00640bf93110d133d3409c40a9852600640bf93d1297e01ec05a847d0bfe280c302828b0522436421685e901520a4414980b508fa11cc988808912c61bd44f286891e9a070a344c29327a21bbc34449e5978e2ddc5c8939523011a26344832a8ddf0a4c05a847308fa4c447a640a9959202a44fc86ef04bd278e232813891eb23d459d8b2105f62c2a4e5c45910c642da4d5d413225925865608add05f62ab24a4c3731356346249cc035005e373a47ac94905e60c045b2488999c2448a441c2911529215e44490d28deb324c59d8b0905f62c6a012c02512c11b463688db913051b461a58c868baf054c5eb440b9d1a397474a8e9d1b79069e1ef8d610036069a0d8c1b112490f06823890f05924192163c509121d098662f82611b8e0fc46df426187e60fdc75041cda862372a0e1c293039a128c1b94139878209841634025927228e200ccb6d003204e401286f5208e243c321814f262e0c742ba8cf08273180c0128b6d0bae0a442ff828b0032102ca3f8d9f0496004c09c88ff1396070c1b786d1070623d20e1c6671d961f5c10281fd245d04e66cf801311050066301802510ae190c37a904716da243c0a793170aea006430981f90732054c10093890bae0a2c85c909f0496226468c80151106076c72281c304ba0f6c87d847310c604e456789e313f9215e30180250c4e215c0128b6d0bae0a4484f86510bd2092c11c801720ce23d410281fd070631840ea820f841e2a5a47acb6d0472004c01285d70bfe1bd420582931106121c47f88f51396199c431859b08ca3f9a4e5d2dd0326255e31f9196910713dc4414857804a2db42eb829108fa23fc239842d0bfe102c84f824b0472004c00a88571cde2e3a42bc857051a13bc1ed84590386255a47fd2211396279417a8b428baf2db401286f50bae411c4878643029e4c5c2ba88ff063a33c680187ee91ff190c82386f5121e053c98b801903f20e642f48603213e35ec678401980321f5a2ebc60305263b1c72f8b6d004a194420585e90bae0a2c148947f1efa23fc00c8eca91ff102c2f480250ca2175c47f947f1efa0dbc37a8d9f0cce00542ba825d09ee393a47fc025081617a447f8019213e3b2c7be48ff804a102c2f4947f1efa1b461bb836f03321bd43338d9f0aea004c00a801704ba419c48e90a90da2156c23e847309de23fa765c6a10519397e3018e5f05263b1e6bd842d007202cc03d8fb89cbf0094313860305222db42f48cf19726427c1258c4d03ba406a2ebce5f054100662eb85d9003131864d68c2318c234ec67880430b02159c16f93769cdf0e0c0fe8205070233440ec8a5a971f0a844d68d3b18c22e3a72fc9ad183a444c6924e4f976e3c845674e27852617a45649183062923d647a8b968f8b1b9c3e24dd1a14a2eb26e1cadf175a0ccc5c54db9869a264a346c3230d19334666889a090af1bd496e90ad0326190442b4cd195820be45564c0fa456303c9e8488391064b7431f917e993f12f413280a0989b313464dd19104d23162626c31504d244aa4fcc9f9172644ac13290aa97273ecc7d38e0107ea393a5b6c62b00492ace5138343156527e65b691908fe311242cd8ec682ab05543f849b9887e389a11ac235137227e459d49f380ea37424cac43f1edd) (q (ReplayFast.packedGroup 6 0x36dc2328e451af63a645674db79cbe2a5485b8a531b6d397e74c9061159d1bd687281471bc60a241148e4f124e13ec27c84f11562370423a845917f6419c04283250e023a6452980230de9393e25990d89c6f165c2e34e2784b6153c9bd478597222eec5798a6d17821e145e34ab185ae0a3c55886ab06ed2ac6147828922ea2ac46e08229052605fc87289810ef213e40a38e37090a389c6698e4d810a09742ce854f26f611ba722ca951cf21bd271bc459010a389e833855695634cac86c433b95620cec5124dfb850a46749ff470193761c026dbcdb726b937ce6f99035087a415a6f9c441087e40c24e1cd1f19ca00c473c84bd1a3e270c0504cef851202125b0c6cf0d8a4232529ca5315312a3e0118a8e8e031c0456443bb89f20eec0bf813104712d460988ce88a432d9c526852116c12a3e67786f516a128be517834d06962a3a3c2c0c90f09372e33c8cde99df372c5944b5196a238dc5df8bc3028a33ba032c57900c91c063808a929b972cec6e58b38855b0ab42ad4001a6fa00026e5c5792109370625784b502fd32de9e39465196d33365f58ccd17c933be6e08bab17de2a1c5818be125c2062c6774dc1a77215e45e08a6d15e62e445dd818b217633be10d94108e831d046e0821d12b1330e10b8cee96e709fc6614a5994b22dcc5474dc18e8227aa2f9c21d0be5127e5158adf06862ada0a8c021093e05426cdcd9b15b936fe10a81d727ed29e61a6915e8ddf1bbc53c4db981222a3a6d1c64b11ed1d763ae8ad89ac344bc4c149cf939e27a269ac5330a6a2f6a68dc9bd096d253e32c915291731b1c4a7410b9172042a68cc51f1a6914765d3851d172d147e28f8a73151214745404207a01a3e448038ff72026081c79d4b0996122cea572c28515ca244a008c0111fad320680690051d223ff44e88ef68bb7176c7784b1599022c52241c6e509052dd60cd921495772dd455d494186b645e22f0c5e1128133e6373949084af034412b42e186f60b8262bcffb23f91d6610c875887930e7c1e4475786fe1d5a610cc2118ad237603d88dc99e33b745f44cd586923eea0b9c2f902e532de24c91ed0df632da2e7c2631eb917362e685cf0ed1327e56f8ad90a4228aa649d1b714f9321e2fc867f237e463a26fc4df150d142667c84ce85570aac67082f111461422640c305279531f62e88afa98cb28dc630d0c514ad317e5eb81bb0372392262cc0911485294e1a88a1f0672294a626c50905e12ff62ce856c96eb0d1419c835316e904a609a8129004d041e15b810705692f5e76f8fb1036e39ea5dccbb906a20d1c5604bb994560d145304b9d8e060a5a5c9c599177245825c7d293016a462c15d4b7b87fa1c0a54cca1f16263e5c54c428385060a5a2c2c6c70b092db668d832a968703041be4b09947a0c144bf4af799220aca28fd3ef0a3d2b1e83c82849573065c0434aafa6f2075a4aec3f912ba1222548cc651fd51bbe1c182b28ae31b1c3778571103129ae1f38dfa948b1d1c08d48a991523dda0e4c1cf0391147e5ea851f17e128e631a93648efb40b43be4a2999020182501c4f7080107a64b881e9129522f611388bc89bf137c5fb41e992e625440f4895493f31ba42fa49e599aa12224edc20303f607524e5c5d115ed185e30b89cb282e29c24e5c35506762dea4d5c25103be12da4aec46f11a3034c468494f8d9215ca4a3d0ed25cd25061ea8f1e89ab161426a48c9a1ba1fb472683f51e26220e0da8eba902f019442447ed9c3a3fb41fa90128faf4f5426245e78bce511a0f5c44703d51bbe36786d71a2917ce1bf88168bcf43f42f945db9c9610cc77a45c18fda49d22c2c6cf0dae1b6c68a4487825a434a18ac8c905ea0c0c55742cba13238ac2208dbe804b0cfc1ab8b7a8033009400c84fb05f5009600c8025025a0064012822321b2075ca3f90d4825f2ae45e240a9825a235a012c603025e0a441658941052600941f180a90032121c2ed831521be448c31693091b46119468f8e790a1f1bbc5674315859600941f18293090e0a4418a80a90b82220c4e590b708ca179c68f42cb92820a4401283e3025e1a3c05480190bd210b423984590fae448c32583d90c8e028468f8f7b0c5a43442c2836d1cf212f4185850f05962b1a3ebc12f052202a422c802508e6250418a83e300320a2c125808521b21f5c73c82d715291f5e16b87d692830c54148802507c604bc37880a9052625042ff91850d5a02e42b9848708ca18b44e54941825e1bc405484730d5a402c00a88b78c5a08e2345c0911b810c5614980250152316418a8d7b06422b3a18ac315004a04bc8c881390152316414883e30d1e00642f4842d08e60f6414584590496021486c8f210a1e20ec34587d786da3564a4a468ba0820af47b189db1dc10c56012812f0bfe464405482910bd20c546bd918504962e4c3eb8c4d14510c5601280a918b217a42168b9304d2410413bc1bb1455009600c831521be00944a3829104ee0b243444315804a251c148827705ae1bd2012c603025e006401281cda30a448a012c0a905261a2c4a38025052209dc09780190dea0c540e647b5810a1462377c5e708151a2e148827708fa1704344cb29178a0c045c845c18c5a04ba18ac681049643644794277852602a4097828b04ee17a400c815b062a108c01243159d1239f46dd8e5b0abe) (ReplayFast.packedGroup 6 0x10b445a856b0b4e12d472a84af0956144475b86d31b8d268e16693168977268c21a8431206210b445a83f9207a0ffc8288e3f18be3c4c25d84ab209912ee022842d116a0f8c07c84bb1a0a1c6c4664c5f886a10c425a90309347268c813843b209130162ff848c9347268c25a8f0c934710b445a83ff07f238e4822903709561b4c82148c9885a232406582931345106e355841a97af080c76e4b958abe505252ac02f1d3925ee06c8e448943154425046df81961b7a369c3ed0da511ee23d844d81da1132324c35d212910863248a54861f034c21042578bbe095a12ec29304b90b8618782e0869f0e141a741c9806e07223dacb950f6923461c0914a8da31b444bd40558526097402a90e30b8917062e08a7a900f07ec8a188d08a17142c40392069257085c10c821b12552e4e048910a922f317c5eb8e87036a3baa20dd23f180a184c1408b9284bb245c63c923f180a166487f86090512106c12e82d100420ada48bc59d122e334a768c6e51da1345605c8d149e5f50345e148f9885e23e207ac0f5253606aa791d0ad187e1692007c031155206d40078118949f00e40768f0e9047010c017856124de0fd42b387c91ae64d9c4658ce320fa17b410e8a4f25851c461f492d70e22208a762c4550919397e76288be8723140c21a839097ff0fdc61b90c717fd36de32c816b10e111ee01c8e5f227a115423d80192786467c6db4f2180f600e441c4ed588ca3b52290c4df0a424c1278fc20303f6075a6fdc1dd145501268ce80491bf51e9e7ba8f231ea21e547bc433986721e9a787c07b22f938be79b92d31f59054e0a982ea95db26c450b89df218a26824ccd1e9133126ce5ac8e2f13662bb25accb59167514ae7d88fad1f4e3e042958faa963300642454a8387e61584465420d9f5e3e047008f291f5a08347d44677a5120a4c00c8453150633a2221c44325850a7e33b829f23552c4e59c829312952aee0dc8aa3806a047c84d87e0952f2aec54b8b2715460ccc58c4a978d1e2a5c1a0834d16253c1e12982969dbb08041028ca8845b1bcc116442988523ca276bc0cb191d08b61168398884b30fc2124ed18ba616b48364ec78ab6228c12b47ef8dae1b3c3638013002e1fba759c021002a094c4894ea5a7c65382750cea521d20bc24aec43f27d9115e0da8a2a889b1144301803b08ae1134949943512b93a761f98bfe9c8f4dcc723919281f7202c0fa80fb098539be22980189cbf180c9024e53889202d241ec83d0a3527964f2848c8ccb02e46f441518cca054476b4e4f8d024e12557caaf03b939166fd87029bc337841fa8f409483290414b4e3b83b6065c0944e3587b247ea6f9d19f052d378e5fb91b9150d148617e85209b832b045cb809714c10d1e1a38345145536de07682972526244a6dac1dd142228aa68fd10904d91fbe3f78e3a99d7019428d4cb7843e138431a830525492ff606085d3119d205e182881697b3087402c84e30dd60c14a43920c95a34b343e1873b0fea4dbc0724acd85da184c2ad4ab3a3aa2ff2127c589049d17dea1c85f695632e5c10f89fc95332ce417f8a12951f2e5c4fe82ff165929de065829328810c5615e831494eb4e744d04987930e40aa538c38505421d9c7874a5f8d9240724c3c987275e40ba4c3c43d08763ae2265c4cb130d29762f084fe94ab0f5426b4a2f87e628ba514c02d1451294e02c89a0945f0f9471a4a2da17a1162513cf3f1cda3fc2512c05f218e4b0250fc9bf043e2c8250dc4b108b128465088e5317b1284677b8e91036e40324ffca61146e279e2e9945a938728bc5d9835714c9261e0258158924f3fcc1bb476b953a01f454e876a9193032c1498a1b01960a4c4ff468da2025194508433b943e294c19d8a988c2b1854346856c864b4c641924881873e01149c84785a6a24b0a120c56704811c0652f811313cd1bd6131826919d5161635b865c8a3f15bc1ef442980863802041c08308522202288d04d1d66110482744298a2210a226ccadb0af22b72114c58509b1032e07680cb025a08a428ad33702f10ab602a82ac866f0334513834715790496a1890cf21e503361a2835114b9032e07683370412032c066812521c9106e5c98c78866f0bec19b85150262378c114877909f613c428f402588360094538834114a9147e149828f0c5a32da28ac515045245d43bc4515a2ea439419b84f905261454242926926f6171c9e18db48a2b0a2414790e5028e43646f1833709f613e427884db156237041498475088e1c04722933922022a3c5299067219d0cde147833688372acc56643378dea04c41148e4f124e13ec27c8ab11b82056c14982891b6e0cdc2538485083643cc28a808508ca39e409c8ce51a3e02844c381b51be62b442bc8a2c8a2b218c28a8a7714ea147c2bc88c920ae41347898ebb262a40c220dcc43176e3ac474d43379b6e0a2437a813121ca052409d8de30452393c27c8ab11b820374216847517f61164042841b0f0a43cc73c8ce51a3e270c56f81b5066e289220dc41b02451e1601187849c9b106c22c4db78c5a1bd625984fb05261bd437d82890452393c4938ab11b8243946f181471c8a11d4833862f1ac6183c762902904720ca400a82591b6d391614986fb0512167c31746f589660a241148e4f124e13ec27c8ab11b820a4c87286f5090a08e400a8e4d2182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x529463384a718da14e60b38c028823307462e8c710a721f243fc94a518ce104463d843b179114e660e8c5d006a31c49508c7b082310445b48c62885f0fc429c441198e2307462e8035180231ec30192cf18a210443f3881f242610ba60ec4ab095e319c6368c0329620fdc63b481d8a6200d42b0843b10391fa61f387e9189d305662083cb8a66059c1f683cb182714d429994a2980f00bc01a8c0898030b9c3b6938a97f72de46634bc98a6214cca638bcc96f314d42998cd6903701b429a8531086e206c5bc4b99893634d22fdc5fb27852de62988437294d2dbe2988c31187a10dca5e4b6187ea30f23f4c7e918192d4e22888b4885f14c42178524968702242d3913d240a2cbe360853103ce07cc35a915917da3b244b64b158c062c52595c03311a3158495d484f8a6a14cc02283e9078d0b9e21894ac84b70b9c427414d84b6234403e854f0aaa052c0a64aa1a66e2dbc0ee4a3194622a8459785b3167d2c560768ec483b306641ad81d895ef146c9e78cd8945f0884a37419383262bdc1f88a2e95ef2bdc1f683eb1c512bde711901e87b701041ed4af584463c2a3acc18b0eb115ce2e89128817346142b980b895a331cc37746d58ece1b544a94acb9d7e0fdc75c4abd954a0a5a559cdd916863722552c5e3050924fe6268296843728ac10d8219127d2a6e089838082fb05f468a40b982fa02e2067c17d019d10960be842494e305f4559476b82fa1daa28fc17d0a3d18560be861494df05f457b457182fa15c20e4c17d0391296e0be8eca8fe305f43f8401b82fa006a0d3c17d034d28fe0be916e940f05f464849fb82fa36c24e7c17d16c1166e0be859a8b3f05f42cf49c782fa36ca4d6c17d173125960be8ca8925705f45fd48fd82fa358a29dc17d0a7501060be80408adf05f42b7459182fa1642146c17d051900260be800880fb05f403e48f182fa23f2476c17d11e1224e0be88928f3305f43cc489182fa22422b6c17d0ad9084e0be82128db305f436c4835959629bc5bc8bc912ca280457a4833a4562caa409d2111cb5176e10e914c8b2708842e880c315a2146a069c0d302511616a068bd085df005c15782ee888703dc15f8aa2870700ec78743819b9e0e0c77d8ef90aba0e047788443116a0f8c76f83ff07f23bdc6178ef30cb2164c419881309d5110e1c08ef108a6392c6e78ef900560e0477883831df63b7c2ae84431d850e061c08dce8a871ffc3e4885e8703150c77c83831df61614725843f070116161c18efb0b0a3be47618f711dbd161693d89fa8a870fd477c444397fe12bc77b43838706373a1c2d08114f90e0e1c1847b1c950e0e77c86cd1de202245b485db07033b7c9698ec2866f43fc2e2427785fe2af2105c33715362c6c1a58a3e840b11d447641fd8b0a1a5a0eac303209506062b3844282fb075401f823902fa060462a862d03fa0e0c10283811a46150ca128d0914b609da0c0c18129c207520bec18103aa53841c181fd040a0e040be862d0a8505f60c081d503fa082c99783850c560e043b38b53070650940be862d14b505f60ea8d3b18460fdc257817c8f0b309c99846f594da4ae44c646db962a273c503418183aa00fc6cf81808d9b114430186778b96135e01f88b6830307541dc81d50db61b349db803f070607f410283810472060412581d9198a18b452d8d188303060436d81d507f2082c1ff84d726e605f20c0c1d507fe06021c3c92b2706358219ec55f234507560ea82d724750c3696c83f125590a864da80cb23bd07560ea82a1247e006494180dd01960e1c1868c231826098c65e8c00861b0a840ea8019250603740658387247e0e744d68231005e010c1868d2519ba34241fa935304c6091c02f929518aa1c6c676867719161bf2186c2a103aa48fc00c928301ba032c4d68043070e0cf469d8ce704c64a5463a8677135a0e0c1c28d3b061a339a1c3d23f135a0e0c1c283870dea34ec6738d2504964a54186ccaf1a06059416f830d138d1bd662d89ac870f26b41c18385184630746099295182a0b7c1868aa483ab07f41028dad00324a0c06e83870dea308c3c280890496075422b8c068f0b1bd40768c008deb032c06e89ad0ace0a842af8381005e010c1fa936700be1c9441a857f0ca203b45384387854226b437a9295070e3114683802f00860fd43c243878abe26b41c1838713b63004611922b04ca304a37ac55f135a1bd413489db18451bd61c183871a8234a437a92591b0136b66d68d3b03fa081400c928301da31d4134824b03aa115c6574d29935a31149698d289a0f26b49588d069d3b03dc08b4e458dda409271cce391df6395c0dd8f14968706dc72048cd87ee23321d1c3a301f24d5a55dc43b1575093e23287de80e709941868073049d241693787d30e4a1f2483e83f50ace010c96592c3120a48445a1805e9c7f0fd46b94e399c7206e40da8ebc9c733a5c0db90149107220c0dc81b71d29220e44190129a0b01344574b698b2e180c22385c6944b0fbc0228a2493f7293c77a444b873e112a4edc043005e0fd45b485af26cd1dae4ed876a85cf0b9c3c549f5933a26bc4fa89fb130a239c4ee48d1a7ae2342669c2631455317e1228f7e8da7098c13046b38b5a2e2a357c09525e21aca2c2c6af0b09164e2b283eb0afd02e62ad80b90b261ab22b5c56b088212ec045903c8ad7) (ReplayFast.packedGroup 6 0x12d461440cf8a6613940678cb10cb23232067c4b501ce33da002c5350a6214cc07e83e5030612542498005019d060e29a85330ff61c2411e87cf078a0f1c29e8ca281fb03f43e487d50ff2213ca52818281fb14c429980fd294a125424980050a820ed41f383e9187212cc65840fd8ff608f442780fd030730e442784b3181103f63fd823d109e1fa462040cf801a150493883c680c714c40c180cf150214d45ee840900c611d44b6809115b1018e298818301fa2f040318409179e10f40f381ba81fb14c40678183150214d45ee840908e211e407e8bce83cf14c429a818317ba11940318d6907ce36920ddc5310a4e060e06780630812060c14981bb03ce11dc11481ed14e60ef453642298812033c14981e708ee018c4b383bd12c507b60c18409019e0a4c0dd80910a1d079e29a8a7d1796024c4b441bb83060a4c06784090a6a11cc1c2418380c60eb40dd818303ce4454238841308ea11644e7868d237e144c101918f0c22177423781f309361aec0f68533170652dc4b58be712f6471c57e41f38d4a16fc2b7855a83cf060c0dd80cf081214d453e8bdf012225a40f9844703ce099c5cc853f084107ce0c18063075a11644e78b990a25060e29a81f3179607cc5e880cf14e608a45e4851325a2273c0c181e6845307cc0678a73083e119471b81e71d6214cc5e68bc90b7a080411441f38a4a38dc12441bb819e28ac20581f303762b3c0318409087a14941248d37083e170a0f9cd3503e61f7a205c40b0a6a11d456a453f8a6a033c53e86bb241e337c5c0440b80c60eb4299840b0a7e122c209845915ae273c88e453f8a6a11c456a440b819e143c20441bb849610240da81bb195507ce1258063075a2e6427684b683cf092c2048cb5036e36a2067c24b0a7e033c23981e703ba07cc8f9922283e7079c12580cf03ba1aac19785a70a7e11cc36086bb0a621ad45f68bf10d2e21a44238d5d15b1079e29f80cf08e2018c1d6853108b211942098bc1032614c429f80cf082611cc5f68471178210b420586c10d7e1ad426d84ef28ba2fba067c53f0496018c1d686bf0a62079c0f986b50a66077499b832f0b2a09245e78bcd033637f406781d713fa259c1138b97169a1f0c39d85db176e533c1e78bd3163a4adc26d84008b2b092c0ee85310d5617242ca8597223e149a2d0c6050ad914fe298853517ba066c69a824b00c60eb435f81e703ba37f40eb832f140a089c5cf849b096e136c2778be1060a4ada294c4770b95149e5e7852580c61024219843d1af110861478b9e881714c42998d35179a104c5f243bd887a2d846d2424980c6102421f843d1b51039e16982510a6214cc25684b3241e1d545f240638812018c07383bd088a102c25a824918120fdc2578ca6849309242578d7510363662205c4b51b4a32c440d8d7c877b039c03183e31169092625a83f707d63024616808b16dd03f6049896c81cf356c6aa80630812039c6af80fd0fce182c5b48d4881fb1c2407e84b3094e535c64a40e79aaa018c20485310882039c40f8527036e325425980fd9aa20fdc61440e7881214d43f392bd1a92018c07e80e7185103f62048d551a5e06ec134824b1bf5039e3b883e307de351423282d7198e4b0c16e8d591a220b7c67b406381fa09241de8063079e11c4204824b081632546aa933709da21ec21084d30c1a206c6a485fd1abe11045e440638812092c07e83bd0492102c64a86bf0a6a14c40f381f30d6a2f740cd806312d207746fe81d7065e28141138b9f25521f0c39d80e702ce05946a892b72989018e204824b01fa0ef420585310a6a018c5ee440b992a14d4205852514f9102e238840b14e614960db8d54881711e4205893b086f0254515440b88f2025c2054249877a1024299824914fe34d42388479179a024c4b54249877a03f412582491aa90ef62998bbf049603f464a8409077a35540db8a6c877b03f420485350a6235541de8bc117764cec0cd846507aa352446284370b410ef612593370a6a14c45e08bbb2676066c45f854f0842129c11442499a6a11c40ee832f08121b04298853317ca2f3469a819b088211dc23c81d717ce25ac1139477174903f612580fd1b4e077207ec409077a1114124853f088a11442168cab196a3274a5487e70e12204440f8529070214c429984ab095e14946508ca70d1e03f424984e5190a181c32893208a7f30242228249885a12ac1dc8a6d036e362c6bc824929490ef620483bd07f20ffc255853f181230b461a94af0a7114fe29f87e11ace1ff6a588d648fc3304c1e587db2966361a29fc02b0a6214cc6538c991962328452885411b6e32321dec5310a660ef425584af002e29b429f8c091956328465381bb070203f464282cd0c26268c15b920f0eaa2ef207ec5350a6203f49578a470ffa32643f2808b193a182e21b94a88a7f06dc6cc8c3d2962362a294c53103761a542944539981a304c62044098812092c62444118c1603f494744098a6a14c460e8c5d006a10442168c0118f6111c631853918da129c63394a50ffa1c243f287cf081214fc3f045398822300463d844718c6307462e8c710a66300c1d887cf102214e42734c03983a300c62e4c01983a317401a8411085a14cc1db87c90f9e1fe440894a518ce129c6368c0109ce300e1f88c769803307462e8035082210b41db87c90ff2)) (q (ReplayFast.packedGroup 6 0x35443a404180fe369c16689ab01d2184c9bc81090c960102084c2cd00fe369c07489ab2712060c9a28a688083100407780eb08f201046b6821281d3189c16680e900fe369c4d540e99b4e04240c186ab059a01fc309941b063243a415786a70d42192c074937918e647bc00c93231cbe10642424109821204d66d3807f059a184c44c88a31156506a084c07f0c260b349bc832f05320a4c0658109213e0a3c8f78ce91b7e064c11a8b29058a1e843df8f2f1721042607486130bba4ffa074c2cd00fe1d54309810927361a9c35091cb0ade19340c19379114a1b642ee853b01de0a5a03fc07f01960a4c0bd8613059a4de4355832f05320a3c15a80ed01de03ac98b853704260d8c0ab82e90966129c0c185bd01d211fc1ff8dbf2052218c5678627115a04d48a882c50f421efc2c2870081d3055c06580bb8c4e13fa03fcda70c2601fc6cf80170a6e4e6c05d80e909f22c62074d19d040902ee30986ab00fe367c00b939b0a6e073c6d38459017611a42338285040902ee30986ab00fe367c00b939b006e0e1c16684b30a6e073c6d38459080605ec26d86a70d420cbc14c801927120a5c520828319f60d3c05d81830c6203a45609069256e2b72074c52d026a0b143d187a10f3e1fd43df885301d245446c4908922362e8203fc17b059a1aac01b807f2612369c30993790d4e1a8411c8019002a0a5c2538da31146467415b407f8c264e6c0108017059a0d747cd86ab039e05ec1ca8a0700fe07243558ea0856f109c6f4417b8c260b340bd82b6856b03bc0758a0684a326444c1830112fd073e0e7835d0c260b3401b925f056e094418c82970d4e1a846d18f7b114a394c2d24251839e1a9c12881830aea17647bd4251806e073c92f8613059a0adc05a8319089243a20e7c613059a00dc92f82b8839309fc12c4037806e184c1b58363057205ee00b8d9e826b104459d4037806e1bc472781350c5a48f209ac0370de2393c16990a7020746141784037a30a47c401b81dd04a20b4c09a918b268a3c1c0814037806e114c01b8297015a029c8c28449081609fc0bd81cf04a20724454417b806e0a5c224840b04fe461452f817b015a029c30982b504aa24042ad86270c5a107c245870307aa13fc68d441f91720f441fe8d1a856b429c8c286130c5a0bc415a4411937e2c8465b8b3488170a5c52f861323160b4c60c8aa50cc900de8c286130816462c9ad8017006e429c31682f1056d102e8c2861305a6429c205935b002e0bc415d440b94be4614309919f127e2e3a204c6ab07f6496a1f3c12d21a905ee727817a8007000c48240fb800603ea1f2c0030be50b8600182e0879b000c83543cb80063b4a1e3c0030ead0df6001837c878b000c69643bd80061d4a1c2c00310090b9e001921e8587000c8ed424f800620a2124c0030ec507d600181f4847b000c387422980061d7a0f6c0030d85079e001886e8377000c41541b98006209a0c1c6a70d4215b207ec6230bb9039e1b593e0819f088c28a406381962682002c60f0b21000e06780e7000a12bc6148005095e344400284af1aaa018c01c8a4f08f642e40018d491abe33dc16f8435295a205496140cf80c6427c12580fd28fe293c23d80cf1a7a32c46d781bb1b49033e1fa80cf1a2e060c69540cf87ea018ca3f81e70306350c06781b91b51079e64e8d311af206e61fa855f02ca0b0c0dc890283771a5440e40fd9882018ca3f80390abe3094125909f217211ec60482bd182e311c07b8abb1879000e0018063199600346634005800a000c0318d67001a3542073c00500c6367407f8d5a800b03f400280e7006a018c29981bb07e6059c27388110f9e0ed42b0847b1b5d06ee62080fd800a03f40b38169183d03f600280e7006a14cc1f892f7085d039e002800300c6039c6a294e107c630b425587fc81cf06ec61481bb1ab607b40dd83f703ce03f4073824f1a9107b60dd83e3000a30a4a588d4d00c6079c07380fd1a9211945cc907683cf00140b3853329561f9a07ec0e703ce03f46af41e7a95a10d46aa41bb801a018a002c00300c600141258c95193200361fc94e0800b0014256806301da003460480031932136c0318535297206ec65a84551daa05fc64680b502d645642948a048377000c64c94b9000a2e640018c990a66119423883cf193a10c45e64183a4f61db4173400d98120fcc2988533177e2f0424d8005849632c41258c09180e32841f8800502d63232002c53309ce14c4299880d10221fe43e784930a820ed2001c3bf000a00340018183032614e43ea87c9037630d442e8d8e837712b40c18c07000600341df81930a721f543e483b50abe367460a8cb0830700340018d51000a353461484ad07963252001c4a7000600340028d4d07ce363a001c005001a129c6a681831ae206ec2b084310006213c61a41bb80c603b40448d9308aa44f43018b2f0b95060e527806281fb018c07686031c6e2d0a073c063085a11542248d5f295a3522067c2db196900362578005096a12ac6508d87079630d2002c063091e003400280cf096a538465383e30fc230e2067c4af000b00340028d51019e12cc64a40cf800a52943fd823d17f50036002800d0ff608f45bc8cc7001a1fec11e806329c20f8c29c400d800a14d42988533294a104424a8493001a15141e687db1022033c1f58cb107da) (ReplayFast.packedGroup 6 0xac2ae80431a3a3f3404f806700de1c6c3e4882f00c223447de808b1f8a23a40de92331eb617ac1cf802b0aba159c021823100d6162483d854d07921dec6c8818d258901be7e685670faa41f4965827500de3ef40458fc5073e4b1c64b912680df0e7464b806e80cf3f3401580890b4e34742a380671f7a4eec9378d730f9217ac83e81212596099c13a806f810a3d6a033cfcd0aba010c0458fc500ce17ac3d28e25105e175438940679f9a022c7e285470112169c68e806f00ce04d40c3406f8a92151c01580430faa41f4963922904824b2c893814504ce01bc6c8409f87de0fd47e2808b1f79026e0158fcd0086017c4ae871b1f7a1f5483e808b25963f149639127243201ac3f9880903a101c604d809f08720e842ae8567008608c40338fbd005e0fd493793ed19c6232c71f87c9043a17b483e8241259604f4060917702820f94125807100760ef437e41418ffe01b495e83a319b1019e01f80671d0a09a46cf8fae813f026c21c83a10aba159c02182310eca1f449378fbd00ce33a4742802b00da09a43858faf25d60b2401d80f71f09026e21c83a10aba159c02182311a3a027c2a68765104a1cac3f287770fa20a942db926f048217ac7de80671d0a00ac0368143257a2784385809b2942030c23182190316050411487f6813f10e42ae823f0bd616dc41d87d124de027a21cc43908963a1211fcd1d0242027e7de80671d0a00ac04f8fda8243159c1fa8ce3047e0482225c43100ce3ef20c3c55d0895050e2ae823107de3474015806d0872050c24280c90baa061c1d1844b905e20dc960823f0b750e8e3038045073e1f543ff86fd0a9648a4a5080f11faa12e4280423f8c6619bc37181b92695061e21c806d005615741188565008a0fbc1cf844b0a9a41ec41291ad0fc61c6c39387e5054a1b8c94291b513c25284120821d030e19c41c241d1808a1f5483e854b24521804120414380da10e4242845d08be00ac1188565008a0e7c2ae8e2525964e6411f85ed0ee61dbc83e82a502861c8c39785690eee20bc4129285236a2784a5085bb258218e4248821d030e19c4282850a837b11140de808508b62ed2033c45329c200340e88fc5049633fc022803b1eb600b41198cbf016a33a403381a9057a0e8c292409f80da12d401d81b7013e1c9c3ff92870a4b12ac7ea41d181da3f7470583e3052603741c38fdf0aba07447de93bb1c623cb20e8cce905260e1c7ef847f0c5a3ac20e5c1cb03a2084a28ac9b50075143e7f981dc824f049c0eb44e7939e1a9444981f2870f11fc2e586270512139423f80ed0b8e165c147926901960e1c4458c8f09ce449400990b902a5139e065828f0b6a222a1c3c47908fe172c27386ab01960a3c56785c70b2e097428781dd20ba2ae41c38f6b24a20f4c094450f81962b3c2d38a7315622f445cb834b2282272ca2d44e7880213962288676893731f4a2d44958ade1002249c9c3158511a6018802d1b79113687482ec814b029403c80751579103e0cc86dc875f00b418bc2df02ca03dc15d430ba4be16e448942bb823a1cfc83e8793253e4762151c79b05450a760c481f50f6e0c5a080c203117500ee01d8e49075e3bbc0808edf04d20aea080cdcd075e3bbc01d8e4906163b840198eed089a23443e5858f0f9241f42b08eeb087a0e74197801908d23b0406e82310ace4b0c965857f04ea194414b81011046367c26d801727be0a743248d6b1d9d0ebe7768b691dca37342d3803b1c920c2c7708eeb1912113476081b380da526c3e9873103661f243ff907d0abe00cc21e8567008638fc71892c32666338c46586e901be04f431b85d3079614142c6840e861700fc185860308a222dc2e5430b807e00ec7248eef061609a4080823883cf1e440f3430b9b4e0aee01d81f0853b0b743cb8589258a1da4185829d0c0e0aec76d41f1922e37ea01dceeb00763b840f8847b1dde10ec1f18a4f1dca3bb42c383af22aa124c3d641f1962a07c426d803b1dc23bac777843b1dda3b044118dcc889b0fd46e643af8d2a11320f8ceed1dd600ec7708ee91dde10ec2b083f1075e1f343bb8493149e51fc77281f11dbd124e777803b1dc23bac21d8561075e03b43e4907d007251fc85c8edf1d8209946e692cb1d9e09d4607444da8fe3b7a01dd4e11dd611cc772803b089a3bba01dceed07f23b8c1ff8ee91b9a00eca7284928077114c21a80ed00764d6c76787d90fca2884281849389563b9a242c657258d11ce03d8453007620e2234ce311d8110be352856c884f0b5c25f41d9844e0762210c9991646107e1a68333060a2e32179c2f3132d1046313838688172c7c4f482f5168d0fb66748018870f18b48cf852c869f08948c380a31c760772194c47b2849085e0c4824511d505be10b830302dd0ba62d68a7883fb1b94174885503fa197443486bd26c10ba6372884510ce17c2169c6c5072e0ca2162c22b23350ae64cf809113110ade56085f715250ad611092b684ef09dc4ce42af8dd628ba141c18327bd08d673794b4839f073c1f983f11c85073e81a83f71c5507266608ea707da371a0bdc4bb202d055e16b8db4826b3f7c7ed84411d0904260b48d4e81d324ec883897280ff24ec5838972808303a403f82cd0d56369c4d5941b06320d740208135030619340844135808204d2084c6d70c9643a400c8297050a))) (q (q (ReplayFast.packedGroup 6 0x7bc0f180e480ff0b2c6e289b91c8101ee12482f080e3119422c405d852200641f6807b00fe017416b800d037601c40e18dbc80e301c42f4800d046e0b6c063855d037642e425793cd168a1b4472e8e751d220fdc05940c79b92031c2578aca818f395c7328165005a010c030871b20fa090485c83aa81670b7c1374071801a371c7318071018e3a52038c2bd05aa0b2472a83af1ced017603f807b07da0af400c8291001a01c4059802b00ba3d2407982d505923c5c18b8fa482370b7c15d40f3801a405c063c1bb0385017615e8237001a42e407984ab08fa031c2b5851100ba11043ca8f4481e7092c6cf800d052622d425781bb0c5610b40bf86d52712343c678940b201d02ce11b8e431b3e092c70f8dd724d603ca038c01907da01ec03f80b3049608dc6cf8291001a0a4c08d83ff08fa031c93590dd00e2047451585b31279046e12582371b3e0af400688b5095e06ec31593cd0956111486e811d14561bd41348c80816701fc03d83ed00320a4405982d7001a0a4c31581ab05b60e0476681dd092609a432c811a835704340b281bb095e05fc75686d10cb23ce2059c3ed05ae00641f6807f05b601ec148800d016606ec257811d852618ac0bf8c3b0da23ab432c9010816700641f6807f00560b6c006855d17fe02cc1c08269023712bc0ab40b3857a02cc16f84af03760e7c079c26908ad02ce0b2802b25861dcc3b887450e461ebc946902306120c1c07080df0caa04740d5811b01e608f40da87bb255101fe03d83ed00320a440598237001a0a4c6cf90b90c5612ac12584af24d6245c9e6805f1456083406388b500e20fe449b807f040d08361dc86f4816701ec1f6823700320a440068dbb1b3e092c257926b1cf62c940bf86d080f718b41f6400d87da18b423d8293007239bc059807b26b60fb421582350df2092c00c8ea5001a083464790e9214e0bc2106c2c9089a323a006d47f07da39bc00c8a4b00be0a4c01c85ff001a0a2c7528605018e4d6c21582350df2092c23b83e1041a1a0c25590a709a50f862519354841b017c05989f3252623c425590a7041a134c1f094451b864e548ab4477a712343c6ed93730d06511406086af22ae2e2a192cd97064906f604481bc870f0a4c1c3445f829205e222ec63f0cd5020e2cd8082885f0054217444b80823c0a01bc409006d0bbe238852880430084177443983ee2f5a1f5c59f0ab50f8672389ba81eb01a407a43d18ca2323a0bec5bf02f90496197812487270e241c941c983923432002c60d00090eee6a5945a8707493442c40b78ba6087c42480b70f860fac34e418182ce00ea063ca4b070633a41488acf172e031c197834b284a29ca063c8b5018e0eec21b86cd05160a44567847707a249441c191cb131606041218b9715620a4c358838a87a32c7402f438399d200fc1dd82910516031c14984370d9a292c9ad83830c5a2b3c2ff860507a2262c9c490e9089a49441f082c9156a2df47b243d185260e0c01f88b5018e292c2ff935b077610dc366805f24a219141e8906f0d9e13421ddc3bb116910de3158ce8885f008403c8912884f323c03344179446287418089c4873f0b5c16882bd073e3e4c7c78df71f023c9c0168043119a2ffc390855f0e323e2c2b184ab1f190e7e12582d707010c362af830c855b519463c82ac854b4b2451189c106022862124d0df0c8e349a11fca8b060a263a119c99105fe299210bc54f101d071e00f8ac083673dcc3d88216820f199c33489fa80cf06043018b6909ca273c12580672446109c6cf82d70d56091c2aa8017038e4c8c9c486411e9e0e5c4e34067849600ec0c08603139e139411f8b6920c6169c152839f122e019c0d98f53046601ac214824901f203dc7d68f810c220b4408383e5a71226f2124c39d00621c1438386fd0e561c643e480990232016444241b3854a098c7ab81b304910f2607b8aa28367098c66d81b31ebd0e7e2e78fb0854b37941318e0084933c641318f2883670fd40d94247939e109c35593c7051908fe0c08e690d9a39f47438b691d02222c11f8dbb1cfa3a2493787c90ffe24342538e82847f36ec125805f168a0fcc40941819d3208fc0c08da71cf9060611f8dbb0302092c8a8418184920fd4017823f1d1615841ce8e6904663a641528d9f002e43dc02181811ce603dc1d192cb048e1bf43e4839e87470fd401785610ee641f43e8839f905e0ecc2d787a483030104a0390670ca20b740c042a585ae3a62124ce89047f3a646d382d71b3e092c7478017005200ec87b915b1cd608fc7af82671fc908fe1ce804307ea074483e92c305ba419c11f82670af603dc7c441d18e36074211fc3f5008608c41ce8f611e96276c46880f7011a43e20e8c7c9236a02541d941bd821a06dc6fd41bba84a33a20c3d45f04be15e426f4143807a05fa0a0c48b091a105c23741358fea06ea090c2490f1a09ea04fc6a50d56111c04f86210bba11bc0fd8398813f111c5ce409b8d3e10ba049c1dd21ba29ca038c093086d01be0888a6080cf3e9c1318f5480bf382c7ee8f2d00be01c47ef860300ce13947de406780ce017c0388fdf08f63a1468e81b31fb5019e02f80711fbe0f8c1fa8b531f79017e7e6805f16d23f7a02fcfcd00be293c742405f80be037c070806680bf00ac7e6809f0086026c02f806f0e3501c62c3807080cf) (ReplayFast.packedGroup 6 0x16c04c83d9016e06ec2d68a89160a2eb49a187c300461fd41b9942127422faa05bc1c314562a4c1d58ad50f861fd4011942106e64e8456b409983920a4c75884750266070c14480cb27ee037404c81e114562a4c1d58ac113422ab456f8ad5056e1efc3e180b7027a16a42bc874b0fea05cca218a252269078604c81c905263ac423a847f051204cc06593f700b606ec2d68a89160a285c5d68b6701d603bc72280b7027a017c09c87c3246e061449541c985263ac423a828902662b6c5808bf5150a2f7c5d4912111ce1f0c3dd8b870fea3dcc90c92fb0806099c68085f917d904ce112805b01960a4c0e48411051e03b40f085a7045a09742e5847509460a240848adb14ee2c045c38bc307b2091425e410981960a4c08481330a65078606581c908220a3c0f083c101da5092281c0cb08fe11d41ec903887830d7c19783c101da0a3c06581c90822016c149850308ea116420182890a7e14140848a9315aa087c3a48b4c8a7f141408481bb043e2d343e187f5243238cc2d68b008133032c04c8cd08a0b042437386ed17e90f0628280ed051e032c0e48411044a0a4c25182890212087c18281330a7e279c53b83c117e514fe0e485050526032c208828f044a03b4251828902120c143158b028a7b0a4c56d89e7152504ce6e1834d026504260848ba88a0b032c0e48411051e07860768063044a128c06582931426285c4f589df051207844d844a386be42fa0e4c53d044a0a3c07680670512072402f84a30c56315a251c53d051e03b414481c900be016c065822d08fe128c15d89fc894706a408a8167026e00ea0e4c29300ce2b6c02d80cb152626840e4822d08f211fc567906108062b0456a8749109107260338a9300b62b240e483bf05262b6c2e980cb09b626845608849043e141496687c30c523ac43fa8475094514f612e81a900b603740768289010a418429e8fc31fca3a2c8c88fd30066157c56983b28a7b016c12e82890a7e14f41af88330a0514f607682250a7914fe076822506d614f609b876a822b384470181151b7514ee1998f008a733e9c73d80dd1f620aec570949a8a6b0a4c56d8a7700cd072609c80671591016e257805a83772f7c2d68be280b7016c02f81bb08fe12d422980cb19d249ac16b862b122e1bd204cc0cb14ee16b46e8405b851e016c0658437191d016e21b828f19d206ec23f80cb00ae032c0dd847f08ea0f6469c905f037611fc23a83d908a6072402d826905ae4fe202dc1bb08a211d423f80cb00b6026429a828f1dae0f6469c903b00ad14d604c805b037611d423f80cb09fe129471a828f191d026625a8627051e026414481bb08a6143c0ee832f16b6016c23a80cb0a6629dc3218aa08a67042424d821f15d9126e4f3849a82132b045d68af1218a2dc204cc099051e032c9fb829305122a140e189fe81330a3c0dd8453088a114471c828906e617e40dd845308a22acc147805b01960264a30810913d502660dd845308a238e4197847f052602645e1914115e502660dd845308a238e4197828f00b611d423f809907b229dc8a0857315f504260b28f1481334e1c5598533036e3c2202dc1bb08a61114228842d096a03747088fd31d163f8c01d806d005606dc04c872d0e521c6438e84af00be042451a805a8a070a4c758444fa262285a0ddc4d71b4e06ec14784b5116a0fe41ff822d0386113c1968502837703b46d381ba8a67415c1f7903e80cb0194424453181da0aea295d1350b0634820f1c29315b60a3c065847f038e078c285431f863e42f20e3c29315b6071c4d0452988b20e9c87d4527825a10421c6c38d0f7e215432f45258c0a1bea288cb211626279c573450d94c2044c590450b95922b04282d44700ca2b72281c0cb119227f203ece2700f90dc621f8d84841f0dc41078a908a03396c798843f1e550aee15d8d7a81fb03f4273809e800b18bc0028d76882b105423743a78b460e9a128c1df096d08ce5848251060608ca0e5c6251d8d012e0e5804b025113960ee89fd012629cc48b816b1421134e33f91be89a338b448844c3931a277c50b89b111ce26820d5c5d11e0a446a08ac1151bc9035e0d5942d0a064572069c0d701a63c7a251d13515a912462e5840901690f0e1aa8a9a874b330c1e141d7874a075a242cd8306e511f6652837488ef0c0c02f4457891a30142d043e987d229ac6ff43e987d20fd47ce43eda18a277a0efc1df10ee4e2487043e1889211ba169c22b06b20e6409890d905a50f7e10f87d725450176301805c878f4d0c3de87810696436a1d5cac122422b7a1cfc98d13be0d0c50b4387831219cc1e6400f887e003a151c2df054508fe11f8a62865b30cc615422d88fe0a4c2e586ab045a10241c389ad0cce097431680ed073e032c1969068873f0a4c27284790b9609740338acf1456222c4a386ab0952245a196c0cb01da0c5e296806686130cac5cd8b6c860f4c7c1ef42cb828608e215dcb6911150a4648b852a85170a3c31681bf819614b208dc0cb0526365201fc03f047206fc74482bd021a0b4473b84af1d6e395407b81691b8e398c016811a84df092c0ec424f8a462382124c6410dee4eda11aca191dfa2692106c931126a24844948ed11245081e0c583c6835744848d9850c823b0cb494e855681e71e0413540cf90aa093a063c12d019d02ce405873b0986)) (q (ReplayFast.packedGroup 6 0x22ba050c98d150a2a0451b8a8714ae2934839837f0dd219e40c88637027a0f3204cceb50b32203a03fc82127d60fd47cf406585924c32031c237114d016e5d18b5d05f2282202ac7c50d72516c5c2404b831207d2010d0e716350026004862700960084147809901960a4c032806307c611e402a8acf13fa2ac41c987c30f761fd47b9805b165a2f4c5e58345196e0e34144852b15f1016e02a829300420194065804b051e2ac41c987c30fea018c23c805b09b62f2c20083bf226a0a2457c405580aa019402d810880cb0a3c04c81be80c7018c025802101960a4c06b8bd113fa2edc0328bd280c7012c3ef80210012015404c805b01964eb408d91fd16aa16bc1a2806313ae3f0c0768b3080c718842ee8be91a721934232818310f9012e23a847f00420a3c02a809900b6032c149804b15b6284c59c8bc300fe2f7c10f834507161f0c3fa8063077e0f6489a8b0101da03bc29a8459014603ac18f83da80c7016c09c404b801211d423f828f00aa026402d80cb00c6012c05093f7015602c407680eb88b2019c0758175217903ae22c80dda632019a058cbe909fe017a055d1fd0a15028602580cb01320154147800900c611fc02d81a9218602ac22c90bd00ce04548fe850b1342058c0f1404b8c4e0022010c009051e026406582931752008423f84750096018e313852c80972e7c2e88b910c4e2eac4e6866080430a3c06589eb0132012c286829317522b0402a8b971b8216bc010828f00962b045cb80550196026405882890012016c4318627010a0c5a025c28f0012015402d80cb082203b40258d7b172d012e00480ed051e2b0402a805b08ea430c22c8b9f16e2100ca3881ba804303b472b400980420a3c02a809900b6032c149800901ba012c0318a8f120e2ea423f847507b216b40508b908097002404c80eb05fe2cf4075821f01ba0024010828f0132032c1a68a8f00fe11d402540eb819600241478099120e032c01089fd08ea11fc06e800907b2015402d80cb142e01fc4fb85ad014103760658099001203741478ac081bb2a7c17f89a080ff026406582931531012e2d681728013002414780ed00aa016c22c804b00fe2b02051c2751cf638047d38f291cda3eca025c05b0012015407684590806012c03fc0ed01b9012e14780cb00964fdc04c90d707161f0c3fa800908ea2b5490c82891525002614780990096435c1bb80cb00fe00844fe8a7302260e04075809901de032c01e8008809703b404c828f0a1e012c0518b7506de12b4907404b8042012c5ea40a381960084147804b1562028c1498129172e2f4475883ba82530a3c09480cb0042012c55889fd014601fc1498bd10a3a16b4a2d86b919a904a60258021159d012e07780ed051e02640eb80ed00aa016c22c812908fe2b24201810d019611fc147812908ea028c07780eb0132016c0b884db2042374c62b850318de0a2424e804b06de021485681a082e30a4c0948adb08ea028c0d480eb01da0a3c04c805b0196268456f81c70dca07bc09d8ac115aa05c40d589190a7104a602d805501da116406eccef00cd028e07780ed051e026419790bf152d01fe05180ed00fd028e04c8a9e80ff02640108067165a015402d8cef08b1008602a805b021202642168293004228c414780cb143e01fc5938b3f138a105c17c8b110c864d141448ae913ce0cbc1a790d680ff008404c842d052628c403f828901320a3c0658a1f01ba2c841a6851080ff026454f802181ae032c010806305fe285a031c28f17590086147829302520bfc5d481c902520bfc149828f17521b9406580990a5a241c321934500c60d4c2d990910bea2e9c425875b0042298429181c480430a3c02a809900b60d3c1b78021241e028c03f850f02d612a44c34129851e032c4f5806306a616cc147809901960a4c483852d0c864d14509820f1aba4244a2d884b141e07949fb87f5069e0dbc2fc80210806028c88d850f140a04a42338465061d083e06585d3051226c2099cac505fe269a031c0d7051e018c17f8ac0821303b46bd40b784a629c202ac0ed051e02648ba80550d56249a02ac055013208e40099175051e097402d80cb05260d3c9fb80b7139e35dc9e3828d04a2411a02ac0990472004c8ba80ef051203ac147822d00b6032c14989cf1e3a0d3c02a93f7067602dc6bb869128ca4f1c146847507ba083c19689f4816f03b4147825d045a032c313828b00ce47f405b40d780b614c205bc29315b6032c82f850a813318b41478293016e2fd40998a8501964fdc56d8ba902122f7c67c87bb1ee6026412192fb056d026609980cb27ee02640e180b705262b6c5fa8a85175233e43e187b901ae2fb43dd87b1044a2e1c8b282b785122c02112c48525bd042667c87bd0f020a4c23a868517a102de09981c30132032c9fb80b708ea04245608bad1b821b940e485f503c3453c42141c98ba606ee1448af08213516c4f386b9051214f457c8b05146e148c17440b78266070c04c80cb27ee042423f817314c22b045d68b9f172e1b942e885f5016e210a084c1330386026406593f702e629845d68b91173e27ac37285d10bea212c42687f50512042457880c9243250842018ba527422d241e2818b0bf22e9a0b9c289093502de3c0868481330a4c758847f0392026489b8ac8813307241498eb108ea11fc09981c30512) (q (ReplayFast.packedGroup 6 0x5212158c36d06ee0ac434085bf1ade1aa447b855a88af180c0d043b3a5aa1aac22b81fb219a0eca22bc603064217ec71b84328767180c96783b2880f235c20843b38c0617ec0eb9149052d0c86301811b03bf180c2e586270c06172c31686a50d564f0c4d689cf080e4b3c12584d7080212dc2668a3f03ae077c8ce871f052d084604b832083ab180c30d869f03e6027a0d8c3b303620bfc17a82108233180c2f280d90232046a067c6e30c6a138406781d4882b156c2ee841484530dfc0608228889313e402f43398442083a05cca5f0171060e4d88a0f0672277a004c009030500de00480368233002408c40fd801203f20d8c0090361110e0048e52874b00241d2443d8012115a106c009041907a600481e8828300240a0406f801201ba185c0090615027e004809e81d30024074421b8012086a21dc0090da910d60048834886700244f2441b801237ca1f7c00914810fa6004874087cb002466143db8012497a190c00906410f6600490b2879b002498843c980121a0a1e2c009297d0f0600493d08777002465f43b3801224921d8c00919fd074e00481d28223002408840db8012036a1d5c00924850e360048932871700244a9434f80124e0219ec0091d590a5e0048296845f0024117431f801224c218bc009111d0c3e004894a861b00244a142f980122552174c00912890b7e0048968856f002449a4293801225c2147c00912590a2e0048962851300244b5425d801225ba128c00912b509060048966845b00244a84225801224ba10fc00912f10846004894c841f002449d41eb801225d20f2c00912ed078e004895883af002424441c9801225ca0e3c00912bd0716004896c837f435c02341bd86b64164469404b86f6012a0ddccf30882421a0ced4bb0c06273c2e384470a25060e4018140816b18bc2ee809a808f011c70980b50d9a388205ac0471c2612d405a8dbd008e384c0c184451c2e38741c08ce9057a27442558e18830702d46de8e1d0882011c70984b50125011e05a8dbd008e092c1c081bd1c39011e05a8dbd008e379c1338e2116d2385c0c18e19033a092c1c0419d816a36f4006821101f21f244008e1c830702d46de80471bce099c7108b691c2e10cc700800d0abe12b41c090dd088637dc16881de808f380405a8dbd006600341d68ddf0032159c0ce8e21087e253c70d80470356150c0c141ab87fa0686004848a830702d46de845b08ca060a023c00d016a36f4019855f075a385401183b30f9241f402392751bee0b74477419d801a377c2b383ad0032090c05a8dbd0066157c2d392cf04da10b43c08843033a068470a802307660cf43e489f90faa174453d41a1875a0064967817318f106761d68019259e10b463c800d1bbe159c05a8dbd18d2008c0b9c9cf083607ca090c5ad02f502d60ce824b0242068405a88b5149643bc0b941a1949e385c21a8e1c816b384c090800d0aba002405a81a904960e0401c909f21720af41e48df6824304846f3800d1c02092c1c0844908a6387470b8e1311f224e43e487ff121a38646ef830d094e386a090ce010012092c1c0842b001a33fc60893d1085a384c0d481210abe110ca038df6833b11ec7104183a57a385a0bdc05d1785011e16f8047048105d61ce908b165505ce19689fc82e315741d6940316561f2c2c781711c02386c61b8dde82e30eb4a01815b16561f3c408843f0aba232c0218f291e721964275416987d23e647ca83ef1bf104be4d7824513b904a69ed870c8243104429390d4806f00dc8f0411b8012123208cc60303d503c615488ae80a3112c4879066806b0fdc3e3400d9f6601447f780f10232092c1c08035001a403c1db87d30e4a387c52a8f3c801b03c40288fef04960e0400688831d2a046c98a81748237092c1c081651c3d0036006901301e201447f7824b070200d495087c90ffe11248008561001204a47b4890d02e9003608c80511fde03c42b0824b0702002408d800d1c3e059479e8043091a0f8c465411981e201447f7843b202503c6078842d0242046a078c24b070204bc807816901e205fc4fe40f180a23fbc1258381025e403c0b49017088e11548099001110603c4522811881e3092c80b84550702220c2239001202601447f7812f201e03c408cc7d3280a0ec2078c24b07020afc7c980511fde0af48078169006a1d1c08c80f101f2419c1f29008825f405c301824b070201447f78035001204bc216844708aa404c8008e95110605c4245845b1c3e05940b98747023203e40bac4a7201105ce03687d30fd636849804171825e092c1c084472002404c0288fef006a0f8c1fe83b11c3e3fe43e981650e2d04be0b8812f023505c630180091d8a046e80980511fde092c1c08e951106077421e8a7280a312bc12583811c3e0594016800902fe046c366901729c222d474a844503ba404c4419001130a225444b891f0b0e01440a684ab2011053603680f9234a4a1a08dc11b0d9a405a08dce1f049605fc1c08165077227f408d8e950882404a08dc24b0702387c0b2811b13f904be301822d092104a69e88039085a06a485c8f9308863eca090d0170c0610b40048490823711ec527817a821308ac0a640d781ae1a22077c37f024103b60ce88f281af04bc06b888900ad03ae45782cf02a5035e0978257055222bc168815281970b3c40740a38bae) (ReplayFast.packedGroup 6 0xa5c1b28558810f13b400d401d800a026c0028603278e006c00183b3050a080c0fd80d501a222cc0938c19015a22cc06880d504125274166810a800b18b4001c01b0766180c0018005003a1bcc04f83d508d605f200ec3b3000a111c00182050e06180c0a9401b81fa0014083801b06ca0ca200dc60301fa519404380bb0766006c16d86cd10320074991401b810e03f43018c79020e02ec1fe801b020a0b4414a4105820e021c1fe80bb01fa180ca3283b3103200740d3822b0c5613fa04ccde11e89006e1ac8397072a006a043c3b302920ee420082db01fa180c63c82d7020e11eca12862b0b8a165c0438111094e0b4415682bd017610b411b8099020a127c290805504c61e9a082c107050e0ecc0a483b905b603f43018c7905ae11eca12862b0b8a165c043811107c60b4415682bd017610b402383811d5605945149305041a041402a41498c06041c07e8c790b8a165c16d847b010e0b5ca12862b05a20ab427f8be9050e04645a981928233180c63c802515923d94196812e810f08ac4c0817921b205240438122820b03f405d80910209044648b80671455041e30182970c5603f430186fb0932519404d81110c9e0aa408341118c0627ea083c6030932180c11b882d07dd03f635581070766180c08c811101fa008208cc1d50765044608383b30c06044427f8693052e04640a9c5e509cd04460b983b2820f18b4001406f822201ba05dc0bb020e0ecc0b983b902a6180ca3284990b4e273c46285fd18f24f1c59b911f03ee069425384ad0c564f8c23890b508020f341df8ac7052e0b441cc871f0dc2062ca0483c91bb64dcc0608eff0ba6324a0c5c60300be36d4508818b151636ac4c7418b98ca2a220a9c153076505ce316815388e2000a083c0bb0766180c23884470006041c2df9101190e0d9c1018297154a12842ad412987fa3412083c0bb076611c4001810706ca04a2083c0bb0766111c23880030bf20dcc1cb860328ca126411b82c913f6068c0a9862b0c9d02ee301810702e602ec316849928ca066c0c5944f1189066e37b839903ee23120c5c603020e05cc05d862d28ca126414383b30ec2458427f80b117d2062c8df88c50bfa07dc0cd8513073212ac25686c7033a10d4031890a833b500c62984550da636d20c5c60323d902ee00280210d2602ea0b9c6ab05ae0012094c60318f212148f985c4820f0ecc0838603052e111c2699101190e25ec1008203033e01246828002820f180c24c8c7907de171410185970d1901be19c806e820b180c56d8add0dd20f942d38ad915ae2b7c4d0830d0316457409f869b158221b414382291525001601086030009026e3018c78800b041c00240038136000a069d0690ef22a5204dc3b30c06068411c80150042180c1fe80d3052e478c04d8105061207dc10090cd0732462423341058472005c98b40d380420ff411c8017262e08e400b80d3020a184c4514105820a0a1c11c801722ea427c14286ef04063c7c1588308820b1b1c3648c4d050a119c10186a92181034e301859918f20a0419186a515a1028673e8e7f1d1236ec72d855f0e21026e0108603048d000e001845680b70c0c033400387660084223845519d2180c27c84f70966129c6bb84bf033a1a3c20485bf101e016c001804707020a441a7937f136a0594143812903062d62001c3b3004213e427b84b30c0635dc20485bf101e12fc02d823900520054253819d08aa10b44e78ce909b602842ce918f0136433c0948631030a0fa44da8515122e000c1608b3b254a28f2001cf251f0e3e0c0018df481430c9c19d8287219a0854050405b953e0c5402d803a8143180c03389a926fe174c050835116b1016e5158113134101566e28e611d763a7c9698e8680430154010805b0c0612fc1cb89c70c82488c35589cf0c1204140b981a10c061264a3283b308aa105410180d308f905ce98f851e80b700841d9860300aa016c37985bf219a07e414381730aa218442cf84d5060e027a0b9c10500420ecc02d85bf219a07e46f58055084a33a434f82fb0ab607cca4f8193016b342c058405b99d206c40b9805b0d9e183c85680b48363008430186f71aed05ce08280210c0631e414a805505f60ecc2168cc9073207dc02d845b08aa111c28c8173032611ac47e856d12ae190400e81ff264505ce30b825f1ffe3d9c749877d1fd9016e30181a100ab00841d9860319d210042388239002601546bb86f71b1a4eda02ac3b308e20a1c30189cf0de616fc24a83ea804333a402a802103be16fc34f86a5092a3dea010c0550d561024082860319d20c84010833b0416438c0b981928043015420482cb27ee092c35586030b4e0e041968475004226144ce828f17861bb45c940558c0635dc301829725aa180c63c946508f232cc27e83e907c642b4082933f123a2a5c00685c5187e10b43288337008e280c17783bf158e12e448486870dc2015402f8fa719c600bc274824b0ace312a02ac6030b4e27540d88eff0816015402d4479a15a04143018c79267e247454b800d25aa10b4328833708ea33a4165804711fe3e9c67185671e5111d66749402866f041430190471aed041630183b30472005c3099067020a0a5c45183370b3216fc62686430c31041611c801720ce184c8ba8ce907662c3408293de88cf180c24c88fa820b16fc86581f9020a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f043138b3d0aa62a7a071c30f043a038c43c8b3308e22a7c04a8b2c847f08641c3404b8432012a11dd2cb0086344a11ac04121bd080e1f98fc0823b1a84020811d04060a120becb4f13b22daa09acae713620bd45754101826a02440be40e985920aa4051841d101d020e527808303a2229404181d1038e040414240838006089c1b486f311aa03a48c280830cfa1fc423894788107000c1b4918514be2354379822711ba020c0ed41c7806e42f2085c24b094e042a0c5c1c70122264c2d6818a838f0adc2d681c6824304845e3423198b20c3a114c27503a102f60b3800a811b023405e8a2e829301c408d4107815a029c083405d80ba05220a0c05d0281002602e8008843f017411f41ab80ba06aa10ac05d0469083602e8ada8037017400d420b80ba0a920c3c05d030d029602e80a4840b01746f841ff80ba517a0fdc05d086507ce02e841a83df01741f741ed80ba13620f5c05d0725079602e891483bf017433141d780ba4e5a0eac05d1d61074602e8296834301740d041c780ba0c7a0dfc05d17bd06ee02e8be6836b017454241b380ba2fb20d8c05d16c506be02e8a12834f017412e41a580ba09420d1c05d14c5067e02e8bae833b017459c419b80ba2ea20c5c05d131d05f602e81ea82eb01740f2417380ba2d5a0afc05d170d055e02e8b0082a701745f9414d80ba2a3209ac05d1515047e02e81d68237017408d411580ba2ec2087c05d17e903de02e8bf8818b42a431740af818208741be409d95c636e410f408b80ba10b4881843280ef22341754073838e2b140488a66803300b4440810f003101b625981dc804b0094057406b80160fdc02f40698a4e101a019c377037d00660158506801f0af4833400b8016380c00786cd1c21003e0058e03001e12ac704400f803236ec0058e0308a60ec46f28e0f0aba51fc70680470d2a09941c8800e80330224005808b1c05002e00580031c21002e1d6800a801f293c703400b9c06002c1259155149e381c21883b70f921f4c3cb8747049600ec01c947f213e42e402382bd1bea03dc039811f1bca06a4641400b9c06383c6ee8dbb00d6090c2d380770ace08c42b08c1b10be1f243e587d520fa1ffc2c7800b1c0a04e44be8a7b172a489c96b86350ba217b497d91270f1a01b42c394a103da19d40ba400b9c0636ec42f87d30e621d1c3e487ff20fa383c6ee8033003201ac12185a700ee159c118814d0bd617b408a81ab00be0fc48a986530ca2092c01d80c5008e09a40da8aa9001e027400580bd00d208740af80ef26650316125803b077e380c60d8d9f05ae112c00980151bea167407b80c51c0e31fc2d18571050503163ff80330ac20e740368587257a52840ba80c50cea04d4231414d8032377470785670f96163c3e487ff1b76380c2b0857d07e2017c0d5811588b6119495e8e0680d7024c7018dbb1bca099c2c48e0f00d615842d3807710be265437f811506e21f243e685ed036a06bc0db87970eee093429780c10ce61d0a049c24b0075022e6dd84b50076383404584451c0e12ac704932713a1022e6dd8e0d0882369c0494011895e017c008805f07ee022c25a803b03ba245c0bf8a0a811712d40bf84e48023169c22081bb096a022c255803b00223f1a01acf29046210a473d8fb10882011c015803b03ba245c53984451f560e842c3814d1f5a1294023805f02fe0cb401a41518af21ba42718151109a216ca45942a82a31cf43a885db03de475a0a4c1a102361114381414189e60682093d0cd212607dc8cc411999fa078a088c4d1136d041e2768150820b0c141ef40fda9a60c9207ac4f51ed903b61108b9081d3000c11d40d582b60e92010c2bd004100be01781d081a30dec14e4031806203d205dc2ab101d026e2c98460810f0cfc0d9405599c22b32012c12d10ad007610188068037246c0a0400594da024414540038176001430185c50006021c1d984550136019c01284db003a006c27784f10d0e4c140c3825f09be517c074881700b20bf45fe94631b8e024414393891465000e04383b308aa02ec002809b00ce114400d800300fe4e2406840038176180c002801b004a13244fd809b0932021c0d0846d07de0e5c26383b308aa019c2288003057a12e421682d118d6015406887ed0132098c7bc82a31ea1034600d802509e213bc6854087810e009205dc025003613b4012801b09de009400d84f10c062b6c00d8ac913422b74186871527122ab204fc2190619009600183b3279a18ac22a809f017600948fe8156804b000c002860323da08dc00d809f034205541d9845101da0b5c63c919d0c560074012843514b2500a012c003000a180c8f682370036027c0d08155076611440768455003a035401280d104c1035605d801d07661154002860318f2000c22882d7022247b411b801b013e06840aa80ed233a4f34a01800d0cb20462068c0bb003a0ecc22a80050c0631e400182d7022247b411b801b013e06840aa80ed279a098c268839e81770b6c001409f80060b6c00d8003046e0ecc228840107a611549c4862b000a180c8f693c7279a31e400e89ed05ae03b448981110316027c196816b09a22d146ea8cd2813f180c002801b000608dc1d9845108024f1c63c89ed122647b41e980ed08e211542e28687279a00742169305041a015426182b8803b180c00183b3003a) (ReplayFast.packedGroup 6 0x1740178345005a18b419783e70925017612d80b1026e0364017805d008e00dc12e8042826f0364017805d008e27bc208800a81b30174023802f00161084017805d03a206840238493001603640018199026e0d4c1a6802d139a308452e8e3c826f287409b8bb281b3085406c834d083e04de5118d0f02f903660cf85ad176502b609b802c80bb06840e980ad005e07442f280d9233a3d0c237831900ba1dd408d841304c60d7c1b084df191e3832131c9b50015017601781d1015a096c27f805d0325074e12d80b18526016450a40ad805e0744126802f03a2098c13f80b11b4e000c0d0811b0bc20554232845900720f040e980ac84c700bc0e88263271201248ca82c900ca10449844263805e323a0a4c1490341097e22c811a84bb0d1c1a88a64805f0a1c149825d02a62c0c2e980c11bc60974581815307b22a1c10c8a0122d62e24399835d005d09760a9919f04ba054c8cf812d03b22c0c5fb90c517110976581825b0526285402c821d239e2fda12dcbc50c4e0072128c1d104ea159c987424da33a068205ac2c9005900760d0801d03a24674121817b178e1b940908b9105160d3468f92a8803b2f1c143824d0236096c00e8af304be1d84128401d849a046c040822719920f9c36386c9230e007412581dd214e009c1f083d705e202d212dc24d02360484143825b15e62f1c12880df0242000c0028ebc84b710b41278ce929c25092128c17b218a2dda127c0031e8e415c7f1903325a63902126c32f02420a1c5e3817b049a2bcc43288430f020014139424d86b60a1c0bd8bc716ee43145794247848a09c4043877e846b13e475741e187161b6c0ef848302f902b640c80ad03c108c623886da84433c8c46341e1814e2242013c0ad014e009a0e6c4f9035d06760d084130235049e1068add152603e62028ad6800f001c4fe40e18ba644ec3598ec881bf51fc13783c1007242e414a408d873600b2030c40f0059010e316802c800f06bc03089a1011a08940038a15131a010c05fc6e50a460d5c059c24f109621ac8874061811a001c03089a1078e2632046c5af134101863748225000e27ac4c6858b01f1001e4d080b301c2001c01b80de800f268407080b30dd216bc1128095024e104444d889d07d227ac4ef808d107a146c96685e7145e0ccc00387bb0af215dc05f806110a21ec438d829f0b99049e4d080b301c2037e50b86e90b5e037c11241178af2078488240fb8f0e4712070c0e1142e00dc0708a1711aa268411282870306038e9a0802c81c3268407080e301f30a1c4d840e3844a431443289df1082459c1c740e1941e02cc4d082870ce21ba42d789b106fe174c86290910796277c1a98637005a0e6c4e940b381661b9411289a101c2038c2d780df812a037a071c28706d20d6c50b83ed136103860708081142903864d085af044a025405986e501bf0fa478889ea81672854021c627142d00c6a12802d8086037c0598b3d005a00c44df8627046a23d206fc0b3167a00b40218031137e000c31381cd11e902ce021830f16420884123819c808702cc06f8043167a2a7c0ce830f0ba6030443290c52372210458b8a431ee633240cc90930d8a466206fca9f033a010c59e85ad0dca0c3c06f8b1706b6290c118821922e202ca06fca9f033a010c59e90c50165010e02180b3850e2b9a021c30f233e290c10c8a9f04620e240ce916b22761ccc58b88e5005f3dcc3408126805b067418780df15ce174c060802d16421bb411091dd259a28bc1338a9e805b2a7c12580e3061e002c02189bf00b22ca42768b35033a02cc59d86e900760574027821d01be2b9c06085d309b600b446c80030f062cb41dc802f167a467c521864914022c5a017c6350dd203042e9837f0b5a357451c8fc322e2212c2bb80fb005d02ce187800b137e0164594824b09ee038a021c24b01c613ec005824b045605e409d80df033a2b9c2e9830f19722c2c4c090d90f322cd431d825b0086056c06080e309b600ec0168b3b04a20184390824d0e323a7408b82e501f20ef43d580e1016509469b1863c81bf0a1c187819d1642092c07184db006226fc06f8b3b19d613e4594424d850e06741878ae70ba6030454f8a0123722c5c3a78b3c81c7017c01d800b02fe059c4df40df8c4e0c3c0ce8b210a361ef441f8b3d0f3a2a7a018c24d07c62c840ad819d061e2a7c0e8827500622c2c483851b0f7e1ea406f80e31676221c85884e104a24e6457b425184ea0f8c0ce8003166611c41e7840d165a16bc7e540e3861e067428d87bd107e189c88640df861e0674590815b0062241c28d87bf0f522a7c376808d161604f40e88275049a038c027805311b61e1402f84c121624e4c40b8567157d00c60e8824d01c60f8c590830f043a067400182dd27122cd4128851b0f7e202412e805f0062030c06f8b3316764674262847107fe0ec42e08501165909760b3809280630c3c10e8b2106f20674128851b0f864e2459a813f03ea1bb4517824d01c6013c46c88db00621e12128ca9f049a038c590819d0dda0c3c10e815b0a5a037c46f8a4308222cf42d6834d22ae120459684711665037e54f819d16421bb418780c301be2ccc2388b2d0b5e3c443138b3c849b2c840ce830f043a2ca45ec8b3b0c4e2cf4123ca9f0b5a0d34a2d86b90f89038e590830f02b6002c29680e30e72)) (q (ReplayFast.packedGroup 6 0x8ec79f818b1cb901061408025008233a4451862300ce01044518ce90c3e0a042ef80bb0bca00149f193f708760782020c2810bbe178c012800507c6000c12580551146184c020861b14be188c2ab90d9136a019a020c6110496000c6f690a32816310c74c80031aa60034023838125a6157c71781651e7639740db81c0804b00e401283c50616178c0e5909e804b001401e8a4f16f60a1c020803d0072001484f83fd023e029c01280a50822028a052c03901e222349f340a3800a022401e804107d20ff407f8a0303c10176002800b07c609d40018fc31e623f942af934f0769010601e800509da13dc020805d05120a4c1438cb703c50176125803b000a002c0208163149e00f41fe870309ee022402e8287037e030c07287390f8207ac0cd405d8082001401e8a4f07fa1c0c27684f700ba0a1c5cf8be1196e2f6a02ec041000a002c125803b02c600f427684f709b6022406180e50e6e1ce442a87c1288e0a1c5d28bab0c6a4222020c03d000a293c1fe870309ee13e40448225140a030c50a82af050e27aa01ec24b011200140bf82870082002c02f803b02ce06bc1128007007a10041df847107d201268888a048083092c0248ce900ba18ac143817f0006114c02092b280bb012467480052766228c21783ba809300e485c909f0856012410b807727663b1a024c00508020efc143824b02fe02240ef838b00920f049fb919d22221b6a024c38b03be000c208805d02fa30ec37280071dfe08c2020c00700ba30ea01ec00508e60fe42298703023d001601e947f007a000400280410016017c1f983f71b4e3f02020c287007a000402082c9049a5304032930902861042020c287007a000400282d7004619440168ce90602064c130919513920a848a3868a807f0104032403d80020a1c0118651000a00f40248579007e064c01c824b217205fc8ca81af03be138c02f4049800a0a1c000803d004619440018039049642e40bf803f032601248ca8a4f097601ac02e83c1078a0f348ce83dd014a262a035c00b0406017a02ec1df082216b40be403f800a0a1c00094e1007b008c328800300ba12d401e800d19d200fc0bf862d284a09a40288fe4807b12d401186510af233a4035817f284a1964508821e8003000416b909f000200f4038c2d7005900f60d0811b057a12bc143800500461944001803d08b214b44f1403d850e093400084af057a0a040028003007a085418c8eb304aa05a409c40578552028c12b880e80030004126403786ce00b2002c287000a2e441a68bc7068a010a002cb9102f6008c32880d70516146c3de8781000a06848ce824304d90016011865101ae04840d0811b233a090c00291450516048401b817b01da2e445e08b770a76511a002ca6d1722008c32880d700de00140d0919d048605eca23834b01e61ef2002c121023606840028089233a000c0e384d708b100d67368fc28003008c3288001006a0a1c06b4035806a09d40738057095e02c202bc287006a039c05481c3006a039c14380a91772010a000c287006a056c13a800b00ae00b467480e7015201c4066800080e3002c001819d00e1039e01c811880af0a1c01a823700ae18b4073811980f20092073c003001601c405481c280e300347da83f500e1015e02b823700160a1c01a815b04ea007407383c1000242e40924001801a3ca473d8a6d0122000202bd44f006b0a1c011865109fe09d426d938900ae05041e8800b02ea0464006803507ea03fc7d3417587f601b208cc023000605d42bc8fe5023233ac0e74175835e01640d2834d02e9050602b80230ca213fc9c48275078200d40a089b50c5a01420a0c2750046194427f938900ae0f0401a84af033900d601186510006003405885790962077c01a8fb480af008c328801d00ae0fec036824b122e29b2038cfa7096203fc01a4051a816343c284402f87464b2a011c1411b4e0504a3f81410046096c001802f215a064c6cf80130342255c038843c805f01440e88141004600bc14081ab0036475414641ab83561194001825e839f07242d681a6805f01440e8802304b6000c0178e7880a305049758050833f0d6401640518282369c0a080230dee096c001947f05ae367c00b819f0a6e268c83380511cf20c74586856f26f5067e0a082d7005a51fc12d8003029204e20a0c023086e008c2158140833b000c64d414184b6000c0a48e58826f18ac01640b180063964023800d1d36302c1fa8f33259606ac3b9845b08ca15a495e8fe880bb000c130940304d201260e78d46805f46740a080488047096c01781d100ba02c409b824d0046074c0bf40238006068408d83e7078212bc0388022826f017412d802f026e067c01e81d1000605dc12e836306c2095418c8253078200b46748139023605a622c819d21f504e66728139057e05a212ec02f00ba04dc0cf803d21b205dc12190bd042a0dac8808bab02a62a1c5f78dcb1711085684f80c706d905de12681d0807b0744096817705aa00f41b68b730499067e01781d1049a017451d817f0dbe00bc0e8813704b62d448a390a100060b540c9836d0236068412991190a5104de09b84af033d04de09b80b100ba00bc12d817f02620ddc0e9cb512805067e09b811b005e074412d8003034246741e0845908ca067426f807e826f017406cc4871142046a058c02f1756) (q (ReplayFast.packedGroup 6 0x7440018237003d00ae001876720d208dc0e8801f8552333c41693b31e86228c0f7811f061628b200cc003001a011c0658e968003000427c8045003e08bc31381d10082009413a862d095e08e400b8035003200ac1b6844b023a09fc65682550a5a084c40782bb0996028201ac02d068a0d44530401f800201146f681c3005500062538039008a0744012801f0002092c001803503ba11c4171836f241e037201cc04509f20744012824b006a4cdc01c890f120d00ae00c81d1004a00ac73d404589ee01cc02a818906f60a1c27684f907ca01d44d882e915fa024409f82c3050e01cc174809102ae005400183e3272a030c23892b3008a2be203ac4ed050e015403984f907ca0cfc03a80150006091404a808f018203240d382df08e24acc10882410b5e39c474b833508721ed40e24095844a28040d7408f848a0cfc04786b90ba6034409f81ba811f09140c4833f04f603bc3c4813b16be1ecc17582990625015603a807300aa13b45c584f902be2e2437482f904322e0c4ef862d005a044c181926680eb01cc02a84ed000613e432483e5050e136c5828beb03922fdc50b813f00ea072458280c1021e07942e9878317aa024406f8003011e00b41cd8b6705fa3a6473d8243010a03bc50d81ad0075023e1a883031cf501d609f809106b200b40b7916d0e9901ce02a801500062a24039864914ad01ce00a820f050e28dc06081b50ba613b453f805515124714122878b101213e427b898d150e035409f920701de123c0c281910b7a2a0202dc5d306fe1b9433981e72389015602a8015041e0a1c51b80c1036a174c2d686e509da29fc00184f909ee263454380d50f0629cc02d867314ae037c23882e314fa100c8bb911a80b718d42e9837f0795015602a84f907c9015627c80730d1e016c0ea828700aa055c0d384ed037600540d7813f00ea06cc0ff820680eb055c23881bf11ce057c1ac876080e7015427b815309da06ec31a86e3002a136c0168073035e081409f830324c901ce0ad81cc80b701540d3828702ae030404884f702a60d5c001824702be037c74b83591d1600b418181cc80ab0154276805b050e0ba41ab82890c6a174c1bf85ad0dca13e4112807304da091417c8865108a210440481b9240e19c4247920f038901ce3c0884310c9016e2d683570d1e13b404880bf09f20054001805b00e639946e48e8b1d7e4b4c6d38ea280e70e541438003079a0f6c06f922b078a110c1ba88ed059211340ac405b8006011c74b8f3f1f6a003407f92d31fe101562d686e509ee0a1c00a8b0305260f648b84051a19a1a040fb88f2807300542968035802a007c0e880050006031c1718471006a4bac8f780a511660e9c07e90bd1d3207bc30f8c8e806b031c0ee8f1f01d20d7c85e81ef0c3e109a00fc039002a031c00381d10002000c00f81d5006a02547458dc9191e14b40b280a51cad00d6000801503aa0fa40e8827500062e5c5bf8bd5163a3c44005809d006900e600a81d109ee001201acf31006a3f9200ac039002a509400a8039050e02a400a8039044e00040408cc90d8e076c0018201032e0664178825913663a6200ac36506b600541438d6a802b0d941ad8397007200046cf801500a213dc27c926121e201544d9806680a333a401680010006008c328862f11fa031c99d887308b2016c003403980a20f8c01186510496089c01c909f29020d9436386c500e6029c1f38c19034213fc0aa889080e70f8c21e405180a200e4790909f290220e4364807503f5014612582270002427c1b2801d014e3064853819502510006028800103e501468cf8083000607445bd811f004a0b8a022c5af1cca0ff42068ea88067020c171401f83a200140f184f709da0a4c65b8288803300640e8800509f200ca00cc1d1000a0f8c26d8051001601cc048808f012e13dc27681a703c60c5c1498289027e041400f8045003102760e883ff000901ce0e8800509ee13b453083d9196e29fa028c15b03a20104017802b00e600b41b6805105ea0bfc3408091149234fc119407383a200bc31382c900ae10ea028ca5b071900ce1128091131900ae012800507c609d4001800d008e00cc01580731e7e032c11d805119d101ce0238025001a00cc015800507c609d4039809d1cda08ec1258fa2813b01cc012800d008e00cc133802f0c4e00147998f1b04fe02740ad816500a208bc21d838121d642ba04ec43f0aba011c1f188cb1d560ff479c81710cb20cf2039c00d0aba00940238033005600141f1827519d2014411d807310e20fe479a4073801a19642578f3880a300940068047006600bc313815b02ca02ec21d4033800a0f8c13a80031d2e39742ae92cb04a20e8c32c8e8d07fe3a42017c02504ea000c0288ce900660ddc4a4800d00e63a5c72e802f1d1901ce051805106ee2524006803319d200b40028275019616b403982ff0602062c27e809c8197000c51340a380a20ddc4a4800d006600b401280050146032c0d280cd0122068a066c00507c609d40018e971cba16c471240cb801a009400283e304ea0bfc18081af0b0213f4417810120fa4b2c72e40a3822a0bfc18081af09fa03da028c00527c60b5c051862b00a1028e16b8005001a4f8c31580a3191e02ee0528380816300ac11d40a58552032c12b80ea8147011c012800507c609d4001846902ca) (ReplayFast.packedGroup 6 0x4bac0bf405d9cfa3f040588f2a80af001c31381d106d60b54164805702fe01743b3806587160124267405d82fe024c11289a1005301244c64007800e13dc003800103a201c415e84db06de0ddc0cc832f0a4a13e48348029016e18c456e830d056a2b02014c2bd0189001e03882bd06ee074467491470802019c1258d9f002e00a405e8065208e001c8a382bd120d001e6748093000e11c40d78225077e268402e85ad175a2bdc50440bd987e031c163906680cf01c415e8ce908020ddc8a381d10a4a019c14088fc80cf0af40e8832f25d64674068809300ce022401280bc81a326d4a03887e80cf019c065c0931341030e2388add0196030c56a4093812600ea066c01b0a160832065c30d055e2b02064c27905c1031e31390ad267d02fe000801a80d7002c1fb806a817b08940d78cf5133502e6042899c81570fa4055820c81531ba42e9945c814b18d409f823e812b030437283430e860d0c060837f0dca02544358698812b1d6c0fa815d05b102461438094810f0a1c0254049810e000404880030352092c024828700b62d141e0947f022202ec1968265187501260438001049605fc04881d1007a2d1400383b9010e0004125817f0122074401e8b45035e001c10c840108e20efc02440a1850e00d2043c0910432001401a80a122d61cd43c080c10e66021c011801b00060294197836706ba369ca3f826b005a35ac033814906060bdc73c812f01162d02052c0a107f6006c05086f300061ab400d86f3000619ec05c84d70291028601181e5000a00d40608091043245ac05287330e76021c42580a128e6068408d9115021e0d5c04881a903fe1d640d940a5800a00d40bd812122e1028606080e102bd02560e8805b80b643bc025883122e9016e02581af1342025402d898c812b0894001934111aa00b4324818280b7000c01a80950c92277a025c04b014a268401a81af0ba608940608a17142a1b942d680a92712274c31b805b13be037c4a080a0815306bc50b85ad0ba608940608003141a18d402d89df01be02a405e8941131902f604891728153285c2d686e5044a0d6c05040a5806a012c0d785d3044a030437b89a1000219ac3188a170dca16b402d89df11a602868db898c809713f402580a90419012e02580a101522b7a050c0a9014a028451540a5825a0762050cadd061a037c01a822b231a2b3c05093e3005a022c55682f708910286186821915ba000c26d817f113e4f8c1dc810d005a39343ae404b806a08d407a804b01522ada025c04b014202945568b6527e2016a052c0a51b364f8c01640a58002091402d9147013a18dc54340a1a7c607a2025c1c917d62d9c5c58adf018205148e280010f1e451c0258a88811708ac0458778813b424c8d89162812702f402f4035813a2bc404982e902ae2a4c050832f06b60d7451b8b05043202444718483006a2bfc57d911515f10286052809d15e2024c06f8a9305d2000c0508a3701223a5c1a88357005a18b458240a595260274578809302ae000c2d686491609028604e8af10126037c8bc40939526024c05289b1106208ac03d80a10153000417d407b829601ec0bc40a1814a2bbc04989b10142055c5798b030af2467c3498109106200b457582f70536019c1ed82b31f0d028632880a0814b024c0528015228e26c2052c0931362029401184fd160502960528aef0ca22c141748157146e41c41a080910b5a4f8c08b8af2814b08ac86f91230d8e35fc1cc4093814a2c1454980a501522c0c0ab82e902b62bbc0498af30af205442088303146e00b419f83670019024e05280a91606467c51b80bf06ce00b41818113012502fe02280a501522c0c00186f3073207e4a3a80bb05fa432c57540bb80be002c059c24b010902a63138b04814b2bbc549834102ae1b94339815b06f6029432886f7004609240228b0d0cd62bf457586310752219c43087a90372174457d80a9146e520c0168135238102a61748341006a11c457c40a585d208745778a930682055c2d686e50ce62c0c0528a37012200d42418af915f611c457984e301460ea2052c68f16062bbc549834102ae16b4001815b002a02941b290111f6a376c17e938915d50296581802d014a0c0ca0e805e814b34cc83840a390d2211c43388550af217ba050c4fd004502761c481d0812f044c181809681370d94016409986ce43340fc80030205025e02f84b30075023e40784190899022e2598eae810b05ac0c0407d8aba232a03ac30315b901ce10683e920d2142a02ac3fd0291011e16d802c803700140e84009808204c402082870456117c1cc86c907c6002400d812280131a4ca0383e30456394422f823702f2051c45782fb077e04ec4c08779057a136c1cc86c90d8a1b8434982d300fa12bc25393e1169601540049041130222c4045804680ab137c0c393f1199a0e0c32d40478fda0264093824f04ca3d446f783af1db1010611583990d921b141f182fb0d260a1c12581790ef2010402390f126f5011e86c8981005a0f8c237811b010a1114195923d027101061f181a0807304c401640358dca16ac29180b2803f13dc00f402b954e266a00fc00107fe0ff4015800b14560fa40e889a104ea007c00084db09da2aac1868add041a1a3c5568ad7158207ac082881701361efc24b9208803f007c0168113007642bc97991d0803f)))) (q (q (ReplayFast.packedGroup 6 0xc6c18e851f01ea01fc28b8c9e8023056c005c0870001002600080a10012002c008801a803f30ec049401b8086000400181cf026e0a4c00d828b00b6007c1d59389045a0bf40238092803f009402f401b8002069c001857920aa138c26e82251eda0a22008c0010016002405081370022010c000801b00b6008404d801f004e043c0af80ad06820cb2013c00102b6008406886c70dc2026c10e80c10ba61e0c013844f17aa041c0184027843a473c02380848043087402481b5151202cc8e7401b8002016c024801a803f0184000401b8002017c00f80e3006e2a1c17e801b1499007e02f800300e2007c01082fd004a075401381b10b5a2d9a013c00101a21b1c069871f05e24d1403e8027153900960238c3a8043000402f800302a62fdc2d68c3b202201f41a081bd1711007e0008a89036a2a1c86282fd14ae023452640118002002c00480a1003e0004024801105f626340d7822701c6285c05680db07d9004600080230092004427180e30039007e000800b0142002400080230006007c17d8007035e27dc0718a170af216b482a401f8002017c011801905fa038c04d801d17fa06c400dc0830e3d002600080a10016011401186510036007c05e801d0012067c07e8003034e073c17c857918bd007e00080450046194400a84ff000e4e240118003051608b40d382fd0af23f9402181ce8037000400580450046194400a80a10092006400380bd003a2a24004819f18c206d200cc049004600465368bfd0369002e00080a1026e0044186813700022b7446088c300b60874060815b041a174c1bf80190352038c56f801b14ea2ab40058053009e007c1378ab6803f18dc10686e9043a19cc173838507961ccc0c7818d0b564b8c072401b80020344363809b018208342e980570e3e018c9a2807d117a02240538d57159d0066000820d15ba1ba402d821d0182174c00c8037005a014455686cb156e04f40578385062203ba00cc0011456083456e86e900b60874060815b0ba60dfc56f918d159e006400d8a75155a04f431b8387156e092c06f89168037000410686e92712023456b80a5156d00660008adf14560834374821d0182174c00180b5033e1b2c55b8673013a02541c28243193e023c556401180020284008830d0002028400080c1017a08342e98ac915ba2b7c00481e5285609f404d80b5033e210451590df156e1ec404f8aad2416032404e4011861a00364d08ac9043a0164186820d0ba603043ee8adc800f00a41124001800e0bec0004007800213e400380bf0032136c11480030002004400d806f001a03349b4912321be461406e80ec80370364000400d8032469c351800c8033006408480008033000427c8043000e00040bb80e7003200e486c9117017e136c10d8961019900660008007002202fc07090df016202d4a05800d83da0032008c0bf1591001e27d80018452000400f8021264e004400d83e3000e00bc01280190016017c125803b010a00fa00cc0c7020600ac2d68353003100be00080eb2492092c0f8401b803603ac055401180024c9c00f80210452189c924824b006a0f8c0038011005e002c02f803b012600fe02e8224805f092c92481dd005d0046313800100420044005805f0126266c04c8349134d00463138001002204cc4878a9d009900d600d803500be002c03580b8806b006c61f8627045209dc0089047121e00d401f8a9d0d46500a015c02b08220124080402b820a27c200fc0010056000c003924900ca01b400f4065817e12cc56f81dd009b28ac01ec3c3134100ae0158001017e136c039402b89ee02fc00082290056004432182f105da189c104814f094e184c0618669241e07bc07f86148057002c1868a531591004601580c505e5000608683e30452000c01e8007009a0004012824b0126004402181dd0da1013601e804d0496032a026c003021a001c02b803d0106092c11484a7016e03fc1fe80f100ce019403690a700f20134085406594560f0448b403d826e000c0868229000e015c08880250106035c034803d00ca085c07b807681af08a401280d7005d044609b905e821b04dc00d905f015503b607681a081333ed42148fa71cce2a0a019c87504410046005800d006639ec0088fb4806b0b1c01a4005800a00d2020c2bd008100be0178034804b009401a405b84ea016a025c275009501ee15e807a805b02640164073857a01ca028c051005904269e6802c80c7018c0164105857a105a081c2bd0415040615e823281ff228c01a40fd84ea042207bcec7006903d615e8aae81e70af453740f195ca00d2076d19d006903ae15e906881d309d44b240e1825600b206ec2bd2611036e336802c81af49ac01640d584ea036a069c2a900590346a40802c818f0af41c640c5857a4e3a061c2bd262d02f6418802c816f189401640b1854e00b2041c2d1005901f6167802c80cf09fc01a4057846e00b201ec623005900ce005800d1f6a399c7d3842900f9001e003803d0002015c2598ce90066019c208801e80cf0744313898101a62a5411190df22464c248b44033800213e400f8083061a189c7dc8acf006602240614057807a001c1b593e3003d00f6003862700ae00f4033906908220e340248232807b015c67481d10016019c125805f04ea0f8c01d8093044a268401e805d809201748ad816080cf) (ReplayFast.packedGroup 5 0x44000800b035e00340248007008a000c00780010012003402281af0b6606d40a993270026006612582f50125004e00086f708ba02041248b0d1b3e05cc00990b4802f0004006804500360022005c001001a16b43478007008a000c005800f8496007a003c001000e0034024800f002e0064010919f036900860249147029900660008017001e00648cf810e802f0004007800d0092001c0118021004a009c8cf874f002d009e5e384dd15122bd45f540258002001c010822b001e003402480230012017c17b8025233e1d3c03d8a4c804b00045448b67025a0b12010c001001e003401180050032467c5e38bfd142d003e00382fb000e003401186510012003c0d781d708ed003e00080190d1e003401186510012003c5f49389004209bc65d4021801a00142e980c10046233c00e400f801a1a3c007801c80330034024800500322632007c009001a008c002857901521adc84740078002003400a800500920064003800f15121d3c0da80010092005400bc023000a29b452b80fb28e5003e000800d002a01240da80010012003401186e306a6012400a84db000a16b453680a301521adc1d4400d861a000400b80090142016c007800d15ba006e18180ba801b000400780170142016c006800909b6000456e8adf012e467c51540178002003400d80170d262b7a00dc001001e0e5462b801b002e003c02f800100122b7417b808b1559006e0008017072a003c050800d09660004060820d0ba60dfc56e8adf159250ac8cf835d108228ac365809f047a04ec0bc40178002005c007c00d0c4e2b7a006c001001a006c007868f00120284025815b004200940008009001e006c006868f0142012c010807500bd008600484b3078628ac92481dc801b0004050801b001e002400680411591006e000800f00360204515868f00120284025824b0785006e0008009001e02045158355264e006ca018ac880370004004800f010228ac19884b30079003e00080090036003c34780a10096056c01084db004b4dcc9c4831501750086000820d0142174c1bf801b0d1e012c004800f072e2b740108097271228ac4698d9a8043000456e8ad7012e033c515867311a62ada00dc01b05f60004007801b15920284278820d01f22b7200dc001001e005e00680a0801f003c27e800100120e5c0078909264e0e5400180170cd6100422e8d9f0fde028406a801301d200ca00bc4f7001f00040049327072e003c8568c3f161a19ac6cf824b112619040098017161e147c09c8ac8801f00040049327072e0e54347800309662b249248d9f0026005c00d800f00aa04e200dc4b3208e4e24253861d0186)) (q (ReplayFast.packedGroup 3 0x1c006802300120d4c2d68010800b000400680090966008c32880050006004c0e48017002a089411586930e9e03f403d898101e608b417c800d02da002200ac001001a005400184db0046002404b820e802f000400680230006002418182f7044a08ac3a7807b0459004e006802300121a3c1a985ad000e00460fe85790039001e000800d0046000c004830305ee0894045822c80070004001800d000e003e02280090036002e0488000800700040068007008a0024050805b0032000400680490006002c5fb919f150d002e0008007000600340228b0d0c4e2d9a001c68f000e002c0018011002e06ba001c68f000e) (q (ReplayFast.packedGroup 1 0x108c0018009044a0bd4000800d000a01140018293161a08b2002c003034e000c0068023000e001400b805f00220bec112401189c60a2a003c0030392) (ReplayFast.packedGroup 0 0x20034002800f000200340028045000602ec0054003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31627 : (runProg 6 (evenMask 217) (s31627,get4 s31627 0) p31627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h48 h82 h84 h86 h88 h104 h106 h110 h112 h122
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,(R Z7709 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z5027,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5954 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u88 Z2900 88),(R (R Z6818 u68 68) u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3992,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R (R Z5183 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2072 104),(R Z6108 u83 83),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z3154 127),(R Z6974 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4580,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,(R (R Z5503 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2295,(R Z6436 u110 110),Z2295,Z2295⟩,⟨Z3319,(R Z7133 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4908,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5683 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2672 u20 20),Z6622,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3528,(R Z7567 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7739,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R Z5075 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,(R (R Z5984 u68 68) u92 92),Z1912,Z1912⟩,⟨(R u122 (R u106 Z2997 106) 122),(R Z6837 u68 68),(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩⟩,⟨⟨Z273,(R Z4128 u86 86),Z273,Z273⟩,⟨Z1256,(R Z5337 u86 86),Z1256,Z1256⟩,⟨(R u106 Z2115 106),Z6147,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u122 Z3210 122),(R Z6998 u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4735 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1482,(R (R Z5538 u48 48) u112 112),Z1482,Z1482⟩,⟨Z2358,(R Z6476 u92 92),Z2358,Z2358⟩,⟨Z3355,(R Z7302 u83 83),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5730,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6682,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,(R Z7619 u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7794 u116 116),Z88⟩,⟨(R Z941 u20 20),Z5106,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1944,(R (R Z6019 u68 68) u116 116),Z1944,Z1944⟩,⟨(R u127 Z3050 127),(R (R Z6879 u68 68) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4297 u48 48) u86 86) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1294,Z1294⟩,⟨Z2204,(R (R Z6246 u83 83) u92 92),Z2204,Z2204⟩,⟨(R u63 Z3244 63),(R (R Z7056 u83 83) u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4789 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1509,Z5588,Z1509,Z1509⟩,⟨(R u49 Z2511 49),Z6526,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,(R (R Z7358 u83 83) u110 110),Z3413,Z3413⟩⟩,⟨⟨Z694,Z4976,Z694,Z694⟩,⟨Z1770,(R (R Z5779 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2793,(R Z6722 u68 68),Z2793,Z2793⟩,⟨Z3617,(R (R Z7649 u92 92) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3873,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1075 u81 81),(R (R Z5144 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2001 u40 40),Z6068,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3095 u58 58),(R (R Z6928 u83 83) u110 110),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z364,Z4424,Z364,Z364⟩,⟨Z1355,(R Z5415 u86 86),Z1355,Z1355⟩,⟨Z2252,Z6312,Z2252,Z2252⟩,⟨Z3264,(R Z7108 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z573,Z4859,Z573,Z573⟩,⟨Z1533,(R (R Z5643 u48 48) u112 112),Z1533,Z1533⟩,⟨(R u49 Z2547 49),Z6564,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,(R Z7432 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z726 15),Z5000,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R (R Z5833 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R (R (R Z6775 u68 68) u83 83) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3661,(R (R (R Z7682 u92 92) u110 110) u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R Z7720 u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z751 79),Z5035,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,(R Z5959 u68 68),Z1892,Z1892⟩,⟨(R u49 Z2929 49),(R (R Z6823 u68 68) u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z247,Z4020,Z247,Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5189 u48 48) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6121 u92 92),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u127 Z3165 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4636 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1418 u20 20),Z5511,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2313,(R Z6450 u92 92),Z2313,Z2313⟩,⟨Z3324,Z7143,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),Z4913,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R (R Z5703 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6656,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z7576 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3769,Z7746,Z35⟩,⟨(R u79 Z789 79),(R Z5079 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1922,(R Z5991 u68 68),Z1922,Z1922⟩,⟨(R u122 Z3004 122),(R (R Z6845 u68 68) u116 116),(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨Z284,Z4152,Z284,Z284⟩,⟨Z1264,(R Z5343 u86 86),Z1264,Z1264⟩,⟨(R u106 Z2166 106),Z6152,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3218,Z7007,Z3218,Z3218⟩⟩,⟨⟨(R u106 Z492 106),Z4739,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1496,(R (R Z5547 u48 48) u112 112),Z1496,Z1496⟩,⟨(R Z2372 u48 48),(R Z6486 u92 92),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3373,(R (R Z7332 u83 83) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z671,Z4952,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5747 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,(R Z6695 u110 110),Z2764,Z2764⟩,⟨Z3575,(R Z7634 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R (R Z7812 u110 110) u116 116),(R u65 Z127 65)⟩,⟨Z1032,Z5116,Z1032,Z1032⟩,⟨(R u104 Z1954 104),Z6031,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z3061 127),(R Z6889 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4320,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u82 Z1319 82),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2223,(R Z6256 u83 83),Z2223,Z2223⟩,⟨(R u127 Z3250 127),(R Z7063 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4815,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1513,(R (R Z5604 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u49 Z2521 49),Z6539,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3432,(R (R Z7395 u83 83) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z702,Z4980,Z702,Z702⟩,⟨Z1788,Z5786,Z1788,Z1788⟩,⟨(R (R Z2804 u86 86) u114 114),(R Z6729 u68 68),(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩,⟨Z3632,(R (R Z7657 u92 92) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3877,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1096,Z5148,Z1096,Z1096⟩,⟨(R u104 Z2007 104),Z6080,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 Z3109 122),(R Z6934 u92 92),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4460,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1383,Z5430,Z1383,Z1383⟩,⟨(R Z2266 u42 42),(R Z6340 u116 116),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3269 63),(R Z7113 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z581,(R (R Z4879 u48 48) u112 112),Z581,Z581⟩,⟨Z1542,Z5650,Z1542,Z1542⟩,⟨(R u49 Z2607 49),(R Z6587 u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3467,(R Z7441 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),Z5004,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,(R (R Z5858 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2859,(R Z6783 u68 68),Z2859,Z2859⟩,⟨Z3668,Z7689,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7725,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z5049,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,(R (R Z5968 u68 68) u83 83),Z1897,Z1897⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z6827 u68 68) u92 92),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z261,(R (R Z4036 u48 48) u112 112),Z261,Z261⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5317 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2099,Z6128,Z2099,Z2099⟩,⟨Z3185,Z6987,Z3185,Z3185⟩⟩,⟨⟨Z470,(R (R Z4680 u48 48) u112 112),Z470,Z470⟩,⟨Z1465,Z5520,Z1465,Z1465⟩,⟨Z2341,(R Z6455 u92 92),Z2341,Z2341⟩,⟨Z3328,Z7165,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),Z4919,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),(R (R Z5713 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6664 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,(R Z7584 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R (R Z7763 u110 110) u116 116),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5087 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,(R Z5999 u68 68),Z1930,Z1930⟩,⟨Z3018,(R Z6851 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z295,(R Z4256 u86 86),Z295,Z295⟩,⟨Z1274,(R Z5352 u86 86),Z1274,Z1274⟩,⟨(R u106 Z2177 106),(R Z6159 u116 116),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3233 63),Z7014,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4748,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1501,Z5558,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6503,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,(R (R Z7341 u83 83) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z684,(R (R Z4962 u48 48) u112 112),Z684,Z684⟩,⟨(R Z1734 u42 42),Z5751,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2771,(R Z6704 u116 116),Z2771,Z2771⟩,⟨Z3589,(R (R Z7639 u92 92) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z148,Z3858,(R (R Z7843 u110 110) u116 116),Z148⟩,⟨Z1049,Z5126,Z1049,Z1049⟩,⟨(R u104 Z1962 104),Z6043,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3071,Z6893,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4356 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u122 (R u82 Z1323 82) 122),(R Z5388 u86 86),(R u122 (R u82 Z1323 82) 122),(R u122 (R u82 Z1323 82) 122)⟩,⟨Z2236,(R Z6272 u83 83),Z2236,Z2236⟩,⟨(R u127 Z3254 127),Z7071,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4834 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1517,(R (R Z5613 u48 48) u112 112),Z1517,Z1517⟩,⟨(R u113 Z2531 113),Z6551,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3439,(R Z7419 u110 110),Z3439,Z3439⟩⟩,⟨⟨Z709,Z4986,Z709,Z709⟩,⟨Z1799,(R (R Z5811 u48 48) u112 112),Z1799,Z1799⟩,⟨(R u63 Z2814 63),(R Z6738 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R (R Z7664 u92 92) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1100 u24 24),Z5156,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 Z2057 104),(R Z6087 u110 110),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3127 63),Z6944,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,Z4492,Z406,Z406⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5460 u48 48) u112 112),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u106 Z2272 106),Z6406,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3292 127),Z7118,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z589,(R (R Z4899 u48 48) u112 112),Z589,Z589⟩,⟨Z1549,(R (R Z5659 u48 48) u112 112),Z1549,Z1549⟩,⟨(R u113 Z2634 113),Z6607,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3503,(R Z7450 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z738 15),Z5011,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1832,(R (R Z5865 u48 48) u112 112),Z1832,Z1832⟩,⟨(R Z2881 u24 24),(R (R Z6790 u68 68) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3680,Z7695,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7733,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z5054,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1905,(R Z5980 u68 68),Z1905,Z1905⟩,⟨(R u113 Z2958 113),(R Z6833 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z269,Z4084,Z269,Z269⟩,⟨Z1235,(R Z5329 u86 86),Z1235,Z1235⟩,⟨(R Z2108 u42 42),Z6135,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3200 u58 58),Z6992,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4716 u48 48) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1478,Z5531,Z1478,Z1478⟩,⟨(R Z2345 u110 110),(R Z6464 u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3341,(R (R Z7295 u83 83) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z647 79),(R Z4940 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1655 u92 92),Z5722,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2733 113),(R Z6675 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3559,(R Z7594 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3813,(R Z7788 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u114 114),Z5101,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u114 114)⟩,⟨Z1934,(R Z6011 u68 68),Z1934,Z1934⟩,⟨(R u63 Z3030 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4268 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1286 u81 81),(R Z5361 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2189,(R Z6234 u83 83),Z2189,Z2189⟩,⟨(R u63 Z3238 63),Z7029,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z506,Z4758,Z506,Z506⟩,⟨Z1505,(R (R Z5581 u48 48) u112 112),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6520 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3395,(R Z7348 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z690,Z4969,Z690,Z690⟩,⟨(R u106 Z1749 106),Z5759,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2777,(R Z6718 u68 68),Z2777,Z2777⟩,⟨Z3613,(R Z7644 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,⟨(R (R Z1070 u81 81) u86 86),Z5136,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1975 u110 110),Z6060,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3091,(R Z6917 u83 83),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4405 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u122 Z1333 122),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨Z2241,(R Z6288 u83 83),Z2241,Z2241⟩,⟨(R u127 Z3258 127),(R Z7078 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z562,(R (R Z4855 u48 48) u112 112),Z562,Z562⟩,⟨Z1527,Z5623,Z1527,Z1527⟩,⟨(R u113 Z2537 113),(R Z6558 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R Z7428 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R Z720 u110 110),Z4990,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1812,Z5816,Z1812,Z1812⟩,⟨(R u127 Z2837 127),(R Z6746 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,(R Z7676 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,Z5164,Z1142,Z1142⟩,⟨(R u104 Z2063 104),(R Z6092 u116 116),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3140 63),Z6969,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4560,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R (R Z5477 u48 48) u112 112),Z1400,Z1400⟩,⟨(R u106 Z2283 106),Z6412,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u127 Z3299 127),(R Z7125 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4903,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5670,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2664,(R Z6615 u110 110),Z2664,Z2664⟩,⟨Z3519,(R Z7475 u110 110),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z743 79),Z5019,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1845 104),Z5872,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6808 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3697,(R Z7702 u116 116),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,Z7710,(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z5028,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5955 u68 68),Z1871,Z1871⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6819 u68 68) u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),Z4000,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1165 88),Z5185,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2075 104),Z6112,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3162 127),(R Z6976 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4608 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R Z5504 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2300,(R Z6438 u116 116),Z2300,Z2300⟩,⟨Z3320,(R Z7134 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4910,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5694 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2673 u20 20),Z6624,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3531,(R Z7568 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7743,(R u65 Z30 65)⟩,⟨(R u79 Z785 79),(R Z5076 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1918,(R Z5986 u68 68),Z1918,Z1918⟩,⟨(R u122 Z2998 122),(R Z6839 u68 68),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z275,Z4132,Z275,Z275⟩,⟨Z1259,(R Z5339 u86 86),Z1259,Z1259⟩,⟨Z2135,Z6148,Z2135,Z2135⟩,⟨Z3212,Z6999,Z3212,Z3212⟩⟩,⟨⟨Z488,Z4736,Z488,Z488⟩,⟨Z1491,Z5539,Z1491,Z1491⟩,⟨Z2368,(R (R Z6478 u92 92) u110 110),Z2368,Z2368⟩,⟨Z3357,(R (R Z7303 u83 83) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),(R Z4949 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5731,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6684,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3569,(R Z7623 u110 110),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R Z7805 u116 116),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z5111 u48 48) u112 112),Z1023,Z1023⟩,⟨(R Z1947 u40 40),(R (R Z6020 u68 68) u116 116),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z3051 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4299 u48 48) u86 86) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1300,(R Z5371 u86 86),Z1300,Z1300⟩,⟨Z2212,(R (R Z6248 u83 83) u92 92),Z2212,Z2212⟩,⟨(R u63 Z3247 63),(R Z7057 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1510,Z5598,Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z6527,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R Z7390 u83 83),Z3417,Z3417⟩⟩,⟨⟨Z695,Z4977,Z695,Z695⟩,⟨Z1783,(R (R Z5783 u48 48) u112 112),Z1783,Z1783⟩,⟨(R Z2800 u114 114),(R Z6726 u68 68),(R Z2800 u114 114),(R Z2800 u114 114)⟩,⟨Z3618,(R Z7650 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3874,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1084,Z5145,Z1084,Z1084⟩,⟨(R Z2002 u40 40),Z6071,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3096,(R (R Z6929 u83 83) u116 116),Z3096,Z3096⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4432,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,(R Z5417 u86 86),Z1356,Z1356⟩,⟨Z2262,Z6330,Z2262,Z2262⟩,⟨(R u63 Z3265 63),(R Z7109 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z576,(R (R Z4864 u48 48) u112 112),Z576,Z576⟩,⟨Z1536,(R (R Z5647 u48 48) u112 112),Z1536,Z1536⟩,⟨Z2594,Z6572,Z2594,Z2594⟩,⟨Z3463,Z7434,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z727 15),Z5001,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,(R (R Z5834 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u127 Z2850 127),(R Z6780 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3663,(R (R Z7683 u92 92) u110 110),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3722,Z7721,(R u1 Z8 1)⟩,⟨(R u79 Z752 79),Z5042,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,(R Z5960 u68 68),Z1893,Z1893⟩,⟨(R u49 Z2932 49),(R (R Z6824 u68 68) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z4028,Z249,Z249⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5190,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6122 u92 92),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z3166 127),(R Z6980 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,Z4640,Z455,Z455⟩,⟨Z1447,(R (R Z5517 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2318,(R Z6452 u92 92),Z2318,Z2318⟩,⟨Z3325,Z7147,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),Z4916,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),(R (R Z5704 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2713 49),(R Z6659 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3539,Z7578,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R Z7759 u110 110),(R u1 Z36 1)⟩,⟨(R u79 Z790 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1923,(R Z5992 u68 68),Z1923,Z1923⟩,⟨(R u122 (R u106 Z3007 106) 122),(R Z6846 u68 68),(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩⟩,⟨⟨Z288,Z4160,Z288,Z288⟩,⟨Z1265,(R Z5346 u86 86),Z1265,Z1265⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z6155 u110 110),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨(R u122 Z3221 122),Z7011,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z497,Z4740,Z497,Z497⟩,⟨Z1497,Z5550,Z1497,Z1497⟩,⟨(R Z2373 u42 42),(R Z6487 u92 92),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3375,(R (R Z7333 u83 83) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z676,Z4953,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5748 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2767,(R Z6696 u110 110),Z2767,Z2767⟩,⟨Z3578,(R Z7635 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R Z7813 u110 110),(R u65 Z129 65)⟩,⟨Z1044,Z5118,Z1044,Z1044⟩,⟨Z1956,Z6032,Z1956,Z1956⟩,⟨(R u127 Z3062 127),Z6890,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4324,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1320,(R Z5380 u86 86),Z1320,Z1320⟩,⟨Z2224,(R Z6259 u83 83),Z2224,Z2224⟩,⟨(R u127 Z3251 127),(R (R Z7065 u83 83) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4822 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1514,Z5605,Z1514,Z1514⟩,⟨(R u49 Z2522 49),Z6540,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3434,(R Z7411 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z703,Z4981,Z703,Z703⟩,⟨Z1789,(R (R Z5792 u48 48) u112 112),Z1789,Z1789⟩,⟨(R (R Z2805 u86 86) u114 114),(R Z6733 u68 68),(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3633,(R Z7658 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5152,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u104 Z2009 104),Z6082,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6936,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4468,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5439 u48 48) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6342,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u63 Z3271 63),(R (R Z7114 u92 92) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z585,(R (R Z4890 u48 48) u112 112),Z585,Z585⟩,⟨Z1545,Z5652,Z1545,Z1545⟩,⟨(R u49 Z2609 49),(R Z6588 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3498,Z7444,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5008 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1826,(R (R Z5859 u48 48) u112 112),Z1826,Z1826⟩,⟨Z2860,(R Z6784 u68 68),Z2860,Z2860⟩,⟨Z3670,Z7692,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3730,(R (R Z7727 u110 110) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R (R Z5051 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,(R Z5970 u68 68),Z1899,Z1899⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6829 u68 68),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z262,Z4040,Z262,Z262⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2104 u42 42),Z6130,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3191,(R Z6988 u110 110),Z3191,Z3191⟩⟩,⟨⟨Z471,Z4684,Z471,Z471⟩,⟨Z1468,Z5521,Z1468,Z1468⟩,⟨(R Z2342 u110 110),(R Z6456 u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3331,(R (R Z7167 u110 110) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z643,Z4920,Z643,Z643⟩,⟨(R Z1631 u24 24),Z5715,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),Z6667,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R Z7585 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R Z7764 u110 110),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5089,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,(R Z6000 u68 68),Z1931,Z1931⟩,⟨(R u63 Z3019 63),(R (R Z6852 u68 68) u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4260 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1282 u81 81),(R Z5353 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u122 (R u106 Z2178 106) 122),(R Z6160 u116 116),(R u122 (R u106 Z2178 106) 122),(R u122 (R u106 Z2178 106) 122)⟩,⟨(R u63 Z3234 63),(R Z7024 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z502,Z4749,Z502,Z502⟩,⟨Z1502,(R (R Z5562 u48 48) u112 112),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6514,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,(R Z7343 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z686,Z4964,Z686,Z686⟩,⟨Z1735,Z5752,Z1735,Z1735⟩,⟨Z2773,(R Z6713 u68 68),Z2773,Z2773⟩,⟨Z3591,(R (R Z7640 u92 92) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z152,Z3859,(R Z7844 u110 110),Z152⟩,⟨Z1063,Z5127,Z1063,Z1063⟩,⟨(R u104 Z1963 104),Z6052,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3079,Z6896,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z341 79),Z4360,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u122 Z1324 122),(R Z5389 u86 86),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2237,(R Z6276 u83 83),Z2237,Z2237⟩,⟨(R u127 Z3255 127),Z7072,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4836,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1518,Z5615,Z1518,Z1518⟩,⟨(R u113 Z2532 113),Z6552,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3445,(R Z7423 u92 92),Z3445,Z3445⟩⟩,⟨⟨Z711,(R (R Z4987 u48 48) u112 112),Z711,Z711⟩,⟨Z1800,(R (R Z5812 u48 48) u112 112),Z1800,Z1800⟩,⟨(R u63 Z2815 63),(R Z6739 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R Z7665 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5161 u48 48) u112 112),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u104 Z2059 104),(R Z6088 u110 110),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z3128 63),(R Z6959 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4500 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R (R Z5469 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2276,Z6408,Z2276,Z2276⟩,⟨(R u127 Z3294 127),Z7119,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z590,(R (R Z4900 u48 48) u112 112),Z590,Z590⟩,⟨(R Z1550 u86 86),Z5661,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6610,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3505,Z7451,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z739 15),Z5012,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1833,(R (R Z5869 u48 48) u112 112),Z1833,Z1833⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6791 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3683,Z7697,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3742,Z7736,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z5055,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,(R (R Z5981 u68 68) u92 92),Z1906,Z1906⟩,⟨(R u122 Z2992 122),(R Z6834 u68 68),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z270,(R (R Z4105 u48 48) u112 112),Z270,Z270⟩,⟨Z1236,(R Z5330 u86 86),Z1236,Z1236⟩,⟨(R u106 Z2110 106),Z6136,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3201,Z6993,Z3201,Z3201⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4720 u48 48) u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1479,Z5532,Z1479,Z1479⟩,⟨Z2347,(R Z6472 u92 92),Z2347,Z2347⟩,⟨Z3351,(R Z7296 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z648 79),(R Z4941 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,Z5723,Z1659,Z1659⟩,⟨(R u113 Z2738 113),(R Z6676 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R Z7601 u110 110),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,Z7789,(R u65 Z68 65)⟩,⟨Z934,Z5103,Z934,Z934⟩,⟨Z1941,(R Z6012 u68 68),Z1941,Z1941⟩,⟨(R u63 Z3037 63),(R (R Z6875 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4276 u86 86),Z300,Z300⟩,⟨(R Z1287 u81 81),(R Z5362 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2191,(R Z6236 u83 83),Z2191,Z2191⟩,⟨(R u63 Z3239 63),(R (R Z7031 u110 110) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,(R (R Z4764 u48 48) u112 112),Z512,Z512⟩,⟨Z1506,(R (R Z5582 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6522 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3397,(R (R Z7349 u83 83) u110 110),Z3397,Z3397⟩⟩,⟨⟨Z691,Z4970,Z691,Z691⟩,⟨(R u106 Z1753 106),(R (R Z5764 u48 48) u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2778,(R (R Z6719 u68 68) u92 92),Z2778,Z2778⟩,⟨Z3614,(R Z7646 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5137,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1977,Z6062,Z1977,Z1977⟩,⟨(R Z3092 u58 58),(R (R Z6920 u83 83) u92 92),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z349,(R (R Z4407 u48 48) u112 112),Z349,Z349⟩,⟨(R u122 (R u82 Z1334 82) 122),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u122 (R u82 Z1334 82) 122),(R u122 (R u82 Z1334 82) 122)⟩,⟨Z2242,(R Z6301 u92 92),Z2242,Z2242⟩,⟨(R u127 Z3259 127),(R Z7095 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z565,Z4856,Z565,Z565⟩,⟨Z1529,Z5630,Z1529,Z1529⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6559 u116 116),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3456,(R Z7429 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R Z721 u110 110),Z4991,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1813,(R (R Z5824 u48 48) u112 112),Z1813,Z1813⟩,⟨(R u127 Z2840 127),(R (R Z6764 u68 68) u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,(R (R Z7678 u92 92) u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),Z5167,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2066 104),Z6095,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3151 127),(R Z6971 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4568,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1401,(R (R Z5484 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u106 Z2284 106),Z6428,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3316 u112 112),Z7126,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4905 u86 86),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5671,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2668,(R Z6616 u110 110),Z2668,Z2668⟩,⟨Z3521,(R Z7480 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z744 79),Z5020,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1846,(R Z5890 u83 83),Z1846,Z1846⟩,⟨(R u104 Z2888 104),(R Z6809 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3699,Z7703,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7718,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R (R Z5032 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,(R Z5956 u68 68),Z1873,Z1873⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6820 u68 68) u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1181 u83 83),(R (R Z5187 u48 48) u112 112),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R (R u104 Z2077 104) u112 112),Z6119,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R u127 Z3163 127),(R Z6977 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4628,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R Z5505 u48 48) u112 112),Z1413,Z1413⟩,⟨Z2303,(R Z6440 u116 116),Z2303,Z2303⟩,⟨Z3321,Z7135,Z3321,Z3321⟩⟩,⟨⟨Z618,Z4911,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5699,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6654,Z2700,Z2700⟩,⟨Z3533,(R Z7573 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R Z7744 u110 110),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z5077 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1919,(R Z5987 u68 68),Z1919,Z1919⟩,⟨(R u122 (R u106 Z3001 106) 122),(R Z6843 u68 68),(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩⟩,⟨⟨Z277,Z4140,Z277,Z277⟩,⟨Z1260,(R Z5340 u86 86),Z1260,Z1260⟩,⟨(R u106 Z2164 106),Z6150,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u122 Z3214 122),Z7004,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u106 Z489 106),Z4737,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1494,Z5540,Z1494,Z1494⟩,⟨(R (R Z2369 u42 42) u48 48),(R (R Z6482 u92 92) u116 116),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3359,(R (R Z7320 u83 83) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),(R Z4950 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5739 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R (R Z6691 u110 110) u116 116),Z2750,Z2750⟩,⟨Z3572,(R Z7630 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R Z7809 u116 116),(R u1 Z92 1)⟩,⟨Z1025,Z5114,Z1025,Z1025⟩,⟨(R u104 Z1951 104),(R Z6022 u68 68),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z3056 127),(R Z6885 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1310 u18 18) u58 58),(R Z5372 u86 86),(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,⟨Z2214,(R Z6250 u83 83),Z2214,Z2214⟩,⟨(R u127 Z3248 127),(R Z7058 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4809 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1511,Z5599,Z1511,Z1511⟩,⟨(R u49 Z2515 49),Z6535,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R (R (R Z7392 u83 83) u110 110) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z696,Z4978,Z696,Z696⟩,⟨Z1786,(R (R Z5784 u48 48) u112 112),Z1786,Z1786⟩,⟨(R (R Z2801 u86 86) u114 114),(R (R Z6727 u68 68) u110 110),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3619,(R Z7655 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3875,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1085,Z5146,Z1085,Z1085⟩,⟨(R u104 Z2004 104),Z6072,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3097 u58 58),(R Z6930 u83 83),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4448,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1364,Z5418,Z1364,Z1364⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6336 u110 110),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u63 Z3266 63),(R Z7110 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z579,Z4866,Z579,Z579⟩,⟨Z1538,(R (R Z5648 u48 48) u112 112),Z1538,Z1538⟩,⟨(R u49 Z2597 49),Z6579,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,Z7439,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z728 15),Z5002,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1820,(R (R Z5853 u48 48) u112 112),Z1820,Z1820⟩,⟨(R u127 Z2852 127),(R (R Z6781 u68 68) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3665,(R (R Z7685 u92 92) u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R Z7723 u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R Z5043 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R (R Z5966 u68 68) u83 83),Z1894,Z1894⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R (R Z6825 u68 68) u92 92) u110 110),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z250,Z4032,Z250,Z250⟩,⟨(R u88 Z1218 88),Z5191,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R u104 Z2082 104) u112 112),(R Z6123 u92 92),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨Z3175,Z6982,Z3175,Z3175⟩⟩,⟨⟨Z459,Z4648,Z459,Z459⟩,⟨Z1452,Z5518,Z1452,Z1452⟩,⟨Z2319,(R Z6453 u92 92),Z2319,Z2319⟩,⟨Z3326,(R Z7149 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4917 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1628 u24 24),Z5707,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2717 49),(R Z6660 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3540,Z7582,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R Z7760 u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z5085 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1924,(R Z5995 u68 68),Z1924,Z1924⟩,⟨(R u122 (R u106 Z3010 106) 122),(R Z6848 u68 68),(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩⟩,⟨⟨Z291,Z4169,Z291,Z291⟩,⟨Z1268,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1268,Z1268⟩,⟨(R u122 (R u106 Z2172 106) 122),(R Z6156 u110 110),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R Z3227 u110 110),(R Z7012 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u106 Z498 106),Z4741,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1499,(R (R Z5555 u48 48) u112 112),Z1499,Z1499⟩,⟨(R (R Z2374 u42 42) u48 48),Z6494,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3376,(R (R Z7338 u83 83) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z677,Z4955,Z677,Z677⟩,⟨Z1712,(R (R Z5749 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2768,(R Z6702 u116 116),Z2768,Z2768⟩,⟨Z3581,(R Z7637 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3832,(R (R Z7837 u110 110) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1046,(R (R Z5123 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1957,(R Z6038 u83 83),Z1957,Z1957⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4332,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u122 Z1321 122),(R Z5381 u86 86),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2229,(R Z6260 u83 83),Z2229,Z2229⟩,⟨(R u127 Z3252 127),(R Z7066 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4827,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1515,Z5606,Z1515,Z1515⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,Z7413,Z3436,Z3436⟩⟩,⟨⟨Z705,Z4982,Z705,Z705⟩,⟨Z1791,(R (R Z5803 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u63 Z2808 63),(R (R Z6736 u68 68) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3635,(R Z7662 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5153 u48 48) u112 112),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u104 Z2010 104),Z6083,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3124,Z6941,Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4476,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5441,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u106 Z2270 106),(R Z6402 u92 92),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u63 Z3273 63),(R (R Z7115 u92 92) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z587,(R (R Z4894 u48 48) u112 112),Z587,Z587⟩,⟨(R Z1547 u86 86),Z5653,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2610 49),(R Z6592 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,Z7445,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),Z5009,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1827,(R (R Z5863 u48 48) u112 112),Z1827,Z1827⟩,⟨Z2870,(R Z6788 u68 68),Z2870,Z2870⟩,⟨Z3672,(R Z7693 u110 110),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7728 u110 110),(R u65 Z20 65)⟩,⟨Z758,(R (R Z5052 u48 48) u112 112),Z758,Z758⟩,⟨Z1900,(R Z5978 u68 68),Z1900,Z1900⟩,⟨(R u113 Z2953 113),(R Z6830 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z263,Z4049,Z263,Z263⟩,⟨(R u88 Z1228 88),(R Z5327 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2105 u42 42),Z6131,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3197,(R Z6989 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z473,(R (R Z4696 u48 48) u112 112),Z473,Z473⟩,⟨Z1470,Z5522,Z1470,Z1470⟩,⟨(R Z2343 u110 110),(R Z6460 u92 92),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3335,(R Z7168 u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z645 79),(R Z4938 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1646 88),Z5716,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2731 113),Z6668,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3555,Z7588,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z7766 u116 116),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5093,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,(R Z6007 u68 68),Z1932,Z1932⟩,⟨(R u63 Z3024 63),(R (R Z6853 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4263 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1283 u81 81),(R Z5354 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u122 (R u106 Z2182 106) 122),Z6163,(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨(R u63 Z3235 63),(R Z7027 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4750,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1503,(R (R Z5573 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6518 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3393,(R Z7344 u83 83),Z3393,Z3393⟩⟩,⟨⟨Z688,Z4966,Z688,Z688⟩,⟨(R Z1736 u42 42),Z5756,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2774,(R (R Z6715 u68 68) u83 83),Z2774,Z2774⟩,⟨Z3594,(R Z7641 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z154,Z3860,(R Z7846 u116 116),Z154⟩,⟨Z1064,Z5128,Z1064,Z1064⟩,⟨(R u104 Z1966 104),(R Z6054 u92 92),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3089,(R Z6898 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z343 79),Z4376,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z1331 82),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2238,(R (R Z6280 u83 83) u110 110),Z2238,Z2238⟩,⟨(R u127 Z3256 127),Z7073,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4845 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,(R (R Z5621 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2534 113),(R Z6555 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z7424 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z718,Z4988,Z718,Z718⟩,⟨Z1808,(R (R Z5813 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R (R Z6744 u68 68) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,(R Z7673 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5162,Z1129,Z1129⟩,⟨(R u104 Z2060 104),(R Z6090 u116 116),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u63 Z3136 63),Z6960,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4504,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1397,Z5471,Z1397,Z1397⟩,⟨Z2277,Z6410,Z2277,Z2277⟩,⟨(R u127 Z3295 127),Z7120,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z591,Z4901,Z591,Z591⟩,⟨(R Z1551 u86 86),Z5662,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2652,Z6611,Z2652,Z2652⟩,⟨Z3506,(R Z7457 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z741 15),Z5013,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1834,(R (R Z5870 u48 48) u112 112),Z1834,Z1834⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6806 u68 68) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3686,Z7700,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R Z7737 u110 110),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z5056,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1907,(R (R Z5982 u68 68) u92 92),Z1907,Z1907⟩,⟨(R u122 (R u106 Z2994 106) 122),(R (R Z6835 u68 68) u110 110),(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩⟩,⟨⟨Z271,(R (R Z4107 u48 48) u112 112),Z271,Z271⟩,⟨Z1248,(R Z5331 u86 86),Z1248,Z1248⟩,⟨(R u106 Z2112 106),Z6139,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3202 u58 58),Z6996,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R Z483 u42 42),Z4728,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1480,Z5533,Z1480,Z1480⟩,⟨Z2356,(R Z6473 u92 92),Z2356,Z2356⟩,⟨Z3352,(R Z7297 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),(R Z4942 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5724,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6679 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3563,(R Z7602 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3817,(R (R Z7791 u110 110) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z938 u20 20),Z5104,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1942,(R (R Z6015 u68 68) u110 110),Z1942,Z1942⟩,⟨(R u127 Z3045 127),(R Z6876 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4292 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1288,(R Z5363 u86 86),Z1288,Z1288⟩,⟨Z2192,(R Z6242 u83 83),Z2192,Z2192⟩,⟨(R u63 Z3241 63),(R Z7032 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4767,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,(R (R Z5583 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u49 Z2509 49),(R Z6523 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,(R (R Z7350 u83 83) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z692,Z4974,Z692,Z692⟩,⟨(R Z1761 u114 114),Z5774,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2779,(R Z6720 u68 68),Z2779,Z2779⟩,⟨Z3615,(R Z7647 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨(R (R Z1072 u81 81) u86 86),Z5138,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1989,Z6063,Z1989,Z1989⟩,⟨(R Z3093 u58 58),(R Z6921 u83 83),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z353,(R (R Z4408 u48 48) u112 112),Z353,Z353⟩,⟨Z1341,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1341,Z1341⟩,⟨Z2250,(R Z6302 u92 92),Z2250,Z2250⟩,⟨(R u127 Z3260 127),(R Z7103 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z567,Z4857,Z567,Z567⟩,⟨Z1530,Z5631,Z1530,Z1530⟩,⟨(R u49 Z2542 49),(R Z6560 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R (R Z7430 u92 92) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R Z722 u110 110),Z4992,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1814,(R (R Z5828 u48 48) u112 112),Z1814,Z1814⟩,⟨(R u127 Z2846 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,(R (R Z7679 u92 92) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3958 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R (R Z5168 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2068 104),Z6096,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3152 127),(R Z6972 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4572,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R (R Z5495 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2288,Z6430,Z2288,Z2288⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨(R Z614 u92 92),Z4906,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5676 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u20 20),(R Z6619 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3524,Z7481,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5025 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1849 104),(R Z5906 u92 92),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u88 Z2889 88),(R (R Z6814 u68 68) u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3701,Z7707,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R Z7719 u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z5034,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1875,(R Z5958 u68 68),Z1875,Z1875⟩,⟨Z2912,(R (R Z6821 u68 68) u92 92),Z2912,Z2912⟩⟩,⟨⟨Z244,Z4012,Z244,Z244⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5188 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u104 Z2078 104) u112 112),Z6120,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u127 Z3164 127),(R (R Z6978 u92 92) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4632,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1415 u20 20),Z5510,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2304,Z6442,Z2304,Z2304⟩,⟨Z3323,(R Z7142 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z619 15),Z4912,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5702 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),Z6655,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R (R Z7575 u92 92) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3767,(R Z7745 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z787 79),(R Z5078 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1920,(R Z5990 u68 68),Z1920,Z1920⟩,⟨(R u122 (R u106 Z3003 106) 122),(R (R Z6844 u68 68) u110 110),(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩⟩,⟨⟨Z282,Z4144,Z282,Z282⟩,⟨Z1262,(R Z5341 u86 86),Z1262,Z1262⟩,⟨(R u122 (R u106 Z2165 106) 122),Z6151,(R u122 (R u106 Z2165 106) 122),(R u122 (R u106 Z2165 106) 122)⟩,⟨(R u122 Z3216 122),(R Z7006 u116 116),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z491,Z4738,Z491,Z491⟩,⟨Z1495,Z5541,Z1495,Z1495⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z6484 u92 92) u116 116),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3372,(R Z7321 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z669,(R Z4951 u86 86),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5743 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,(R (R Z6692 u110 110) u116 116),Z2753,Z2753⟩,⟨Z3574,(R Z7633 u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,Z7810,(R u1 Z104 1)⟩,⟨Z1026,Z5115,Z1026,Z1026⟩,⟨(R u104 Z1953 104),(R Z6023 u68 68),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 Z3057 127),Z6888,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4316,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1311 u58 58),(R Z5373 u86 86),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2217,(R Z6255 u83 83),Z2217,Z2217⟩,⟨(R u127 Z3249 127),(R Z7059 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4813,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1512,Z5600,Z1512,Z1512⟩,⟨(R u49 Z2518 49),Z6538,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R (R Z7393 u83 83) u110 110),Z3420,Z3420⟩⟩,⟨⟨Z697,Z4979,Z697,Z697⟩,⟨Z1787,(R (R Z5785 u48 48) u112 112),Z1787,Z1787⟩,⟨(R (R Z2802 u86 86) u114 114),(R (R Z6728 u68 68) u116 116),(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩,⟨Z3620,(R (R Z7656 u92 92) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z194,Z194⟩,⟨Z1086,Z5147,Z1086,Z1086⟩,⟨(R u104 Z2006 104),Z6079,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u122 Z3100 122),Z6933,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4456 u48 48) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,(R (R Z5427 u48 48) u112 112),Z1366,Z1366⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6338 u116 116),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u63 Z3268 63),(R Z7112 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z580,(R (R Z4872 u48 48) u112 112),Z580,Z580⟩,⟨Z1539,(R (R Z5649 u48 48) u112 112),Z1539,Z1539⟩,⟨(R u49 Z2598 49),Z6583,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z7440 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z730 15),Z5003,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1821,(R (R Z5857 u48 48) u112 112),Z1821,Z1821⟩,⟨Z2855,(R Z6782 u68 68),Z2855,Z2855⟩,⟨Z3666,Z7688,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R Z7724 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R (R Z5047 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R (R Z5967 u68 68) u83 83),Z1896,Z1896⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z255,(R (R Z4033 u48 48) u112 112),Z255,Z255⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5192,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2083,(R Z6124 u92 92),Z2083,Z2083⟩,⟨Z3177,Z6984,Z3177,Z3177⟩⟩,⟨⟨Z460,Z4676,Z460,Z460⟩,⟨Z1464,Z5519,Z1464,Z1464⟩,⟨Z2321,(R Z6454 u92 92),Z2321,Z2321⟩,⟨Z3327,(R Z7163 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z632 15),Z4918,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1629,Z5708,Z1629,Z1629⟩,⟨(R u49 Z2718 49),(R Z6663 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3542,Z7583,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7761,(R u1 Z39 1)⟩,⟨(R Z810 u112 112),(R Z5086 u86 86),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1929,(R Z5996 u68 68),Z1929,Z1929⟩,⟨(R u122 (R Z3013 u114 114) 122),(R Z6850 u68 68),(R u122 (R Z3013 u114 114) 122),(R u122 (R Z3013 u114 114) 122)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4176 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1273,(R Z5350 u86 86),Z1273,Z1273⟩,⟨(R u122 (R u106 Z2176 106) 122),(R Z6158 u116 116),(R u122 (R u106 Z2176 106) 122),(R u122 (R u106 Z2176 106) 122)⟩,⟨(R u63 Z3232 63),(R Z7013 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4747 u48 48) u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1500,Z5556,Z1500,Z1500⟩,⟨Z2401,Z6495,Z2401,Z2401⟩,⟨Z3378,(R (R (R Z7339 u83 83) u92 92) u110 110),Z3378,Z3378⟩⟩,⟨⟨Z682,Z4956,Z682,Z682⟩,⟨(R Z1733 u42 42),Z5750,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2769,(R Z6703 u116 116),Z2769,Z2769⟩,⟨Z3585,(R Z7638 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z146,Z3854,(R Z7840 u116 116),Z146⟩,⟨Z1048,Z5125,Z1048,Z1048⟩,⟨Z1960,(R Z6040 u83 83),Z1960,Z1960⟩,⟨Z3068,Z6892,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),Z4340,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u82 Z1322 82),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2235,(R Z6264 u83 83),Z2235,Z2235⟩,⟨(R u127 Z3253 127),(R Z7070 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4828,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z5607,Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,Z7414,Z3437,Z3437⟩⟩,⟨⟨Z708,Z4983,Z708,Z708⟩,⟨Z1796,(R (R Z5807 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u63 Z2811 63),(R Z6737 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,(R (R Z7663 u92 92) u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1099 u18 18) u24 24),Z5155,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2029,Z6084,Z2029,Z2029⟩,⟨(R u63 Z3125 63),(R Z6943 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4484,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1390 u92 92),(R (R Z5450 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2271 106),(R Z6404 u92 92),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3291 127),(R Z7116 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z588,(R (R Z4898 u48 48) u112 112),Z588,Z588⟩,⟨(R Z1548 u86 86),Z5654,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2632 113),Z6596,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,Z7448,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z735 15),Z5010,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,(R (R Z5864 u48 48) u112 112),Z1828,Z1828⟩,⟨(R Z2880 u40 40),(R (R Z6789 u68 68) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3677,(R Z7694 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7730 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R (R Z5053 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1901,(R Z5979 u68 68),Z1901,Z1901⟩,⟨(R u113 Z2956 113),(R Z6831 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z267,Z4051,Z267,Z267⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5328 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2107 u42 42),Z6132,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3199 u58 58),Z6990,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z480,(R (R Z4712 u48 48) u112 112),Z480,Z480⟩,⟨Z1471,(R (R Z5528 u48 48) u112 112),Z1471,Z1471⟩,⟨(R Z2344 u110 110),(R Z6463 u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3337,(R Z7170 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z646 79),(R Z4939 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1647 88),(R (R Z5721 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2732 113),(R Z6674 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3557,(R Z7593 u110 110),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R Z7773 u116 116),(R u65 Z66 65)⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R Z5098 u48 48) u112 112),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1933,(R Z6010 u68 68),Z1933,Z1933⟩,⟨(R u63 Z3025 63),(R Z6854 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4264 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1285 u81 81),(R (R (R Z5359 u48 48) u86 86) u112 112),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6164,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u63 Z3237 63),(R Z7028 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4757,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1504,(R (R Z5577 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6519 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3394,(R Z7347 u83 83),Z3394,Z3394⟩⟩,⟨⟨Z689,Z4968,Z689,Z689⟩,⟨(R Z1737 u42 42),(R (R Z5757 u48 48) u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2776,(R Z6716 u68 68),Z2776,Z2776⟩,⟨Z3595,(R Z7643 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z156,Z3861,(R (R Z7849 u110 110) u116 116),Z156⟩,⟨Z1065,(R (R Z5134 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1969,(R Z6056 u92 92),Z1969,Z1969⟩,⟨Z3090,Z6899,Z3090,Z3090⟩⟩,⟨⟨(R u79 Z344 79),Z4384,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u122 (R u82 Z1332 82) 122),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u122 (R u82 Z1332 82) 122),(R u122 (R u82 Z1332 82) 122)⟩,⟨Z2240,(R Z6286 u83 83),Z2240,Z2240⟩,⟨(R u127 Z3257 127),Z7077,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4849,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,Z5622,Z1520,Z1520⟩,⟨(R u113 Z2535 113),(R Z6556 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z7426 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z719 u110 110),Z4989,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1809,Z5815,Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R (R Z6745 u68 68) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,(R (R Z7674 u92 92) u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,Z5163,Z1141,Z1141⟩,⟨(R u104 Z2062 104),(R Z6091 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3137 63),(R Z6968 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4540 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,Z5473,Z1398,Z1398⟩,⟨(R u106 Z2282 106),Z6411,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u127 Z3297 127),Z7123,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z604,Z4902,Z604,Z604⟩,⟨(R Z1552 u86 86),(R (R Z5668 u48 48) u112 112),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2658,Z6612,Z2658,Z2658⟩,⟨Z3517,(R Z7458 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5017 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1838,(R (R Z5871 u48 48) u112 112),Z1838,Z1838⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6807 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3688,(R Z7701 u110 110),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R Z7738 u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R Z5074 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,(R (R Z5983 u68 68) u92 92),Z1911,Z1911⟩,⟨(R u122 Z2995 122),(R (R Z6836 u68 68) u116 116),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z272,(R (R Z4108 u48 48) u112 112),Z272,Z272⟩,⟨Z1254,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1254,Z1254⟩,⟨(R u106 Z2113 106),Z6140,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u122 Z3208 122),(R Z6997 u110 110),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R Z484 u42 42),Z4733,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1481,Z5534,Z1481,Z1481⟩,⟨Z2357,(R Z6474 u92 92),Z2357,Z2357⟩,⟨Z3353,(R Z7298 u83 83),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z657 79),(R Z4944 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5728 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6680 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3564,(R Z7608 u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3823,(R Z7792 u110 110),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z940 u20 20),Z5105,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1943,(R (R Z6016 u68 68) u110 110),Z1943,Z1943⟩,⟨(R u127 Z3049 127),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4296 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1291,(R Z5364 u86 86),Z1291,Z1291⟩,⟨Z2203,(R Z6244 u83 83),Z2203,Z2203⟩,⟨(R u63 Z3242 63),(R Z7034 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4788 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1508,Z5585,Z1508,Z1508⟩,⟨(R u49 Z2510 49),(R Z6524 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,(R Z7351 u83 83),Z3412,Z3412⟩⟩,⟨⟨Z693,(R (R Z4975 u48 48) u112 112),Z693,Z693⟩,⟨Z1765,(R (R Z5775 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2787,(R Z6721 u68 68),Z2787,Z2787⟩,⟨Z3616,(R (R Z7648 u92 92) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5139,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1990,Z6064,Z1990,Z1990⟩,⟨(R Z3094 u58 58),(R Z6927 u83 83),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z354,Z4423,Z354,Z354⟩,⟨Z1343,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1343,Z1343⟩,⟨Z2251,Z6310,Z2251,Z2251⟩,⟨(R u127 Z3263 127),(R Z7107 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z569,Z4858,Z569,Z569⟩,⟨Z1532,(R (R Z5639 u48 48) u112 112),Z1532,Z1532⟩,⟨(R u49 Z2544 49),Z6563,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R (R Z7431 u92 92) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4998 u48 48) u112 112),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1815,(R (R Z5832 u48 48) u112 112),Z1815,Z1815⟩,⟨(R u127 Z2847 127),(R (R Z6768 u68 68) u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3651,(R Z7680 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3988 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R (R Z5179 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2069 104),(R Z6106 u83 83),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z3153 127),(R Z6973 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4576 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R (R Z5499 u48 48) u112 112),Z1406,Z1406⟩,⟨(R Z2293 u112 112),Z6432,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3318,Z7129,Z3318,Z3318⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4907,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5679,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u20 20),(R Z6620 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3527,(R Z7486 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z746 79),Z5026,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1855 104),(R Z5938 u110 110),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6815 u68 68) u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3703,(R Z7708 u110 110),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31627 ok31627)
